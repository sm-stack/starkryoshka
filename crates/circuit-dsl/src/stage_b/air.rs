//! Batched row constraints. Constraint `i` of `N` has weight `alpha^(N-1-i)`
//! times its public selector, evaluated by Horner's rule in a fixed order.
//! Every constraint has degree at most eight, counting the selector.
#![allow(
    clippy::many_single_char_names,
    clippy::needless_range_loop,
    reason = "protocol notation indexes lanes and coordinates"
)]
use super::layout::{
    A, ACC, B, B0, B1, CARRY, COLS, DIGITS, F1, F2, F3, F4, F5, F6, F7, FA, FB, INV, LEAF_CAP,
    NDIGITS, NEXT, NODE, OUT, PARTIAL, POW, REM, S_IN, SHIFT, Shape, TA, TB, TERM, VALUE, X, X4,
    X16, XQ, Y, sel,
};
use starkryoshka_field::{
    Ef, Fp,
    poseidon2_keys::{DIAG_16, KEYS_16},
};

/// Extension basis element `u`.
pub const U: Ef = Ef([Fp::ZERO, Fp::ONE, Fp::ZERO]);
/// Its square.
pub const U2: Ef = Ef([Fp::ZERO, Fp::ZERO, Fp::ONE]);

/// Recompose three base lanes in the `u` basis.
#[must_use]
pub fn triple(v: &[Ef]) -> Ef {
    v[0] + U * v[1] + U2 * v[2]
}

/// Constants of the constraint polynomial, fixed before batching.
#[derive(Clone, Copy, Debug)]
pub struct Consts {
    /// Stage A WHIR folding coins.
    pub coins: [Ef; 17],
    /// Stage A WHIR variables.
    pub n: usize,
    /// Both Stage A roots.
    pub roots: [[Fp; 4]; 2],
    /// Evaluation domain generators.
    pub omega: [Fp; 2],
    /// Absorptions per chain.
    pub absorb: [Fp; 2],
    /// Routing steps per chain.
    pub levels: Fp,
}
impl Consts {
    /// Bind the shape and the public Stage A values.
    #[must_use]
    pub fn new(shape: &Shape, coins: [Ef; 17], roots: [[Fp; 4]; 2]) -> Self {
        Self {
            coins,
            n: shape.n,
            roots,
            omega: [shape.omega(0), shape.omega(1)],
            absorb: shape.leaf.map(|b| Fp::from_u64(b as u64 - 1)),
            levels: Fp::from_u64(shape.levels as u64),
        }
    }
}

/// External Poseidon2 layer.
pub fn external(state: &mut [Ef; 16]) {
    for block in state.as_chunks_mut::<4>().0 {
        let [a, b, c, d] = *block;
        let ab = a + b;
        let cd = c + d;
        let sum = ab + cd;
        *block = [sum + b + ab, sum + b + c + c, sum + d + cd, sum + d + a + a];
    }
    for j in 0..4 {
        let sum = state[j + 4..]
            .iter()
            .step_by(4)
            .fold(state[j], |x, &y| x + y);
        for x in state[j..].iter_mut().step_by(4) {
            *x += sum;
        }
    }
}
/// Internal Poseidon2 layer.
pub fn internal(state: &mut [Ef; 16]) {
    let sum: Ef = state.iter().copied().sum();
    for (x, &d) in state.iter_mut().zip(&DIAG_16) {
        *x = sum + *x * d;
    }
}
/// Seventh power.
#[must_use]
pub fn sbox(x: Ef) -> Ef {
    let x2 = x.square();
    let x3 = x2 * x;
    x3.square() * x
}
/// Key of full round `r` in `0..8` and lane `l`.
#[must_use]
pub fn full_key(r: usize, l: usize) -> Fp {
    KEYS_16[if r < 4 {
        16 * r + l
    } else {
        86 + 16 * (r - 4) + l
    }]
}
/// Key of partial round `j`.
#[must_use]
pub fn partial_key(j: usize) -> Fp {
    KEYS_16[64 + j]
}
/// One full round on post-linear states.
#[must_use]
pub fn full(state: &[Ef], r: usize) -> [Ef; 16] {
    let mut s: [Ef; 16] = core::array::from_fn(|l| sbox(state[l] + full_key(r, l)));
    external(&mut s);
    s
}

/// Inverse powers of the primitive `2^k`-th root, for `j < 2^(k-1)`.
#[must_use]
pub fn twiddle(k: usize, j: usize) -> Fp {
    Fp::inv_two_adic_root_of_unity(u32::try_from(k).unwrap_or(u32::MAX))
        .unwrap_or(Fp::ZERO)
        .pow(j as u64)
}

/// The Stage A fold of one leaf with inverse coset point powers `xs`.
#[must_use]
pub fn fold(leaf: &mut [Ef], xs: &[Ef], coins: &[Ef]) -> Ef {
    let k = coins.len();
    let tw: [Fp; 16] = core::array::from_fn(|j| twiddle(k, j));
    let mut half = leaf.len() / 2;
    for (i, &r) in coins.iter().enumerate() {
        let left = Ef::ONE - r;
        let right = r * xs[i];
        for j in 0..half {
            let a = leaf[j];
            let b = leaf[j + half];
            let t = if j == 0 { right } else { right * tw[j << i] };
            leaf[j] = left * (a + b) + t * (a - b);
        }
        half /= 2;
    }
    leaf[0] * Fp::HALF.pow(k as u64)
}

struct Acc {
    alpha: Ef,
    total: Ef,
    group: Ef,
    count: u64,
}
impl Acc {
    fn push(&mut self, e: Ef) {
        self.group = self.group * self.alpha + e;
        self.count += 1;
    }
    fn close(&mut self, selector: Ef) {
        self.total = self.total * self.alpha.pow(self.count) + selector * self.group;
        self.group = Ef::ZERO;
        self.count = 0;
    }
}

/// Count of batched constraints.
pub const CONSTRAINTS: usize = 68 + 58 + 32 + 4 + 16 + 8 + 10 + 6 + 50;

/// Evaluate the batched constraints at one point.
#[must_use]
#[expect(clippy::too_many_lines, reason = "one fixed constraint order")]
pub fn evaluate(
    cur: &[Ef; COLS],
    next: &[Ef; NEXT.len()],
    shift: &[Ef; SHIFT.len()],
    s: &[Ef; sel::COUNT],
    c: &Consts,
    alpha: Ef,
) -> Ef {
    let mut acc = Acc {
        alpha,
        total: Ef::ZERO,
        group: Ef::ZERO,
        count: 0,
    };
    let next_state: &[Ef; 16] = next.first_chunk().unwrap_or(&[Ef::ZERO; 16]);
    // First rows: the initial layer and four full rounds.
    let mut s0: [Ef; 16] = core::array::from_fn(|l| cur[S_IN + l]);
    external(&mut s0);
    let targets = [F1, F2, F3];
    let mut state = s0;
    for (r, &t) in targets.iter().enumerate() {
        let y = full(&state, r);
        for l in 0..16 {
            acc.push(cur[t + l] - y[l]);
        }
        state = core::array::from_fn(|l| cur[t + l]);
    }
    let y = full(&state, 3);
    for l in 0..16 {
        acc.push(next_state[l] - y[l]);
    }
    for l in 0..4 {
        acc.push(next[16 + l] - cur[S_IN + l]);
    }
    acc.close(s[sel::P0]);
    // Second rows: partial rounds, the fifth and sixth full rounds.
    let mut z: [Ef; 16] = core::array::from_fn(|l| cur[F4 + l]);
    for j in 0..22 {
        let p = cur[PARTIAL + j];
        acc.push(p - sbox(z[0] + partial_key(j)));
        z[0] = p;
        internal(&mut z);
    }
    let y = full(&z, 4);
    for l in 0..16 {
        acc.push(cur[F5 + l] - y[l]);
    }
    let y = full(&cur[F5..F5 + 16], 5);
    for l in 0..16 {
        acc.push(next_state[l] - y[l]);
    }
    for l in 0..4 {
        acc.push(next[16 + l] - cur[CARRY + l]);
    }
    acc.close(s[sel::P1]);
    // Third rows: the last two full rounds.
    let y = full(&cur[F6..F6 + 16], 6);
    for l in 0..16 {
        acc.push(cur[F7 + l] - y[l]);
    }
    let y = full(&cur[F7..F7 + 16], 7);
    for l in 0..16 {
        acc.push(cur[OUT + l] - y[l]);
    }
    acc.close(s[sel::P2]);
    // Transcript capacity continuity.
    for l in 12..16 {
        acc.push(next_state[l] - cur[OUT + l]);
    }
    acc.close(s[sel::T]);
    // Chain flags and routing, on every chain row.
    let (fa, fb, b0, b1) = (cur[FA], cur[FB], cur[B0], cur[B1]);
    let fe = Ef::ONE - fa - fb;
    for f in [fa, fb, b0, b1] {
        acc.push(f.square() - f);
    }
    acc.push(fa * fb);
    acc.push((Ef::ONE - fa) * cur[A]);
    acc.push(fe * cur[B]);
    acc.push(fe * cur[REM]);
    for l in 12..16 {
        acc.push(fa * (next_state[l] - cur[OUT + l]));
    }
    let (n0, n1) = (Ef::ONE - b0, Ef::ONE - b1);
    let pick = [n0 * n1, b0 * n1, n0 * b1, b0 * b1];
    let digest: [Ef; 4] = core::array::from_fn(|l| cur[OUT + l] + cur[CARRY + l]);
    for l in 0..4 {
        let mut child: Ef = (0..4).map(|k| pick[k] * next_state[4 * k + l]).sum();
        if l == 3 {
            child -= pick[3] * NODE;
        }
        acc.push(fb * (digest[l] - child));
    }
    acc.close(s[sel::C0] + s[sel::C1]);
    for r in 0..2 {
        for l in 0..4 {
            acc.push(fe * (digest[l] - c.roots[r][l]));
        }
        acc.close(s[[sel::C0, sel::C1][r]]);
    }
    // Transitions to the next chain row, with round-one corrections.
    let (sc, sn) = (s[sel::C], s[sel::N1]);
    let [rem1, a1, bb1, acc1, pow1] = *shift;
    let (a, b, rem, x, pow) = (cur[A], cur[B], cur[REM], cur[ACC], cur[POW]);
    acc.push(sc * (a1 - a + fa - fe * c.absorb[0]) - sn * fe * (c.absorb[1] - c.absorb[0]));
    acc.push(sc * (bb1 - b + fb - fe * c.levels));
    acc.push(sc * fb * (rem - rem1.double().double() - b0 - b1.double()));
    acc.push(sc * fa * (rem1 - rem));
    let pow2 = pow.square();
    let step = x * (Ef::ONE + b0 * (pow - Ef::ONE)) * (Ef::ONE + b1 * (pow2 - Ef::ONE));
    acc.push(sc * (acc1 - fa * x - fb * step - fe * Fp::PRIMITIVE_ROOT));
    acc.push(
        sc * (pow1 - fa * pow - fb * pow2.square() - fe * c.omega[0])
            - sn * fe * (c.omega[1] - c.omega[0]),
    );
    for l in 0..4 {
        acc.push(sc * fe * (next_state[12 + l] - LEAF_CAP[l]));
    }
    acc.close(Ef::ONE);
    // Fold rows.
    let xs: [Ef; 5] = core::array::from_fn(|i| cur[X + i]);
    for i in 0..4 {
        acc.push(xs[i + 1] - xs[i].square());
    }
    acc.push(xs[0] * next[XQ] - Ef::ONE);
    acc.close(s[sel::FQ0] + s[sel::FQ1]);
    let value = triple(&cur[VALUE..]);
    let mut base: [Ef; 32] = core::array::from_fn(|i| cur[i]);
    let f0 = fold(&mut base, &xs, &c.coins[..5]);
    let mut ext: [Ef; 16] = core::array::from_fn(|i| triple(&cur[3 * i..]));
    let f1 = fold(&mut ext, &xs, &c.coins[5..9]);
    acc.push(s[sel::FQ0] * (value - f0) + s[sel::FQ1] * (value - f1));
    acc.close(Ef::ONE);
    // Term rows.
    let xq = cur[XQ];
    acc.push(cur[X4] - xq.square().square());
    acc.push(cur[X16] - cur[X4].square().square());
    acc.push(cur[Y] - cur[X16].square());
    for m in 0..11 {
        acc.push(cur[Y + m + 1] - cur[Y + m].square());
    }
    for i in 0..NDIGITS {
        let d = cur[DIGITS + i];
        acc.push(d * (d - Ef::ONE) * (d - Ef::TWO) * (d - Ef::from_u64(3)));
    }
    let top = (16..NDIGITS)
        .rev()
        .fold(Ef::ZERO, |t, i| t.double().double() + cur[DIGITS + i]);
    acc.push(cur[INV] * (top - Ef::from_u64(u64::from(u32::MAX))) - Ef::ONE);
    let (ta, tb) = (triple(&cur[TA..]), triple(&cur[TB..]));
    acc.push(triple(&cur[TERM..]) - ta * tb);
    acc.close(s[sel::TQ0] + s[sel::TQ1]);
    let factor = |coin: Ef, y: Ef| Ef::ONE + coin * (y - Ef::ONE);
    let n = c.n;
    let y0: [Ef; 12] = core::array::from_fn(|m| cur[Y + m]);
    let z: [Ef; 13] = core::array::from_fn(|m| if m == 0 { cur[X16] } else { y0[m - 1] });
    let a0: Ef = (0..6).map(|m| factor(c.coins[5 + m], y0[m])).product();
    let b0p: Ef = (6..n - 5).map(|m| factor(c.coins[5 + m], y0[m])).product();
    let a1: Ef = (0..6).map(|m| factor(c.coins[9 + m], z[m])).product();
    let b1p: Ef = (6..n - 9).map(|m| factor(c.coins[9 + m], z[m])).product();
    acc.push(s[sel::TQ0] * (ta - a0) + s[sel::TQ1] * (ta - a1));
    acc.push(s[sel::TQ0] * (tb - b0p) + s[sel::TQ1] * (tb - b1p));
    acc.close(Ef::ONE);
    acc.total
}
