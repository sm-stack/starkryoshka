//! Batched row constraints. Constraint `i` of `N` has weight `alpha^(N-1-i)`
//! times its public selector, evaluated by Horner's rule in a fixed order.
//! Every constraint has degree at most eight, counting the selector.
//!
//! The permutation, transcript and chain constraints are those of the frozen
//! Stage B. Fold rows fold one leaf, or one half of a round-one leaf, at the
//! public coins; term rows evaluate the WHIR equality weight of a query
//! point. The lookup argument adds one constraint for a round, two for a
//! layer row's children and one for the products of the zerocheck.
#![allow(
    clippy::many_single_char_names,
    clippy::needless_range_loop,
    reason = "protocol notation indexes lanes and coordinates"
)]
use crate::{
    N,
    layout::{
        A, ACC, B, B0, B1, CARRY, CLAIM, CLAIM_IN, CLAIM_OUT, COIN, COLS, DIGITS, F1, F2, F3, F4,
        F5, F6, F7, FA, FB, INV, INVERSE, K, LAMBDA, LEAF_BLOCKS, LEAF_CAP, LEVELS, NDIGITS, NEXT,
        NEXT_COINS, NODE, NODES, NY, OUT, PARTIAL, POW, PRODUCT, REM, RHO, S_IN, SHIFT, SPLIT, TA,
        TB, TERM, Tree, VALUE, WIDTH, X, X4, X16, XC, XQ, Y, omega, sel,
    },
};
pub use starkryoshka_circuit_dsl::stage_b::air::{
    U, U2, external, fold, full, internal, partial_key, sbox, triple,
};
use starkryoshka_field::{Ef, Fp};
use starkryoshka_rvm::gkr::{combine, descend};

/// Constants of the constraint polynomial, fixed before batching.
#[derive(Clone, Copy, Debug)]
pub struct Consts {
    /// WHIR folding coins.
    pub coins: [Ef; N],
    /// Roots of `main` and round one.
    pub roots: [[Fp; 4]; 2],
    /// Evaluation domain generators.
    pub omega: [Fp; 2],
    /// Absorptions per chain, minus one.
    pub absorb: [Fp; 2],
    /// Routing steps per chain.
    pub levels: [Fp; 2],
}

impl Consts {
    /// Bind the public values.
    #[must_use]
    pub fn new(coins: [Ef; N], roots: [[Fp; 4]; 2]) -> Self {
        Self {
            coins,
            roots,
            omega: [omega(0), omega(1)],
            absorb: LEAF_BLOCKS.map(|b| Fp::from_u64(b as u64 - 1)),
            levels: LEVELS.map(|l| Fp::from_u64(l as u64)),
        }
    }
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
pub const CONSTRAINTS: usize = 68 + 58 + 32 + 4 + 16 + 8 + 10 + 5 + 1 + 50 + 2 + 2 + 1 + 3;

/// One round of the lookup argument: the claim after the message `m`, the
/// coordinate `rho` and the coin `r`. The message holds coefficients one to
/// four of a polynomial `p` with `(1 - rho) p(0) + rho p(1) = claim`.
#[must_use]
pub fn round(claim: Ef, m: &[Ef; 4], rho: Ef, r: Ef) -> Ef {
    let sum = m[0] + m[1] + m[2] + m[3];
    claim - rho * sum + r * (m[0] + r * (m[1] + r * (m[2] + r * m[3])))
}

/// Fold a round-one half leaf: `lanes` holds sixteen extension elements at
/// positions `16 h ..16 h + 16` of the full leaf, the other half is zero.
#[must_use]
pub fn fold_half(lanes: &[Ef], half: usize, xs: &[Ef; 5], coins: &[Ef]) -> Ef {
    let mut leaf = [Ef::ZERO; WIDTH];
    for i in 0..WIDTH / 2 {
        leaf[16 * half + i] = triple(&lanes[3 * i..]);
    }
    fold(&mut leaf, xs, coins)
}

/// Fold a round-zero leaf of 32 base lanes.
#[must_use]
pub fn fold_base(lanes: &[Ef], xs: &[Ef; 5], coins: &[Ef]) -> Ef {
    let mut leaf: [Ef; WIDTH] = core::array::from_fn(|i| lanes[i]);
    fold(&mut leaf, xs, coins)
}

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
    let mut state = s0;
    for (r, &t) in [F1, F2, F3].iter().enumerate() {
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
    for (tree, selector) in Tree::ALL.into_iter().zip([sel::C0, sel::C1]) {
        for l in 0..4 {
            acc.push(fe * (digest[l] - c.roots[tree.round()][l]));
        }
        acc.close(s[selector]);
    }
    // Transitions to the next chain row, with round-one corrections.
    let (sc, sn) = (s[sel::C], s[sel::N1]);
    let [rem1, a1, bb1, acc1, pow1, _] = *shift;
    let (a, b, rem, x, pow) = (cur[A], cur[B], cur[REM], cur[ACC], cur[POW]);
    acc.push(sc * (a1 - a + fa - fe * c.absorb[0]) - sn * fe * (c.absorb[1] - c.absorb[0]));
    acc.push(sc * (bb1 - b + fb - fe * c.levels[0]) - sn * fe * (c.levels[1] - c.levels[0]));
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
    acc.push(xs[0] * cur[XC] - Ef::ONE);
    acc.close(s[sel::F0] + s[sel::FL] + s[sel::FH]);
    let value = triple(&cur[VALUE..]);
    let f0 = fold_base(cur, &xs, &c.coins[..K]);
    let lo = fold_half(cur, 0, &xs, &c.coins[K..2 * K]);
    let hi = fold_half(cur, 1, &xs, &c.coins[K..2 * K]);
    acc.push(s[sel::F0] * (value - f0) + s[sel::FL] * (value - lo) + s[sel::FH] * (value - hi));
    acc.close(Ef::ONE);
    // Term rows.
    let xq = cur[XQ];
    acc.push(cur[X4] - xq.square().square());
    acc.push(cur[X16] - cur[X4].square().square());
    acc.push(cur[Y] - cur[X16].square());
    for m in 0..NY - 1 {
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
    let [p0, p1] = factors(&c.coins, |m| cur[Y + m]);
    acc.push(s[sel::TQ0] * (ta - p0[0]) + s[sel::TQ1] * (ta - p1[0]));
    acc.push(s[sel::TQ0] * (tb - p0[1]) + s[sel::TQ1] * (tb - p1[1]));
    acc.close(Ef::ONE);
    // Rounds of the lookup argument. The rows before a permutation of values
    // are not rounds, but the constraint holds there as well: their
    // coordinate is not claimed, and it makes up for the difference.
    let message: [Ef; 4] = core::array::from_fn(|k| triple(&next_state[3 * k..]));
    let rho = triple(&cur[RHO..]);
    acc.push(triple(&cur[COIN..]) - triple(&cur[OUT..]));
    let claim = round(triple(&cur[CLAIM..]), &message, rho, triple(&shift[3..]));
    acc.push(triple(shift) - claim);
    acc.close(s[sel::GR]);
    // Zerocheck: the part of a round that is not linear in the table.
    let sum = message[0] + message[1] + message[2] + message[3];
    acc.push(triple(&cur[PRODUCT..]) - rho * sum);
    acc.close(s[sel::ZR]);
    // Layers of the lookup argument.
    let nodes: [Ef; 8] = core::array::from_fn(|k| triple(&cur[NODES + 3 * k..]));
    let [u0, u1, lambda] = core::array::from_fn(|k| triple(&cur[NEXT_COINS + 3 * k..]));
    let [n, d] = combine(&nodes);
    acc.push(n + triple(&cur[LAMBDA..]) * d - triple(&cur[CLAIM_IN..]));
    // `d` is the product of the four claimed child denominators. Requiring
    // an inverse only adds a check, so it costs no soundness. It is stricter
    // than the native GKR verifier, which needs `d != 0` at the top only, so
    // it is a completeness condition: below the top the children are values
    // of multilinear extensions at random coordinates. Honest denominators
    // are nonzero on the hypercube (barring a LogUp pole), so each extension
    // is a nonzero polynomial, and by Schwartz–Zippel an honest proof fails
    // here with probability at most its number of variables over `|F|`.
    acc.push(d * triple(&cur[INVERSE..]) - Ef::ONE);
    acc.push(triple(&cur[CLAIM_OUT..]) - descend(&nodes, [u0, u1], lambda));
    acc.close(s[sel::LR]);
    acc.total
}

/// The two partial products of the equality weight of each round, from the
/// squares `y(m) = x^(32 * 2^m)` of a term row.
pub fn factors(coins: &[Ef; N], y: impl Fn(usize) -> Ef) -> [[Ef; 2]; 2] {
    let factor = |coin: Ef, y: Ef| Ef::ONE + coin * (y - Ef::ONE);
    let mut out = [[Ef::ONE; 2]; 2];
    for (r, start) in [(0, K), (1, 2 * K)] {
        for m in 0..N - start {
            out[r][usize::from(m >= SPLIT[r])] *= factor(coins[start + m], y(m));
        }
    }
    out
}
