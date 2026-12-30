//! Random linear combination of 200 constraints. The highest degree
//! is eight, including the selector. The chain offset tracks the query
//! index directly, with no coset point or private digit decomposition.
#![allow(
    clippy::many_single_char_names,
    clippy::needless_range_loop,
    reason = "AIR lane indices"
)]
use crate::layout::{
    A, B, B0, B1, CARRY, CLAIM, CLAIM_IN, CLAIM_OUT, COIN, COLS, F1, F2, F3, F4, F5, F6, F7, FA,
    FB, INVERSE, LAMBDA, LEAF_CAP, NEXT, NEXT_COINS, NODE, NODES, OUT, PARTIAL, PRODUCT, REM, RHO,
    S_IN, SHIFT, Tree, sel,
};
use starkryoshka_field::{Ef, Fp};
use starkryoshka_rvm::gadgets::{external, full, internal, partial_key, sbox, triple};
use starkryoshka_rvm::gkr::{combine, descend};

use starkryoshka_rvm::fixed::Scalar;
struct Acc<V> {
    alpha: V,
    total: V,
    group: V,
    count: u64,
}

impl<V: Scalar> Acc<V> {
    fn push(&mut self, e: V) {
        self.group = self.group * self.alpha + e;
        self.count += 1;
    }
    fn close(&mut self, selector: V) {
        let mut power = V::from(Ef::ONE);
        let mut base = self.alpha;
        while self.count > 0 {
            if self.count & 1 == 1 {
                power = power * base;
            }
            base = base * base;
            self.count >>= 1;
        }
        self.total = self.total * power + selector * self.group;
        self.group = V::from(Ef::ZERO);
        self.count = 0;
    }
}

/// One round of the lookup argument: the claim after the message `m`, the
/// coordinate `rho` and the coin `r`. The message holds coefficients one to
/// four of a polynomial `p` with `(1 - rho) p(0) + rho p(1) = claim`.
#[must_use]
pub fn round<V: Scalar>(claim: V, m: &[V; 4], rho: V, r: V) -> V {
    let sum = m[0] + m[1] + m[2] + m[3];
    claim - rho * sum + r * (m[0] + r * (m[1] + r * (m[2] + r * m[3])))
}

/// Evaluate the batched constraints at one point.
#[must_use]
#[expect(clippy::too_many_lines, reason = "one fixed constraint order")]
pub fn evaluate_with<V: Scalar>(
    cur: &[V; COLS],
    next: &[V; NEXT.len()],
    shift: &[V; SHIFT.len()],
    s: &[V; sel::COUNT],
    roots: &[[V; 4]; 2],
    alpha: V,
) -> V {
    let mut acc = Acc {
        alpha,
        total: V::from(Ef::ZERO),
        group: V::from(Ef::ZERO),
        count: 0,
    };
    let next_state: [V; 16] = core::array::from_fn(|i| next[i]);
    // First rows: the initial layer and four full rounds.
    let mut s0: [V; 16] = core::array::from_fn(|l| cur[S_IN + l]);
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
    let mut z: [V; 16] = core::array::from_fn(|l| cur[F4 + l]);
    for j in 0..22 {
        let p = cur[PARTIAL + j];
        acc.push(p - sbox(z[0] + V::from(partial_key(j).into())));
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
    let fe = V::from(Ef::ONE) - fa - fb;
    for f in [fa, fb, b0, b1] {
        acc.push(f * f - f);
    }
    acc.push(fa * fb);
    acc.push((V::from(Ef::ONE) - fa) * cur[A]);
    acc.push(fe * cur[B]);
    acc.push(fe * cur[REM]);
    for l in 12..16 {
        acc.push(fa * (next_state[l] - cur[OUT + l]));
    }
    let (n0, n1) = (V::from(Ef::ONE) - b0, V::from(Ef::ONE) - b1);
    let pick = [n0 * n1, b0 * n1, n0 * b1, b0 * b1];
    let digest: [V; 4] = core::array::from_fn(|l| cur[OUT + l] + cur[CARRY + l]);
    for l in 0..4 {
        let mut child: V = (0..4)
            .map(|k| pick[k] * next_state[4 * k + l])
            .fold(V::from(Ef::ZERO), |a, b| a + b);
        if l == 3 {
            child -= pick[3] * NODE;
        }
        acc.push(fb * (digest[l] - child));
    }
    acc.close(s[sel::C0] + s[sel::C1]);
    for (tree, selector) in Tree::ALL.into_iter().zip([sel::C0, sel::C1]) {
        for l in 0..4 {
            acc.push(fe * (digest[l] - roots[tree.round()][l]));
        }
        acc.close(s[selector]);
    }
    // Transitions to the next chain row, with round-one corrections.
    let (sc, sn) = (s[sel::C], s[sel::N1]);
    let [rem1, a1, bb1, _, _, _] = *shift;

    let (a, b, rem) = (cur[A], cur[B], cur[REM]);
    acc.push(
        sc * (a1 - a + fa - fe * V::from(Ef::from_u64(10))) + sn * fe * V::from(Ef::from_u64(3)),
    );
    acc.push(sc * (bb1 - b + fb - fe * V::from(Ef::from_u64(11))));
    acc.push(sc * fb * (rem - rem1.double().double() - b0 - b1.double()));
    acc.push(sc * fa * (rem1 - rem));
    for l in 0..4 {
        acc.push(sc * fe * (next_state[12 + l] - V::from(LEAF_CAP[l].into())));
    }
    acc.close(V::from(Ef::ONE));
    // Rounds of the lookup argument. The rows before a permutation of values
    // are not rounds, but the constraint holds there as well: their
    // coordinate is not claimed, and it makes up for the difference.
    let message: [V; 4] = core::array::from_fn(|k| triple(&next_state[3 * k..]));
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
    let nodes: [V; 8] = core::array::from_fn(|k| triple(&cur[NODES + 3 * k..]));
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
    acc.push(d * triple(&cur[INVERSE..]) - V::from(Ef::ONE));
    acc.push(triple(&cur[CLAIM_OUT..]) - descend(&nodes, [u0, u1], lambda));
    acc.close(s[sel::LR]);
    acc.total
}

/// Native outer AIR evaluation.
#[must_use]
pub fn evaluate(
    cur: &[Ef; COLS],
    next: &[Ef; NEXT.len()],
    shift: &[Ef; SHIFT.len()],
    s: &[Ef; sel::COUNT],
    roots: &[[Fp; 4]; 2],
    alpha: Ef,
) -> Ef {
    evaluate_with(
        cur,
        next,
        shift,
        s,
        &roots.map(|r| r.map(Ef::from_base)),
        alpha,
    )
}
