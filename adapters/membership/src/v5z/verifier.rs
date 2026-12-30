// Adapted from leanEthereum/leanPCS 67e63be3. MIT OR Apache-2.0.
//! Reduce a membership-v5g proof stream to three one-point PCS claims.
//! The [app transcript](super::transcript) binds the index and resolved claim.
//! It reads W's root, samples α, reads T's root, samples s, then reads
//! X, C, S, next_u and next_v before sampling t and r.
//!
//! **Revealed** (upstream `docs/membership.md`): `X = ũ(s)`, `C = ṽ(s + 1)` (the gate's product and the copy slot at
//! `s`), `S = ũ(s + 1) + ṽ(s)` (`V + Y`, which the gate reads only as a sum).
//!
//! **Claims**, `p_k = w_k(s) / (1 + w_k(s))` the coordinates of `s` in the novel basis (`k < m − 1`):
//! - **witness**, on `W` at `embed_point(c_0, p_1 .. p_{m−2}, t)`, `c_0 = (t + s)/(1 + t + s)`:
//!   the point of the conic of rank-one points that read `W` through `X, C, S` alone, which reads
//!   `N' [(1 + t^2) X + t^2 C + (t + t^2) S] / (1 + t + s)`, `N' = Π_{1 ≤ k < m−1} 1/(1 + w_k(s))`; its three
//!   coefficients are independent quadratics in `t`, so a wrong revealed triple passes for two `t` at most;
//! - **wiring**, on the index at `(p_0 .. p_{m−2}, r)`: `N ((1 + r) next_u + r next_v)`, `N = Π_{k < m−1}
//!   1/(1 + w_k(s))`;
//! - **copy**, on `T` at `(p_0 .. p_{x''−1}, ε_0, ε_1, 0, p_{x''} .. p_{m−2}, ζ/(1 + ζ), κ)`, `ε_0 = Y^2/(1 + Y^2)`,
//!   `ε_1 = Y/(1 + Y)` (the limbs' weights), `ζ = Z'(s) s`, `κ = D_u D_v(s) / (ζ + D_u D_v(s))`: it reads
//!   `ε N/(1 + ζ) · s Z' (q + (D_u D_v / (s Z')) P)(s) / (ζ + D_u D_v)`, and the verifier sets it to
//!   `ε N/(1 + ζ) · s · rest(s) / (ζ + D_u D_v(s))` (`ε = 1/((1 + Y)(1 + Y^2))`), `rest = X S_u D_v + C S_v D_u +
//!   Y^3 [(Z'/Z_{P'})(X + v) D_v + Z_{R'}(s + 1) G]`, `G = S + C + X C`, `S_v = s + 1 + γ + next_v`,
//!   `D_v = (α + s + 1 + γ)(α + next_v)`.
//!
//! The verifier checks one nonzero product (`Error::Degenerate` otherwise): of the inverted `1 + w_k(s)`,
//! `1 + ζ`, `ζ + D_u D_v`, `s + p_k` (the pins), `1 + t + s`, and of `s` and `Z'(s)`. It does not reject `s ∈ K`: soundness does
//! not need it, and zero knowledge counts `Pr[s ∈ K] = 2^-128` in its `ε_rev` (upstream `docs/membership.md`).

use super::circuit::{gamma1, pins, rows_vanishing};
use crate::{
    E, Error, K,
    circuit::{PUBLIC_ROWS, PUBLIC_WORDS, anchor_values},
    scalar::{Channel, Scalar, inverse},
};
/// `T`'s limb coordinates `(ε_0, ε_1) = (Y^2/(1 + Y^2), Y/(1 + Y))` (limb bit 0 read with weight `Y^2`, limb bit 1
/// with `Y`) and the scale `1/((1 + Y)(1 + Y^2))` of their weights: [`crate::scalar::extension`]'s, in the other
/// order.
pub fn limb_coordinates() -> ([E; 2], E) {
    let ([e1, e0], scale) = crate::scalar::extension();
    ([e0, e1], scale)
}

/// `Y^3 = Y + 1`.
pub fn y3() -> E {
    E::new(0, 1, 0) + E::ONE
}

/// What [`reduce`] leaves: the two commitments (each root's two scalars) and the three claims.
pub struct Reduced<S> {
    pub roots: [[S; 2]; 2],
    pub witness: (Vec<S>, S),
    pub wiring: (Vec<S>, S),
    pub copy: (Vec<S>, S),
}

/// The verifier on any [`Scalar`]: the proof read from `channel`, down to the commitments it names and three claims.
pub fn reduce<S: Scalar>(channel: &mut impl Channel<S>, log_rows: usize) -> Result<Reduced<S>, Error> {
    if !(14..=22).contains(&log_rows) {
        return Err(Error::Shape);
    }
    let m = log_rows + 2;
    let h = m - 1; // T's dimension: the coefficient bits.
    let xb = m - 4;
    let base = |x: K| S::constant(E::from(x));
    let one = S::constant(E::ONE);
    let zero = S::constant(E::ZERO);

    let public = channel.statement();
    let witness_root = channel.next_root()?;
    let alpha = channel.sample();
    let table_root = channel.next_root()?;
    let s = channel.sample();
    let mut revealed = [s; 5];
    for value in &mut revealed {
        *value = channel.next()?;
    }
    let [x, c, sum, next_u, next_v] = revealed;
    let [t, r] = channel.sample_pair();
    channel.finish()?;

    // w_k(s), k ≤ h: w_h = Z'(s).
    let mut w = vec![s];
    for k in 0..h {
        w.push(w[k] * w[k] + w[k]);
    }
    let z = w[h];
    let zeta = z * s;
    let gamma = base(gamma1(1 << h));
    let (du, dv) = ((alpha + s) * (alpha + next_u), (alpha + s + gamma) * (alpha + next_v));
    let dd = du * dv;
    let (pin_points, lambda) = pins();

    // One inversion: 1 + w_k (k < h), 1 + ζ, ζ + D_u D_v, s + p_k, 1 + t + s; s and Z'(s) only checked nonzero.
    let mut denominators: Vec<S> = w[..h].iter().map(|&w| one + w).collect();
    denominators.extend([one + zeta, zeta + dd]);
    denominators.extend(pin_points.iter().map(|&p| s + base(p)));
    denominators.push(one + t + s);
    let mut prefix = vec![one];
    for &value in &denominators {
        prefix.push(prefix[prefix.len() - 1] * value);
    }
    let all = prefix[denominators.len()];
    if !(all * s * z).is_nonzero() {
        return Err(Error::Degenerate);
    }
    let mut running = inverse(all);
    let mut inverses = denominators.clone();
    for i in (0..denominators.len()).rev() {
        inverses[i] = running * prefix[i];
        running = running * denominators[i];
    }
    let p: Vec<S> = (0..h).map(|k| w[k] * inverses[k]).collect();
    let (zeta_inverse, copy_inverse) = (inverses[h], inverses[h + 1]);
    let pin_inverses = &inverses[h + 2..h + 2 + PUBLIC_ROWS];
    let n_rest = (2..h).fold(inverses[1], |acc, k| acc * inverses[k]); // N'
    let n_all = n_rest * inverses[0]; // N

    // The witness claim: coordinate 0 at `c_0 = (t + s)/(1 + t + s)`, the top one at `t`.
    let conic_inverse = inverses[h + 2 + PUBLIC_ROWS];
    let c0 = (t + s) * conic_inverse;
    let t2 = t * t;
    let witness_value = n_rest * conic_inverse * ((one + t2) * x + t2 * c + (t + t2) * sum);
    let witness_point = [&[c0][..], &p[1..h], &[t]].concat();

    // The wiring claim.
    let wiring_value = n_all * ((one + r) * next_u + r * next_v);
    let wiring_point = [&p[..h], &[r][..]].concat();

    // The copy claim: rest(s).
    let gate = sum + c + x * c;
    let tau = rows_vanishing(h);
    let z_rows_next = (0..h).fold(base(tau[0]), |acc, k| acc + base(tau[k]) * w[k]);
    let values = anchor_values(&[K::ZERO; PUBLIC_WORDS]);
    // (X + v)/Z_{P'} = X Π_k 1/(s + p_k) + Σ_k v_k λ_k/(s + p_k): the words, then the constants 0 (no term), 1, 3.
    let mut pinned = x * pin_inverses.iter().fold(one, |acc, &inv| acc * inv);
    for k in 0..PUBLIC_ROWS {
        let weight = if k < PUBLIC_WORDS {
            public[k] * base(lambda[k])
        } else if values[k] == K::ZERO {
            continue;
        } else {
            base(lambda[k] * values[k])
        };
        pinned = pinned + weight * pin_inverses[k];
    }
    let rest = x * (s + next_u) * dv
        + c * (s + gamma + next_v) * du
        + S::constant(y3()) * (z * pinned * dv + z_rows_next * gate);
    let ([e0, e1], scale) = limb_coordinates();
    let copy_value = S::constant(scale) * n_all * zeta_inverse * s * rest * copy_inverse;
    let kappa = dd * copy_inverse;
    let limbs = [S::constant(e0), S::constant(e1), zero];
    let copy_point = [&p[..xb], &limbs[..], &p[xb..h], &[zeta * zeta_inverse, kappa]].concat();
    let witness_point = embed_point(&witness_point);
    Ok(Reduced {
        roots: [witness_root, table_root],
        witness: (witness_point, witness_value),
        wiring: (wiring_point, wiring_value),
        copy: (copy_point, copy_value),
    })
}

/// `embed_point` on any scalar: `1` at coordinate `d − 1` (`h`), `0` at `d` (`a`).
fn embed_point<S: Scalar>(p: &[S]) -> Vec<S> {
    let n = p.len() + 2;
    let d = n - 6;
    [&p[..d - 1], &[S::constant(E::ONE), S::constant(E::ZERO)], &p[d - 1..]].concat()
}
