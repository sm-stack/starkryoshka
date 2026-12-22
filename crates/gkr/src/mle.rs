//! Boolean multilinear extensions with variable zero in the low bit.
use super::{Ef, lerp};
#[cfg(feature = "alloc")]
use alloc::{vec, vec::Vec};

/// Equality polynomial. Mismatched dimensions yield zero.
#[must_use]
pub fn eq_eval(r: &[Ef], x: &[Ef]) -> Ef {
    if r.len() != x.len() {
        return Ef::ZERO;
    }
    r.iter()
        .zip(x)
        .map(|(&a, &b)| lerp(Ef::ONE - a, a, b))
        .product()
}
/// Tabulate equality on the cube. Returns an empty table outside the
/// supported prover dimensions.
#[cfg(feature = "alloc")]
#[must_use]
pub fn eq_table(r: &[Ef]) -> Vec<Ef> {
    if r.len() > super::MAX_N {
        return Vec::new();
    }
    let mut out = vec![Ef::ONE];
    for &x in r {
        for j in 0..out.len() {
            let hi = out[j] * x;
            out[j] -= hi;
            out.push(hi);
        }
    }
    out
}
/// Evaluate by recursively splitting the highest bit. Invalid dimensions
/// yield zero. Verifier entry points check all dimensions independently.
#[must_use]
pub fn mle_eval(evals: &[Ef], point: &[Ef]) -> Ef {
    if !evals.len().is_power_of_two() || evals.len().trailing_zeros() as usize != point.len() {
        return Ef::ZERO;
    }
    if let Some((&x, tail)) = point.split_last() {
        let (a, b) = evals.split_at(evals.len() / 2);
        lerp(mle_eval(a, tail), mle_eval(b, tail), x)
    } else {
        evals[0]
    }
}
