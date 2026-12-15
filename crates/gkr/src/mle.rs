//! Boolean multilinear extensions with variable zero in the low bit.
use super::{Fp, lerp};
#[cfg(feature = "alloc")]
use alloc::{vec, vec::Vec};

/// Equality polynomial. Mismatched dimensions yield zero.
pub fn eq_eval(r: &[Fp], x: &[Fp]) -> Fp {
    if r.len() != x.len() {
        return Fp::ZERO;
    }
    r.iter()
        .zip(x)
        .map(|(&a, &b)| lerp(Fp::ONE - a, a, b))
        .product()
}
/// Tabulate equality on the cube. Returns an empty table outside the
/// supported prover dimensions.
#[cfg(feature = "alloc")]
#[must_use]
pub fn eq_table(r: &[Fp]) -> Vec<Fp> {
    if r.len() > super::MAX_N {
        return Vec::new();
    }
    let mut out = vec![Fp::ONE];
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
pub fn mle_eval(evals: &[Fp], point: &[Fp]) -> Fp {
    if !evals.len().is_power_of_two() || evals.len().trailing_zeros() as usize != point.len() {
        return Fp::ZERO;
    }
    if let Some((&x, tail)) = point.split_last() {
        let (a, b) = evals.split_at(evals.len() / 2);
        lerp(mle_eval(a, tail), mle_eval(b, tail), x)
    } else {
        evals[0]
    }
}
