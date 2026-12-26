//! Polynomial helpers of the provers, shared with outer provers.

use alloc::{vec, vec::Vec};
use starkryoshka_field::{Ef, Fp};

/// Equality weights over the hypercube, least significant variable first.
#[must_use]
pub fn eq_table(point: &[Ef]) -> Vec<Ef> {
    let mut t = vec![Ef::ZERO; 1 << point.len()];
    t[0] = Ef::ONE;
    let mut size = 1;
    for &x in point {
        for i in 0..size {
            let high = t[i] * x;
            t[i + size] = high;
            t[i] -= high;
        }
        size *= 2;
    }
    t
}

/// Replace the values of a polynomial at `0, 1, ...` by its monomial
/// coefficients. Fails only for more points than the field has.
#[must_use]
pub fn interpolate(v: &mut [Ef]) -> Option<()> {
    let Some(degree) = v.len().checked_sub(1) else {
        return Some(());
    };
    for i in 1..=degree {
        let inverse = Fp::from_u64(i as u64).inv()?;
        for j in (i..=degree).rev() {
            v[j] = (v[j] - v[j - 1]) * inverse;
        }
    }
    for i in (0..degree).rev() {
        let node = Fp::from_u64(i as u64);
        for j in i..degree {
            let high = v[j + 1];
            v[j] -= high * node;
        }
    }
    Some(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn helpers_agree_with_their_definitions() {
        let point = [3, 5, 7].map(Ef::from_u64);
        let t = eq_table(&point);
        for (i, &w) in t.iter().enumerate() {
            let want = point.iter().enumerate().fold(Ef::ONE, |v, (b, &x)| {
                v * if i >> b & 1 == 1 { x } else { Ef::ONE - x }
            });
            assert_eq!(w, want);
        }
        // 2 + 3x + 5x^2 at 0, 1, 2, 3.
        let mut v = [0u64, 1, 2, 3].map(|x| Ef::from_u64(2 + 3 * x + 5 * x * x));
        assert_eq!(interpolate(&mut v), Some(()));
        assert_eq!(v, [2, 3, 5, 0].map(Ef::from_u64));
    }
}
