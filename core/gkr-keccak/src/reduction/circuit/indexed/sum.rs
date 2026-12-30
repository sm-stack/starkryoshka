//! Public sumcheck. The prover interpolates at 0..=D and sends all
//! coefficients except the linear one, recovered from the running claim.
use super::{Channel, Duplex, E, Game, Result, check, sample};
use alloc::vec::Vec;
#[cfg(feature = "prover")]
use rayon::prelude::*;
#[cfg(feature = "prover")]
use {
    crate::prover::kernels::{double, fold, xor},
    core::array::from_fn,
};

pub(super) fn equal(a: E, b: E) -> Result<()> {
    #[cfg(feature = "witness")]
    let matches = starkryoshka_leanpcs::witness::checked_equal(a, b);
    #[cfg(not(feature = "witness"))]
    let matches = a == b;
    check(
        matches,
        starkryoshka_leanpcs::PcsError::TableSumcheckTerminal,
    )
}

#[cfg(feature = "prover")]
pub(super) fn coefficients<const D: usize>(v: [E; D], total: E) -> [E; D] {
    let x = |i: usize| E::new(i as u64, 0, 0);
    let mut result = [E::ZERO; D];
    result[0] = v[0];
    for i in 0..=D {
        let y = match i {
            0 => v[0],
            1 => total + v[0],
            _ => v[i - 1],
        };
        let mut poly = alloc::vec![E::ZERO;D+1];
        poly[0] = y;
        let mut denom = E::ONE;
        for j in (0..=D).filter(|&j| j != i) {
            denom *= x(i ^ j);
            for k in (1..=D).rev() {
                poly[k] = poly[k] * x(j) + poly[k - 1];
            }
            poly[0] *= x(j);
        }
        let inv = denom.inv();
        for k in 1..D {
            result[k] += poly[k + 1] * inv;
        }
    }
    result
}

// A single gate definition is used for both the packed prover and the
// recorded verifier. The latter must never inspect tagged limbs.
pub(super) trait Gate {
    fn mul(a: E, b: E) -> E;
    fn add(a: E, b: E) -> E;
    fn selected(k: E, value: impl FnOnce() -> E) -> E {
        Self::mul(k, value())
    }
}
pub(super) struct Native;
impl Gate for Native {
    fn mul(a: E, b: E) -> E {
        a * b
    }
    fn add(a: E, b: E) -> E {
        a + b
    }
}
#[cfg(feature = "prover")]
pub(super) struct Fast;
#[cfg(feature = "prover")]
impl Gate for Fast {
    fn selected(k: E, value: impl FnOnce() -> E) -> E {
        if k == E::ZERO {
            E::ZERO
        } else {
            Self::mul(k, value())
        }
    }
    fn mul(a: E, b: E) -> E {
        crate::prover::kernels::mul(a, b)
    }
    fn add(a: E, b: E) -> E {
        xor(a, b)
    }
}

#[cfg(feature = "prover")]
pub(super) fn samples<const N: usize, const D: usize>(
    a: &[E; N],
    b: &[E; N],
    evaluate: impl Fn(&[E; N]) -> E,
) -> [E; D] {
    const {
        assert!(D < 16);
    }
    // Walk consecutive field points with the four possible XOR
    // differences (1,3,7,15), using only shifts and additions.
    let delta: [E; N] = from_fn(|j| xor(a[j], b[j]));
    let mut step = [delta; 4];
    for i in 1..=D.ilog2() as usize {
        for (j, &e) in delta.iter().enumerate() {
            step[i][j] = xor(double(step[i - 1][j]), e);
        }
    }
    let mut cur = *b;
    from_fn(|i| {
        if i == 0 {
            evaluate(a)
        } else {
            let diff = &step[(i + 1).trailing_zeros() as usize];
            for j in 0..N {
                cur[j] = xor(cur[j], diff[j]);
            }
            evaluate(&cur)
        }
    })
}

// Only the index column is in K. Its ring-switch weights are already in E.
// For (a + X da)(u + X du) the transmitted coefficients are au and da du.
// Keep the words packed until the first extension-field challenge arrives.
#[cfg(feature = "prover")]
pub(super) fn ring_prefix(
    game: &mut Game<'_, impl Channel, impl Duplex>,
    words: &[u64],
    weights: &[E],
    claim: &mut E,
) -> Result<(E, Vec<[E; 2]>)> {
    use crate::prover::kernels::{base, mul};
    let pairs = || {
        words
            .as_chunks::<2>()
            .0
            .par_iter()
            .zip_eq(weights.as_chunks::<2>().0.par_iter())
            .with_min_len(128)
    };
    let coefficients = pairs()
        .map(|(&[a, b], &[u, v])| {
            if a | b == 0 {
                [E::ZERO; 2]
            } else {
                [base(u, a), base(xor(u, v), a ^ b)]
            }
        })
        .reduce(|| [E::ZERO; 2], |a, b| from_fn(|j| xor(a[j], b[j])));
    let r = advance(game, claim, coefficients)?;
    let rows = pairs()
        .map(|(&[a, b], &[u, v])| {
            [
                xor(E::new(a, 0, 0), base(r, a ^ b)),
                xor(u, mul(r, xor(u, v))),
            ]
        })
        .collect();
    Ok((r, rows))
}

pub(super) fn public_sum<const N: usize, const D: usize>(
    game: &mut Game<'_, impl Channel, impl Duplex>,
    n: usize,
    mut claim: E,
    mut rows: Vec<[E; N]>,
    evaluate: impl Fn(&[E; N]) -> E + Sync,
) -> Result<(Vec<E>, E, [E; N])> {
    let mut point = Vec::with_capacity(n);
    #[cfg(feature = "prover")]
    let mut scratch = Vec::new();
    #[cfg(not(feature = "prover"))]
    let _ = (&mut rows, evaluate);
    for round in 0..n {
        #[cfg(feature = "prover")]
        let values = rows
            .as_chunks::<2>()
            .0
            .par_iter()
            .with_min_len(64)
            .map(|[a, b]| samples(a, b, &evaluate))
            .reduce(|| [E::ZERO; D], |a, b| from_fn(|j| xor(a[j], b[j])));
        #[cfg(feature = "prover")]
        let values = if rows.is_empty() {
            values
        } else {
            coefficients(values, claim)
        };
        #[cfg(not(feature = "prover"))]
        let values = [E::ZERO; D];
        let r = advance(game, &mut claim, values)?;
        point.push(r);
        #[cfg(feature = "prover")]
        fold(&mut rows, &mut scratch, r, round == 0);
        #[cfg(not(feature = "prover"))]
        let _ = round;
    }
    Ok((point, claim, rows.first().copied().unwrap_or([E::ZERO; N])))
}

pub(super) fn advance<const D: usize>(
    game: &mut Game<'_, impl Channel, impl Duplex>,
    claim: &mut E,
    values: [E; D],
) -> Result<E> {
    let v = game.send_public(values)?;
    let r = sample(&mut game.sponge);
    let tail = v[1..].iter().rev().fold(E::ZERO, |a, &b| a * r + b);
    *claim = v[0] + r * (*claim + v[1..].iter().copied().sum::<E>() + r * tail);
    Ok(r)
}
