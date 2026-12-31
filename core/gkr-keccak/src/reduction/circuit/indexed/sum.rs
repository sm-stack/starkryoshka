//! Public sumcheck. The prover sends all coefficients except the linear one,
//! which the running claim determines.
use super::{Channel, Duplex, E, Game, Result, check, sample};
use alloc::vec::Vec;
#[cfg(feature = "prover")]
use rayon::prelude::*;
#[cfg(feature = "prover")]
use {
    crate::prover::kernels::{fold, line, reduce, xor},
    core::array::from_fn,
    starkryoshka_prover_isa::Wide,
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

#[cfg(feature = "prover")]
pub(super) fn add<const D: usize>(mut a: [Wide; D], b: [Wide; D]) -> [Wide; D] {
    for (x, y) in a.iter_mut().zip(b) {
        *x ^= y;
    }
    a
}

// The linear coefficient is not sent.
#[cfg(feature = "prover")]
pub(super) fn skip_linear<T: Copy, const D: usize>(v: &[T]) -> [T; D] {
    from_fn(|i| v[i + usize::from(i > 0)])
}

#[cfg(feature = "prover")]
pub(super) fn product(a: &[E; 2], b: &[E; 2]) -> [Wide; 2] {
    let [[p, dp], [q, dq]] = from_fn(|i| line(a[i], b[i]));
    [
        crate::prover::kernels::wide(p, q),
        crate::prover::kernels::wide(dp, dq),
    ]
}

pub(super) fn public_sum<const N: usize, const D: usize>(
    game: &mut Game<'_, impl Channel, impl Duplex>,
    n: usize,
    mut claim: E,
    mut rows: Vec<[E; N]>,
    // Coefficients of one row pair in the order of `skip_linear`.
    #[cfg(feature = "prover")] terms: impl Fn(&[E; N], &[E; N]) -> [Wide; D] + Sync,
) -> Result<(Vec<E>, E, [E; N])> {
    let mut point = Vec::with_capacity(n);
    #[cfg(feature = "prover")]
    let mut scratch = Vec::new();
    #[cfg(not(feature = "prover"))]
    let _ = &mut rows;
    for round in 0..n {
        #[cfg(feature = "prover")]
        let values = rows
            .as_chunks::<2>()
            .0
            .par_iter()
            .with_min_len(64)
            .map(|[a, b]| terms(a, b))
            .reduce(|| [Wide::default(); D], add)
            .map(reduce);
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
