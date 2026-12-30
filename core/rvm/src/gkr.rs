//! The lookup bus of a one-tree machine: a quaternary fractional-sum GKR.
//!
//! A two-tree machine commits the running sum of its lookup terms. A
//! one-tree machine proves the same sum with a circuit of four-way additions
//! of fractions over [`LEAVES`] terms per row, the last ones `0 / 1`. Its
//! sumcheck messages have four coefficients, one block of the transcript.
//!
//! Leaf `t + LEAVES * row` holds term `t` of a row. A node with index `y` has
//! the children `4 y + j`, so a layer is reached from its two low variables.
//! Layer `i` has `2 i` rounds on
//! `sum_y eq(point, y) (N(y) + lambda D(y))`, where `N / D` is the sum of the
//! four children, and then sends the children at the new point. The top four
//! nodes are sent first: their sum and the public terms cancel.
//!
//! The reduction ends with one claim on the numerators and denominators of
//! all terms at a random row, which the zerocheck takes over.
#![allow(
    clippy::many_single_char_names,
    reason = "protocol notation: transcript, state, numerator, denominator"
)]

use starkryoshka_field::Ef;
use starkryoshka_transcript::{poseidon2::StageATranscript, protocol::Coins};

use crate::{
    RvmError,
    layout::{MAX_ROW_LOG, TERMS},
    proof::{Reader, Result, sumcheck_round},
};

/// Logarithm of the leaves of a row.
pub const TERM_LOG: usize = 5;
/// Leaves of a row.
pub const LEAVES: usize = 1 << TERM_LOG;
/// Coefficients of a round message.
pub const DEGREE: usize = 4;
/// Values that end a layer: four numerators, then four denominators.
pub const VALUES: usize = 8;
const MAX_VARS: usize = MAX_ROW_LOG + TERM_LOG + 1;
const _: () = assert!(TERMS <= LEAVES);

/// The claim on the lookup terms at one random row.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Leaf {
    /// Coordinates of the term.
    pub term: [Ef; TERM_LOG],
    /// Coordinates of the row, padded with zeros.
    pub row: [Ef; MAX_ROW_LOG],
    /// Weight of the denominators.
    pub lambda: Ef,
    /// The numerator plus `lambda` times the denominator.
    pub claim: Ef,
}

/// Numerator and denominator of the sum of four fractions.
#[must_use]
pub fn combine<V: crate::fixed::Scalar>(v: &[V; VALUES]) -> [V; 2] {
    let [n0, n1, n2, n3, d0, d1, d2, d3] = *v;
    let (low, high) = (d0 * d1, d2 * d3);
    [
        (n0 * d1 + n1 * d0) * high + (n2 * d3 + n3 * d2) * low,
        low * high,
    ]
}

/// The claim on the children at coordinates `u` with weight `lambda`.
#[must_use]
pub fn descend<V: crate::fixed::Scalar>(v: &[V; VALUES], u: [V; 2], lambda: V) -> V {
    let at = |v: &[V]| {
        let low = v[0] + u[0] * (v[1] - v[0]);
        let high = v[2] + u[0] * (v[3] - v[2]);
        low + u[1] * (high - low)
    };
    at(&v[..4]) + lambda * at(&v[4..])
}

/// Number of layers below the top four nodes.
///
/// # Errors
/// Rejects an odd number of variables.
pub fn layers(row_log: usize) -> Result<usize> {
    let vars = row_log + TERM_LOG;
    if row_log > MAX_ROW_LOG || !vars.is_multiple_of(2) {
        return Err(RvmError::Statement);
    }
    Ok(vars / 2 - 1)
}

/// Point, weight and claim between two layers.
struct State {
    point: [Ef; MAX_VARS],
    len: usize,
    lambda: Ef,
    claim: Ef,
}

impl State {
    /// Bind the children of a node and move to a random one.
    fn close(
        &mut self,
        t: &mut StageATranscript,
        layer: u32,
        v: &[Ef; VALUES],
        coins: &[Ef],
    ) -> Result<()> {
        t.absorb_fields(b"gkr", layer, v)?;
        let mut u = [Ef::ZERO; 3];
        t.challenge_fields(b"gkr-next", layer, &mut u)?;
        self.len = coins.len() + 2;
        self.point[..2].copy_from_slice(&u[..2]);
        self.point[2..self.len].copy_from_slice(coins);
        self.lambda = u[2];
        self.claim = descend(v, [u[0], u[1]], u[2]);
        Ok(())
    }
    fn leaf(&self) -> Leaf {
        let mut row = [Ef::ZERO; MAX_ROW_LOG];
        let coins = &self.point[TERM_LOG..self.len];
        row[..coins.len()].copy_from_slice(coins);
        Leaf {
            term: core::array::from_fn(|i| self.point[i]),
            row,
            lambda: self.lambda,
            claim: self.claim,
        }
    }
}

fn number(i: usize) -> Result<u32> {
    u32::try_from(i).map_err(|_| RvmError::Statement)
}

/// The top four nodes must cancel the `public` terms, without a pole.
fn check_top(v: &[Ef; VALUES], public: Ef) -> Result<()> {
    let [n, d] = combine(v);
    if d == Ef::ZERO || n + public * d != Ef::ZERO {
        return Err(RvmError::Relation);
    }
    Ok(())
}

const START: State = State {
    point: [Ef::ZERO; MAX_VARS],
    len: 0,
    lambda: Ef::ZERO,
    claim: Ef::ZERO,
};

/// Reduce "all terms and `public` sum to zero" to one claim on the terms.
pub(crate) fn verify(
    t: &mut StageATranscript,
    input: &mut Reader<'_>,
    row_log: usize,
    public: Ef,
) -> Result<Leaf> {
    let layers = layers(row_log)?;
    let mut s = START;
    let v = input.fields()?;
    check_top(&v, public)?;
    s.close(t, 0, &v, &[])?;
    for i in 1..=layers {
        let mut coins = [Ef::ZERO; MAX_VARS];
        let mut claim = s.claim;
        for (j, (coin, &rho)) in coins.iter_mut().zip(&s.point).take(2 * i).enumerate() {
            let message: [Ef; DEGREE] = input.fields()?;
            *coin = sumcheck_round(t, b"gkr", j, &message, rho, &mut claim)?;
        }
        let v = input.fields()?;
        let [n, d] = combine(&v);
        if n + s.lambda * d != claim {
            return Err(RvmError::Relation);
        }
        s.close(t, number(i)?, &v, &coins[..2 * i])?;
    }
    Ok(s.leaf())
}

#[cfg(feature = "prover")]
mod prover {
    use super::{
        DEGREE, Ef, Leaf, RvmError, START, StageATranscript, VALUES, check_top, combine, layers,
        number,
    };
    use crate::{
        poly::{eq_table, interpolate},
        proof::{Result, sumcheck_round},
    };
    use alloc::vec::Vec;
    use rayon::prelude::*;

    /// Items per parallel task.
    const SERIAL: usize = 256;

    fn gather(nodes: &[[Ef; 2]]) -> [Ef; VALUES] {
        core::array::from_fn(|k| nodes[k % 4][k / 4])
    }

    /// Prove the sum of `leaves`, pairs of numerator and denominator. With
    /// `honest` unset it also runs on a false sum.
    pub(crate) fn prove(
        t: &mut StageATranscript,
        out: &mut Vec<u8>,
        leaves: Vec<[Ef; 2]>,
        row_log: usize,
        public: Ef,
        honest: bool,
    ) -> Result<Leaf> {
        let layers = layers(row_log)?;
        if leaves.len() != 4 << (2 * layers) {
            return Err(RvmError::Statement);
        }
        let mut levels = Vec::with_capacity(layers + 1);
        let mut nodes = leaves;
        for _ in 0..layers {
            let parents = (nodes.par_chunks_exact(4))
                .with_min_len(SERIAL)
                .map(|c| combine(&gather(c)))
                .collect();
            levels.push(nodes);
            nodes = parents;
        }
        let send = |out: &mut Vec<u8>, v: &[Ef]| {
            for x in v {
                out.extend(x.to_be_bytes());
            }
        };
        let mut s = START;
        let mut v = gather(&nodes);
        if honest {
            check_top(&v, public)?;
        } else {
            // The best a cheating prover can do: top nodes that pass.
            let [n, d] = combine(&v);
            let scale = (v[5] * v[6] * v[7]).inv().ok_or(RvmError::Relation)?;
            v[0] -= (n + public * d) * scale;
        }
        send(out, &v);
        s.close(t, 0, &v, &[])?;
        for (i, nodes) in (1..).zip(levels.into_iter().rev()) {
            let mut table: Vec<[Ef; VALUES]> = nodes.par_chunks_exact(4).map(gather).collect();
            let mut coins = Vec::with_capacity(2 * i);
            let mut claim = s.claim;
            for j in 0..2 * i {
                let eq = eq_table(&s.point[j + 1..2 * i]);
                // For large honest layers, recover sample zero from the
                // incoming claim. Keep all five samples for rho=1, small
                // layers and the deliberately dishonest test prover.
                let rho = s.point[j];
                let inverse = if honest && eq.len() >= SERIAL {
                    (Ef::ONE - rho).inv()
                } else {
                    None
                };
                let first = usize::from(inverse.is_some());
                let mut values = (table.par_chunks_exact(2))
                    .zip(&eq)
                    .with_min_len(SERIAL)
                    .map(|(pair, &w)| {
                        let step: [Ef; VALUES] = core::array::from_fn(|k| pair[1][k] - pair[0][k]);
                        let mut at = pair[first];
                        let mut samples = [Ef::ZERO; DEGREE + 1];
                        for value in &mut samples[first..] {
                            let [n, d] = combine(&at);
                            *value = w * (n + s.lambda * d);
                            for (x, &delta) in at.iter_mut().zip(&step) {
                                *x += delta;
                            }
                        }
                        samples
                    })
                    .reduce(
                        || [Ef::ZERO; DEGREE + 1],
                        |a, b| core::array::from_fn(|k| a[k] + b[k]),
                    );
                if let Some(inv) = inverse {
                    values[0] = (claim - rho * values[1]) * inv;
                }
                interpolate(&mut values).ok_or(RvmError::Statement)?;
                let message: [Ef; DEGREE] = core::array::from_fn(|k| values[k + 1]);
                send(out, &message);
                let r = sumcheck_round(t, b"gkr", j, &message, s.point[j], &mut claim)?;
                table = (table.par_chunks_exact(2))
                    .with_min_len(SERIAL)
                    .map(|p| core::array::from_fn(|k| p[0][k] + r * (p[1][k] - p[0][k])))
                    .collect();
                coins.push(r);
            }
            let v = table[0];
            let [n, d] = combine(&v);
            if honest && n + s.lambda * d != claim {
                return Err(RvmError::Relation);
            }
            send(out, &v);
            s.close(t, number(i)?, &v, &coins)?;
        }
        Ok(s.leaf())
    }
}
#[cfg(feature = "prover")]
pub(crate) use prover::prove;
