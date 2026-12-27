//! BEEP: a row-matrix interleaved Reed–Solomon commitment over random
//! evaluation domains, with combined-row out-of-domain sampling and sumcheck
//! folding.
//!
//! The committed table has `2^17` base-field entries. Table index
//! `t = i0 + 32 (i1 + 32 j)` splits into a round-0 row `i0`, a round-1 row
//! `i1` and a final coefficient `j`. Round 0 encodes each of the 32 rows
//! `sum_j' T[i0 + 32 j'] X^j'` on the public random domain `D_0` of `2^22`
//! points of `F_p`. Five sumcheck folds of the low row bits give a folded
//! table of 4,096 extension elements. Round 1 recommits it as 32 rows of 128
//! coefficients on `D_1` of `2^21` points, folds five more row bits and sends
//! the final 128 coefficients in the clear.
//!
//! The protocol is the one of `tarn/stage-b/soundness` (`Beep.accept`):
//! the round-0 samples (`DEEP` points `z0`, each with `FOLD` row coins `b0`)
//! and the combined answers `y0` come right after the commitment, before the
//! caller's own challenges. The answer at point `t` is
//! `sum_i prod_s b[t][s]^(bit s of i) row_i(z[t])`. Then the caller's linear
//! claim is folded; each sumcheck message also carries one split value per
//! point, the claim on the rows whose current low bit is one, which the
//! verifier folds with the sumcheck coin. `U1` is committed, `z1`, `b1` and
//! `y1` follow, then proof of work, the round-0 queries, the batching coin
//! `gamma`, the round-1 folds, the final polynomial, proof of work and the
//! round-1 queries.
//!
//! The same protocol runs on a `2^18` table (`K0 = 6`): 64 round-0 rows of
//! the same 4,096 coefficients, six round-0 folds and an unchanged second
//! round. Both codes are then the codes of the `2^17` table. The `*_rows`
//! functions and the `K0` parameter of [`Committed`] select it. The default
//! `K0 = FOLD` is the `2^17` protocol, byte for byte.
#![cfg_attr(not(feature = "std"), no_std)]

#[cfg(feature = "alloc")]
extern crate alloc;

mod domain;
#[cfg(feature = "prover")]
mod mpe;
#[cfg(feature = "prover")]
mod prover;
pub mod recursive;
mod verifier;

pub use domain::point;
#[cfg(feature = "prover")]
pub use prover::{ATTEMPTS, Committed};
pub use verifier::{Deep, read_deep, read_deep_rows, verify, verify_folded, verify_rows};

use starkryoshka_field::{Ef, Fp};
use starkryoshka_merkle::MerkleError;
use starkryoshka_transcript::TranscriptError;

/// Rows of each committed matrix.
pub const ROWS: usize = 32;
/// Row bits folded per round.
pub const FOLD: usize = 5;
/// Largest number of round-0 row bits.
pub const MAX_FOLD0: usize = 6;
/// Variables of the committed table.
pub const LOG: usize = 17;
/// Entries of the committed table.
pub const SIZE: usize = 1 << LOG;
/// Coefficients per round-0 row.
pub const WIDTH0: usize = SIZE / ROWS;
/// Coefficients per round-1 row.
pub const WIDTH1: usize = WIDTH0 / ROWS;
/// Final polynomial coefficients.
pub const FINAL: usize = WIDTH1;
/// Folding coins of both rounds.
pub const COINS: usize = 2 * FOLD;
/// Out-of-domain points per round.
pub const DEEP: usize = 4;
/// Largest number of queries per round.
pub const MAX_QUERIES: usize = 16;
/// Bytes of the combined answers at the out-of-domain points of one round.
pub const DEEP_BYTES: usize = DEEP * 24;

/// Merkle tree identifiers of the two rounds.
pub const TREE: [u8; 2] = [0, 1];

/// Domain sizes, queries and proof of work.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Params {
    /// Log sizes of `D_0` and `D_1`.
    pub domain_log: [u32; 2],
    /// Queries per round.
    pub queries: [usize; 2],
    /// Proof-of-work bits before each round of queries.
    pub work: [u32; 2],
}

impl Params {
    /// Production schedule: rates `2^-10` and `2^-14`, 14 and 10 queries,
    /// 21 and 21 bits of work. These are the numbers of
    /// `tarn/stage-b/src/Params.lean`, proved unconditionally sound in
    /// `tarn/stage-b/soundness/BeepSoundness.lean`.
    pub const PRODUCTION: Self = Self {
        domain_log: [22, 21],
        queries: [14, 10],
        work: [21, 21],
    };
    /// Reduced schedule for fast tests only. It is not sound.
    pub const TEST: Self = Self {
        domain_log: [16, 11],
        queries: [4, 3],
        work: [8, 8],
    };

    /// Check structural limits.
    ///
    /// # Errors
    /// Rejects domains smaller than a row, out of range or too many queries.
    pub fn check(&self) -> Result<()> {
        let ok = self.domain_log[0] as usize > WIDTH0.ilog2() as usize
            && self.domain_log[1] as usize > WIDTH1.ilog2() as usize
            && self.domain_log.iter().all(|&l| l <= 30)
            && self.queries.iter().all(|&q| (1..=MAX_QUERIES).contains(&q))
            && self.work.iter().all(|&w| w <= 64);
        if ok { Ok(()) } else { Err(Error::Params) }
    }
}

/// BEEP failures.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Error {
    /// Truncated, trailing or noncanonical proof bytes.
    Encoding,
    /// A verifier check failed.
    Rejected,
    /// Unsupported parameters.
    Params,
    /// Fiat–Shamir failure, including invalid proof of work.
    Transcript(TranscriptError),
    /// Merkle authentication failure.
    Merkle(MerkleError),
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "BEEP {self:?}")
    }
}

impl core::error::Error for Error {}

impl From<TranscriptError> for Error {
    fn from(e: TranscriptError) -> Self {
        Self::Transcript(e)
    }
}

impl From<MerkleError> for Error {
    fn from(e: MerkleError) -> Self {
        Self::Merkle(e)
    }
}

/// BEEP result.
pub type Result<T> = core::result::Result<T, Error>;

/// Sequential reader over proof bytes.
pub(crate) struct Reader<'a>(pub(crate) &'a [u8]);

impl<'a> Reader<'a> {
    pub(crate) fn bytes(&mut self, n: usize) -> Result<&'a [u8]> {
        let (head, tail) = self.0.split_at_checked(n).ok_or(Error::Encoding)?;
        self.0 = tail;
        Ok(head)
    }
    pub(crate) fn array<const N: usize>(&mut self) -> Result<&'a [u8; N]> {
        let (head, tail) = self.0.split_first_chunk::<N>().ok_or(Error::Encoding)?;
        self.0 = tail;
        Ok(head)
    }
    pub(crate) fn base(&mut self) -> Result<Fp> {
        Fp::from_be_bytes(self.array::<8>()?).ok_or(Error::Encoding)
    }
    pub(crate) fn ext(&mut self) -> Result<Ef> {
        Ef::from_be_bytes(self.array::<24>()?).ok_or(Error::Encoding)
    }
    pub(crate) fn exts<const N: usize>(&mut self) -> Result<[Ef; N]> {
        let mut out = [Ef::ZERO; N];
        for x in &mut out {
            *x = self.ext()?;
        }
        Ok(out)
    }
    pub(crate) fn u64(&mut self) -> Result<u64> {
        Ok(u64::from_be_bytes(*self.array::<8>()?))
    }
}

/// `eq(r, i)` for every `i < 2^FOLD`, bit `b` of `i` paired with `r[b]`.
#[must_use]
pub fn eq_table(r: &[Ef; FOLD]) -> [Ef; ROWS] {
    let mut t = [Ef::ZERO; ROWS];
    eq_fill(r, &mut t);
    t
}

/// Write `eq(r, i)` for every `i < 2^r.len()` into `out`, which must have
/// exactly that length.
pub fn eq_fill(r: &[Ef], out: &mut [Ef]) {
    out.fill(Ef::ZERO);
    out[0] = Ef::ONE;
    let mut size = 1;
    for &x in r {
        for i in 0..size {
            let e = out[i] * x;
            out[i + size] = e;
            out[i] -= e;
        }
        size *= 2;
    }
}

/// `sum_i eq(r, i) z^i = prod_b (1 - r_b + r_b z^(2^b))`.
#[must_use]
pub fn eq_powers(r: &[Ef; FOLD], z: Ef) -> Ef {
    powers(r, z)
}

/// Fold the coefficients of a univariate evaluation over any suffix.
fn powers(r: &[Ef], z: Ef) -> Ef {
    let mut acc = Ef::ONE;
    let mut p = z;
    for &x in r {
        acc *= Ef::ONE - x + x * p;
        p = p.square();
    }
    acc
}

/// Evaluate low-degree-first coefficients at `x`.
#[must_use]
pub fn horner(coefs: &[Ef], x: Ef) -> Ef {
    coefs.iter().rev().fold(Ef::ZERO, |acc, &c| acc * x + c)
}

/// Sort and deduplicate drawn indices in place; return the unique count.
pub(crate) fn unique(indices: &mut [u64]) -> usize {
    indices.sort_unstable();
    let mut n = 0;
    for i in 0..indices.len() {
        if n == 0 || indices[i] != indices[n - 1] {
            indices[n] = indices[i];
            n += 1;
        }
    }
    n
}

/// Siblings in the canonical multiproof of sorted unique leaves.
pub(crate) fn sibling_count(height: u32, sorted: &[u64]) -> usize {
    let mut active = [0u64; MAX_QUERIES];
    let n = sorted.len().min(MAX_QUERIES);
    active[..n].copy_from_slice(&sorted[..n]);
    let mut len = n;
    let mut count = 0;
    for _ in 0..height {
        let mut read = 0;
        let mut written = 0;
        while read < len {
            let index = active[read];
            read += 1;
            if read < len && active[read] == index ^ 1 {
                read += 1;
            } else {
                count += 1;
            }
            let parent = index >> 1;
            if written == 0 || active[written - 1] != parent {
                active[written] = parent;
                written += 1;
            }
        }
        len = written;
    }
    count
}

#[cfg(test)]
mod tests;
