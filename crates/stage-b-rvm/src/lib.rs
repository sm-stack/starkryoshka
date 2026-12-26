//! Stage B for the recursion VM: a narrow trace of the native verifier of
//! one proof for [`Key::CORE_SHRINK`](starkryoshka_rvm::Key::CORE_SHRINK),
//! committed with BEEP on a `2^18` table.
//!
//! The table has 4,096 rows of 64 base columns. Every Poseidon2 permutation
//! of the RVM transcript and of one authentication path per query and tree
//! takes three rows, with the row layout and constraints of the frozen
//! Stage B ([`starkryoshka_circuit_dsl::stage_b`]). Blocks of three query
//! rows fold each opened leaf and evaluate its WHIR term.
//!
//! Every RVM challenge and every prover value outside the Merkle openings and
//! the final polynomial is public. The verifier replays the zerocheck, the
//! constraint polynomial of the machine, the WHIR sumcheck chain and its
//! terminal identity natively; the table proves that those values are the
//! Fiat–Shamir transcript of a proof whose openings authenticate. All
//! cross-row relations are linear claims, batched with the row openings into
//! one BEEP functional.
#![cfg_attr(not(feature = "std"), no_std)]

#[cfg(feature = "alloc")]
extern crate alloc;

pub mod air;
pub mod claims;
pub mod layout;
pub mod native;
#[cfg(feature = "prover")]
mod prover;
pub mod script;
pub mod select;
#[cfg(feature = "prover")]
mod trace;
mod verifier;

#[cfg(feature = "prover")]
pub use prover::{Proved, prove};
#[cfg(feature = "prover")]
pub use trace::{Witness, build};
pub use verifier::verify;

use starkryoshka_field::{Ef, Fp};
use starkryoshka_rvm::proof::{AUX_OPENINGS, MAIN_OPENINGS};

/// RVM zerocheck rounds: the row variables of the core machine.
pub const ZC: usize = 13;
/// RVM constraint degree.
pub const ZC_DEGREE: usize = 8;
/// WHIR variables of the core machine.
pub const N: usize = 19;
/// Queries per WHIR round.
pub const Q: [usize; 2] = [23, 18];
/// Coefficients of the final polynomial.
pub const FINAL: usize = 1 << (N - 10);
/// Stage B zerocheck rounds over the row variables.
pub const ROUNDS: usize = layout::ROW_LOG;
/// Stage B coefficients sent per round: all but the constant.
pub const DEGREE: usize = 8;
/// Largest power of the batching coin over the openings and all claims.
pub const FUNCTIONAL_DEGREE: u64 = 5277;

/// Failures of the outer proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// Unsupported key, schedule or public inputs.
    Statement,
    /// Truncated, trailing or noncanonical bytes.
    Encoding,
    /// The inner proof does not verify or a check of its replay failed.
    Inner,
    /// The constraint polynomial does not vanish at the zerocheck point.
    Relation,
    /// The polynomial commitment opening failed.
    Beep(starkryoshka_beep::Error),
    /// Fiat–Shamir failure.
    Transcript,
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "Stage B RVM {self:?}")
    }
}

impl core::error::Error for Error {}

impl From<starkryoshka_beep::Error> for Error {
    fn from(e: starkryoshka_beep::Error) -> Self {
        Self::Beep(e)
    }
}

impl From<starkryoshka_transcript::TranscriptError> for Error {
    fn from(_: starkryoshka_transcript::TranscriptError) -> Self {
        Self::Transcript
    }
}

impl From<starkryoshka_rvm::RvmError> for Error {
    fn from(_: starkryoshka_rvm::RvmError) -> Self {
        Self::Inner
    }
}

/// Result of this crate.
pub type Result<T> = core::result::Result<T, Error>;

/// RVM challenges and prover values, published in the outer proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Publics {
    /// Roots of `main`, `aux` and the round-one table.
    pub roots: [[Fp; 4]; 3],
    /// First values of `main` and `aux`.
    pub first: [Fp; 2],
    /// Bus challenges.
    pub bus: [Ef; 2],
    /// Constraint batching coin.
    pub alpha: Ef,
    /// Zerocheck row point.
    pub rho: [Ef; ZC],
    /// Zerocheck messages: coefficients one to eight.
    pub zc: [[Ef; ZC_DEGREE]; ZC],
    /// Zerocheck coins.
    pub point: [Ef; ZC],
    /// Openings of `main`.
    pub main: [Ef; MAIN_OPENINGS],
    /// Openings of `aux`.
    pub aux: [Ef; AUX_OPENINGS],
    /// Opening batching coin.
    pub eta: Ef,
    /// WHIR table and claim batching coins.
    pub wa: Ef,
    /// WHIR claim batching coin.
    pub wb: Ef,
    /// WHIR sumcheck messages `(h0, h2)`.
    pub sc: [[Ef; 2]; N],
    /// WHIR folding coins.
    pub coins: [Ef; N],
    /// Out-of-domain point of round one.
    pub ood: Ef,
    /// Answer at the out-of-domain point.
    pub ood_answer: Ef,
    /// Folded values at the round-zero queries.
    pub answers0: [Ef; Q[0]],
    /// Round-zero mixing coin.
    pub gamma0: Ef,
    /// Folded values at the round-one queries.
    pub answers1: [Ef; Q[1]],
    /// Round-one mixing coin.
    pub gamma1: Ef,
    /// Multilinear value of the final polynomial at the last coins.
    pub v: Ef,
}

impl Default for Publics {
    fn default() -> Self {
        Self {
            roots: [[Fp::ZERO; 4]; 3],
            first: [Fp::ZERO; 2],
            bus: [Ef::ZERO; 2],
            alpha: Ef::ZERO,
            rho: [Ef::ZERO; ZC],
            zc: [[Ef::ZERO; ZC_DEGREE]; ZC],
            point: [Ef::ZERO; ZC],
            main: [Ef::ZERO; MAIN_OPENINGS],
            aux: [Ef::ZERO; AUX_OPENINGS],
            eta: Ef::ZERO,
            wa: Ef::ZERO,
            wb: Ef::ZERO,
            sc: [[Ef::ZERO; 2]; N],
            coins: [Ef::ZERO; N],
            ood: Ef::ZERO,
            ood_answer: Ef::ZERO,
            answers0: [Ef::ZERO; Q[0]],
            gamma0: Ef::ZERO,
            answers1: [Ef::ZERO; Q[1]],
            gamma1: Ef::ZERO,
            v: Ef::ZERO,
        }
    }
}

impl Publics {
    /// Extension elements on the wire.
    pub const FIELDS: usize = 2
        + 1
        + ZC
        + ZC * ZC_DEGREE
        + ZC
        + MAIN_OPENINGS
        + AUX_OPENINGS
        + 3
        + 2 * N
        + N
        + 2
        + Q[0]
        + 1
        + Q[1]
        + 2;
    /// Encoded length: three roots, two base values and the extension elements.
    pub const LEN: usize = 3 * 32 + 2 * 8 + 24 * Self::FIELDS;

    fn visit(&mut self, mut f: impl FnMut(&mut Ef)) {
        self.bus.iter_mut().for_each(&mut f);
        f(&mut self.alpha);
        self.rho.iter_mut().for_each(&mut f);
        self.zc.as_flattened_mut().iter_mut().for_each(&mut f);
        self.point.iter_mut().for_each(&mut f);
        self.main.iter_mut().for_each(&mut f);
        self.aux.iter_mut().for_each(&mut f);
        for x in [&mut self.eta, &mut self.wa, &mut self.wb] {
            f(x);
        }
        self.sc.as_flattened_mut().iter_mut().for_each(&mut f);
        self.coins.iter_mut().for_each(&mut f);
        f(&mut self.ood);
        f(&mut self.ood_answer);
        self.answers0.iter_mut().for_each(&mut f);
        f(&mut self.gamma0);
        self.answers1.iter_mut().for_each(&mut f);
        f(&mut self.gamma1);
        f(&mut self.v);
    }

    /// Decode canonical bytes of length [`Self::LEN`].
    ///
    /// # Errors
    /// Rejects a wrong length and noncanonical words.
    pub fn decode(bytes: &[u8]) -> Result<Self> {
        if bytes.len() != Self::LEN {
            return Err(Error::Encoding);
        }
        let mut p = Self::default();
        let (roots, rest) = bytes.split_at(96);
        for (root, word) in p.roots.iter_mut().zip(roots.as_chunks::<32>().0) {
            *root = starkryoshka_transcript::poseidon2::decode(word).ok_or(Error::Encoding)?;
        }
        let (first, rest) = rest.split_at(16);
        for (x, word) in p.first.iter_mut().zip(first.as_chunks::<8>().0) {
            *x = Fp::from_be_bytes(word).ok_or(Error::Encoding)?;
        }
        let mut words = rest.as_chunks::<24>().0.iter();
        let mut ok = true;
        p.visit(|x| match words.next().and_then(Ef::from_be_bytes) {
            Some(v) => *x = v,
            None => ok = false,
        });
        if ok { Ok(p) } else { Err(Error::Encoding) }
    }

    /// Append the canonical encoding.
    #[cfg(feature = "alloc")]
    pub fn encode(&self, out: &mut alloc::vec::Vec<u8>) {
        for root in &self.roots {
            out.extend(starkryoshka_transcript::poseidon2::encode(*root));
        }
        for x in &self.first {
            out.extend(x.to_be_bytes());
        }
        let mut copy = *self;
        copy.visit(|x| out.extend(x.to_be_bytes()));
    }
}

#[cfg(all(test, feature = "prover"))]
mod tests;
