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
//! Public: the RVM challenges that enter an outer computation, the openings
//! of the table, the roots and the multilinear value of the final
//! polynomial. The verifier evaluates the constraint polynomial of the
//! machine at the openings natively. Every other value stays in the table.
//! The lookup argument (the quaternary GKR of [`starkryoshka_rvm::gkr`]) is
//! verified by constraints, with its coins private except the five that
//! select a lookup term and the last weight. The RVM verifier is linear in
//! the WHIR sumcheck messages, the out-of-domain answer and the query answers
//! once the challenges are fixed, so they fold into the terminal claim. The
//! zerocheck is linear up to one product for each permutation. The table
//! proves that the public values are the Fiat–Shamir transcript of a proof
//! whose openings authenticate. All cross-row relations are linear claims,
//! batched with the row openings into one BEEP functional.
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
#[cfg(all(test, feature = "prover"))]
mod tarn_gen;
#[cfg(feature = "prover")]
mod trace;
mod verifier;

#[cfg(all(test, feature = "prover"))]
pub(crate) use prover::prove_within;
#[cfg(feature = "prover")]
pub use prover::{Proved, prove};
#[cfg(feature = "prover")]
pub use trace::{Witness, build};
pub use verifier::verify;
#[cfg(all(test, feature = "prover"))]
pub(crate) use verifier::verify_with;

use starkryoshka_field::{Ef, Fp};
use starkryoshka_rvm::{gkr::TERM_LOG, proof::MAIN_OPENINGS};

/// RVM zerocheck rounds: the row variables of the core machine.
pub const ZC: usize = 13;
/// RVM constraint degree.
pub const ZC_DEGREE: usize = 8;
/// WHIR variables of the core machine.
pub const N: usize = 19;
/// Queries per WHIR round.
pub const Q: [usize; 2] = [29, 21];
/// Coefficients of the final polynomial.
pub const FINAL: usize = 1 << (N - 10);
/// Stage B zerocheck rounds over the row variables.
pub const ROUNDS: usize = layout::ROW_LOG;
/// Stage B coefficients sent per round: all but the constant.
pub const DEGREE: usize = 8;
/// Largest power of the batching coin over the openings and all claims.
pub const FUNCTIONAL_DEGREE: u64 = 4903;
/// Production BEEP schedule of this table: the domains of the frozen `2^17`
/// schedule, one round-zero query fewer for eight more bits of work.
pub const PRODUCTION: starkryoshka_beep::Params = starkryoshka_beep::Params {
    domain_log: [22, 21],
    queries: [13, 10],
    work: [29, 21],
};

/// Exclusive bound on the length of a proof, for the prover and the public
/// verifier alike. Openings vary in length, so the prover searches nonces
/// for a short one (`beep::Committed::open_within`), and then fails with
/// [`Error::ProofTooLarge`] rather than return a longer proof. The public
/// [`verify`] refuses a proof of this length or more before reading it, as
/// L1 does.
pub const MAX_BYTES: usize = 40_000;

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
    /// No nonce search found an opening short enough: the proof would have
    /// `len` bytes, and must have fewer than `max`.
    ProofTooLarge {
        /// Length of the shortest proof found.
        len: usize,
        /// Exclusive bound.
        max: usize,
    },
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

/// RVM challenges, openings and roots, published in the outer proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Publics {
    /// Roots of `main` and of the round-one table.
    pub roots: [[Fp; 4]; 2],
    /// First value of `main`.
    pub first: Fp,
    /// Bus challenges.
    pub bus: [Ef; 2],
    /// Coordinates of the lookup term at the end of the lookup argument.
    pub term: [Ef; TERM_LOG],
    /// Weight of the denominators at the end of the lookup argument.
    pub lambda: Ef,
    /// Constraint batching coin.
    pub alpha: Ef,
    /// Zerocheck coins.
    pub point: [Ef; ZC],
    /// Openings of `main`.
    pub main: [Ef; MAIN_OPENINGS],
    /// Opening batching coin.
    pub eta: Ef,
    /// WHIR claim batching coin.
    pub beta: Ef,
    /// WHIR folding coins.
    pub coins: [Ef; N],
    /// Out-of-domain point of round one.
    pub ood: Ef,
    /// Round-zero mixing coin.
    pub gamma0: Ef,
    /// Round-one mixing coin.
    pub gamma1: Ef,
    /// Multilinear value of the final polynomial at the last coins.
    pub v: Ef,
}

impl Default for Publics {
    fn default() -> Self {
        Self {
            roots: [[Fp::ZERO; 4]; 2],
            first: Fp::ZERO,
            bus: [Ef::ZERO; 2],
            term: [Ef::ZERO; TERM_LOG],
            lambda: Ef::ZERO,
            alpha: Ef::ZERO,
            point: [Ef::ZERO; ZC],
            main: [Ef::ZERO; MAIN_OPENINGS],
            eta: Ef::ZERO,
            beta: Ef::ZERO,
            coins: [Ef::ZERO; N],
            ood: Ef::ZERO,
            gamma0: Ef::ZERO,
            gamma1: Ef::ZERO,
            v: Ef::ZERO,
        }
    }
}

impl Publics {
    /// Extension elements on the wire.
    pub const FIELDS: usize = 2 + TERM_LOG + 2 + ZC + MAIN_OPENINGS + 2 + N + 4;
    /// Encoded length: two roots, one base value and the extension elements.
    pub const LEN: usize = 2 * 32 + 8 + 24 * Self::FIELDS;

    fn visit(&mut self, mut f: impl FnMut(&mut Ef)) {
        self.bus.iter_mut().for_each(&mut f);
        self.term.iter_mut().for_each(&mut f);
        f(&mut self.lambda);
        f(&mut self.alpha);
        self.point.iter_mut().for_each(&mut f);
        self.main.iter_mut().for_each(&mut f);
        f(&mut self.eta);
        f(&mut self.beta);
        self.coins.iter_mut().for_each(&mut f);
        for x in [
            &mut self.ood,
            &mut self.gamma0,
            &mut self.gamma1,
            &mut self.v,
        ] {
            f(x);
        }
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
        let (roots, rest) = bytes.split_at(64);
        for (root, word) in p.roots.iter_mut().zip(roots.as_chunks::<32>().0) {
            *root = starkryoshka_transcript::poseidon2::decode(word).ok_or(Error::Encoding)?;
        }
        let (first, rest) = rest.split_first_chunk::<8>().ok_or(Error::Encoding)?;
        p.first = Fp::from_be_bytes(first).ok_or(Error::Encoding)?;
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
        out.extend(self.first.to_be_bytes());
        let mut copy = *self;
        copy.visit(|x| out.extend(x.to_be_bytes()));
    }
}

#[cfg(all(test, feature = "prover"))]
mod tests;
