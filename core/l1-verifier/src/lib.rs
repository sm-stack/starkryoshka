//! Poseidon2-authenticated core BEEP openings and n17 L1 verifier proofs.
//! [`vmless`] verifies the fixed n20 circuit with a folded terminal opening.
#![cfg_attr(not(feature = "std"), no_std)]

use starkryoshka_adapter_common::PublicInputs;
use starkryoshka_beep::recursive::{self, Reduction};
use starkryoshka_field::Ef;
use starkryoshka_rvm::{
    fixed,
    proof::{native, public_words},
};

/// Exclusive proof length cap.
pub const MAX_BYTES: usize = 40000;
/// Keccak BEEP parameters of the n17 outer proof.
pub const PRODUCTION: starkryoshka_beep::Params = starkryoshka_beep::Params {
    domain_log: [22, 21],
    queries: [14, 10],
    work: [22, 21],
};
/// Core machine row variables.
pub const ZC: usize = 13;
/// Degree of either zerocheck.
pub const DEGREE: usize = 8;
/// L1 verifier row variables.
pub const ROUNDS: usize = 11;

/// Failures of either proof.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Error {
    /// Invalid or noncanonical wire.
    Encoding,
    /// Inner machine proof failed.
    Inner,
    /// Invalid constraint, projection or opening.
    Relation,
    /// Failed transcript draw.
    Transcript,
    /// BEEP verification failed.
    Beep(starkryoshka_beep::Error),
}
impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "L1 verifier {self:?}")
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
type Result<T> = core::result::Result<T, Error>;

fn statement(public: PublicInputs) -> [u8; 65] {
    let mut s = [0; 65];
    s[0] = public.zkvm_id as u8;
    s[1..33].copy_from_slice(&public.program_vkey);
    s[33..].copy_from_slice(&public.public_values_hash);
    s
}

fn reduce(public: PublicInputs, raw: &[u8]) -> Result<Reduction> {
    Ok(recursive::reduce(&statement(public), raw, |m, c| {
        native::functional(&m[9..22], m[106], c)
    })?)
}

mod air;
#[cfg(feature = "prover")]
pub use air::evaluate_with;
mod claims;
pub mod layout;
mod select;
#[cfg(feature = "prover")]
pub use select::contains;
mod verifier;

#[cfg(feature = "prover")]
mod prover;
#[cfg(feature = "prover")]
mod trace;

struct Replay {
    statement: [Ef; 17],
    leaf: Ef,
    air: Ef,
}
impl Replay {
    fn new(public: PublicInputs, p: &Reduction) -> Self {
        let words = public_words(public);
        Self {
            statement: fixed::statement(&words),
            leaf: native::leaf_weight(p.machine[8]),
            air: fixed::terminal(&words, &p.machine),
        }
    }
}

/// Fixed n20 circuit and independent L1 verifier transcript.
pub mod vmless {
    #[cfg(feature = "prover")]
    pub use super::prover::{CheckedCore, prove};
    pub use super::verifier::verify;
    #[cfg(feature = "prover")]
    use super::{PublicInputs, Result};

    /// Commit and open a fixed n19 table from `rvm::fixed::materialize`.
    ///
    /// # Errors
    /// Reject an invalid table, prefix or PCS opening.
    #[cfg(feature = "prover")]
    pub fn prove_core(public: PublicInputs, table: &[starkryoshka_field::Fp]) -> Result<Vec<u8>> {
        starkryoshka_transcript::prover_pool()?.install(|| {
            let bytes = core_proof(public, table)?;
            super::reduce(
                public,
                bytes
                    .get(..super::recursive::PUBLIC)
                    .ok_or(super::Error::Encoding)?,
            )?;
            Ok(bytes)
        })
    }

    /// Generate a core and retain its checked reduction and n17 witness.
    ///
    /// # Errors
    /// Reject an invalid table, prefix, PCS opening or tape.
    #[cfg(feature = "prover")]
    pub fn prove_checked_core(
        public: PublicInputs,
        table: &[starkryoshka_field::Fp],
    ) -> Result<(Vec<u8>, CheckedCore)> {
        starkryoshka_transcript::prover_pool()?.install(|| {
            let bytes = core_proof(public, table)?;
            let _timer = starkryoshka_transcript::phase("verify");
            let checked = CheckedCore::new(public, &bytes)?;
            Ok((bytes, checked))
        })
    }

    #[cfg(feature = "prover")]
    fn core_proof(public: PublicInputs, table: &[starkryoshka_field::Fp]) -> Result<Vec<u8>> {
        use starkryoshka_rvm::{fixed, proof::lanes};
        let timer = starkryoshka_transcript::phase("beep");
        let oracle =
            starkryoshka_beep::recursive::Commitment::new(&super::statement(public), table)?;
        drop(timer);
        let prefix = fixed::prefix(public, table, lanes(&oracle.seed()))?;
        let _timer = starkryoshka_transcript::phase("beep");
        let (mut out, tape) =
            oracle.open(&prefix.public, prefix.state, prefix.weights, prefix.value)?;
        out.extend(prefix.bytes);
        out.extend(tape);
        Ok(out)
    }
    /// Replay the unwrapped proof, including all paths and transcript draws.
    ///
    /// # Errors
    /// Reject an invalid reduction or private tape.
    #[cfg(feature = "prover")]
    pub fn verify_core(public: PublicInputs, bytes: &[u8]) -> Result<()> {
        CheckedCore::new(public, bytes)?;
        Ok(())
    }
}

#[cfg(test)]
mod tests;
