//! Poseidon2-authenticated core BEEP openings and n17 Stage B proofs.
//! The original B1 API and [`vmless`] have separate verification domains.
#![cfg_attr(not(feature = "std"), no_std)]

use starkryoshka_adapter_common::PublicInputs;
use starkryoshka_beep::recursive::{self, Reduction};
use starkryoshka_field::Ef;
use starkryoshka_rvm::{
    Key,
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
/// Stage B row variables.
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
        write!(f, "B1 {self:?}")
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

#[cfg(feature = "prover")]
/// Produce the B1 proof of the fixed core. Public reduction followed by
/// private machine messages, opened leaves, paths and final polynomial.
///
/// # Errors
/// Reject a different program, false machine trace or bad PCS claim.
pub fn prove_core(
    public: PublicInputs,
    trace: &starkryoshka_rvm::witness::Trace,
) -> Result<Vec<u8>> {
    use starkryoshka_rvm::proof::{core_prefix, lanes};
    let oracle = recursive::Commitment::new(&statement(public), &trace.main)?;
    let prefix = core_prefix(public, trace, lanes(&oracle.seed()))?;
    let (mut out, tape) =
        oracle.open(&prefix.public, prefix.state, prefix.weights, prefix.value)?;
    reduce(public, &out)?;
    // Seed and 84 openings are already available from the public reduction.
    out.extend(&prefix.bytes[40..prefix.bytes.len() - 84 * 24]);
    out.extend(tape);
    Ok(out)
}

mod air;
mod claims;
pub mod layout;
mod select;
mod verifier;
pub use verifier::verify;

#[cfg(feature = "prover")]
mod prover;
#[cfg(feature = "prover")]
mod trace;
#[cfg(feature = "prover")]
pub use prover::prove;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    B1,
    Fixed,
}
impl Mode {
    fn tag(self) -> u64 {
        match self {
            Self::B1 => 0x4231,
            Self::Fixed => starkryoshka_rvm::fixed::COMMIT_TAG,
        }
    }
}

struct Replay {
    mode: Mode,
    statement: [Ef; 17],
    sum: Ef,
    leaf: Ef,
    air: Ef,
}
impl Replay {
    fn new(mode: Mode, public: PublicInputs, p: &Reduction) -> Result<Self> {
        use starkryoshka_rvm::fixed;
        if mode == Mode::Fixed {
            let words = public_words(public);
            return Ok(Self {
                mode,
                statement: fixed::statement(&words),
                sum: Ef::ZERO,
                leaf: native::leaf_weight(p.machine[8]),
                air: fixed::terminal(&words, &p.machine),
            });
        }
        let key = Key::CORE_SHRINK;
        let words = public_words(public);
        let m = &p.machine;
        let bus = [m[0], m[1]];
        Ok(Self {
            mode,
            statement: native::statement(&key, &words)?,
            sum: native::public_sum(&key, &words, bus)?,
            leaf: native::leaf_weight(m[8]),
            air: native::air(
                &key,
                &words,
                bus,
                m[8],
                m[2..7].try_into().map_err(|_| Error::Encoding)?,
                m[7],
                &m[9..22],
                m[22..106].try_into().map_err(|_| Error::Encoding)?,
            )?,
        })
    }
}

/// Independently replay a raw B1 core proof, including all Merkle paths.
///
/// # Errors
/// Reject failed equations, malformed tapes or transcript mismatches.
#[cfg(feature = "prover")]
pub fn verify_core(public: PublicInputs, bytes: &[u8]) -> Result<()> {
    replay_core(Mode::B1, public, bytes)
}

#[cfg(feature = "prover")]
fn replay_core(mode: Mode, public: PublicInputs, bytes: &[u8]) -> Result<()> {
    let (raw, tape) = bytes
        .split_at_checked(recursive::PUBLIC)
        .ok_or(Error::Encoding)?;
    let p = reduce(public, raw)?;
    trace::build(&p, &Replay::new(mode, public, &p)?, tape)?;
    Ok(())
}

/// Fixed n20 circuit and independent Stage B transcript. The choice of
/// relation is made by the verifier and is never read from the proof.
pub mod vmless {
    use super::{Mode, PublicInputs, Result};

    /// Commit and open a fixed n19 table from `rvm::fixed::materialize`.
    ///
    /// # Errors
    /// Reject an invalid table, prefix or PCS opening.
    #[cfg(feature = "prover")]
    pub fn prove_core(public: PublicInputs, table: &[starkryoshka_field::Fp]) -> Result<Vec<u8>> {
        use starkryoshka_rvm::{fixed, proof::lanes};
        let oracle =
            starkryoshka_beep::recursive::Commitment::new(&super::statement(public), table)?;
        let prefix = fixed::prefix(public, table, lanes(&oracle.seed()))?;
        let (mut out, tape) =
            oracle.open(&prefix.public, prefix.state, prefix.weights, prefix.value)?;
        super::reduce(public, &out)?;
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
        super::replay_core(Mode::Fixed, public, bytes)
    }
    /// Wrap a fixed circuit proof in Stage B.
    ///
    /// # Errors
    /// Reject an invalid proof or opening.
    #[cfg(feature = "prover")]
    pub fn prove(public: PublicInputs, bytes: &[u8]) -> Result<Vec<u8>> {
        super::prover::wrap(Mode::Fixed, public, bytes)
    }
    /// Verify the fixed circuit and its Stage B proof.
    ///
    /// # Errors
    /// Reject noncanonical bytes, false equations and wrong statements.
    pub fn verify(public: PublicInputs, bytes: &[u8]) -> Result<()> {
        super::verifier::check(Mode::Fixed, public, bytes)
    }
}

#[cfg(test)]
mod tests;
