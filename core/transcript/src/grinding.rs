//! Optional prover work search. Only a nonce crosses the boundary.
use super::{Digest, TranscriptError, poseidon2};
use std::sync::OnceLock;

/// Implementations must return the minimum valid nonce or decline the search.
pub trait Grinder: Sync + Send {
    /// Search the canonical base field starting at zero.
    /// # Errors
    /// Reports a failed search.
    fn stage_a(
        &self,
        capacity: poseidon2::Digest,
        bits: u32,
    ) -> Result<Option<u64>, TranscriptError>;
    /// Search the inclusive range starting at `first`.
    /// # Errors
    /// Reports a failed search.
    fn keccak(
        &self,
        state: &Digest,
        round: u32,
        bits: u32,
        first: u64,
    ) -> Result<Option<u64>, TranscriptError>;
}

/// Process-wide search provider shared by prover workers.
pub static GRINDER: OnceLock<Box<dyn Grinder>> = OnceLock::new();
