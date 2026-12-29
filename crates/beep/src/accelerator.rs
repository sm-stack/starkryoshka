//! Optional whole encodings. The caller retains the polynomials for sparse openings.
use crate::{Fp, Result};
use starkryoshka_transcript::{Digest, poseidon2};
use std::sync::OnceLock;

/// A commitment whose authentication levels remain with the encoder.
pub trait Resident<D>: Send + Sync {
    /// Commitment root.
    fn root(&self) -> D;
    /// Missing siblings for sorted, unique indices, in wire order.
    /// # Errors
    /// Propagates read or query failures.
    fn open(&self, indices: &[u64]) -> Result<Vec<D>>;
}

/// Whole encoding and tree construction. Return `None` for unsupported shapes.
pub trait Encoder: Send + Sync {
    /// Indexed Keccak binary tree over the given domain.
    /// # Errors
    /// Propagates encoding failures.
    fn keccak(
        &self,
        round: u8,
        log: u32,
        polys: &[Vec<Fp>],
    ) -> Result<Option<Box<dyn Resident<Digest>>>>;
    /// Recursive Poseidon2 tree padded to 4^11 leaves.
    /// # Errors
    /// Propagates encoding failures.
    fn recursive(
        &self,
        round: u8,
        polys: &[Vec<Fp>],
    ) -> Result<Option<Box<dyn Resident<poseidon2::Digest>>>>;
}

/// Process-wide encoder shared by prover workers.
pub static ENCODER: OnceLock<Box<dyn Encoder>> = OnceLock::new();
