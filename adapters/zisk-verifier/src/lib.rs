//! Strict `ZisK` v1.4 Poseidon2 vadcop final leaf admission.
#![no_std]

extern crate alloc;

use alloc::vec::Vec;
use proofman_fields::{Goldilocks, Hash, Poseidon2_16, PrimeField64};
use starkryoshka_field::{Fp, MODULUS};
use starkryoshka_transcript::poseidon2::encode;
use zisk_verifier::{VADCOP_FINAL_VK_POSEIDON2, verify_saved_words};

/// Size of a seed-free, uncompressed Poseidon2 leaf.
pub const SIZE: usize = 369_976;

const OUTPUT_DOMAIN: u64 = 0x5a49_534b_0001_0040;

/// Compute the I-1 public values hash from the 64 verified output words.
#[must_use]
pub fn outputs_hash(outputs: &[u32; 64]) -> [u8; 32] {
    let mut message = [Goldilocks::new(OUTPUT_DOMAIN); 65];
    message[1..].copy_from_slice(&outputs.map(|v| Goldilocks::new(u64::from(v))));
    encode(Poseidon2_16::linear_hash(&message).map(|v| Fp::from_u64(v.as_canonical_u64())))
}

/// Failure to admit a `ZisK` leaf.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error {
    /// Invalid length, header, setup identifier or field encoding.
    Encoding,
    /// Proof or program mismatch.
    Verification,
    /// Output is not a vector of 32-bit words.
    Output,
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "ZisK {self:?}")
    }
}
impl core::error::Error for Error {}

fn decode(bytes: &[u8]) -> Result<Vec<u64>, Error> {
    if bytes.len() != SIZE {
        return Err(Error::Encoding);
    }
    let words: Vec<_> = bytes
        .as_chunks::<8>()
        .0
        .iter()
        .copied()
        .map(u64::from_le_bytes)
        .collect();
    let end = words.len() - 5;
    if words[..3] != [0, 69, 1]
        || words[end..end + 4] != VADCOP_FINAL_VK_POSEIDON2
        || words[end + 4] != 1
        || words.iter().any(|&w| w >= MODULUS)
    {
        return Err(Error::Encoding);
    }
    // The final 2^5 tree needs eight of the sixteen reserved cap nodes.
    // The other eight are padding before the 32 cubic evaluations and nonce.
    let terminal = end - 3 * 32 - 1;
    if words[terminal - 32..terminal].iter().any(|&w| w != 0) {
        return Err(Error::Encoding);
    }
    Ok(words)
}

/// Verify a canonical uncompressed leaf against the release setup and a trusted ROM root.
///
/// # Errors
/// Refuses aggregates, other families, trailing metadata, invalid STARKs and non-u32 outputs.
pub fn verify(program: &[u64; 4], bytes: &[u8]) -> Result<[u32; 64], Error> {
    let words = decode(bytes)?;
    let verified = verify_saved_words(&words, &VADCOP_FINAL_VK_POSEIDON2, Some(program))
        .map_err(|_| Error::Verification)?;
    verified.outputs_u32().ok_or(Error::Output)
}

mod air;
pub use air::Vadcop;
#[cfg(feature = "prover")]
mod build;
#[cfg(feature = "prover")]
pub use build::Execution;
