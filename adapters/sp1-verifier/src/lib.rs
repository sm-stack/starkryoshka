//! SP1 6.10.0 shrink verifier for the pinned recursion machine and proof shape.
//! All protocol operations are compiled from the upstream recursive verifier.
#![no_std]
extern crate alloc;
#[cfg(feature = "std")]
extern crate std;

mod air;
mod execute;
#[cfg(feature = "prover")]
mod prove;
mod row;

pub use air::Shrink;
#[cfg(feature = "prover")]
pub use prove::Execution;
use starkryoshka_rvm::RvmError;

/// SP1 program digest in the recorded upstream shrink input.
pub const PROGRAM: [u32; 8] = [
    1_576_162_852,
    1_519_705_343,
    53_940_743,
    115_650_763,
    1_855_924_357,
    1_027_613_949,
    1_956_555_979,
    905_169_881,
];

/// Verify a shrink proof encoded in upstream witness order as canonical
/// little-endian words. Return its 32 committed public digest bytes.
///
/// # Errors
/// Rejects malformed encodings, invalid proofs and program mismatches.
pub fn verify(guest: [u32; 8], bytes: &[u8]) -> Result<[u8; 32], RvmError> {
    execute::run(guest, bytes, false, |_, _| {})
}
