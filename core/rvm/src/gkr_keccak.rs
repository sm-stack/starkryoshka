//! V2 GKR-Keccak membership on the shared binary verifier AIR.
pub use crate::leanpcs::RateProfile;
use crate::{
    air::Arith,
    leanvm::binary_verifier_evaluate,
    proof::late::{Air, N25, Openings, Relation, Schedule},
};
use starkryoshka_adapter_common::ZkVmId;

#[cfg(feature = "gkr-keccak")]
mod build;
#[cfg(feature = "gkr-keccak")]
pub use build::{BlueprintExecution, Execution, PublicHash, blueprint_hash, public_hash};
#[cfg(feature = "gkr-keccak")]
pub use starkryoshka_gkr_keccak::{BLUEPRINT_KECCAK_DOMAIN, blueprint_keccak_hash};
#[cfg(all(test, feature = "gkr-keccak"))]
mod tests;

/// Dedicated verifier for the V2 GKR-Keccak membership relation.
#[derive(Clone, Copy, Debug, Default)]
pub struct GkrKeccakMembership(pub RateProfile);

impl Air for GkrKeccakMembership {
    type Shape = &'static [u8];
    fn zkvm_id(&self) -> ZkVmId {
        ZkVmId::LeanVm
    }
    fn schedule(&self) -> Schedule {
        N25
    }
    fn shape(&self) -> Self::Shape {
        match self.0 {
            RateProfile::Rate16 => b"LeanPcs/v2/gkr-keccak/p2/r16f5/work17/no-retries/24x4",
            RateProfile::Rate4 => b"LeanPcs/v2/gkr-keccak/p2/r4f5/work17/no-retries/24x4",
        }
    }
    fn evaluate<A: Arith>(&self, a: &mut A, row: &Openings<A::V>, r: &Relation<A::V>) -> A::V {
        binary_verifier_evaluate(a, row, r)
    }
}

/// Pinned depth-32 Keccak-256 proof, Rate16.
#[cfg(all(feature = "gkr-keccak", feature = "test-vectors"))]
pub mod fixture {
    use super::Execution;
    use crate::proof::{Result, RvmError};
    use starkryoshka_gkr_keccak::{KeccakMode, Proof, Statement};
    use starkryoshka_leanpcs::{Poseidon2Goldilocks, element_of_bytes};
    use starkryoshka_transcript::poseidon2::decode;

    /// Decode two digests, commitment, counted scalars and the remaining opening.
    /// # Errors
    /// Rejects truncated streams and noncanonical roots.
    pub fn client() -> Result<(Statement, Proof<Poseidon2Goldilocks>)> {
        let bytes = include_bytes!("../../l1-verifier/fixtures/gkr_keccak.client");
        let (header, tail) = bytes.split_first_chunk::<100>().ok_or(RvmError::Encoding)?;
        let ([root, nullifier, commitment], len) = header.as_chunks::<32>() else {
            return Err(RvmError::Encoding);
        };
        let n = u32::from_le_bytes(len.try_into().map_err(|_| RvmError::Encoding)?) as usize;
        let (stream, opening) = tail
            .split_at_checked(n.checked_mul(24).ok_or(RvmError::Encoding)?)
            .ok_or(RvmError::Encoding)?;
        Ok((
            Statement {
                root: *root,
                nullifier: *nullifier,
                depth: 32,
                mode: KeccakMode::Keccak256,
            },
            Proof {
                root: decode(commitment).ok_or(RvmError::Encoding)?,
                stream: stream
                    .as_chunks::<24>()
                    .0
                    .iter()
                    .map(element_of_bytes)
                    .collect(),
                opening: opening.to_vec(),
            },
        ))
    }
    /// Record the pinned verification.
    /// # Errors
    /// Propagates decoding and verification errors.
    pub fn execution() -> Result<Execution> {
        let (s, proof) = client()?;
        Execution::new(&s, &proof)
    }
}
