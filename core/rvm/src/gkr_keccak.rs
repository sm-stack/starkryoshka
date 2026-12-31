//! V2 GKR-Keccak membership on the shared binary verifier AIR.
pub use crate::leanpcs::RateProfile;
use crate::{
    air::Arith,
    leanvm::binary_verifier_evaluate,
    proof::late::{Air, N25, N26, Openings, Relation, Schedule},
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

/// First proof size of a GKR-Keccak wrap. Each size is a distinct AIR shape
/// with its own program keys. Later stages keep their sizes.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum BlueprintSchedule {
    /// 524,288 rows.
    #[default]
    N25,
    /// 1,048,576 rows, for clients that exceed N25.
    N26,
}
impl BlueprintSchedule {
    /// Every size, smallest first.
    pub const ALL: [Self; 2] = [Self::N25, Self::N26];

    /// Parameters of the first proof.
    #[must_use]
    pub const fn schedule(self) -> Schedule {
        match self {
            Self::N25 => N25,
            Self::N26 => N26,
        }
    }
    /// Table height.
    #[must_use]
    pub const fn height(self) -> usize {
        1 << (self.schedule().log_degree - 6)
    }
    /// Smallest size that holds the rows.
    #[must_use]
    pub fn for_rows(rows: usize) -> Option<Self> {
        Self::ALL.into_iter().find(|s| rows <= s.height())
    }
    /// Lowercase stage label, `n25` or `n26`.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::N25 => "n25",
            Self::N26 => "n26",
        }
    }
}

/// Dedicated verifier for the V2 GKR-Keccak membership relation.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct GkrKeccakMembership(pub RateProfile, pub BlueprintSchedule);

impl Air for GkrKeccakMembership {
    type Shape = &'static [u8];
    fn zkvm_id(&self) -> ZkVmId {
        ZkVmId::LeanVm
    }
    fn schedule(&self) -> Schedule {
        self.1.schedule()
    }
    // The N25 tags predate N26 and stay fixed, since every key binds them.
    fn shape(&self) -> Self::Shape {
        use BlueprintSchedule as Size;
        match (self.0, self.1) {
            (RateProfile::Rate16, Size::N25) => {
                b"LeanPcs/v2/gkr-keccak/p2/r16f5/work17/no-retries/24x4"
            }
            (RateProfile::Rate4, Size::N25) => {
                b"LeanPcs/v2/gkr-keccak/p2/r4f5/work17/no-retries/24x4"
            }
            (RateProfile::Rate16, Size::N26) => {
                b"LeanPcs/v2/gkr-keccak/n26/p2/r16f5/work17/no-retries/24x4"
            }
            (RateProfile::Rate4, Size::N26) => {
                b"LeanPcs/v2/gkr-keccak/n26/p2/r4f5/work17/no-retries/24x4"
            }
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
