//! The membership-v5g verifier shares the binary arithmetic and hash chips
//! with leanVM. The fixed commitment binds the index, dimensions, query
//! counts, work per round, transcript labels and complete arithmetic DAG.
use crate::{
    air::Arith,
    leanvm::binary_verifier_evaluate,
    proof::late::{Air, N25, N26, Openings, Relation, Schedule},
};
use starkryoshka_adapter_common::ZkVmId;
pub use starkryoshka_leanpcs::RateProfile;

#[cfg(feature = "leanpcs")]
mod build;
#[cfg(feature = "leanpcs")]
pub use build::Execution;
#[cfg(all(test, feature = "leanpcs"))]
mod tests;

/// Dedicated verifier for the Poseidon2 membership application.
#[derive(Clone, Copy, Debug, Default)]
pub struct LeanPcsMembership(pub RateProfile);

impl Air for LeanPcsMembership {
    type Shape = &'static [u8];
    fn zkvm_id(&self) -> ZkVmId {
        ZkVmId::LeanVm
    }
    fn schedule(&self) -> Schedule {
        match self.0 {
            RateProfile::Rate16 => N25,
            RateProfile::Rate4 => N26,
        }
    }
    fn shape(&self) -> Self::Shape {
        match self.0 {
            RateProfile::Rate16 => b"LeanPcs/v1/membership-v5g/p2/r16f5/work17/no-retries/24x4",
            RateProfile::Rate4 => b"LeanPcs/v1/membership-v5g/p2/r4f5/work17/no-retries/24x4",
        }
    }
    fn evaluate<A: Arith>(&self, a: &mut A, row: &Openings<A::V>, r: &Relation<A::V>) -> A::V {
        binary_verifier_evaluate(a, row, r)
    }
}

/// Trusted test vector for the small, real SHAKE256-320 membership circuit.
/// The index comes from circuit setup. Never read an index from a client.
#[cfg(all(feature = "leanpcs", feature = "test-vectors"))]
pub mod fixture {
    use super::Execution;
    use crate::proof::{Result, RvmError};
    use starkryoshka_leanpcs::Poseidon2Goldilocks;
    use starkryoshka_membership::{Proof, VerifyingKey, statement::Statement};
    use starkryoshka_transcript::poseidon2::decode;

    /// Index, public message, app transcript and three length-prefixed openings.
    /// # Errors
    /// Rejects malformed fixture framing.
    pub fn client() -> Result<(VerifyingKey<Poseidon2Goldilocks>, Statement, Proof)> {
        let data = include_bytes!("../../stage-b-core-pcs/fixtures/leanpcs.client");
        let root = decode(data[..32].try_into().map_err(|_| RvmError::Encoding)?)
            .ok_or(RvmError::Encoding)?;
        let vk = VerifyingKey {
            root,
            log_rows: 18,
            depth: 0,
        };
        let public = Statement {
            msg: data[32..72].try_into().map_err(|_| RvmError::Encoding)?,
            piop: [0; 32],
        };
        let (stream, mut rest) = data[72..].split_at(2 * 32 + 5 * 24);
        let mut openings = core::array::from_fn(|_| alloc::vec::Vec::new());
        for proof in &mut openings {
            let (len, tail) = rest.split_first_chunk().ok_or(RvmError::Encoding)?;
            let (bytes, tail) = tail
                .split_at_checked(u32::from_le_bytes(*len) as usize)
                .ok_or(RvmError::Encoding)?;
            *proof = bytes.to_vec();
            rest = tail;
        }
        if !rest.is_empty() {
            return Err(RvmError::Encoding);
        }
        Ok((
            vk,
            public,
            Proof {
                stream: stream.to_vec(),
                openings,
            },
        ))
    }
    /// Record a fresh verification of the masked client proof.
    /// # Errors
    /// Propagates client decoding and verification errors.
    pub fn execution() -> Result<Execution> {
        let (vk, public, proof) = client()?;
        Execution::new(&vk, &public, &proof)
    }
}
