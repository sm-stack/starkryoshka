//! The membership-v5g verifier shares the binary arithmetic and hash chips
//! with leanVM. The fixed commitment binds the index, dimensions, query
//! counts, work per round, transcript labels and complete arithmetic DAG.
use crate::{
    air::Arith,
    leanvm::binary_verifier_evaluate,
    proof::late::{Air, N25, N26, Openings, Relation, Schedule},
};
use starkryoshka_adapter_common::ZkVmId;

/// Encoding rate bound by the verifier schedule and shape.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub enum RateProfile {
    /// Rate 1/16.
    #[default]
    Rate16,
    /// Rate 1/4.
    Rate4,
}

#[cfg(feature = "leanpcs")]
impl From<starkryoshka_leanpcs::RateProfile> for RateProfile {
    fn from(profile: starkryoshka_leanpcs::RateProfile) -> Self {
        match profile {
            starkryoshka_leanpcs::RateProfile::Rate16 => Self::Rate16,
            starkryoshka_leanpcs::RateProfile::Rate4 => Self::Rate4,
        }
    }
}

#[cfg(all(feature = "leanpcs", any(test, feature = "test-vectors")))]
const INDEX_ROOT_LOG18_DEPTH0: [u8; 32] = [
    0x7f, 0x2d, 0x5f, 0xb3, 0x61, 0xf6, 0x1b, 0xdc, 0x1c, 0xe7, 0x23, 0x1e, 0x03, 0xad, 0x65, 0xbc,
    0x40, 0xfe, 0xae, 0x67, 0xf8, 0x28, 0x61, 0x4a, 0xcb, 0xb4, 0x49, 0xab, 0x1d, 0x9d, 0x50, 0xd4,
];

#[cfg(feature = "leanpcs")]
pub(crate) mod build;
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
        if !data.starts_with(&super::INDEX_ROOT_LOG18_DEPTH0) {
            return Err(RvmError::Statement);
        }
        let root = decode(&super::INDEX_ROOT_LOG18_DEPTH0).ok_or(RvmError::Encoding)?;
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
