//! Thin `#![no_std]` bridge adapter for upstream `leanEthereum/leanVM` (`521e2b2`) under
//! Case A (swapping only the outer Merkle tree and Fiat-Shamir duplex sponge to Goldilocks
//! Poseidon2 via `patches/leanvm-521e2b2-case-a.patch`, while keeping all upstream proving,
//! `leanXMSS`, `leanSPHINCS`, `leanDA`, and VM-internal Keccak-256 execution untouched).
#![no_std]

extern crate alloc;

pub mod field;
pub mod poseidon2;
pub mod trace;

use core::fmt;

use crate::poseidon2::{Digest, decode_digest, encode_digest};
use starkryoshka_adapter_common::{PublicInputs, ZkVmId};

/// Public statement identifier for the `leanVM` adapter.
pub const ZKVM_ID: ZkVmId = ZkVmId::LeanVm;

/// Pinned upstream `leanEthereum/leanVM` commit targeted by `patches/leanvm-521e2b2-case-a.patch`.
pub const UPSTREAM_REV: &str = "521e2b2";

/// Errors returned by the `leanVM` Case A bridge adapter.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AdapterError {
    /// Wrong adapter ID or noncanonical Goldilocks digest limbs in `PublicInputs`.
    InvalidStatement,
    /// Malformed, truncated, or noncanonical `"LVMTR01\0"` upstream trace file.
    InvalidTrace,
}

impl fmt::Display for AdapterError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl core::error::Error for AdapterError {}

/// Bind `PublicInputs` (`zkvm_id == LeanVm`, canonical `program_vkey`, `public_values_hash`)
/// into `(fiat_shamir_iv, public_input)` Goldilocks Poseidon2 digests.
///
/// # Errors
/// Fails if `zkvm_id != ZkVmId::LeanVm` or either 32-byte field is noncanonical.
pub fn statement_digests(public: PublicInputs) -> Result<(Digest, Digest), AdapterError> {
    if public.zkvm_id != ZKVM_ID {
        return Err(AdapterError::InvalidStatement);
    }
    let iv = decode_digest(&public.program_vkey).ok_or(AdapterError::InvalidStatement)?;
    let input = decode_digest(&public.public_values_hash).ok_or(AdapterError::InvalidStatement)?;
    Ok((iv, input))
}

/// Convenience helper to construct canonical `PublicInputs` for `ZkVmId::LeanVm`.
#[must_use]
pub fn public_inputs(iv: Digest, input: Digest) -> PublicInputs {
    PublicInputs {
        zkvm_id: ZKVM_ID,
        program_vkey: encode_digest(iv),
        public_values_hash: encode_digest(input),
    }
}

/// Parse a `"LVMTR01\0"` binary trace exported by patched upstream `leanVM`.
///
/// # Errors
/// Fails if the wire trace is malformed or contains noncanonical Goldilocks lanes.
pub fn parse_upstream_trace(bytes: &[u8]) -> Result<trace::LeanVmTrace, AdapterError> {
    trace::LeanVmTrace::from_bytes(bytes).ok_or(AdapterError::InvalidTrace)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::{E, K};
    use crate::poseidon2::{CaseASponge, hash_pair};
    use starkryoshka_field::Fp;

    #[test]
    fn upstream_trace_wire_roundtrip() {
        let iv = [
            Fp::from_u64(11),
            Fp::from_u64(22),
            Fp::from_u64(33),
            Fp::from_u64(44),
        ];
        let pub_in = [
            Fp::from_u64(55),
            Fp::from_u64(66),
            Fp::from_u64(77),
            Fp::from_u64(88),
        ];
        let public = public_inputs(iv, pub_in);
        assert_eq!(statement_digests(public), Ok((iv, pub_in)));

        let mut tr = trace::LeanVmTrace::full();
        let mut sponge = CaseASponge::new(iv, pub_in, &mut tr);
        let a = sponge.sample(&mut tr);
        let b = sponge.sample(&mut tr);
        let _c = tr.mul_e(a, b);
        let _d = tr.add_e(a, b);
        let _k = tr.mul_k(K(a.c0), K(b.c0));
        let _p = hash_pair(iv, pub_in, &mut tr);
        tr.stats.proof_bytes = 161_136;

        let encoded = tr.to_bytes();
        let decoded = parse_upstream_trace(&encoded).unwrap_or_else(|e| unreachable!("{e:?}"));
        assert_eq!(decoded.stats, tr.stats);
        assert_eq!(decoded.perms, tr.perms);
        assert_eq!(decoded.k_muls, tr.k_muls);
        assert_eq!(decoded.e_muls, tr.e_muls);
        assert_eq!(decoded.e_adds, tr.e_adds);

        // Wrong adapter ID rejected.
        let mut wrong = public;
        wrong.zkvm_id = ZkVmId::Zisk;
        assert_eq!(
            statement_digests(wrong),
            Err(AdapterError::InvalidStatement)
        );

        // Corrupt magic rejected.
        let mut bad = encoded;
        bad[0] ^= 1;
        assert_eq!(
            parse_upstream_trace(&bad).err(),
            Some(AdapterError::InvalidTrace)
        );
    }

    #[test]
    fn binary_tower_sample_consistency() {
        let a = E::new(
            0x1234_5678_9abc_def0,
            0xfedc_ba98_7654_3210,
            0x0102_0304_0506_0708,
        );
        let b = E::new(
            0x9e37_79b9_7f4a_7c15,
            0xdead_beef_cafe_babe,
            0x1122_3344_5566_7788,
        );
        assert_eq!(a * b, b * a);
        assert_eq!(a * a.inv(), E::ONE);
    }
}
