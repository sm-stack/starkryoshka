//! Host and `no_std` adapter for `leanEthereum/leanVM` (`521e2b2`) under Case A
//! (binary tower `GF(2^64) -> GF(2^192)` + WHIR/Ligerito PCS + 3-tree Bus GKR, with
//! outer Merkle trees and Fiat-Shamir sponge swapped to Goldilocks Poseidon2).
#![no_std]

extern crate alloc;

pub mod bus;
pub mod field;
pub mod multilinear;
pub mod poseidon2;
pub mod trace;
pub mod transcript;
pub mod whir;

use alloc::vec::Vec;
use core::fmt;

use crate::bus::{BusGkrOutput, N_TREES, prove_gkr_grand_products, verify_gkr_grand_products};
use crate::field::{E, K, powers};
use crate::multilinear::{dot, eq_eval, eq_kernel, multilinear_eval};
use crate::poseidon2::{Digest, decode_digest, encode_digest};
use crate::trace::LeanVmTrace;
use crate::transcript::{ProverTranscript, Transcript};
use crate::whir::{WhirConfig, commit_level0, prove_whir_with_config, verify_whir_with_config};
use starkryoshka_adapter_common::{PublicInputs, ZkVmId};

/// Public statement identifier for the `leanVM` adapter.
pub const ZKVM_ID: ZkVmId = ZkVmId::LeanVm;

/// Pinned upstream `leanEthereum/leanVM` commit mirrored by this adapter.
pub const UPSTREAM_REV: &str = "521e2b2";

/// Errors returned by the `leanVM` Case A verifier and prover.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerifierError {
    /// Multilinear table length does not match `2^point.len()`.
    MultilinearSize,
    /// Expected a power-of-two size.
    NotPowerOfTwo,
    /// Proof ended prematurely.
    ProofExhausted,
    /// Trailing bytes left unread after verification.
    ProofNotConsumed,
    /// Noncanonical Goldilocks limb in a 32-byte Poseidon2 digest.
    NonCanonicalDigest,
    /// Proof-of-work grinding check failed.
    GrindingNonce,
    /// Binary Poseidon2 Merkle root mismatch.
    MerkleRootMismatch,
    /// Bus GKR layer product mismatch.
    GkrLayer(usize),
    /// Bus count tree root is zero.
    BusCountZero,
    /// Invalid WHIR configuration or shape.
    WhirShape,
    /// Tabulated query ladder mismatch.
    QueryCountLadder,
    /// WHIR final query evaluation mismatch.
    WhirFinalQuery,
    /// WHIR terminal identity mismatch.
    WhirTerminal,
    /// WHIR finished without a terminal level.
    WhirNoTerminalLevel,
    /// Wrong adapter ID or noncanonical public statement.
    InvalidStatement,
}

impl fmt::Display for VerifierError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

/// Bind `PublicInputs` (`zkvm_id == LeanVm`, canonical `program_vkey`, `public_values_hash`)
/// into `(fiat_shamir_iv, public_input)` Goldilocks Poseidon2 digests.
///
/// # Errors
/// Fails if `zkvm_id != ZkVmId::LeanVm` or either 32-byte field is noncanonical.
pub fn statement_digests(public: PublicInputs) -> Result<(Digest, Digest), VerifierError> {
    if public.zkvm_id != ZKVM_ID {
        return Err(VerifierError::InvalidStatement);
    }
    let iv = decode_digest(&public.program_vkey).ok_or(VerifierError::InvalidStatement)?;
    let input = decode_digest(&public.public_values_hash).ok_or(VerifierError::InvalidStatement)?;
    Ok((iv, input))
}

/// Summary of a verified Case A `leanVM` core proof (Bus GKR + Binary WHIR opening).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreVerification {
    /// Committed stack root digest.
    pub root: Digest,
    /// Bus GKR output (`count_root`, `point`, `values`).
    pub bus: BusGkrOutput,
    /// Recorded verification trace (Poseidon2 perms + binary-field ops).
    pub stats: trace::LeanVmStats,
}

/// Prove a Phase 2A `leanVM` Case A core instance:
/// - A stacked binary witness polynomial `poly` of `2^log_n` `K`-elements committed via
///   binary Goldilocks Poseidon2 Merkle + OOD binding,
/// - A 3-tree grand-product Bus GKR over `2^bus_depth` `E`-leaves,
/// - A batched WHIR opening binding the OOD claim and a stacked bus-point claim to `root`.
///
/// # Errors
/// Fails on invalid shapes, unbalanced bus, or grinding failure.
pub fn prove_case_a_core(
    public: PublicInputs,
    poly: &[K],
    bus_leaves: [&[E]; N_TREES],
    log_n: usize,
    bus_depth: usize,
    lanes: usize,
    config: &WhirConfig,
) -> Result<Vec<u8>, VerifierError> {
    let (iv, pub_in) = statement_digests(public)?;
    let level0 = commit_level0(poly, log_n, lanes, config)?;
    let root = level0.tree.root();

    let mut pt = ProverTranscript::new(iv, pub_in);
    pt.add_digest(root);
    let ood_point = pt.samples(log_n);
    let poly_e: Vec<E> = poly.iter().map(|&k| E::from(k)).collect();
    let ood_value = multilinear_eval(&poly_e, &ood_point)?;
    pt.add_scalar(ood_value);

    let bus_out = prove_gkr_grand_products(bus_leaves, bus_depth, &mut pt)?;

    // Stack claim at `(bus_out.point, 0..0)` padded to `log_n`, plus the OOD claim.
    let mut bus_stack_point = bus_out.point.clone();
    bus_stack_point.resize(log_n, E::ZERO);
    let bus_stack_val = multilinear_eval(&poly_e, &bus_stack_point)?;
    pt.add_scalar(bus_stack_val);

    let batch = pt.sample();
    let scales = powers(batch, 2);
    let eq_bus = eq_kernel(&bus_stack_point);
    let eq_ood = eq_kernel(&ood_point);
    let weights: Vec<E> = eq_bus
        .into_iter()
        .zip(eq_ood)
        .map(|(a, b)| scales[0] * a + scales[1] * b)
        .collect();
    let _target = dot(&poly_e, &weights);

    prove_whir_with_config(&mut pt, poly, &weights, log_n, lanes, config, &level0)?;
    Ok(pt.into_proof())
}

/// Verify a Phase 2A `leanVM` Case A core proof and capture its full verification trace.
///
/// # Errors
/// Rejects any invalid statement, transcript, Bus GKR, Merkle, `PoW`, or WHIR check.
pub fn verify_case_a_core(
    public: PublicInputs,
    log_n: usize,
    bus_depth: usize,
    lanes: usize,
    config: &WhirConfig,
    proof: &[u8],
    trace: &mut LeanVmTrace,
) -> Result<CoreVerification, VerifierError> {
    let (iv, pub_in) = statement_digests(public)?;
    let mut vt = Transcript::new(proof, iv, pub_in, trace, true);

    let root = vt.next_digest()?;
    let ood_point = vt.samples(log_n);
    let ood_value = vt.next_scalar()?;

    let bus = verify_gkr_grand_products(bus_depth, &mut vt)?;
    let mut bus_stack_point = bus.point.clone();
    bus_stack_point.resize(log_n, E::ZERO);
    let bus_stack_val = vt.next_scalar()?;

    let batch = vt.sample();
    let scales = powers(batch, 2);
    let t0 = vt.trace().mul_e(scales[0], bus_stack_val);
    let t1 = vt.trace().mul_e(scales[1], ood_value);
    let target = vt.trace().add_e(t0, t1);

    let eval_basis = |x: &[E], tr: &mut LeanVmTrace| -> E {
        let w0 = eq_eval(&bus_stack_point, x);
        let w1 = eq_eval(&ood_point, x);
        // Record the dot-product combining step in the trace.
        let p0 = tr.mul_e(scales[0], w0);
        let p1 = tr.mul_e(scales[1], w1);
        tr.add_e(p0, p1)
    };

    verify_whir_with_config(&mut vt, log_n, lanes, config, target, root, &eval_basis)?;
    vt.finish()?;
    Ok(CoreVerification {
        root,
        bus,
        stats: trace.stats,
    })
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

#[cfg(test)]
mod tests {
    use super::*;
    use starkryoshka_field::Fp;

    #[test]
    fn case_a_core_e2e_and_sizing() {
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

        let log_n = 12;
        let bus_depth = 5;
        let lanes = 64;
        let config = whir::test_config(log_n, 2, alloc::vec![12, 8], 8);

        let poly: Vec<K> = (0..1usize << log_n)
            .map(|i| K((i as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 1))
            .collect();
        let push: Vec<E> = (0..1usize << bus_depth)
            .map(|i| E::new(i as u64 + 3, i as u64 * 7 + 1, 9))
            .collect();
        let mut pull = push.clone();
        pull.reverse();
        let count: Vec<E> = (0..1usize << bus_depth)
            .map(|i| E::new(i as u64 + 5, 2, i as u64 + 1))
            .collect();

        let proof = prove_case_a_core(
            public,
            &poly,
            [&push, &pull, &count],
            log_n,
            bus_depth,
            lanes,
            &config,
        )
        .unwrap_or_else(|e| unreachable!("{e:?}"));

        let mut trace = LeanVmTrace::full();
        let out = verify_case_a_core(public, log_n, bus_depth, lanes, &config, &proof, &mut trace)
            .unwrap_or_else(|e| unreachable!("{e:?}"));
        assert_eq!(out.stats.proof_bytes, proof.len());
        assert!(out.stats.poseidon2_perms > 50);
        assert!(out.stats.e_muls > 100);
        assert_eq!(trace.perms.len(), out.stats.poseidon2_perms);
        assert_eq!(trace.e_muls.len(), out.stats.e_muls);

        // Wrong adapter ID rejected.
        let mut wrong = public;
        wrong.zkvm_id = ZkVmId::Zisk;
        let mut tr = LeanVmTrace::counts_only();
        assert_eq!(
            verify_case_a_core(wrong, log_n, bus_depth, lanes, &config, &proof, &mut tr).err(),
            Some(VerifierError::InvalidStatement)
        );
    }
}
