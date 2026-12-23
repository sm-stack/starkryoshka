//! Host and `no_std` adapter for `leanEthereum/leanVM` (`521e2b2`) under Case A
//! (binary tower `GF(2^64) -> GF(2^192)` + WHIR/Ligerito PCS + 3-tree Bus GKR, with
//! outer Merkle trees and Fiat-Shamir sponge swapped to Goldilocks Poseidon2).
#![no_std]

extern crate alloc;

pub mod bus;
pub mod bytecode;
pub mod field;
pub mod keccak;
pub mod multilinear;
pub mod poseidon2;
pub mod ring_switch;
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
    /// Invalid `leanISA` bytecode shape or encoding.
    BytecodeShape,
    /// Bytecode multilinear evaluation mismatch.
    BytecodeValue,
    /// Hashcaster Keccak RMFE product polynomial failed projection check.
    KeccakProduct,
    /// Hashcaster Keccak layer sumcheck terminal mismatch.
    KeccakLayer,
    /// Hashcaster Keccak final opening identity mismatch.
    KeccakOpening,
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

/// Phase 2B full `leanVM` Case A execution batch combining all five upstream verifier modules:
/// `Bytecode` (`fiat_shamir_iv` + `Bytecode::evaluate`), 3-tree Bus GKR, Hashcaster 2 12-layer
/// RMFE Keccak-f\[1600\] GKR, Ring-Switching (64 bit-slices → 1 dense stack claim), and
/// stacked Binary WHIR/Ligerito PCS opening.
///
/// The committed stack polynomial has `2^stack_log` `K`-elements where `q_keccak` occupies
/// the prefix `0..q_keccak.len()` (at `Placement { variables: q_vars, index: 0 }`).
///
/// # Errors
/// Fails on invalid shapes, bytecode mismatches, unbalanced bus, or WHIR/Keccak proving errors.
#[allow(clippy::too_many_arguments)]
pub fn prove_case_a_full_execution(
    bytecode: &bytecode::Bytecode,
    public_input: Digest,
    keccak_inputs: &[[u64; keccak::STATE_LANES]],
    keccak_shape: keccak::KeccakShape,
    bus_leaves: [&[E]; N_TREES],
    bus_depth: usize,
    lanes: usize,
    config: &WhirConfig,
) -> Result<(PublicInputs, Vec<u8>), VerifierError> {
    let iv = bytecode.fiat_shamir_iv();
    let public = public_inputs(iv, public_input);
    let q_vars = keccak_shape.log_steps + keccak_shape.slot_bits();
    let stack_log = q_vars;
    if stack_log < 10 || bus_depth > stack_log {
        return Err(VerifierError::WhirShape);
    }

    // 1. Pre-build `q_keccak` states to commit them at level 0 before drawing challenges.
    let n_steps = 1usize << keccak_shape.log_steps;
    if keccak_inputs.len() != n_steps
        || keccak_shape.depth == 0
        || !keccak::ROUNDS.is_multiple_of(keccak_shape.depth)
    {
        return Err(VerifierError::WhirShape);
    }
    let segments = keccak_shape.segments();
    let mut states = Vec::with_capacity(keccak::ROUNDS + 1);
    states.push(keccak_inputs.to_vec());
    for r in 0..keccak::ROUNDS {
        let next: Vec<[u64; keccak::STATE_LANES]> = states[r]
            .iter()
            .map(|s| keccak::keccak_round(s, r))
            .collect();
        states.push(next);
    }
    let n_slots = 1usize << keccak_shape.slot_bits();
    let mut stack_poly = alloc::vec![K::ZERO; n_steps * n_slots];
    for m in 0..segments {
        for (s, st) in states[m * keccak_shape.depth].iter().enumerate() {
            for (lane, &word) in st.iter().enumerate() {
                stack_poly[s + ((keccak::STATE_LANES * m + lane) << keccak_shape.log_steps)] =
                    K(word);
            }
        }
    }

    let level0 = commit_level0(&stack_poly, stack_log, lanes, config)?;
    let root = level0.tree.root();

    let mut pt = ProverTranscript::new(iv, public_input);
    pt.add_digest(root);

    // 2. OOD binding claim on the committed stack.
    let ood_point = pt.samples(stack_log);
    let stack_e: Vec<E> = stack_poly.iter().map(|&k| E::from(k)).collect();
    let ood_value = multilinear_eval(&stack_e, &ood_point)?;
    pt.add_scalar(ood_value);

    // 3. 3-tree Bus GKR.
    let bus_out = prove_gkr_grand_products(bus_leaves, bus_depth, &mut pt)?;
    let mut bus_stack_point = bus_out.point;
    bus_stack_point.resize(stack_log, E::ZERO);
    let bus_stack_val = multilinear_eval(&stack_e, &bus_stack_point)?;
    pt.add_scalar(bus_stack_val);

    // 4. Hashcaster 2 12-layer RMFE Keccak GKR.
    let instance = pt.samples(keccak_shape.log_steps);
    let lane_eq = eq_kernel(&pt.samples(keccak::LANE_BITS));
    let lane_w = &lane_eq[..keccak::STATE_LANES];
    let mut noop = LeanVmTrace::counts_only();
    let out_w = keccak::lane_output_weights(lane_w, &mut noop);
    let out_val = keccak::compute_keccak_output_claim(keccak_inputs, &instance, lane_w);
    pt.add_scalar(out_val);
    let (_q_keccak, opening_pt, slices) = keccak::prove_keccak(
        &mut pt,
        keccak_shape,
        keccak_inputs,
        &instance,
        &out_w,
        out_val,
    )?;

    // 5. Ring-Switching: 64 bit-slices -> 1 dense claim on the committed stack.
    let (_ring_target, ring_weights) =
        ring_switch::prove_ring_switch(&opening_pt, &slices, &mut pt);

    // 6. Stacked Binary WHIR opening batching [ring_switch, bus_stack, ood].
    let batch = pt.sample();
    let scales = powers(batch, 3);
    let eq_bus = eq_kernel(&bus_stack_point);
    let eq_ood = eq_kernel(&ood_point);
    let weights: Vec<E> = ring_weights
        .into_iter()
        .zip(eq_bus)
        .zip(eq_ood)
        .map(|((rw, eb), eo)| scales[0] * rw + scales[1] * eb + scales[2] * eo)
        .collect();
    prove_whir_with_config(
        &mut pt,
        &stack_poly,
        &weights,
        stack_log,
        lanes,
        config,
        &level0,
    )?;

    // 7. Bytecode evaluation claim at a challenge point over the guest program hypercube.
    let bc_vars = multilinear::log2_strict(bytecode.len() as u64)?;
    let bc_point = pt.samples(bc_vars);
    let bc_val = bytecode.evaluate(&bc_point, &mut noop)?;
    pt.add_scalar(bc_val);

    Ok((public, pt.into_proof()))
}

/// Verify a Phase 2B full `leanVM` Case A execution proof (`Bytecode` + Bus GKR +
/// Hashcaster 2 Keccak GKR + Ring-Switch + Stacked Binary WHIR) and record every
/// Goldilocks Poseidon2 permutation and binary-field op into `trace`.
///
/// # Errors
/// Rejects any invalid statement, transcript, Bus GKR, Keccak GKR, Ring-Switch, WHIR,
/// or `Bytecode::evaluate` check.
#[allow(clippy::too_many_arguments)]
pub fn verify_case_a_full_execution(
    bytecode: &bytecode::Bytecode,
    public: PublicInputs,
    keccak_shape: keccak::KeccakShape,
    bus_depth: usize,
    lanes: usize,
    config: &WhirConfig,
    proof: &[u8],
    trace: &mut LeanVmTrace,
) -> Result<CoreVerification, VerifierError> {
    let (iv, pub_in) = statement_digests(public)?;
    if iv != bytecode.fiat_shamir_iv() {
        return Err(VerifierError::InvalidStatement);
    }
    let stack_log = keccak_shape.log_steps + keccak_shape.slot_bits();
    let mut vt = Transcript::new(proof, iv, pub_in, trace, true);

    let root = vt.next_digest()?;
    let ood_point = vt.samples(stack_log);
    let ood_value = vt.next_scalar()?;

    let bus = verify_gkr_grand_products(bus_depth, &mut vt)?;
    let mut bus_stack_point = bus.point.clone();
    bus_stack_point.resize(stack_log, E::ZERO);
    let bus_stack_val = vt.next_scalar()?;

    let instance = vt.samples(keccak_shape.log_steps);
    let lane_eq = eq_kernel(&vt.samples(keccak::LANE_BITS));
    let out_w = keccak::lane_output_weights(&lane_eq[..keccak::STATE_LANES], vt.trace());
    let out_val = vt.next_scalar()?;
    let (opening_pt, slices) =
        keccak::verify_keccak(&mut vt, keccak_shape, &instance, &out_w, out_val)?;

    let (ring_target, ring_pt, ring_coeffs) =
        ring_switch::verify_ring_switch(opening_pt, &slices, &mut vt);

    let batch = vt.sample();
    let scales = powers(batch, 3);
    let t0 = vt.trace().mul_e(scales[0], ring_target);
    let t1 = vt.trace().mul_e(scales[1], bus_stack_val);
    let t2 = vt.trace().mul_e(scales[2], ood_value);
    let s01 = vt.trace().add_e(t0, t1);
    let target = vt.trace().add_e(s01, t2);

    let eval_basis = |x: &[E], tr: &mut LeanVmTrace| -> E {
        let w0 = ring_switch::ring_weight_traced(&ring_pt, x, &ring_coeffs, tr);
        let w1 = eq_eval(&bus_stack_point, x);
        let w2 = eq_eval(&ood_point, x);
        let p0 = tr.mul_e(scales[0], w0);
        let p1 = tr.mul_e(scales[1], w1);
        let p2 = tr.mul_e(scales[2], w2);
        let a01 = tr.add_e(p0, p1);
        tr.add_e(a01, p2)
    };

    verify_whir_with_config(&mut vt, stack_log, lanes, config, target, root, &eval_basis)?;

    // Bytecode evaluation check.
    let bc_vars = multilinear::log2_strict(bytecode.len() as u64)?;
    let bc_point = vt.samples(bc_vars);
    let bc_claimed = vt.next_scalar()?;
    let bc_actual = bytecode.evaluate(&bc_point, vt.trace())?;
    if bc_actual != bc_claimed {
        return Err(VerifierError::BytecodeValue);
    }

    vt.finish()?;
    Ok(CoreVerification {
        root,
        bus,
        stats: trace.stats,
    })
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

    #[test]
    fn case_a_full_execution_e2e_with_keccak_ring_switch_and_bytecode() {
        let n_inst = 8usize;
        let mut stacked = alloc::vec![0u64; n_inst << bytecode::BUS_BITS];
        for pc in 0..n_inst {
            if pc % 2 == 0 {
                stacked[3 * n_inst + pc] = 1u64 << bytecode::OP_KECCAK;
                stacked[bytecode::KECCAK_BYTECODE_FLAG_SLOT * n_inst + pc] =
                    1u64 << bytecode::KECCAK_FLAG_STATE;
            } else {
                stacked[3 * n_inst + pc] = 1u64 << bytecode::OP_XOR;
                stacked[4 * n_inst + pc] = (pc as u64) + 1;
            }
        }
        let bc = bytecode::Bytecode::new(&stacked).ok();
        assert!(bc.is_some());
        let Some(bc) = bc else {
            return;
        };

        let pub_in = [
            Fp::from_u64(0x111),
            Fp::from_u64(0x222),
            Fp::from_u64(0x333),
            Fp::from_u64(0x444),
        ];
        // 64 real Keccak-f[1600] permutations with depth=12 (2 segments -> slot_bits=6 -> stack_log=12, 2 WHIR levels).
        let keccak_shape = keccak::KeccakShape {
            log_steps: 6,
            depth: 12,
        };
        let mut state = 0xCAFE_BABE_1234_5678u64;
        let mut next_u64 = || {
            state = state
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            state
        };
        let keccak_inputs: Vec<[u64; keccak::STATE_LANES]> = (0..(1usize
            << keccak_shape.log_steps))
            .map(|_| core::array::from_fn(|_| next_u64()))
            .collect();

        let stack_log = keccak_shape.log_steps + keccak_shape.slot_bits();
        let bus_depth = 4;
        let lanes = 64;
        let config = whir::test_config(stack_log, 2, alloc::vec![6, 4], 8);

        let push: Vec<E> = (0..(1usize << bus_depth))
            .map(|i| E::new(i as u64 + 7, i as u64 * 13 + 5, 19))
            .collect();
        let mut pull = push.clone();
        pull.reverse();
        let count = alloc::vec![E::ONE; 1usize << bus_depth];

        let proved = prove_case_a_full_execution(
            &bc,
            pub_in,
            &keccak_inputs,
            keccak_shape,
            [&push, &pull, &count],
            bus_depth,
            lanes,
            &config,
        );
        assert!(proved.is_ok());
        let Ok((public, proof)) = proved else {
            return;
        };

        let mut trace = LeanVmTrace::counts_only();
        let verified = verify_case_a_full_execution(
            &bc,
            public,
            keccak_shape,
            bus_depth,
            lanes,
            &config,
            &proof,
            &mut trace,
        );
        assert!(verified.is_ok());
        assert!(trace.stats.poseidon2_perms > 50);
        assert!(trace.stats.e_muls > 15_000);

        // Mutating the proof must fail verification.
        let mut bad = proof;
        let idx = bad.len() / 3;
        bad[idx] ^= 1;
        let mut bad_trace = LeanVmTrace::counts_only();
        assert!(
            verify_case_a_full_execution(
                &bc,
                public,
                keccak_shape,
                bus_depth,
                lanes,
                &config,
                &bad,
                &mut bad_trace,
            )
            .is_err()
        );
    }

    #[test]
    fn case_a_leanxmss_keccak_chain_execution() {
        // Build a real 16-step Ethereum Keccak-256 WOTS+/XMSS-style hash chain:
        // each step absorbs the previous 32-byte digest with Ethereum Keccak-256 padding (0x01..0x80).
        let steps = 16usize;
        let mut chain_inputs = Vec::with_capacity(steps);
        let mut current = [0u64; 4];
        current[0] = 0x584d_5353_0000_0001; // "XMSS" || 1
        current[1] = 0x1337_cafe_beef_0000;
        for _ in 0..steps {
            let mut st = [0u64; keccak::STATE_LANES];
            st[..4].copy_from_slice(&current);
            st[4] = 0x01; // 32-byte message pad start
            st[16] = 0x80u64 << 56; // 136-byte rate pad end
            chain_inputs.push(st);
            let mut next_st = st;
            keccak::keccak_f(&mut next_st);
            current.copy_from_slice(&next_st[..4]);
        }
        // Final digest of the 16-step Ethereum Keccak-256 hash chain is bound as public_input!
        let pub_in = [
            Fp::from_u64(current[0] & ((1u64 << 48) - 1)),
            Fp::from_u64(current[1] & ((1u64 << 48) - 1)),
            Fp::from_u64(current[2] & ((1u64 << 48) - 1)),
            Fp::from_u64(current[3] & ((1u64 << 48) - 1)),
        ];

        // Program with 16 instructions (8 KECCAK + 8 XOR) -> 256 stacked bytecode entries.
        let n_inst = 16usize;
        let mut stacked = alloc::vec![0u64; n_inst << bytecode::BUS_BITS];
        for pc in 0..n_inst {
            if pc % 2 == 0 {
                stacked[3 * n_inst + pc] = 1u64 << bytecode::OP_KECCAK;
                stacked[bytecode::KECCAK_BYTECODE_FLAG_SLOT * n_inst + pc] =
                    1u64 << bytecode::KECCAK_FLAG_STATE;
            } else {
                stacked[3 * n_inst + pc] = 1u64 << bytecode::OP_XOR;
                stacked[4 * n_inst + pc] = (pc as u64) * 3 + 1;
            }
        }
        let Ok(bc) = bytecode::Bytecode::new(&stacked) else {
            unreachable!("valid leanISA XMSS chain program");
        };

        // 16 real Ethereum Keccak-256 permutations, depth=12 (2 segments, 50 slots -> slot_bits=6 -> stack_log=10).
        // Repeat the 16-step chain 4x (64 permutations -> stack_log=12) so WHIR exercises 2 full folding rounds!
        let mut keccak_inputs = Vec::with_capacity(64);
        for _ in 0..4 {
            keccak_inputs.extend_from_slice(&chain_inputs);
        }
        let shape = keccak::KeccakShape {
            log_steps: 6,
            depth: 12,
        };
        let stack_log = shape.log_steps + shape.slot_bits();
        let bus_depth = 4;
        let lanes = 64;
        let config = whir::test_config(stack_log, 2, alloc::vec![6, 4], 8);
        let push: Vec<E> = (0..(1usize << bus_depth))
            .map(|i| E::new(chain_inputs[i][0], chain_inputs[i][1], 1))
            .collect();
        let mut pull = push.clone();
        pull.reverse();
        let count = alloc::vec![E::ONE; 1usize << bus_depth];

        let proved = prove_case_a_full_execution(
            &bc,
            pub_in,
            &keccak_inputs,
            shape,
            [&push, &pull, &count],
            bus_depth,
            lanes,
            &config,
        );
        assert!(proved.is_ok());
        let Ok((public, proof)) = proved else {
            return;
        };

        let mut trace = LeanVmTrace::counts_only();
        let verified = verify_case_a_full_execution(
            &bc, public, shape, bus_depth, lanes, &config, &proof, &mut trace,
        );
        assert!(verified.is_ok());
        assert_eq!(trace.stats.proof_bytes, proof.len());
    }
}
