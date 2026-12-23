//! End-to-end Phase 2A Stage A test:
//! real `leanVM` Case A proof -> `verify_case_a_core` (`LeanVmTrace`) ->
//! Goldilocks³ Plonkish AIR-LogUp compilation -> Stage A WHIR `prove` ->
//! `#![no_std]` Stage A WHIR `verify` + negative tamper tests.
#![cfg(feature = "prover")]

use std::error::Error;
use std::time::Instant;

use starkryoshka_adapter_leanvm::{
    field::{E, K},
    prove_case_a_core, public_inputs,
    trace::LeanVmTrace,
    verify_case_a_core,
    whir::test_config,
};
use starkryoshka_circuit_dsl::leanvm::binary_chip::prover::{
    CompiledLeanVmTrace, compile_leanvm_trace,
};
use starkryoshka_field::Fp;
use starkryoshka_wrapper_core::{
    PublicInputs, ZkVmId,
    leanvm::{Policy, prove, verify},
};

type TestResult = Result<(), Box<dyn Error>>;

fn build_sample_leanvm_instance(
    queries: Vec<usize>,
) -> Result<(PublicInputs, CompiledLeanVmTrace), Box<dyn Error>> {
    let iv = [
        Fp::from_u64(0x101),
        Fp::from_u64(0x202),
        Fp::from_u64(0x303),
        Fp::from_u64(0x404),
    ];
    let pub_in = [
        Fp::from_u64(0x505),
        Fp::from_u64(0x606),
        Fp::from_u64(0x707),
        Fp::from_u64(0x808),
    ];
    let public = public_inputs(iv, pub_in);

    let log_n = 12;
    let bus_depth = 3;
    let lanes = 64;
    let config = test_config(log_n, 2, queries, 8);

    let poly: Vec<K> = (0..1usize << log_n)
        .map(|i| K((i as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 1))
        .collect();
    let push: Vec<E> = (0..1usize << bus_depth)
        .map(|i| E::new(i as u64 + 3, i as u64 * 7 + 1, 9))
        .collect();
    let mut pull = push.clone();
    pull.reverse();
    let count = vec![E::ONE; 1usize << bus_depth];

    let inner_proof = prove_case_a_core(
        public,
        &poly,
        [&push, &pull, &count],
        log_n,
        bus_depth,
        lanes,
        &config,
    )
    .map_err(|e| format!("Case A inner leanVM proof failed: {e}"))?;

    let mut trace = LeanVmTrace::full();
    verify_case_a_core(
        public,
        log_n,
        bus_depth,
        lanes,
        &config,
        &inner_proof,
        &mut trace,
    )
    .map_err(|e| format!("Case A inner leanVM verification failed: {e}"))?;

    let compiled = compile_leanvm_trace(&trace).ok_or("compile_leanvm_trace returned None")?;
    Ok((public, compiled))
}

#[test]
fn leanvm_case_a_stage_a_e2e_and_tamper_checks() -> TestResult {
    let (public, compiled) = build_sample_leanvm_instance(vec![2, 2])?;
    let row_log = compiled.stats.row_log;
    assert_eq!(
        row_log, 16,
        "expected row_log=16 for CI test (stats={:?})",
        compiled.stats
    );

    let policy = Policy::test_only(row_log);

    let t0 = Instant::now();
    let proof = prove(policy, public, &compiled)?;
    let prove_ms = t0.elapsed().as_secs_f64() * 1e3;

    let t1 = Instant::now();
    verify(policy, public, &proof)?;
    let verify_ms = t1.elapsed().as_secs_f64() * 1e3;

    #[cfg(feature = "metrics")]
    {
        let stats = starkryoshka_wrapper_core::leanvm::verify_with_stats(policy, public, &proof)?;
        eprintln!(
            "[leanvm stage-a fast metrics] perms={} (transcript={}, leaves={}, parents={})",
            stats.permutations(),
            stats.transcript,
            stats.leaves,
            stats.parents
        );
    }

    eprintln!(
        "[leanvm stage-a fast] row_log={} rows={} lookups=(xor={}, clmul={}) proof={} B prove={:.1} ms verify={:.2} ms",
        row_log,
        compiled.stats.total_rows,
        compiled.stats.xor_lookups,
        compiled.stats.clmul_lookups,
        proof.len(),
        prove_ms,
        verify_ms,
    );

    // Tamper 1: wrong ZkVmId rejected.
    let mut wrong_id = public;
    wrong_id.zkvm_id = ZkVmId::Zisk;
    assert!(verify(policy, wrong_id, &proof).is_err());

    // Tamper 2: mutated public_values_hash rejected.
    let mut wrong_pub = public;
    wrong_pub.public_values_hash[31] ^= 1;
    assert!(verify(policy, wrong_pub, &proof).is_err());

    // Tamper 3: flipped byte in Zerocheck messages rejected.
    let mut bad_zc = proof.clone();
    bad_zc[80 + 10] ^= 1;
    assert!(verify(policy, public, &bad_zc).is_err());

    // Tamper 4: flipped byte in WHIR proof rejected.
    let mut bad_pcs = proof.clone();
    let last = bad_pcs.len() - 1;
    bad_pcs[last] ^= 1;
    assert!(verify(policy, public, &bad_pcs).is_err());

    // Tamper 5: truncated or padded proof rejected.
    assert!(verify(policy, public, &proof[..proof.len() - 1]).is_err());
    let mut padded = proof;
    padded.push(0);
    assert!(verify(policy, public, &padded).is_err());
    Ok(())
}

#[test]
#[ignore = "production 128-bit JBR benchmark (run with --release -- --ignored --nocapture)"]
fn leanvm_stage_a_production_128bit_bench() -> TestResult {
    let (public, compiled) = build_sample_leanvm_instance(vec![2, 2])?;
    let policy = Policy::production(compiled.stats.row_log);

    let t0 = Instant::now();
    let proof = prove(policy, public, &compiled)?;
    let prove_s = t0.elapsed().as_secs_f64();

    let t1 = Instant::now();
    verify(policy, public, &proof)?;
    let verify_ms = t1.elapsed().as_secs_f64() * 1e3;

    #[cfg(feature = "metrics")]
    {
        let stats = starkryoshka_wrapper_core::leanvm::verify_with_stats(policy, public, &proof)?;
        eprintln!(
            "[leanvm stage-a fast metrics] perms={} (transcript={}, leaves={}, parents={})",
            stats.permutations(),
            stats.transcript,
            stats.leaves,
            stats.parents
        );
    }

    eprintln!(
        "[leanvm stage-a prod 128b] row_log={} proof={} B prove={:.2} s verify={:.2} ms",
        compiled.stats.row_log,
        proof.len(),
        prove_s,
        verify_ms,
    );
    Ok(())
}

#[test]
fn leanvm_production_schedules_are_whir_valid() -> TestResult {
    for row_log in 16..=19 {
        let sched = Policy::production(row_log).schedule()?;
        sched.validate()?;
        // Verify even 4-ary heights directly.
        let mut dom = sched.log_degree + sched.log_inv_rate;
        for (&k, &d) in sched.folding_factors.iter().zip(sched.domain_shrink) {
            assert_eq!((dom - u32::from(k)) % 2, 0);
            dom -= u32::from(d);
        }
    }
    Ok(())
}
