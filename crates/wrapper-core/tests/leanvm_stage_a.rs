//! End-to-end Stage A test for compressed algebraic `GF(2^64)`/`GF(2^192)` + Goldilocks Poseidon2
//! `leanVM` Case A traces (`ZkVmId::LeanVm = 3`), plus opt-in replay of a real trace exported from
//! patched upstream `leanEthereum/leanVM@521e2b2`.
#![cfg(feature = "prover")]

use std::error::Error;
use std::time::Instant;

use starkryoshka_adapter_leanvm::{
    field::K,
    parse_upstream_trace,
    poseidon2::{CaseASponge, hash_pair},
    public_inputs,
    trace::LeanVmTrace,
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

fn build_sample_trace() -> Result<(PublicInputs, CompiledLeanVmTrace), Box<dyn Error>> {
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

    let mut trace = LeanVmTrace::full();
    let mut sponge = CaseASponge::new(iv, pub_in, &mut trace);
    let mut acc = sponge.sample(&mut trace);
    for i in 0..1_024u64 {
        let x = sponge.sample(&mut trace);
        let sq = trace.mul_e(x, x);
        let p = trace.mul_e(acc, sq);
        let ek = trace.mul_ek(p, K(i.wrapping_mul(0x9e37_79b9_7f4a_7c15).wrapping_add(3)));
        acc = trace.add_e(acc, ek);
        let _ = hash_pair(
            iv,
            [Fp::from_u64(i), Fp::ONE, Fp::TWO, Fp::from_u64(3)],
            &mut trace,
        );
    }
    trace.stats.proof_bytes = 161_136;

    // Verify wire roundtrip with the `"LVMTR01\0"` upstream trace format.
    let wire = trace.to_bytes();
    let decoded = parse_upstream_trace(&wire)?;
    let compiled = compile_leanvm_trace(&decoded).ok_or("compile_leanvm_trace returned None")?;
    Ok((public, compiled))
}

#[test]
fn leanvm_algebraic_stage_a_e2e_and_tamper_checks() -> TestResult {
    let (public, compiled) = build_sample_trace()?;
    let row_log = compiled.stats.row_log;
    assert_eq!(
        row_log, 16,
        "expected row_log=16 for 1,024 E-mul+E-sq+E*K+E-add algebraic chip (stats={:?})",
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
            "[leanvm stage-a algebraic metrics] perms={} (transcript={}, leaves={}, parents={})",
            stats.permutations(),
            stats.transcript,
            stats.leaves,
            stats.parents
        );
    }

    eprintln!(
        "[leanvm stage-a algebraic fast] row_log={} rows={} lookups=(u16={}, triple5={}) proof={} B prove={:.1} ms verify={:.2} ms",
        row_log,
        compiled.stats.total_rows,
        compiled.stats.u16_lookups,
        compiled.stats.triple5_lookups,
        proof.len(),
        prove_ms,
        verify_ms,
    );

    // Negative tamper checks.
    let mut wrong_id = public;
    wrong_id.zkvm_id = ZkVmId::Zisk;
    assert!(verify(policy, wrong_id, &proof).is_err());

    let mut wrong_pub = public;
    wrong_pub.public_values_hash[31] ^= 1;
    assert!(verify(policy, wrong_pub, &proof).is_err());

    let mut bad_zc = proof.clone();
    bad_zc[80 + 10] ^= 1;
    assert!(verify(policy, public, &bad_zc).is_err());

    let mut bad_pcs = proof.clone();
    let last = bad_pcs.len() - 1;
    bad_pcs[last] ^= 1;
    assert!(verify(policy, public, &bad_pcs).is_err());

    assert!(verify(policy, public, &proof[..proof.len() - 1]).is_err());
    let mut padded = proof;
    padded.push(0);
    assert!(verify(policy, public, &padded).is_err());
    Ok(())
}

#[test]
#[ignore = "compiles a real exported upstream leanVM Case A trace (.context/tmp/leanvm_real_case_a_trace.bin)"]
fn leanvm_real_upstream_trace_algebraic_compile_sizing() -> TestResult {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../.context/tmp/leanvm_real_case_a_trace.bin"
    );
    let raw = std::fs::read(path)?;
    let trace = parse_upstream_trace(&raw)?;
    let t0 = Instant::now();
    let compiled =
        compile_leanvm_trace(&trace).ok_or("real upstream trace failed algebraic chip")?;
    let ms = t0.elapsed().as_secs_f64() * 1e3;
    eprintln!(
        "[REAL upstream leanVM 4xXMSS+1xSPHINCS+1xDA b0=4] ops={:?}\n  -> algebraic chip compiled in {:.1} ms: {:?}",
        trace.stats, ms, compiled.stats
    );
    Ok(())
}

#[test]
fn leanvm_production_schedules_are_whir_valid() -> TestResult {
    for row_log in 16..=19 {
        let sched = Policy::production(row_log).schedule()?;
        sched.validate()?;
        let mut dom = sched.log_degree + sched.log_inv_rate;
        for (&k, &d) in sched.folding_factors.iter().zip(sched.domain_shrink) {
            assert_eq!((dom - u32::from(k)) % 2, 0);
            dom -= u32::from(d);
        }
    }
    Ok(())
}
