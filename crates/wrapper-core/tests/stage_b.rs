//! Native trace conformance and end-to-end Stage B proofs.
#[allow(dead_code)]
mod stage_a_vectors;
mod stage_b_vectors;

#[test]
fn production_replay() -> Result<(), Box<dyn std::error::Error>> {
    stage_b_vectors::replay(stage_a_vectors::inputs())
}

#[cfg(feature = "prover")]
mod prover {
    use super::stage_a_vectors;
    use starkryoshka_circuit_dsl::stage_b::{Invalid, SIZE};
    use starkryoshka_field::Fp;
    #[cfg(feature = "test-vectors")]
    use starkryoshka_wrapper_core::ZkVmId;
    #[cfg(any(feature = "metrics", feature = "test-vectors"))]
    use starkryoshka_wrapper_core::stage_a;
    use starkryoshka_wrapper_core::{WrapMode, stage_b::Policy};

    const CASES: [(WrapMode, &[u8]); 2] = [
        (WrapMode::NonZk, include_bytes!("stage_a_vectors/nonzk.bin")),
        (WrapMode::Zk, include_bytes!("stage_a_vectors/zk.bin")),
    ];

    #[test]
    fn circuit() -> Result<(), Invalid> {
        let input = stage_a_vectors::inputs();
        for (mode, bytes) in CASES {
            let policy = Policy::new(mode);
            let program = policy.program(input);
            #[cfg(feature = "metrics")]
            println!(
                "{mode:?} {:?}",
                stage_a::Policy::new(mode).verify_with_stats(input, bytes)
            );
            let mut trace = program.trace(bytes)?;
            println!("{mode:?} {:?}", trace.counts);
            trace.columns()?;
            assert!(trace.counts.cells <= SIZE && trace.counts.rows <= SIZE);
            let end = policy.active_blocks() * 512;
            assert!(trace.witness[end..].iter().all(|v| *v == Fp::ZERO));
            assert!(trace.witness[end - 512..end].iter().any(|v| *v != Fp::ZERO));
            let c = trace.counts;
            let expected = match mode {
                WrapMode::NonZk => (101_618, 98_146, 708 * 121, 10_162, 1415),
                WrapMode::Zk => (112_740, 109_060, 769 * 121, 13_658, 1415),
            };
            assert_eq!((c.cells, c.rows, c.fifth, c.products, c.bits), expected);
            assert!(c.fifth > SIZE / 2);
            // Slot 0 is the unit, 1..=2 are root limbs and 128 * 224 starts the first S-box tile.
            for i in [0, 1, 128 * 224, 3072, 6528, 11264, 11264 + 224, 11264 + 352] {
                trace.witness[i] += Fp::ONE;
                assert!(trace.columns().is_err());
                trace.witness[i] -= Fp::ONE;
            }
        }
        Ok(())
    }

    #[test]
    fn reject_inner_mutations() {
        let input = stage_a_vectors::inputs();
        for (mode, bytes) in CASES {
            let policy = Policy::new(mode);
            let program = policy.program(input);
            let private = mode == WrapMode::Zk;
            let lookup = 48 + if private { 1584 } else { 1536 };
            let pcs = lookup + if private { 7488 } else { 6912 };
            let folds = usize::from(program.params.folding_factors[0]);
            let nonce = pcs + 48 * folds + 72;
            let leaf = nonce + 8;
            let sibling = leaf + 24 * (1 << folds) * usize::from(program.params.num_queries[0]);
            // Root, gate round, lookup layer, fold message, OOD answer, work,
            // query payload, compact sibling, and terminal sumcheck response.
            for i in [
                23,
                71 + 24 * usize::from(private),
                lookup + 215,
                pcs + 23,
                nonce - 1,
                nonce + 7,
                leaf + 23,
                sibling + 23,
                bytes.len() - 1,
            ] {
                let mut bad = bytes.to_vec();
                bad[i] ^= 1;
                assert!(
                    program.trace(&bad).and_then(|t| t.columns()).is_err(),
                    "accepted {mode:?} at {i}"
                );
            }
            let mut extra = bytes.to_vec();
            extra.push(0);
            assert!(program.trace(&extra).is_err());
            assert!(program.trace(&bytes[1..]).is_err());
            for i in [0, 32, 64] {
                let mut changed = program;
                changed.public[i] ^= 1;
                assert!(changed.trace(bytes).and_then(|t| t.columns()).is_err());
            }
        }
    }

    #[cfg(feature = "test-vectors")]
    #[test]
    fn reduced_inner() -> Result<(), Box<dyn std::error::Error>> {
        let input = stage_a_vectors::inputs();
        for (mode, _) in CASES {
            let inner = stage_a::Policy::test_only(mode);
            let mut program = Policy::new(mode).program(input);
            program.params = inner.schedule();
            program.fast = true;
            let bytes = inner.prove(input)?;
            let trace = program
                .trace(&bytes)
                .map_err(|_| "invalid fast assignment")?;
            trace.columns().map_err(|_| "unsatisfied fast circuit")?;
        }
        Ok(())
    }

    #[cfg(feature = "test-vectors")]
    fn exercise(fast: bool) -> Result<(), Box<dyn std::error::Error>> {
        let input = stage_a_vectors::inputs();
        for (mode, bytes) in CASES {
            let p = if fast {
                Policy::test_only(mode)
            } else {
                Policy::new(mode)
            };
            let now = std::time::Instant::now();
            let mut proof = p.prove(input, bytes)?;
            println!(
                "Stage B fast={fast} {mode:?} {} bytes {:?}",
                proof.len(),
                now.elapsed()
            );
            p.verify(input, &proof)?;
            if let Some(dir) = std::env::var_os("STAGE_B_OUTPUT") {
                std::fs::write(
                    std::path::Path::new(&dir).join(format!("stage-b-{fast}-{mode:?}.bin")),
                    &proof,
                )?;
            }
            if fast {
                assert!(Policy::new(mode).verify(input, &proof).is_err());
                let mut changed = input;
                changed.zkvm_id = ZkVmId::Sp1;
                assert!(p.verify(changed, &proof).is_err());
                for i in [
                    31,
                    55,
                    32 + starkryoshka_wrapper_core::stage_b::ZERO_BYTES - 1,
                    proof.len() - 1,
                ] {
                    proof[i] ^= 1;
                    assert!(p.verify(input, &proof).is_err());
                    proof[i] ^= 1;
                }
                proof.push(0);
                assert!(p.verify(input, &proof).is_err());
            }
        }
        Ok(())
    }

    #[cfg(feature = "test-vectors")]
    #[test]
    fn fast() -> Result<(), Box<dyn std::error::Error>> {
        exercise(true)
    }
    #[cfg(feature = "test-vectors")]
    #[test]
    #[ignore = "production proof of work"]
    fn production() -> Result<(), Box<dyn std::error::Error>> {
        exercise(false)
    }
}
