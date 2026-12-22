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
    use starkryoshka_circuit_dsl::stage_b::{Counts, SIZE};
    use starkryoshka_field::Fp;
    #[cfg(feature = "test-vectors")]
    use starkryoshka_wrapper_core::ZkVmId;
    #[cfg(feature = "test-vectors")]
    use starkryoshka_wrapper_core::stage_a;
    use starkryoshka_wrapper_core::{WrapMode, stage_b::Policy};

    type Result = std::result::Result<(), Box<dyn std::error::Error>>;

    const CASES: [(WrapMode, &[u8]); 2] = [
        (WrapMode::NonZk, include_bytes!("stage_a_vectors/nonzk.bin")),
        (WrapMode::Zk, include_bytes!("stage_a_vectors/zk.bin")),
    ];

    // Pinned production layouts: cells, rows, S-boxes, products, bits,
    // permutations and occupied 512-slot blocks.
    fn expected(mode: WrapMode) -> (usize, usize, usize, usize, usize, usize, usize) {
        match mode {
            WrapMode::NonZk => (111_785, 105_907, 84_450, 17_928, 2_454, 563, 223),
            WrapMode::Zk => (117_410, 111_170, 88_800, 19_104, 2_262, 592, 256),
        }
    }

    fn summary(c: Counts) -> (usize, usize, usize, usize, usize, usize, usize) {
        (
            c.cells,
            c.rows,
            c.sboxes,
            c.products,
            c.bits,
            c.permutations,
            c.blocks,
        )
    }

    #[test]
    fn circuit() -> Result {
        let input = stage_a_vectors::inputs();
        for (mode, bytes) in CASES {
            let policy = Policy::new(mode);
            let program = policy.program(input)?;
            let counts = program.counts().map_err(|_| "layout")?;
            println!("{mode:?} {counts:?}");
            assert_eq!(summary(counts), expected(mode));
            assert_eq!(counts.blocks, policy.active_blocks());
            let mut trace = program.trace(bytes).map_err(|_| "assignment")?;
            trace.columns().map_err(|_| "unsatisfied")?;
            assert!(counts.cells <= SIZE && counts.rows <= SIZE);
            let end = policy.active_blocks() * 512;
            assert!(trace.witness[end..].iter().all(|v| *v == Fp::ZERO));
            assert!(trace.witness[end - 512..end].iter().any(|v| *v != Fp::ZERO));
            // The unit, the first S-box tile and its partial rounds, then
            // assigned cells sampled across the whole occupied region.
            let tile = trace.permutations().next().ok_or("no permutation")?;
            let sampled: Vec<usize> = (1..end)
                .step_by(1009)
                .filter(|&i| trace.witness[i] != Fp::ZERO)
                .collect();
            for i in [0, tile, tile + 127, tile + 384].into_iter().chain(sampled) {
                trace.witness[i] += Fp::ONE;
                assert!(trace.columns().is_err(), "{mode:?} slot {i}");
                trace.witness[i] -= Fp::ONE;
            }
        }
        Ok(())
    }

    #[test]
    fn reject_inner_mutations() -> Result {
        let input = stage_a_vectors::inputs();
        for (mode, bytes) in CASES {
            let program = Policy::new(mode).program(input)?;
            let n = bytes.len();
            // Witness root, zerocheck rounds, WHIR messages, nonces, leaves,
            // siblings and the final polynomial.
            for i in [7, 31, 40, 400, 2_000, n / 4, n / 2, 3 * n / 4, n - 9, n - 1] {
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
            for i in [0, 3, 4, 7] {
                let mut changed = program;
                changed.public[i] += Fp::ONE;
                assert!(changed.trace(bytes).and_then(|t| t.columns()).is_err());
            }
        }
        Ok(())
    }

    #[cfg(feature = "test-vectors")]
    #[test]
    fn reduced_inner() -> Result {
        let input = stage_a_vectors::inputs();
        for (mode, _) in CASES {
            let inner = stage_a::Policy::test_only(mode);
            let mut program = Policy::new(mode).program(input)?;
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
    fn exercise(fast: bool) -> Result {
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
                    proof.len() / 2,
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
    fn fast() -> Result {
        exercise(true)
    }
    #[cfg(feature = "test-vectors")]
    #[test]
    #[ignore = "production proof of work"]
    fn production() -> Result {
        exercise(false)
    }
}
