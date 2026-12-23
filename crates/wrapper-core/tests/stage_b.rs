//! Narrow AIR conformance and end-to-end Stage B proofs.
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
    use starkryoshka_circuit_dsl::stage_b::{
        air::{Consts, evaluate},
        claims::{self, Pattern, Sink},
        layout::{COLS, NEXT, ROWS, SHIFT, Shape, sel, slot},
        select,
    };
    use starkryoshka_field::{Ef, Fp};
    use starkryoshka_wrapper_core::{PublicInputs, WrapMode, stage_b::Policy};

    type Result = std::result::Result<(), Box<dyn std::error::Error>>;

    const CASES: [(WrapMode, &[u8]); 2] = [
        (WrapMode::NonZk, include_bytes!("stage_a_vectors/nonzk.bin")),
        (WrapMode::Zk, include_bytes!("stage_a_vectors/zk.bin")),
    ];

    // Row-by-row constraint values with unit weights on one selector.
    fn failures(shape: &Shape, table: &[Fp], consts: &Consts) -> Vec<usize> {
        let at = |row: usize, col: usize| {
            if row < ROWS {
                Ef::from_base(table[slot(row, col)])
            } else {
                Ef::ZERO
            }
        };
        let aps = shape.selectors();
        let mut bad = Vec::new();
        for row in 0..ROWS {
            let cur: [Ef; COLS] = core::array::from_fn(|c| at(row, c));
            let next: [Ef; NEXT.len()] = core::array::from_fn(|i| at(row + 1, NEXT[i]));
            let shift: [Ef; SHIFT.len()] = core::array::from_fn(|i| at(row + 3, SHIFT[i]));
            let s: [Ef; sel::COUNT] =
                core::array::from_fn(|k| Ef::from_u64(u64::from(select::contains(aps[k], row))));
            // Two independent batching coins catch cancellations.
            for alpha in [Ef::from_u64(3), Ef([Fp::ONE, Fp::TWO, Fp::from_u64(5)])] {
                if evaluate(&cur, &next, &shift, &s, consts, alpha) != Ef::ZERO {
                    bad.push(row);
                    break;
                }
            }
        }
        bad
    }

    struct Check<'a> {
        table: &'a [Fp],
        sum: Ef,
        index: usize,
        bad: Vec<usize>,
    }
    impl Sink for Check<'_> {
        fn term(&mut self, row: usize, pattern: Pattern, coef: Ef) {
            pattern.each(|col, w| {
                self.sum += coef * w * Ef::from_base(self.table[slot(row, col)]);
            });
        }
        fn value(&mut self, v: Ef) {
            self.sum -= v;
        }
        fn end(&mut self) {
            if self.sum != Ef::ZERO {
                self.bad.push(self.index);
            }
            self.sum = Ef::ZERO;
            self.index += 1;
        }
    }

    fn check(policy: Policy, input: PublicInputs, bytes: &[u8]) -> Result {
        let (shape, st, w) = policy.witness(input, bytes)?;
        println!("{shape:?} rows {}", shape.rows());
        let consts = Consts::new(&shape, w.publics.coins, w.publics.roots);
        let bad = failures(&shape, &w.table, &consts);
        assert!(
            bad.is_empty(),
            "unsatisfied rows {:?}",
            &bad[..bad.len().min(20)]
        );
        let mut c = Check {
            table: &w.table,
            sum: Ef::ZERO,
            index: 0,
            bad: Vec::new(),
        };
        claims::emit(&shape, &st, &w.publics, Ef::ONE, Ef::from_u64(7), &mut c);
        assert!(c.bad.is_empty(), "false claims {:?} of {}", c.bad, c.index);
        println!("{} claims", c.index);
        Ok(())
    }

    #[test]
    fn circuit() -> Result {
        let input = stage_a_vectors::inputs();
        for (mode, bytes) in CASES {
            check(Policy::new(mode), input, bytes)?;
        }
        Ok(())
    }

    #[cfg(feature = "test-vectors")]
    #[test]
    fn reduced_circuit() -> Result {
        let input = stage_a_vectors::inputs();
        for (mode, _) in CASES {
            let policy = Policy::test_only(mode);
            let bytes = policy.inner().prove(input)?;
            check(policy, input, &bytes)?;
        }
        Ok(())
    }

    #[cfg(feature = "test-vectors")]
    fn exercise(fast: bool) -> Result {
        let input = stage_a_vectors::inputs();
        for (mode, production) in CASES {
            let p = if fast {
                Policy::test_only(mode)
            } else {
                Policy::new(mode)
            };
            let inner = if fast {
                p.inner().prove(input)?
            } else {
                production.to_vec()
            };
            let now = std::time::Instant::now();
            let mut proof = p.prove(input, &inner)?;
            println!(
                "Stage B fast={fast} {mode:?} {} bytes {:?}",
                proof.len(),
                now.elapsed()
            );
            let now = std::time::Instant::now();
            p.verify(input, &proof)?;
            println!("verified in {:?}", now.elapsed());
            if let Some(dir) = std::env::var_os("STAGE_B_OUTPUT") {
                std::fs::write(
                    std::path::Path::new(&dir).join(format!("stage-b-{fast}-{mode:?}.bin")),
                    &proof,
                )?;
            }
            let mut changed = input;
            changed.program_vkey[31] ^= 1;
            assert!(p.verify(changed, &proof).is_err());
            for i in [31, 40, 32 + 24 * 30, proof.len() / 2, proof.len() - 1] {
                proof[i] ^= 1;
                assert!(p.verify(input, &proof).is_err(), "accepted {i}");
                proof[i] ^= 1;
            }
            proof.push(0);
            assert!(p.verify(input, &proof).is_err());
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
