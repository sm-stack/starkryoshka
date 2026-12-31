use super::*;
use crate::gadgets::{U, U2};
use crate::layout::COLS;
use alloc::{vec, vec::Vec};

const ROWS: usize = 256;
const SMALL: Schedule = WhirParams {
    log_degree: 14,
    log_inv_rate: 8,
    folding_factors: &[4; 2],
    domain_shrink: &[2, 1],
    num_queries: &[4, 3],
    grinding_bits_queries: &[16; 2],
    num_ood_samples: &[1],
    ..N26
};
/// Its shape and its schedule, which are independent of each other.
struct Test([u8; 1], Schedule);

fn pack(generate: impl Fn(usize) -> Ef) -> Vec<Fp> {
    let mut table = vec![Fp::ZERO; COLS * ROWS];
    for i in 0..ROWS {
        for (j, lane) in generate(i).0.into_iter().enumerate() {
            table[j * ROWS + i] = lane;
        }
    }
    table
}
fn initial(p: &Point, main: Ef) -> Ef {
    let lookup = &p.early.bus;
    main * lookup.powers[192] + lookup.gamma + p.w + p.quotient
}
fn next(bus: &Lookup, v: Ef) -> Ef {
    v * bus.powers[192] + bus.gamma
}
impl Air for Test {
    type Shape = [u8; 1];
    fn shape(&self) -> Self::Shape {
        self.0
    }
    fn zkvm_id(&self) -> ZkVmId {
        ZkVmId::LeanVm
    }
    fn schedule(&self) -> Schedule {
        self.1
    }
    fn evaluate<A: Arith>(
        &self,
        a: &mut A,
        [fixed, main, one, two]: &Openings<A::V>,
        relation: &Relation<A::V>,
    ) -> A::V {
        let p = &relation.point;
        let z = p.z;
        let z2 = a.mul(z, z);
        let z3 = a.mul(z2, z);
        let z4 = a.mul(z2, z2);
        let z64 = (0..4).fold(z4, |v, _| a.mul(v, v));
        let unit = a.one();
        let modulus = a.sum(&[z64, z4, z3, z, unit]);
        let expected = a.mul(p.early.rho, modulus);
        let u = a.constant(U);
        let square = a.constant(U2);
        let mut unpack = |row: &[A::V]| a.dot(&[(row[1], u), (row[2], square)], row[0]);
        let first = unpack(one);
        let second = unpack(two);
        let lookup = &p.early.bus;
        let offset = a.sum(&[lookup.gamma, p.w, p.quotient]);
        let lhs = a.fma(main[0], lookup.powers[192], offset);
        let rhs = a.fma(first, relation.bus.powers[192], relation.bus.gamma);
        [
            a.sub(main[0], fixed[0]),
            a.sub(main[COLS], fixed[COLS]),
            a.sub(p.quotient, expected),
            a.sub(first, lhs),
            a.sub(second, rhs),
        ]
        .into_iter()
        .rev()
        .fold(a.zero(), |acc, x| a.fma(acc, relation.alpha, x))
    }
}
impl Prover for Test {
    fn base(&self) -> Result<BaseTables> {
        let table = pack(|i| Ef::from_u64(i as u64));
        Ok(BaseTables {
            columns: [table.clone().into(), table.into()],
            rows: ROWS,
        })
    }
    fn quotient(&self, early: &Early) -> Result<[Ef; QUOTIENT]> {
        let mut q = [Ef::ZERO; QUOTIENT];
        q[0] = early.rho;
        Ok(q)
    }
    fn first(&self, _: &BaseTables, point: &Point) -> Result<Vec<Fp>> {
        Ok(pack(|i| initial(point, Ef::from_u64(i as u64))))
    }
    fn second(&self, _: &BaseTables, _: &Point, first: &[Fp], bus: &Lookup) -> Result<Vec<Fp>> {
        Ok(pack(|i| {
            next(bus, Ef(core::array::from_fn(|k| first[ROWS * k + i])))
        }))
    }
}
fn fixture(air: &Test) -> Result<(Key, PublicInputs)> {
    let key = Key {
        bytecode: [Fp::ONE; 4],
        iv: [7; 32],
        fixed: fixed_commitment(air, &air.base()?.columns[0])?,
    };
    let public = PublicInputs {
        zkvm_id: ZkVmId::LeanVm,
        program_vkey: key.vk(air)?,
        public_values_hash: [5; 32],
    };
    Ok((key, public))
}
#[test]
fn worker_counts_and_tree_reuse_preserve_four_table_proof() -> Result<()> {
    let air = Test([23], SMALL);
    let (key, public) = fixture(&air)?;
    let [fixed, _] = air.base()?.columns;
    let handle = FixedCommitment::new(&air, fixed)?;
    assert_eq!(handle.commitment(), key.fixed);
    let make = |workers, keep, shared| {
        rayon::ThreadPoolBuilder::new()
            .num_threads(workers)
            .build()
            .map_err(|_| RvmError::Transcript)?
            .install(|| {
                prover::run(
                    &air,
                    &key,
                    public,
                    (&air, None),
                    keep,
                    shared,
                    |t, early| {
                        let q = air.quotient(early)?;
                        Ok((bind_quotient(t, &q)?, q))
                    },
                )
            })
    };
    let proof = make(1, false, None)?;
    assert_eq!(proof, make(4, false, None)?);
    assert_eq!(proof, make(4, true, None)?);
    assert_eq!(proof, make(1, false, Some(&handle))?);
    assert_eq!(proof, make(8, true, Some(&handle))?);
    assert_eq!(proof, prove_with_fixed(&air, &key, public, &air, &handle)?);
    assert_eq!(
        proof,
        prove_prepared(&air, &key, public, &air, Some(&handle), air.prepare()?)?
    );
    assert_eq!(
        prove_prepared(
            &air,
            &key,
            public,
            &air,
            Some(&handle),
            (air.base()?, Some(Vec::new()))
        ),
        Err(RvmError::Statement)
    );
    verify(&air, &key, public, &proof)
}

#[test]
fn reuse_checks_schedule_every_coefficient_and_both_key_fields() -> Result<()> {
    let air = Test([23], SMALL);
    let (key, public) = fixture(&air)?;
    let [fixed, _] = air.base()?.columns;
    let handle = FixedCommitment::new(&air, fixed)?;
    let mut root = key.fixed.0;
    root[1] += Fp::ONE;
    for fixed in [(root, key.fixed.1), (key.fixed.0, key.fixed.1 + Fp::ONE)] {
        let key = Key { fixed, ..key };
        let public = PublicInputs {
            program_vkey: key.vk(&air)?,
            ..public
        };
        assert_eq!(
            prove_with_fixed(&air, &key, public, &air, &handle),
            Err(RvmError::Statement)
        );
    }
    let mut changed = pack(|i| Ef::from_u64(i as u64));
    changed[COLS * ROWS - 1] += Fp::ONE;
    let other = FixedCommitment::new(&air, changed)?;
    let key = Key {
        fixed: other.commitment(),
        ..key
    };
    let public = PublicInputs {
        program_vkey: key.vk(&air)?,
        ..public
    };
    assert_eq!(
        prove_with_fixed(&air, &key, public, &air, &other),
        Err(RvmError::Statement)
    );

    let key = Key {
        fixed: handle.commitment(),
        ..key
    };
    // The same shape at another size, and the same tables at another rate.
    let other_rate = WhirParams {
        log_inv_rate: 6,
        ..SMALL
    };
    for schedule in [N26, other_rate] {
        let different_schedule = Test(air.0, schedule);
        let public = PublicInputs {
            program_vkey: key.vk(&different_schedule)?,
            ..public
        };
        assert_eq!(
            prove_with_fixed(&different_schedule, &key, public, &air, &handle),
            Err(RvmError::Statement)
        );
    }
    Ok(())
}

/// Two relations that differ only in the work per round share a registration,
/// whichever of them made it. The proof is the same as without a registration,
/// and it does not verify under the other relation.
#[test]
fn a_registration_serves_more_and_less_work() -> Result<()> {
    let weak = Test([23], SMALL);
    let more_work = WhirParams {
        grinding_bits_queries: &[17, 16],
        ..SMALL
    };
    let strong = Test(weak.0, more_work);
    assert_eq!(weak.shape(), strong.shape());
    for (registered, used) in [(&weak, &strong), (&strong, &weak)] {
        let [fixed, _] = registered.base()?.columns;
        let handle = FixedCommitment::new(registered, fixed)?;
        let (key, public) = fixture(used)?;
        assert_eq!(handle.commitment(), key.fixed);
        let proof = prove_with_fixed(used, &key, public, used, &handle)?;
        assert_eq!(proof, prove(used, &key, public, used)?);
        verify(used, &key, public, &proof)?;

        let (other_key, other) = fixture(registered)?;
        assert_eq!(other_key.fixed, key.fixed);
        assert_ne!(other.program_vkey, public.program_vkey);
        assert!(verify(registered, &other_key, other, &proof).is_err());
    }
    Ok(())
}

#[test]
fn four_tables_bind_key_shape_and_late_values() -> Result<()> {
    let air = Test([23], SMALL);
    let (key, public) = fixture(&air)?;
    let mut proof = prove(&air, &key, public, &air)?;
    verify(&air, &key, public, &proof)?;
    let other = Test([22], SMALL);
    for (relation, key) in [
        (
            &air,
            Key {
                bytecode: [Fp::TWO; 4],
                ..key
            },
        ),
        (&air, Key { iv: [6; 32], ..key }),
        (
            &air,
            Key {
                fixed: (key.fixed.0, Fp::ONE),
                ..key
            },
        ),
        (&other, key),
    ] {
        assert_eq!(
            verify(relation, &key, public, &proof),
            Err(RvmError::Statement)
        );
        let changed = PublicInputs {
            program_vkey: key.vk(relation)?,
            ..public
        };
        assert!(verify(relation, &key, changed, &proof).is_err());
    }
    let wrong = PublicInputs {
        public_values_hash: [6; 32],
        ..public
    };
    assert!(verify(&air, &key, wrong, &proof).is_err());
    let roots = 40 + QUOTIENT * 24;
    let split = roots + 80 + (8 * DEGREE + 4 * MAIN_OPENINGS) * 24;
    for index in [
        7,
        63,
        roots + 7,
        roots + 47,
        split,
        split + 27,
        proof.len() - 1,
    ] {
        proof[index] ^= 1;
        assert!(verify(&air, &key, public, &proof).is_err());
        proof[index] ^= 1;
    }
    proof.push(0);
    assert!(verify(&air, &key, public, &proof).is_err());
    Ok(())
}

#[test]
fn point_before_quotient_is_rejected() -> Result<()> {
    let air = Test([23], SMALL);
    let (key, public) = fixture(&air)?;
    // Under reversed timing Q_m = rho + x - z satisfies the sampled
    // equality. The rest of this proof, including both openings, is genuine.
    let bad = prover::run(&air, &key, public, (&air, None), false, None, |t, early| {
        let point = challenges(t, b"point")?;
        let mut q = air.quotient(early)?;
        q[0] -= point[0];
        q[1] = Ef::ONE;
        assert_ne!(point, bind_quotient(t, &q)?);
        Ok((point, q))
    })?;
    assert_eq!(verify(&air, &key, public, &bad), Err(RvmError::Relation));
    Ok(())
}

#[test]
fn absorption_order_changes_challenges() -> Result<()> {
    let air = Test([23], SMALL);
    let (key, public) = fixture(&air)?;
    let mut a = begin(&air, &key, public)?;
    let mut b = a.clone();
    let q = air.quotient(&main_coins(&mut a, key.fixed)?)?;
    let normal = bind_quotient(&mut a, &q)?;
    bind_quotient(&mut b, &q)?;
    main_coins(&mut b, key.fixed)?;
    let reversed = challenges(&mut b, b"point")?;
    assert_ne!(normal, reversed);
    assert_ne!(a.state(), b.state());
    Ok(())
}

#[test]
fn bridge_table_draws_match_native_zero_padding() -> Result<()> {
    use crate::{
        circuit::Circuit,
        recursion::{ProofReader, late},
    };
    let mut native =
        StageATranscript::new([super::super::TRANSCRIPT_TAG, Fp::ZERO, Fp::ZERO, Fp::ZERO]);
    let mut circuit = Circuit::new([Fp::ZERO; 9]);
    // Start with nonzero lanes, then carry the same capacity through all
    // three tags. Cross the rate boundary to check the next squeeze too.
    let prefix = [Ef([Fp::MINUS_ONE; 3]); 4];
    native.absorb_fields(b"", 0, &prefix)?;
    circuit.absorb(&prefix);
    for tag in [1, 3, 4] {
        let root = [Fp::ONE, Fp::TWO, Fp::MINUS_ONE, Fp::from_u64(97 + tag)];
        let first = Fp::from_u64(41 * tag);
        let mut bytes = encode(root).to_vec();
        bytes.extend(first.to_be_bytes());
        table(&mut native, tag, (root, first));
        late::table(&mut circuit, &mut ProofReader::new(&bytes), tag);
        let block = circuit.blocks.last().ok_or(RvmError::Transcript)?;
        assert_eq!(&block[9..12], &[Fp::from_u64(tag), Fp::ZERO, Fp::ZERO]);
        for expected in challenges::<8>(&mut native, b"table")? {
            let cell = circuit.draw();
            assert_eq!(circuit.get(cell), expected, "tag {tag}");
        }
    }
    Ok(())
}

#[test]
fn bridge_checks_both_openings() -> Result<()> {
    use crate::{
        air::{Relation as Machine, lift},
        recursion::late::bridge,
        witness::{auxiliary, violations},
    };
    let air = Test([23], SMALL);
    let (key, public) = fixture(&air)?;
    let proof = prove(&air, &key, public, &air)?;
    let (outer, circuit) = bridge(&air, &key, public, Some(&proof))?;
    let (_, blank) = bridge(&air, &key, public, None)?;
    let layout = circuit.required_layout(14);
    let finished = circuit.finish(14).ok_or(RvmError::Statement)?;
    assert_eq!(layout, finished.layout);
    let blank = blank.finish(14).ok_or(RvmError::Statement)?;
    assert_eq!(finished.program_digest(), blank.program_digest());
    let trace = finished.trace();
    let statement = super::super::public_words(outer).map(Ef::from_base);
    let relation = Machine::new(
        &mut Native,
        &layout,
        lift(trace.program),
        &statement,
        [Ef::from_u64(67), Ef::from_u64(97)],
        Ef::from_u64(123),
        |_, v| v.inv(),
    )
    .ok_or(RvmError::Relation)?;
    let aux = auxiliary(&trace, &relation).ok_or(RvmError::Relation)?;
    assert_eq!(violations(&trace, &aux, &relation), Vec::<usize>::new());
    Ok(())
}

// Baseline of the production verifier, before replacing the test relation
// by the arithmetic, routing, Poseidon2 and Keccak constraints.
#[test]
fn n26_bridge_footprint() -> Result<()> {
    extern crate std;
    use crate::{
        Policy,
        layout::{MAX_CELLS, PORTS},
        recursion::{complete, late::bridge},
    };
    let air = Test([26], N26);
    let key = Key {
        bytecode: [Fp::ONE; 4],
        iv: [7; 32],
        fixed: ([Fp::TWO; 4], Fp::ZERO),
    };
    let public = PublicInputs {
        zkvm_id: ZkVmId::LeanVm,
        program_vkey: key.vk(&air)?,
        public_values_hash: [0; 32],
    };
    assert_eq!(air.schedule().log_degree, 26);
    let (_, circuit) = bridge(&air, &key, public, None)?;
    let policy = Policy::BRIDGE_N22;
    let layout = circuit.required_layout(policy.row_log());
    std::println!(
        "n26 verifier and test relation {layout:?}, rows {} of {}, memory {} of {MAX_CELLS}",
        layout.used_rows(),
        layout.rows(),
        layout.memory * PORTS
    );
    assert_eq!(complete(policy, circuit)?.layout, layout);
    Ok(())
}
