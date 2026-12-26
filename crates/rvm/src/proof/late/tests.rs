use super::*;
use crate::layout::COLS;
use alloc::{vec, vec::Vec};
use starkryoshka_circuit_dsl::stage_b::air::{U, U2};

const ROWS: usize = 256;
struct Test([u8; 1]);

fn unpack(row: &[Ef]) -> Ef {
    row[0] + row[1] * U + row[2] * U2
}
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
    fn small_test(&self) -> bool {
        true
    }
    fn evaluate(&self, [fixed, main, one, two]: &Openings, relation: &Relation) -> Ef {
        let p = &relation.point;
        let z = p.z;
        let m = z.pow(64) + z.pow(4) + z.pow(3) + z + Ef::ONE;
        let first = unpack(one);
        let second = unpack(two);
        horner(
            &[
                main[0] - fixed[0],
                main[COLS] - fixed[COLS],
                p.quotient - p.early.rho * m,
                first - initial(p, main[0]),
                second - next(&relation.bus, first),
            ],
            relation.alpha,
        )
    }
}
impl Prover for Test {
    fn base(&self) -> Result<[Vec<Fp>; 2]> {
        let table = pack(|i| Ef::from_u64(i as u64));
        Ok([table.clone(), table])
    }
    fn quotient(&self, early: &Early) -> Result<[Ef; QUOTIENT]> {
        let mut q = [Ef::ZERO; QUOTIENT];
        q[0] = early.rho;
        Ok(q)
    }
    fn first(&self, point: &Point) -> Result<Vec<Fp>> {
        Ok(pack(|i| initial(point, Ef::from_u64(i as u64))))
    }
    fn second(&self, _: &Point, first: &[Fp], bus: &Lookup) -> Result<Vec<Fp>> {
        Ok(pack(|i| {
            next(bus, Ef(core::array::from_fn(|k| first[ROWS * k + i])))
        }))
    }
}
fn fixture(air: &Test) -> Result<(Key, PublicInputs)> {
    let key = Key {
        bytecode: [Fp::ONE; 4],
        iv: [7; 32],
        fixed: fixed_commitment(air, &air.base()?[0])?,
    };
    let public = PublicInputs {
        zkvm_id: ZkVmId::LeanVm,
        program_vkey: key.vk(air)?,
        public_values_hash: [5; 32],
    };
    Ok((key, public))
}
#[test]
fn four_tables_bind_key_shape_and_late_values() -> Result<()> {
    let air = Test([23]);
    let (key, public) = fixture(&air)?;
    let mut proof = prove(&air, &key, public, &air)?;
    verify(&air, &key, public, &proof)?;
    let other = Test([22]);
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
    let air = Test([23]);
    let (key, public) = fixture(&air)?;
    // Under reversed timing Q_m = rho + x - z satisfies the sampled
    // equality. The rest of this proof, including both openings, is genuine.
    let bad = prover::run(&air, &key, public, &air, |t, early| {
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
    let air = Test([23]);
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
