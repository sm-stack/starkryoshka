//! Fixed wiring circuit for the v1.4 Poseidon2 leaf. Every cell is a base-field
//! value. A fixed signed fan-out balances all occurrences on one `LogUp` bus.
use proofman_fields::{Poseidon2_16, Poseidon2Constants};
use starkryoshka_adapter_common::ZkVmId;
use starkryoshka_field::{Ef, Fp};
use starkryoshka_rvm::{
    air::Arith,
    proof::late::{Air, N22, Openings, Relation, Schedule},
};

/// PIL2 Poseidon2 `vadcop_final` leaf at `ZisK` 1.4.0-alpha.
#[derive(Clone, Copy)]
pub struct Vadcop;

pub(crate) const PORTS: usize = 24;
// Fixed columns 0..24 are addresses, 24..48 are signed multiplicities,
// 48..54 constants, 54..63 one-hot instruction flags, 63 first row.
pub(crate) const CONST: usize = 54;
pub(crate) const BASE: usize = 55;
pub(crate) const CUBIC: usize = 56;
pub(crate) const SELECT: usize = 57;
pub(crate) const PUBLIC: usize = 58;
pub(crate) const PERM: usize = 59;
pub(crate) const FIRST: usize = 63;

fn combine<A: Arith>(a: &mut A, x: &[A::V]) -> A::V {
    let u = a.constant(Ef([Fp::ZERO, Fp::ONE, Fp::ZERO]));
    let u2 = a.constant(Ef([Fp::ZERO, Fp::ZERO, Fp::ONE]));
    a.dot(&[(x[1], u), (x[2], u2)], x[0])
}

pub(crate) const M4: [[u64; 4]; 4] = [[5, 7, 1, 3], [4, 6, 1, 1], [1, 3, 5, 7], [1, 1, 4, 6]];

fn mix<A: Arith>(a: &mut A, input: [A::V; 16]) -> [A::V; 16] {
    let zero = a.zero();
    let blocks: [_; 16] = core::array::from_fn(|i| {
        a.linear::<4>(
            core::array::from_fn(|j| (Fp::from_u64(M4[i % 4][j]), input[i / 4 * 4 + j])),
            zero,
        )
    });
    let sums: [_; 4] =
        core::array::from_fn(|i| a.sum(&[blocks[i], blocks[i + 4], blocks[i + 8], blocks[i + 12]]));
    core::array::from_fn(|i| a.sum(&[blocks[i], sums[i % 4]]))
}

// Each sealed intermediate is a new committed base cell. Its next use is
// linear, so even with the fixed selector the row degree is at most eight.
pub(crate) fn permutation<A: Arith>(
    a: &mut A,
    part: usize,
    mut s: [A::V; 16],
    mut seal: impl FnMut(&mut A, usize, A::V) -> A::V,
) {
    if part == 0 {
        s = mix(a, s);
    }
    if part == 1 {
        for j in 0..22 {
            let x = a.seventh(s[0], Fp::from_u64(Poseidon2_16::RC[64 + j]));
            s[0] = seal(a, 16 + j, x);
            let sum = a.sum(&s);
            for (v, &d) in s.iter_mut().zip(Poseidon2_16::DIAG) {
                let d = a.base(Fp::from_u64(d));
                *v = a.fma(*v, d, sum);
            }
        }
    }
    let (keys, slots): (usize, &[usize]) = match part {
        0 => (0, &[16, 32, 48, 64]),
        1 => (86, &[38, 64]),
        _ => (118, &[16, 64]),
    };
    for (round, &slot) in slots.iter().enumerate() {
        let powered = core::array::from_fn(|i| {
            a.seventh(s[i], Fp::from_u64(Poseidon2_16::RC[keys + round * 16 + i]))
        });
        let mixed = mix(a, powered);
        s = core::array::from_fn(|i| seal(a, slot + i, mixed[i]));
    }
}

fn check<A: Arith>(a: &mut A, alpha: A::V, acc: &mut A::V, x: A::V, y: A::V) {
    let residual = a.sub(x, y);
    *acc = a.fma(*acc, alpha, residual);
}

fn instruction<A: Arith>(
    a: &mut A,
    op: usize,
    rows: &Openings<A::V>,
    relation: &Relation<A::V>,
) -> A::V {
    let [fixed, main, _, _] = rows;
    let mut acc = a.zero();
    let alpha = relation.alpha;
    match op {
        CONST => {
            for i in 0..6 {
                check(a, alpha, &mut acc, main[i], fixed[48 + i]);
            }
        }
        BASE => {
            for i in (0..PORTS).step_by(4) {
                let value = a.fma(main[i], main[i + 1], main[i + 2]);
                check(a, alpha, &mut acc, value, main[i + 3]);
            }
        }
        CUBIC => {
            for i in [0, 12] {
                let [lhs, rhs, addend, expected] = [0, 3, 6, 9].map(|j| combine(a, &main[i + j..]));
                let value = a.fma(lhs, rhs, addend);
                check(a, alpha, &mut acc, value, expected);
            }
        }
        SELECT => {
            for j in 0..4 {
                let [lo, hi] = [0, 8].map(|k| {
                    let delta = a.sub(main[k + 4 + j], main[k + j]);
                    a.fma(main[16], delta, main[k + j])
                });
                let delta = a.sub(hi, lo);
                let value = a.fma(main[17], delta, lo);
                check(a, alpha, &mut acc, value, main[18 + j]);
            }
        }
        PUBLIC => {
            for (&actual, &expected) in main.iter().zip(&relation.public[5..]) {
                check(a, alpha, &mut acc, actual, expected);
            }
        }
        _ => permutation(
            a,
            op - PERM,
            core::array::from_fn(|i| main[i]),
            |a, i, value| {
                check(a, alpha, &mut acc, value, main[i]);
                main[i]
            },
        ),
    }
    acc
}

impl Air for Vadcop {
    type Shape = &'static [u8];

    fn zkvm_id(&self) -> ZkVmId {
        ZkVmId::Zisk
    }
    fn schedule(&self) -> Schedule {
        N22
    }
    fn shape(&self) -> Self::Shape {
        b"zisk/85d48027/poseidon2/vadcop_final/leaf-u32/v1"
    }

    fn evaluate<A: Arith>(
        &self,
        a: &mut A,
        rows: &Openings<A::V>,
        relation: &Relation<A::V>,
    ) -> A::V {
        let [fixed, main, late, _] = rows;
        let zero = a.zero();
        let mut acc = zero;
        for (op, &flag) in fixed.iter().enumerate().take(PERM + 3).skip(CONST) {
            if !a.absent(flag) {
                let v = instruction(a, op, rows, relation);
                acc = a.fma(flag, v, acc);
            }
        }
        // The fixed table chooses a single sender per address. All other
        // appearances have multiplicity +1. Padding has multiplicity zero.
        let bus = &relation.point.early.bus;
        let before = combine(a, late);
        let start = a.mul(fixed[FIRST], before);
        check(a, relation.alpha, &mut acc, start, zero);
        let mut sum = before;
        for j in 0..PORTS / 2 {
            let i = j * 2;
            let [even, odd] = [i, i + 1].map(|k| {
                a.dot(
                    &[(bus.powers[1], main[k]), (bus.powers[2], fixed[k])],
                    bus.gamma,
                )
            });
            let value = combine(a, &late[3 + 3 * j..]);
            let product = a.mul(even, odd);
            let left = a.mul(product, value);
            let right = a.dot(
                &[(fixed[PORTS + i], odd), (fixed[PORTS + i + 1], even)],
                zero,
            );
            check(a, relation.alpha, &mut acc, left, right);
            sum = a.sum(&[sum, value]);
        }
        let next = combine(a, &late[64..]);
        check(a, relation.alpha, &mut acc, next, sum);
        acc
    }
}

/// The work of the single chain is enough below an aggregate of four.
#[cfg(test)]
#[test]
fn four_children_need_no_more_work() {
    use starkryoshka_rvm::{aggregate::Aggregate4, proof::late::MoreWork};
    assert!(Aggregate4::admits(&Vadcop) && MoreWork::new(Vadcop).is_none());
}
