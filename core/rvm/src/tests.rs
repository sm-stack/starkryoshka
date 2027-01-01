//! End-to-end tests and cheating provers.
//!
//! The batched constraint is a polynomial in `alpha`, so its coefficients are
//! the single constraints. Every one of them must be the only violated
//! constraint of some forged trace. A forgery repairs all other cells.

#![allow(
    clippy::many_single_char_names,
    clippy::needless_range_loop,
    clippy::too_many_lines,
    reason = "protocol notation and one list of forgeries"
)]

extern crate std;

use crate::gadgets::U;
use alloc::{collections::BTreeMap, collections::BTreeSet, vec, vec::Vec};
use rayon::prelude::*;
use starkryoshka_adapter_common::{PublicInputs, ZkVmId};
use starkryoshka_field::{Ef, Fp};
use starkryoshka_merkle::quaternary::{LEAF, LEAF16, NODE, node};
use starkryoshka_transcript::poseidon2::{Digest, StageATranscript, encode};
use starkryoshka_whir::WhirParams;

use crate::{
    Key, Policy, RvmError,
    air::{
        Arith, CHIP_CONSTRAINTS, Native, PUBLIC_CELL, PUBLIC_WORDS, Relation, coset_fold, evaluate,
        lift, terms,
    },
    circuit::{Circuit, Finished, Opening, Round, Var, leaf_digest},
    layout::{
        CHUNK, CHUNKS_PER_PERM, COLS, DEGREE, Layout, PAIRS, PORTS, TERMS, ctl, digits, equality,
        fold, p2, sbox as seventh, sel, selectors_at_row, slot, small, subgroup,
    },
    proof::{AUX_OPENINGS, MAIN_OPENINGS, prove, public_words, run, verify},
    recursion::{Checks, ProofReader, complete, outer_statement, shrink, shrink_key},
    witness::{Trace, auxiliary, faulty_permutation, row, violations},
};

/// Unwrap a value that exists by construction.
pub(crate) fn some<T>(x: Option<T>) -> T {
    x.unwrap_or_else(|| unreachable!())
}
pub(crate) fn ok<T, E: core::fmt::Debug>(x: Result<T, E>) -> T {
    x.unwrap_or_else(|e| unreachable!("{e:?}"))
}

pub(crate) fn ext(i: u64) -> Ef {
    Ef([3 * i + 1, 5 * i + 2, 7 * i + 3].map(Fp::from_u64))
}
fn statement() -> PublicInputs {
    PublicInputs {
        zkvm_id: ZkVmId::LeanVm,
        program_vkey: encode([1, 2, 3, 4].map(Fp::from_u64)),
        public_values_hash: encode([11, 22, 33, 44].map(Fp::from_u64)),
    }
}

/// A leaf below made-up siblings, and the root.
fn opening(leaf: Vec<Ef>, index: u64, levels: usize) -> (Opening, Digest) {
    let mut digest = if leaf.len() == 6 {
        crate::circuit::base_digest(&leaf)
    } else {
        leaf_digest(&leaf)
    };
    let mut nodes = vec![digest];
    let mut path = Vec::new();
    for d in 0..levels {
        let siblings: [Digest; 3] =
            core::array::from_fn(|i| core::array::from_fn(|j| small(100 * d + 10 * i + j)));
        let b = (index >> (2 * d) & 3) as usize;
        let mut others = siblings.iter();
        let children = core::array::from_fn(|i| if i == b { digest } else { *some(others.next()) });
        digest = node(children);
        nodes.push(digest);
        path.push(siblings);
    }
    let blocks = leaf.len() / 4;
    (
        Opening {
            leaf,
            blocks,
            path,
            nodes,
        },
        digest,
    )
}

/// A reader that already hashed the path saves the circuit only the work.
#[test]
fn known_nodes_do_not_change_the_chain() {
    const LEVELS: usize = 5;
    let mut base = [Ef([Fp::TWO; 3]); 6].to_vec();
    base[5] = Ef::from_base(Fp::TWO);
    for leaf in [base, (0..16).map(ext).collect()] {
        let (known, root) = opening(leaf, 677, LEVELS);
        assert_eq!(known.nodes.len(), LEVELS + 1);
        assert_eq!(known.nodes.last(), Some(&root));
        let unknown = Opening {
            nodes: Vec::new(),
            ..known.clone()
        };
        let [a, b] = [known, unknown].map(|opening| {
            let mut c = Circuit::new([Fp::ZERO; PUBLIC_WORDS]);
            let round = Round {
                coins: c.witnesses(&[ext(1), ext(2), ext(3), ext(4)]),
                generator: c.base(subgroup(2 * LEVELS + 4)),
                batch: c.witness(ext(5)),
                roots: [None; 2],
            };
            let index = c.witness(Ef::from_u64(677));
            let second = (opening.leaf.len() == 6).then_some(&opening);
            c.query(&round, index, [Some(&opening), second]);
            c.chain.iter().map(|link| link.input).collect::<Vec<_>>()
        });
        assert_eq!(a, b);
    }
}

/// A circuit with every kind of row.
fn sample() -> Circuit {
    const LEVELS: usize = 9;
    let mut c = Circuit::new(public_words(statement()));
    let head = c.absorb(&[ext(1), ext(2), ext(3), ext(4), ext(5)]);
    let draws: Vec<Var> = (0..6).map(|_| c.draw()).collect();
    let x = c.fma(draws[0], draws[1], head);
    let pairs = [
        (x, draws[2]),
        (draws[3], x),
        (head.at(1), head.at(4)),
        (x, x),
    ];
    let y = c.dot(&pairs, draws[4]);
    let z = c.seventh(y, Fp::from_u64(77));
    c.inverse(z);
    c.equal(Var::public(3), Var::public(3));

    let index = c.index(draws[5], LEVELS);
    let position = c.get(index).0[0].as_u64();
    let base = |s: usize| -> Vec<Ef> {
        let mut lanes = [Fp::ZERO; 18];
        for (i, x) in lanes[..16].iter_mut().enumerate() {
            *x = small(s + 31 * i);
        }
        lanes.as_chunks().0.iter().map(|&c| Ef(c)).collect()
    };
    let coins = c.gather(&draws[..4]);
    let generator = c.base(subgroup(2 * LEVELS + 4));
    let leaves = [base(5), base(900), (0..16).map(ext).collect()];
    let [main, setup, other] = leaves.map(|leaf| {
        let (opening, [x, y, z, w]) = opening(leaf, position, LEVELS);
        (opening, c.absorb(&[Ef([x, y, z]), Ef::from_base(w)]))
    });
    let round = Round {
        coins,
        generator,
        batch: draws[1],
        roots: [Some(main.1), Some(setup.1)],
    };
    let v = c.query(&round, index, [Some(&main.0), Some(&setup.0)]);
    let round = Round {
        roots: [Some(other.1), None],
        ..round
    };
    let w = c.query(&round, index, [Some(&other.0), None]);
    let digest = c.compress([head, head.at(1), head.at(2), v, v, v, v, v]);
    let mut coins = vec![x, y, z, w, digest];
    coins.extend([Var::ZERO; 11]);
    let coins = c.gather(&coins);
    c.equality(coins, 5, draws[0], y);
    c.equality(coins, 13, draws[0], y);
    c.constant(ext(9));
    c
}
fn finished() -> Finished {
    some(sample().finish(8))
}

/// Selectors at every boolean point equal those of its row: coordinate `b`
/// is bit `b` of the row, least significant first.
pub(crate) fn selectors_agree<M: crate::air::Air>(air: &M) {
    for row in 0..1 << air.row_log() {
        let point: Vec<Ef> = (0..air.row_log())
            .map(|b| if row >> b & 1 == 1 { Ef::ONE } else { Ef::ZERO })
            .collect();
        assert_eq!(
            air.selectors_at_point(&mut Native, &point),
            air.selectors_at_row(row),
            "row {row}"
        );
    }
}

#[test]
fn generic_selectors_agree_on_boolean_points() {
    selectors_agree(&finished().layout);
}
fn insecure_key(f: &Finished) -> Key {
    Key {
        policy: Policy::insecure_test_only(f.layout.row_log),
        layout: f.layout,
        program: f.program_digest(),
    }
}
fn relation(t: &Trace, public: PublicInputs) -> Relation<Ef> {
    relation_for(t, &public_words(public))
}
fn relation_for(t: &Trace, public: &[Fp; PUBLIC_WORDS]) -> Relation<Ef> {
    some(Relation::new(
        &mut Native,
        &t.layout,
        lift(t.program),
        &public.map(Ef::from_base),
        [ext(1000), ext(2000)],
        ext(3000),
        |_, x| x.inv(),
    ))
}
/// Violated rows. The last row checks the bus.
fn failing_rows(t: &Trace, public: PublicInputs) -> Vec<usize> {
    let r = relation(t, public);
    violations(t, &some(auxiliary(t, &r)), &r)
}

#[test]
fn every_row_end_to_end() {
    let f = finished();
    let (key, trace) = (insecure_key(&f), f.trace());
    assert_eq!(failing_rows(&trace, statement()), []);
    let proof = ok(prove(&key, statement(), &trace));
    assert_eq!(verify(&key, statement(), &proof), Ok(()));

    // Every part of the statement and the key is bound.
    let mut other = statement();
    other.public_values_hash[31] ^= 1;
    assert!(verify(&key, other, &proof).is_err());
    let mut other = statement();
    other.program_vkey[31] ^= 1;
    assert!(verify(&key, other, &proof).is_err());
    let mut other = key;
    other.program[3] += Fp::ONE;
    assert!(verify(&other, statement(), &proof).is_err());
    let mut other = key;
    other.layout.memory += 1;
    assert!(verify(&other, statement(), &proof).is_err());
    let mut other = key;
    other.policy = Policy::insecure_test_only(key.policy.row_log() + 1);
    assert_eq!(
        verify(&other, statement(), &proof),
        Err(RvmError::Statement)
    );

    // So is every byte of the proof.
    for i in (0..proof.len()).step_by(97) {
        let mut bad = proof.clone();
        bad[i] ^= 1;
        assert!(verify(&key, statement(), &bad).is_err(), "byte {i}");
    }
    assert!(verify(&key, statement(), &proof[..proof.len() - 1]).is_err());
    let mut long = proof;
    long.push(0);
    assert!(verify(&key, statement(), &long).is_err());
}

#[test]
fn false_statements_do_not_prove() {
    let f = finished();
    let (key, trace) = (insecure_key(&f), f.trace());
    let mut public = statement();
    public.public_values_hash[31] ^= 1;
    assert_eq!(prove(&key, public, &trace), Err(RvmError::Relation));
    // The verifier rejects whatever a cheating prover sends.
    let proof = ok(run(&key, public, &trace, false));
    assert_eq!(verify(&key, public, &proof), Err(RvmError::Relation));
    let mut bad = trace;
    let at = slot(bad.layout.gates_start(), 0, bad.layout.row_log);
    bad.main[at] += Fp::ONE;
    let proof = ok(run(&key, statement(), &bad, false));
    assert_eq!(verify(&key, statement(), &proof), Err(RvmError::Relation));
}

/// The sample on a one-tree machine, the kind of the core.
fn one_tree() -> (Key, Trace) {
    let f = some(sample().finish(9));
    let key = Key {
        policy: Policy::insecure_one_tree_test_only(9),
        ..insecure_key(&f)
    };
    (key, f.trace())
}

#[test]
fn one_tree_end_to_end() {
    let (key, trace) = one_tree();
    let proof = ok(prove(&key, statement(), &trace));
    assert_eq!(verify(&key, statement(), &proof), Ok(()));
    let mut other = statement();
    other.public_values_hash[31] ^= 1;
    assert!(verify(&key, other, &proof).is_err());
    let mut other = key;
    other.program[3] += Fp::ONE;
    assert!(verify(&other, statement(), &proof).is_err());
    // The two machines of the same size are different.
    let mut other = key;
    other.policy = Policy::insecure_test_only(9);
    assert_ne!(ok(other.description()), ok(key.description()));
    assert!(verify(&other, statement(), &proof).is_err());
    for i in (0..proof.len()).step_by(41) {
        let mut bad = proof.clone();
        bad[i] ^= 1;
        assert!(verify(&key, statement(), &bad).is_err(), "byte {i}");
    }
    assert!(verify(&key, statement(), &proof[..proof.len() - 1]).is_err());
    let mut long = proof;
    long.push(0);
    assert!(verify(&key, statement(), &long).is_err());
    // An even number of row variables does not fill quaternary layers, and
    // the recursion program verifies two-tree machines only.
    let f = finished();
    let even = Key {
        policy: Policy::insecure_one_tree_test_only(8),
        ..insecure_key(&f)
    };
    assert_eq!(
        prove(&even, statement(), &f.trace()),
        Err(RvmError::Statement)
    );
    assert!(shrink(&key, statement(), &mut ProofReader::blank()).is_err());
}

/// The cheating prover adjusts the top nodes so that their sum is right.
#[test]
fn one_tree_rejects_false_statements() {
    let (key, trace) = one_tree();
    let mut public = statement();
    public.public_values_hash[31] ^= 1;
    assert_eq!(prove(&key, public, &trace), Err(RvmError::Relation));
    let proof = ok(run(&key, public, &trace, false));
    assert_eq!(verify(&key, public, &proof), Err(RvmError::Relation));
    let l = trace.layout;
    // A wrong read, a wrong count of reads, and a row that breaks only a chip:
    // the last lane of an idle permutation.
    for (row, col) in [
        (l.gates_start(), 0),
        (l.memory_start(), crate::layout::ctl::ADDRESS),
        (0, crate::layout::p2::F1),
    ] {
        let mut bad = trace.clone();
        bad.main[slot(row, col, l.row_log)] += Fp::ONE;
        assert_eq!(prove(&key, statement(), &bad), Err(RvmError::Relation));
        let proof = ok(run(&key, statement(), &bad, false));
        assert_eq!(
            verify(&key, statement(), &proof),
            Err(RvmError::Relation),
            "({row}, {col})"
        );
    }
}

/// The reduction returns the multilinear extension of the leaves.
#[test]
fn gkr_ends_at_the_leaves() {
    use crate::gkr::{self, LEAVES};
    let row_log = 3;
    let mut leaves: Vec<[Ef; 2]> = (0..LEAVES as u64 * 8)
        .map(|i| [ext(3 * i), ext(7 * i + 1)])
        .collect();
    let sum: Ef = leaves.iter().map(|&[n, d]| n * some(d.inv())).sum();
    let prove = |leaves: &[[Ef; 2]], public: Ef, honest: bool| {
        let mut t = StageATranscript::new([Fp::ZERO; 4]);
        let mut out = Vec::new();
        gkr::prove(&mut t, &mut out, leaves.to_vec(), row_log, public, honest)
    };
    assert_eq!(
        prove(&leaves, sum, true).err(),
        Some(RvmError::Relation),
        "the public terms enter with a plus"
    );
    let leaf = ok(prove(&leaves, Ef::ZERO - sum, true));
    let point: Vec<Ef> = leaf.term.into_iter().chain(leaf.row).take(8).collect();
    let extension = |leaves: &[[Ef; 2]]| -> Ef {
        let mut v: Vec<Ef> = leaves.iter().map(|&[n, d]| n + leaf.lambda * d).collect();
        for &x in &point {
            v = v.chunks(2).map(|p| p[0] + x * (p[1] - p[0])).collect();
        }
        v[0]
    };
    assert_eq!(extension(&leaves), leaf.claim);
    leaves[77][1] += Ef::ONE;
    assert_ne!(extension(&leaves), leaf.claim);
}

#[test]
fn short_indices_use_constrained_low_digits() {
    let mut c = sample();
    for value in [
        0,
        0x3fff,
        0x4000,
        0xffff,
        0x1_1234,
        starkryoshka_field::MODULUS - 2,
    ] {
        let input = c.base(Fp::from_u64(value));
        let index = c.index(input, 7);
        let expected = c.base(Fp::from_u64(value & 0x3fff));
        assert_eq!(c.get(index), c.get(expected));
        c.equal(index, expected);
    }
    let f = some(c.finish(10));
    assert_eq!(failing_rows(&f.trace(), statement()), []);
}

#[test]
fn padding_rejects_spare_permutations_without_missing_folds() {
    let mut target = sample().required_layout(10);
    target.memory += 1; // Zero cells reserved by pad.
    assert!(sample().finish_as(&target).is_some());

    target.chain += 1;
    assert!(target.is_valid());
    assert!(sample().finish_as(&target).is_none());
}

#[test]
fn padding_rejects_odd_permutations_for_the_last_base_fold() {
    let mut target = sample().required_layout(10);
    target.base_folds += 1;
    target.gates += 1; // Two fold rows and one gate fill a program hash block.
    target.hash += 1;
    target.memory += 2;
    target.chain += 2;
    assert!(sample().finish_as(&target).is_some());

    target.chain += 1; // The two base chains must have equal length.
    assert!(target.is_valid());
    assert!(sample().finish_as(&target).is_none());
}

#[test]
fn padding_changes_only_the_layout() {
    let mut l = finished().layout;
    for (size, more) in [
        (&mut l.row_log, 2),
        (&mut l.transcript, 3),
        (&mut l.chain, 60),
        (&mut l.base_folds, 2),
        (&mut l.ext_folds, 1),
        (&mut l.digits, 2),
        (&mut l.equality, 1),
        (&mut l.dots, 2),
        (&mut l.sboxes, 1),
        (&mut l.gates, 3),
        (&mut l.constants, 1),
        (&mut l.memory, 40),
    ] {
        *size += more;
    }
    while !(l.program_rows() + CHUNK * l.constants).is_multiple_of(CHUNKS_PER_PERM) {
        l.gates += 1;
    }
    l.hash = (l.program_rows() + CHUNK * l.constants) / CHUNKS_PER_PERM;
    let f = some(sample().finish_as(&l));
    assert_eq!(f.layout, l);
    assert_eq!(failing_rows(&f.trace(), statement()), []);

    // Four base chains of 16 leave the same 176 permutations for the
    // extension fold as in SHRINK_N20. Its extra blocks need real cells.
    let mut long = l;
    long.row_log += 1;
    long.chain = finished().layout.chain + 4 * 16 + 176;
    assert!(long.is_valid());
    assert!(sample().finish_as(&long).is_none());
    long.memory += 41;
    let padded = some(sample().finish_as(&long));
    assert_eq!(failing_rows(&padded.trace(), statement()), []);

    // A layout that is too small, or without room for the chains, is refused.
    for shrink in [
        |l: &mut Layout| l.chain = 0,
        |l: &mut Layout| l.chain += 1000,
        |l: &mut Layout| l.ext_folds = 0,
        |l: &mut Layout| l.memory -= 41,
        |l: &mut Layout| l.transcript = 1,
    ] {
        let mut small = l;
        shrink(&mut small);
        assert!(sample().finish_as(&small).is_none());
    }
}

/// Chip constraints and bus contribution of one row.
fn local(t: &Trace, aux: &[Fp], r: &Relation<Ef>, index: usize) -> (Ef, Ef) {
    let mut x = row(&t.main, aux, index, t.layout.row_log);
    let s = selectors_at_row(&t.layout, index);
    let terms = terms(&t.layout, &x, &s, r);
    let mut sum = Ef::ZERO;
    for (k, pair) in x.pairs.iter_mut().enumerate() {
        let v = (2 * k..2 * k + 2)
            .map(|i| terms.num[i] * some(terms.den[i].inv()))
            .sum::<Ef>();
        *pair = v.0.map(Ef::from_base);
        sum += v;
    }
    x.sum_next = (sum + s[sel::LAST] * r.public).0.map(Ef::from_base);
    (evaluate(&t.layout, &mut Native, &x, &s, r), sum)
}

/// Kind of a row.
fn kind(l: &Layout, row: usize) -> &'static str {
    let s = selectors_at_row(l, row);
    let kinds = [
        (sel::P, "first"),
        (sel::P + 1, "second"),
        (sel::P + 2, "third"),
        (sel::BASE, "base 1"),
        (sel::BASE + 1, "base 2"),
        (sel::EXT, "ext 1"),
        (sel::EXT + 1, "ext 2"),
        (sel::DIGITS, "digits"),
        (sel::EQUALITY, "equality"),
        (sel::DOT, "dot"),
        (sel::SBOX, "sbox"),
        (sel::GATE, "gate"),
        (sel::FIXED, "fixed"),
        (sel::CONSTANT, "constant"),
        (sel::MEMORY, "memory"),
    ];
    let found = kinds.iter().find(|k| s[k.0] != Ef::ZERO);
    found.map_or("empty", |k| k.1)
}

type Constraint = (&'static str, usize);

/// Evaluates every constraint on its own.
struct Probe {
    aux: Vec<Fp>,
    /// One relation for each of many values of `alpha`.
    relations: Vec<Relation<Ef>>,
    /// Coefficients of the Lagrange polynomials at these values.
    inverse: Vec<Vec<Fp>>,
    /// Honest bus contributions.
    bus: Vec<Ef>,
}
impl Probe {
    fn new(t: &Trace) -> Self {
        let r = relation(t, statement());
        let n = CHIP_CONSTRAINTS;
        let relations = (0..n)
            .map(|i| Relation {
                alpha: core::array::from_fn(|k| Ef::from_base(small(i + 2).pow(k as u64))),
                ..r
            })
            .collect();
        let mut inverse = vec![vec![Fp::ZERO; n]; n];
        for i in 0..n {
            let (mut poly, mut scale) = (vec![Fp::ONE], Fp::ONE);
            for j in (0..n).filter(|&j| j != i) {
                poly.insert(0, Fp::ZERO);
                for k in 0..poly.len() - 1 {
                    let high = poly[k + 1];
                    poly[k] -= high * small(j + 2);
                }
                scale *= small(i + 2) - small(j + 2);
            }
            let scale = some(scale.inv());
            for (row, c) in inverse.iter_mut().zip(poly) {
                row[i] = c * scale;
            }
        }
        let aux = vec![Fp::ZERO; t.main.len()];
        let bus = (0..t.layout.rows()).map(|i| local(t, &aux, &r, i).1);
        Self {
            bus: bus.collect(),
            aux,
            relations,
            inverse,
        }
    }
    /// Violated constraints in some rows, and whether their bus terms change.
    fn effect(&self, t: &Trace, rows: &[usize]) -> (BTreeSet<Constraint>, bool) {
        let mut out = BTreeSet::new();
        let mut change = Ef::ZERO;
        for &j in rows {
            let v: Vec<(Ef, Ef)> = self
                .relations
                .iter()
                .map(|r| local(t, &self.aux, r, j))
                .collect();
            for (k, c) in self.inverse.iter().enumerate() {
                if c.iter().zip(&v).map(|(&c, v)| v.0 * c).sum::<Ef>() != Ef::ZERO {
                    out.insert((kind(&t.layout, j), k));
                }
            }
            change += v[0].1 - self.bus[j];
        }
        (out, change != Ef::ZERO)
    }
}

/// Editing a trace.
#[derive(Clone)]
struct Forge(Trace);
impl Forge {
    fn at(&self, row: usize, col: usize) -> usize {
        slot(row, col, self.0.layout.row_log)
    }
    fn get(&self, row: usize, col: usize) -> Fp {
        self.0.main[self.at(row, col)]
    }
    fn set(&mut self, row: usize, col: usize, v: Fp) {
        let at = self.at(row, col);
        self.0.main[at] = v;
    }
    fn add(&mut self, row: usize, col: usize, v: Fp) {
        self.set(row, col, self.get(row, col) + v);
    }
    fn cells<const N: usize>(&self, row: usize, col: usize) -> [Fp; N] {
        core::array::from_fn(|i| self.get(row, col + i))
    }
    fn ef(&self, row: usize, col: usize) -> Ef {
        Ef(self.cells(row, col))
    }
    fn set_ef(&mut self, row: usize, col: usize, v: Ef) {
        for i in 0..3 {
            self.set(row, col + i, v.0[i]);
        }
    }
    /// Recompute a permutation from its input, with an error after one of
    /// its S-boxes.
    fn permute(&mut self, index: usize, error: Option<(usize, usize)>) {
        let input = self.cells(3 * index, p2::S_IN);
        let row_log = self.0.layout.row_log;
        faulty_permutation(&input, error, |row, col, v| {
            self.0.main[slot(3 * index + row, col, row_log)] = v;
        });
    }
    /// Recompute what the third row `row` passes on, from its own state, its
    /// flags and its output. The next permutation follows.
    fn pass_on(&mut self, row: usize) {
        let [a, n] = [p2::ABSORB, p2::NODE].map(|c| self.get(row, c));
        let bits: [Fp; 2] = self.cells(row, p2::BITS);
        let one = Fp::ONE;
        let g = self.get(row, p2::GENERATOR);
        let point = self.get(row, p2::POINT)
            * (one + bits[0] * (g - one))
            * (one + bits[1] * (g * g - one));
        self.set(row, p2::NEXT_POINT, point);
        // On non-Boolean test flags solve the same polynomial transition
        // for the generator before continuing with this malformed row.
        let next = (a + n)
            .inv()
            .map_or(self.get(row, p2::NEXT_GENERATOR), |inv| {
                (a * g + n * g.pow(4)) * inv
            });
        self.set(row, p2::NEXT_GENERATOR, next);
        let full = (one - a - n) * next;
        if n != Fp::ZERO {
            let both = bits[0] * bits[1];
            let weights = [
                one - bits[0] - bits[1] + both,
                bits[0] - both,
                bits[1] - both,
                both,
            ];
            let at = some(weights.iter().position(|&w| w != Fp::ZERO));
            for i in 0..4 {
                let digest = self.get(row, p2::CARRY + i) + self.get(row, p2::OUT + i);
                let tag = if i == 3 { weights[3] * NODE } else { Fp::ZERO };
                let mut rest = digest + tag;
                for b in (0..4).filter(|&b| b != at) {
                    rest -= weights[b] * self.get(row + 1, 4 * b + i);
                }
                self.set(row + 1, 4 * at + i, rest * some(weights[at].inv()));
            }
        }
        if let Some(known) = (one - n - full).inv() {
            for i in 0..4 {
                let v = a * self.get(row, p2::OUT + 12 + i) + (one - a - n - full) * LEAF[i];
                self.set(row + 1, 12 + i, v * known);
            }
        }
        self.permute((row + 1) / 3, None);
    }
    /// Recompute the permutation after third row `row` from its new input,
    /// and the input of the one after it. All later ones follow honestly.
    fn proceed(&mut self, row: usize) {
        self.permute((row + 1) / 3, None);
        let row = row + 3;
        let s = selectors_at_row(&self.0.layout, row);
        if s[sel::TO_CHAIN] != Ef::ZERO {
            self.pass_on(row);
        } else if s[sel::HASH] + s[sel::TRANSCRIPT] != Ef::ZERO {
            for i in 12..16 {
                self.set(row + 1, i, self.get(row, p2::OUT + i));
            }
        }
    }
}

/// All traces with one changed cell in a few rows of every kind.
fn scan(
    t: &Trace,
    probe: &Probe,
    mut visit: impl FnMut(usize, usize, &BTreeSet<Constraint>, bool),
) {
    let l = t.layout;
    let mut seen = BTreeMap::new();
    let rows: Vec<usize> = (0..l.rows())
        .filter(|&i| {
            let n = seen.entry(kind(&l, i)).or_insert(0);
            *n += 1;
            // Third rows differ by the permutation that follows.
            *n <= 2 || kind(&l, i) == "third"
        })
        .collect();
    let results: Vec<_> = rows
        .par_iter()
        .flat_map_iter(|&i| {
            let mut f = Forge(t.clone());
            let window = [i.saturating_sub(1), i];
            let window = &window[usize::from(i == 0)..];
            let mut out = Vec::new();
            for c in 0..COLS {
                let old = f.get(i, c);
                for new in [old + small(3), Fp::ONE - old] {
                    f.set(i, c, new);
                    let (violated, bus) = probe.effect(&f.0, window);
                    out.push((i, c, violated, bus));
                }
                f.set(i, c, old);
            }
            out
        })
        .collect();
    for (i, c, violated, bus) in &results {
        visit(*i, *c, violated, *bus);
    }
}

/// Columns of each kind of row that neither a constraint nor the bus reads.
fn unused(l: &Layout, row: usize) -> Vec<usize> {
    let s = selectors_at_row(l, row);
    let on = |i: usize| s[i] != Ef::ZERO;
    match kind(l, row) {
        "second" => (58..COLS).collect(),
        // Without a chain there is no chain state, and the last permutation
        // has no successor.
        "third" if on(sel::CHAIN) && on(sel::TO_CHAIN) => vec![],
        "third" if on(sel::CHAIN) => vec![p2::READ],
        "third" if on(sel::TO_CHAIN) => vec![p2::ADDRESS, p2::IN_LEAF, p2::GENERATOR],
        "third" => vec![p2::READ, p2::ADDRESS, p2::IN_LEAF, p2::GENERATOR],
        "base 1" => (39..48).collect(),
        "base 2" => [20].into_iter().chain(42..48).chain(56..60).collect(),
        "ext 2" => [20]
            .into_iter()
            .chain(30..36)
            .chain(42..48)
            .chain(56..60)
            .collect(),
        "digits" => (39..48).chain(56..60).collect(),
        "equality" => (54..60).collect(),
        "empty" => (0..COLS).collect(),
        _ => vec![],
    }
}

#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "slow; `make test` runs it with optimisation"
)]
fn no_cell_is_free() {
    let t = finished().trace();
    let l = t.layout;
    let probe = Probe::new(&t);
    let mut found = BTreeMap::<usize, BTreeSet<usize>>::new();
    scan(&t, &probe, |row, col, violated, bus| {
        let free = found.entry(row).or_default();
        // Nobody reads a cell with multiplicity zero.
        let unread = matches!(kind(&l, row), "fixed" | "memory")
            && col < 48
            && t.main[slot(row, ctl::ADDRESS + col / 3, l.row_log)] == Fp::ZERO;
        if violated.is_empty() && !bus && !unread {
            free.insert(col);
        }
    });
    for (row, free) in found {
        let free: Vec<usize> = free.into_iter().collect();
        assert_eq!(free, unused(&l, row), "{} {row}", kind(&l, row));
    }
}

/// Columns of a row that enter the bus.
fn on_bus(t: &Trace, row: usize) -> Vec<usize> {
    let l = &t.layout;
    let s = selectors_at_row(l, row);
    let on = |i: usize| s[i] != Ef::ZERO;
    let set = |c: usize| t.main[slot(row, c, l.row_log)] != Fp::ZERO;
    match kind(l, row) {
        // The rate of a permutation that reads memory or the program. A node
        // reads neither.
        "first" => {
            let reads = row > 0 && {
                let s = selectors_at_row(l, row - 1);
                let node = t.main[slot(row - 1, p2::NODE, l.row_log)] != Fp::ZERO;
                [sel::HASH, sel::TRANSCRIPT, sel::TO_CHAIN]
                    .iter()
                    .any(|&i| s[i] != Ef::ZERO)
                    && !node
            };
            let width = if reads {
                let flag = |col| t.main[slot(row - 1, col, l.row_log)] != Fp::ZERO;
                if selectors_at_row(l, row - 1)[sel::TO_CHAIN] != Ef::ZERO
                    && !flag(p2::ABSORB)
                    && flag(p2::NEXT_GENERATOR)
                {
                    16
                } else {
                    12
                }
            } else {
                0
            };
            (0..width).collect()
        }
        "third" => {
            let mut out = vec![];
            if on(sel::TRANSCRIPT) {
                out.extend(p2::OUT..p2::OUT + 12);
            }
            if on(sel::CHAIN) {
                out.extend(p2::ADDRESS..=p2::GENERATOR);
                // A chain that stops sends its digest.
                if !set(p2::ABSORB) && !set(p2::NODE) {
                    out.extend((p2::CARRY..p2::CARRY + 4).chain(p2::OUT..p2::OUT + 4));
                }
            }
            if on(sel::CHAIN) || on(sel::TO_CHAIN) {
                out.extend([p2::ABSORB, p2::NODE]);
            }
            if on(sel::TO_CHAIN) {
                out.extend([p2::READ, p2::NEXT_GENERATOR]);
                if set(p2::ABSORB) || set(p2::NODE) {
                    out.push(p2::NEXT_POINT);
                }
                if set(p2::NODE) {
                    out.extend([p2::BITS, p2::BITS + 1]);
                }
            }
            out
        }
        "base 1" => (0..39).chain(60..64).collect(),
        "base 2" => (3..18)
            .chain([fold::X])
            .chain(21..42)
            .chain(48..56)
            .chain(60..64)
            .collect(),
        "ext 1" => (0..48).chain(60..64).collect(),
        "ext 2" => (3..18)
            .chain([fold::X])
            .chain(21..30)
            .chain(36..42)
            .chain(48..56)
            .chain(60..64)
            .collect(),
        "digits" => (0..6).chain(48..56).chain(60..64).collect(),
        "equality" => (0..36).chain(60..64).collect(),
        "dot" | "gate" | "fixed" | "constant" | "memory" => (0..COLS).collect(),
        "sbox" => (0..36).chain(48..COLS).collect(),
        _ => vec![],
    }
}

#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "slow; `make test` runs it with optimisation"
)]
fn the_bus_binds_ports_and_control() {
    let t = finished().trace();
    let l = t.layout;
    let probe = Probe::new(&t);
    let mut found = BTreeMap::<usize, BTreeSet<usize>>::new();
    scan(&t, &probe, |row, col, _, bus| {
        let columns = found.entry(row).or_default();
        if bus {
            columns.insert(col);
        }
    });
    for (row, columns) in found {
        let mut want = on_bus(&t, row);
        want.sort_unstable();
        want.dedup();
        let k = kind(&l, row);
        if matches!(k, "fixed" | "constant" | "memory") {
            // The value of an unread cell is not on the bus. Constants are
            // also sent to the program hash.
            want.retain(|&c| {
                let read = |c: usize| t.main[slot(row, 48 + c / 3, l.row_log)] != Fp::ZERO;
                c >= 48 || read(c) || (k == "constant" && c.is_multiple_of(3))
            });
        }
        let columns: Vec<usize> = columns.into_iter().collect();
        assert_eq!(columns, want, "{k} {row}");
    }
}

#[test]
fn generic_bus_binds_base_leaf_tail_and_kind() {
    let honest = Forge(finished().trace());
    let l = honest.0.layout;
    let base = l.program_start();
    let first = 3 * ok(usize::try_from(honest.get(base + 1, fold::FIRST).as_u64()));
    assert_eq!(on_bus(&honest.0, first), (0..16).collect::<Vec<_>>());
    assert_eq!(honest.get(first, 15), honest.get(base, 15) + LEAF16);
    assert_eq!(failing_rows(&honest.0, statement()), []);

    // Require the bus itself to fail, independently of the permutation rounds.
    let bus = l.rows() - 1;
    for lane in 12..16 {
        let mut bad = honest.clone();
        bad.add(first, lane, Fp::ONE);
        assert!(
            failing_rows(&bad.0, statement()).contains(&bus),
            "lane {lane}"
        );
    }

    // Changing the kind must also change the START tuple, independently
    // of dropping the two extra memory reads.
    let r = relation(&honest.0, statement());
    let aux = some(auxiliary(&honest.0, &r));
    let start = |f: &Forge| {
        let x = row(&f.0.main, &aux, first - 1, l.row_log);
        terms(&l, &x, &selectors_at_row(&l, first - 1), &r).den[TERMS - 1]
    };
    let mut bad = honest.clone();
    bad.set(first - 1, p2::NEXT_GENERATOR, Fp::ZERO);
    assert_eq!(start(&bad), start(&honest) + r.beta[3]);
    assert!(failing_rows(&bad.0, statement()).contains(&bus));
}

/// Forged traces with one violated constraint each, and their edited rows.
fn forgeries(t: &Trace) -> Vec<(Forge, Vec<usize>)> {
    let l = t.layout;
    let mut out = Vec::new();
    let mut push = |rows: &[usize], edit: &dyn Fn(&mut Forge)| {
        let mut f = Forge(t.clone());
        edit(&mut f);
        out.push((f, rows.to_vec()));
    };

    // An error after any S-box of a permutation, followed honestly. The first
    // permutation reads nothing, and its successor starts afresh.
    for round in 0..30 {
        for lane in 0..if (4..26).contains(&round) { 1 } else { 16 } {
            push(&[0, 1, 2], &|f| f.permute(0, Some((round, lane))));
        }
    }
    // The copies of the input for the feed-forward.
    for lane in 0..4 {
        push(&[0, 1, 2], &|f| {
            f.add(1, p2::CARRY + lane, Fp::ONE);
            f.add(2, p2::CARRY + lane, Fp::ONE);
        });
    }

    // Transitions between permutations. These look at the row that decides
    // and at the next permutation.
    let chain = 1 + l.hash + l.transcript;
    let third = |p: usize| 3 * p + 2;
    let find = |want: &dyn Fn(&Forge, usize) -> bool| {
        let f = Forge(t.clone());
        some(
            (chain..l.permutations() - 1)
                .map(third)
                .find(|&r| want(&f, r)),
        )
    };
    let flag = |c: usize| move |f: &Forge, r: usize| f.get(r, c) == Fp::ONE;
    let leaf = find(&flag(p2::ABSORB));
    let inner = find(&flag(p2::NODE));
    let stop = find(&|f, r| {
        f.get(r, p2::ABSORB) + f.get(r, p2::NODE) == Fp::ZERO
            && f.get(r, p2::NEXT_GENERATOR) == Fp::ZERO
    });
    let window = |r: usize| [r, r + 1, r + 2, r + 3];
    // Capacity after the idle permutation, in the program hash, at its end,
    // in the transcript, in a leaf and at the start of a leaf. The digest in
    // a node.
    for r in [
        third(0),
        third(1),
        third(l.hash),
        third(l.hash + 1),
        leaf,
        stop,
    ] {
        for lane in 12..16 {
            push(&window(r), &|f| {
                f.add(r + 1, lane, Fp::ONE);
                f.proceed(r);
            });
        }
    }
    let position = |f: &Forge| {
        let [low, high] = f.cells::<2>(inner, p2::BITS).map(|b| b == Fp::ONE);
        usize::from(low) + 2 * usize::from(high)
    };
    for lane in 0..4 {
        push(&window(inner), &|f| {
            f.add(inner + 1, 4 * position(f) + lane, Fp::ONE);
            f.proceed(inner);
        });
    }
    // Flags and bits other than zero and one, and forbidden combinations.
    let (two, one) = (Fp::TWO, Fp::ONE);
    for (r, cells) in [
        (stop, vec![(p2::ABSORB, two), (p2::IN_LEAF, one)]),
        (stop, vec![(p2::NODE, two)]),
        (inner, vec![(p2::BITS, two)]),
        (inner, vec![(p2::BITS + 1, two)]),
        (leaf, vec![(p2::BITS, one)]),
        (leaf, vec![(p2::BITS + 1, one)]),
        (leaf, vec![(p2::IN_LEAF, Fp::ZERO)]),
        (stop, vec![(p2::INDEX, one)]),
        (
            stop,
            vec![(p2::ABSORB, one), (p2::NODE, one), (p2::IN_LEAF, one)],
        ),
    ] {
        push(&window(r), &|f| {
            for &(c, v) in &cells {
                f.set(r, c, v);
            }
            if f.get(r, p2::ABSORB) != Fp::ZERO {
                f.set(r, p2::ADDRESS, f.get(r, p2::READ));
            }
            f.pass_on(r);
            f.proceed(r);
        });
    }
    // A leaf block from another address.
    push(&window(leaf), &|f| f.add(leaf, p2::READ, one));

    // Wrong powers of the point of a fold, with matching values.
    for row in [l.program_start(), l.ext_start()] {
        for wrong in 0..3 {
            push(&[row, row + 1], &|f| {
                let mut x = f.get(row + 1, fold::INVERSES);
                let powers: [Fp; 4] = core::array::from_fn(|i| {
                    let own = x;
                    x = x * x + if i == wrong { one } else { Fp::ZERO };
                    own
                });
                for (i, &p) in powers[..3].iter().enumerate() {
                    f.set(row + 1, fold::INVERSES + i, p);
                }
                f.set(row + 1, fold::INVERSE8, powers[3]);
                f.set(
                    row + 1,
                    3 * fold::POINT_PORT,
                    some((powers[3] * powers[3]).inv()),
                );
                let batch = f.ef(row, 3 * fold::BATCH_PORT);
                let leaf = core::array::from_fn(|i| {
                    if row == l.ext_start() {
                        f.ef(row, 3 * i)
                    } else {
                        batch * f.get(row, 18 + i) + f.get(row, i)
                    }
                });
                let coins = core::array::from_fn(|i| f.ef(row + 1, 3 * (fold::COIN_PORT + i)));
                let x = powers.map(Ef::from_base);
                let (middle, value) = coset_fold(&mut Native, &leaf, None, &x, &coins);
                for (i, &v) in middle.iter().enumerate() {
                    f.set_ef(row, fold::MID + 3 * i, v);
                }
                f.set_ef(row + 1, 3 * fold::OUT_PORT, value * Fp::HALF.pow(4));
            });
        }
    }

    // Digits out of range with the right sum, and flags other than zero and
    // one with the matching index.
    let row = l.digits_start();
    let index = |f: &mut Forge| {
        let mut v = Fp::ZERO;
        for i in 0..digits::MIN + digits::FLAGS {
            let on = match i.checked_sub(digits::MIN) {
                Some(k) => f.get(row, digits::WIDTH + k),
                None => one,
            };
            v += on * f.get(row, digits::DIGITS + i) * small(4).pow(i as u64);
        }
        f.set(row, 3, v);
    };
    for i in 0..32 {
        push(&[row], &|f| {
            // Trade four units of one digit for one of the next.
            let c = digits::DIGITS + i;
            let next = if i < 31 { f.get(row, c + 1) } else { Fp::ZERO };
            if i == 31 {
                f.add(row, c, small(4));
                f.set(row, 0, f.get(row, 0) + small(4) * small(4).pow(31));
            } else if next == Fp::ZERO {
                f.add(row, c, -small(4));
                f.add(row, c + 1, one);
            } else {
                f.add(row, c, small(4));
                f.add(row, c + 1, -one);
            }
            let high = (0..16).fold(Fp::ZERO, |v, k| {
                v + f.get(row, digits::DIGITS + 16 + k) * small(4).pow(k as u64)
            });
            let gap = high - Fp::from_u64((1 << 32) - 1);
            f.set(row, digits::INVERSE, some(gap.inv()));
            index(f);
        });
    }
    for i in 0..digits::FLAGS {
        push(&[row], &|f| {
            f.set(row, digits::WIDTH + i, two);
            index(f);
        });
    }

    // Wrong intermediate points and weights, continued honestly.
    let row = l.equality_start();
    for wrong in 0..8 {
        push(&[row], &|f| {
            let at = equality::POINT_PORT;
            let [mut x, mut w] = [0, 1].map(|i| f.ef(row, 3 * (at + i)));
            for i in 0..4 {
                for k in 2 * i..2 * i + 2 {
                    w *= Ef::ONE + f.ef(row, 3 * k) * (x - Ef::ONE);
                    x = x.square();
                }
                if wrong == 2 * i {
                    w += Ef::ONE;
                } else if wrong == 2 * i + 1 {
                    x += Ef::ONE;
                }
                let [to_x, to_w] = if i < 3 {
                    [equality::POINTS + 3 * i, equality::WEIGHTS + 3 * i]
                } else {
                    [3 * (at + 3), 3 * (at + 2)]
                };
                f.set_ef(row, to_x, x);
                f.set_ef(row, to_w, w);
            }
        });
    }

    // A wrong cube in every lane.
    let row = l.sboxes_start();
    for i in 0..4 {
        push(&[row], &|f| {
            let x = f.ef(row, 3 * i) + f.ef(row, 3 * (4 + i));
            let cube = x.square() * x + U;
            f.set_ef(row, seventh::CUBE + 3 * i, cube);
            f.set_ef(row, 3 * (8 + i), cube.square() * x);
        });
    }
    out
}

#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "slow; `make test` runs it with optimisation"
)]
fn every_constraint_is_necessary() {
    let t = finished().trace();
    let probe = Probe::new(&t);
    let mut all = BTreeSet::<Constraint>::new();
    let mut alone = BTreeSet::<Constraint>::new();
    let mut add = |violated: &BTreeSet<Constraint>| {
        all.extend(violated);
        if violated.len() == 1 {
            alone.extend(violated);
        }
    };
    scan(&t, &probe, |_, _, violated, _| add(violated));
    let forged: Vec<_> = forgeries(&t)
        .par_iter()
        .map(|(f, rows)| probe.effect(&f.0, rows).0)
        .collect();
    for violated in &forged {
        add(violated);
    }
    // The program digest of the key.
    let row = 3 * t.layout.hash + 2;
    for lane in 0..4 {
        let mut other = t.clone();
        other.program[lane] += Fp::ONE;
        add(&Probe::new(&other).effect(&t, &[row]).0);
    }
    // The full-width transition lets the test isolate even the
    // constraint that forbids a simultaneous absorption and node.
    assert!(alone.contains(&("third", 42)));
    assert_eq!(all, alone);
    assert_eq!(all.len(), 303);
}

/// Hide an unbalanced bus in the auxiliary table.
#[test]
fn forged_auxiliary_table() {
    use crate::layout::{INV, SUM};
    let mut t = finished().trace();
    let l = t.layout;
    // One read returns another value.
    t.main[slot(l.gates_start(), 0, l.row_log)] += Fp::ONE;
    let mut r = relation(&t, statement());
    // Look at the lookup argument only.
    for a in &mut r.alpha[..CHIP_CONSTRAINTS] {
        *a = Ef::ZERO;
    }
    let aux = some(auxiliary(&t, &r));
    let last = l.rows() - 1;
    assert_eq!(violations(&t, &aux, &r), [last]);
    let read = |aux: &[Fp], row: usize, col: usize| {
        Ef(core::array::from_fn(|i| aux[slot(row, col + i, l.row_log)]))
    };
    let add = |aux: &mut [Fp], row: usize, col: usize, v: Ef| {
        for (i, x) in v.0.into_iter().enumerate() {
            aux[slot(row, col + i, l.row_log)] += x;
        }
    };
    let pairs = |row: usize| (0..PAIRS).map(|k| read(&aux, row, INV + 3 * k)).sum::<Ef>();
    let excess = read(&aux, last, SUM) + pairs(last) + r.public;
    assert_ne!(excess, Ef::ZERO);
    let lower = |aux: &mut [Fp], from: usize| {
        for row in from..=last {
            add(aux, row, SUM, Ef::ZERO - excess);
        }
    };
    // A wrong pair, a jump of the sum, a wrong start.
    let row = l.gates_start() + 1;
    for k in 0..PAIRS {
        let mut bad = aux.clone();
        add(&mut bad, row, INV + 3 * k, Ef::ZERO - excess);
        lower(&mut bad, row + 1);
        assert_eq!(violations(&t, &bad, &r), [row], "pair {k}");
    }
    let mut bad = aux.clone();
    lower(&mut bad, row + 1);
    assert_eq!(violations(&t, &bad, &r), [row]);
    let mut bad = aux;
    lower(&mut bad, 0);
    assert_eq!(violations(&t, &bad, &r), [0]);
}

struct Proof {
    key: Key,
    public: PublicInputs,
    bytes: Vec<u8>,
}
/// Trace of the machine that verifies `inner`.
fn wrap(policy: Policy, inner: &Proof) -> (Key, PublicInputs, Trace) {
    let mut reader = ProofReader::new(&inner.bytes);
    let (public, circuit) = ok(shrink(&inner.key, inner.public, &mut reader));
    let f = ok(complete(policy, circuit));
    let key = Key {
        policy,
        layout: f.layout,
        program: f.program_digest(),
    };
    (key, public, f.trace())
}

#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "slow; `make test` runs it with optimisation"
)]
fn recursion_end_to_end() {
    let f = finished();
    let (mut inner, mut trace) = (insecure_key(&f), f.trace());
    let mut public = statement();
    for row_log in [12, 12] {
        let bytes = ok(prove(&inner, public, &trace));
        let proof = Proof {
            key: inner,
            public,
            bytes,
        };
        let policy = Policy::insecure_test_only(row_log);
        let (key, outer, next) = wrap(policy, &proof);
        // The program does not depend on the proof.
        assert_eq!(shrink_key(policy, &inner), Ok(key));
        assert_eq!(outer_statement(&inner, public), outer);
        assert_ne!(outer.program_vkey, public.program_vkey);
        (inner, public, trace) = (key, outer, next);
    }
    let bytes = ok(prove(&inner, public, &trace));
    assert_eq!(verify(&inner, public, &bytes), Ok(()));
}

#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "slow; `make test` runs it with optimisation"
)]
fn recursion_rejects_what_the_verifier_rejects() {
    let f = finished();
    let (key, trace) = (insecure_key(&f), f.trace());
    let honest = ok(prove(&key, statement(), &trace));
    let policy = Policy::insecure_test_only(12);
    let failing = |public: PublicInputs, bytes: &[u8]| {
        let proof = Proof {
            key,
            public,
            bytes: bytes.to_vec(),
        };
        let (_, outer, trace) = wrap(policy, &proof);
        failing_rows(&trace, outer)
    };
    assert_eq!(failing(statement(), &honest), []);
    let mut other = statement();
    other.public_values_hash[31] ^= 1;
    assert_ne!(failing(other, &honest), []);
    // A proof of a false statement by a cheating prover.
    let forged = ok(run(&key, other, &trace, false));
    assert_ne!(failing(other, &forged), []);
    // One change in every part of the proof.
    let step = honest.len() / 40;
    let rejected = (0..honest.len()).into_par_iter().step_by(step).all(|i| {
        let mut bad = honest.clone();
        bad[i | 7] ^= 1;
        !failing(statement(), &bad).is_empty()
    });
    assert!(rejected);
}

/// The builder computes honest values, so a missing check would go unnoticed.
/// It would leave a cell that the prover may choose. Only the cells of the
/// inner proof are free, and every one of them is used.
#[test]
fn only_the_proof_is_free() {
    let f = finished();
    let key = insecure_key(&f);
    let schedule = ok(key.policy.schedule());
    let bytes = ok(prove(&key, statement(), &f.trace()));
    let (_, circuit) = ok(shrink(&key, statement(), &mut ProofReader::new(&bytes)));
    let f = some(circuit.finish(8));
    let (c, l) = (&f.circuit, &f.layout);

    // Cells that some row determines. An equality determines both sides.
    let mut fixed = vec![false; PORTS * l.memory];
    let mut fix = |v: Var| fixed[f.address(v)] = true;
    for g in &c.gates {
        fix(g[3]);
        if g[1..3] == [Var::ONE, Var::ZERO] {
            fix(g[0]);
        }
    }
    c.dots.iter().for_each(|d| fix(d[7]));
    c.sboxes.iter().for_each(|s| fix(s[2]));
    c.digits.iter().for_each(|d| fix(d.output));
    let pairs = (c.equality.iter().map(|e| e[3])).chain(c.folds.iter().flatten().map(|f| f.out));
    pairs.for_each(|v| [v, v.at(1)].into_iter().for_each(&mut fix));

    let free = |from: usize, to: usize| (from..to).filter(|&i| !fixed[i]).count();
    let (n, rounds) = (schedule.log_degree as usize, schedule.num_queries.len());
    let folds: usize = schedule
        .folding_factors
        .iter()
        .map(|&k| usize::from(k))
        .sum();
    let messages = 2 * 3
        + DEGREE * key.layout.row_log
        + (MAIN_OPENINGS + AUX_OPENINGS)
        + 2 * n
        // Roots with their samples, final polynomial, nonces.
        + 3 * (rounds - 1)
        + (1 << (n - folds))
        + rounds;
    // The last block is absorbed for nothing.
    assert_eq!(free(l.tape_in(), l.tape_out() - 4), messages);
    // Leaves, reciprocals for the public words, and the zeros after the eight
    // compressed cells, which are not hashed.
    let leaves = 12 * c.folds[0].len() + 16 * (c.folds[1].len() - 1);
    let used = l.heap() + c.heap_len();
    let compressed = 8;
    assert_eq!(free(l.heap(), used), leaves + PUBLIC_WORDS + compressed);

    // Every free cell has a second reader besides the hash, but the nonces.
    let t = f.trace();
    let reads = |i: usize| {
        let (row, k) = (l.memory_start() + i / PORTS, i % PORTS);
        t.main[slot(row, ctl::ADDRESS + k, l.row_log)].as_u64()
    };
    let unread = (l.tape_in()..l.tape_out() - 4).filter(|&i| reads(i) < 2);
    assert_eq!(unread.count(), rounds);
}

/// The outer statement holds the inner one.
#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "slow; `make test` runs it with optimisation"
)]
fn shrink_passes_the_statement_on() {
    let f = finished();
    let key = insecure_key(&f);
    let bytes = ok(prove(&key, statement(), &f.trace()));
    for word in 0..PUBLIC_WORDS {
        let mut reader = ProofReader::new(&bytes);
        let (outer, mut circuit) = ok(shrink(&key, statement(), &mut reader));
        let mut words = public_words(outer);
        words[word] += Fp::ONE;
        circuit.fixed[PUBLIC_CELL + word] = Ef::from_base(words[word]);
        let t = some(circuit.finish(8)).trace();
        let r = relation_for(&t, &words);
        let rows = violations(&t, &some(auxiliary(&t, &r)), &r);
        let gates = t.layout.gates_start()..t.layout.memory_start();
        let dots = t.layout.dots_start()..t.layout.sboxes_start();
        assert_eq!(rows.len(), 1, "word {word}");
        assert!(gates.contains(&rows[0]) || dots.contains(&rows[0]));
    }
}

/// The circuit asks for the same work as the native verifier.
#[test]
fn missing_work_is_rejected() {
    let f = finished();
    let key = insecure_key(&f);
    let bytes = ok(prove(&key, statement(), &f.trace()));
    let schedule = ok(key.policy.schedule());
    let words = public_words(statement());
    let failing = |bits: &[u8]| {
        let schedule = WhirParams {
            grinding_bits_queries: bits,
            ..schedule
        };
        let mut c = Circuit::new(words);
        let mut reader = ProofReader::new(&bytes);
        let description = ok(key.description());
        crate::recursion::verify(
            &mut c,
            Checks::Legacy,
            key.layout,
            &schedule,
            description,
            (key.program, words),
            &mut reader,
        );
        let t = some(c.finish(8)).trace();
        let rows = failing_rows(&t, statement());
        (rows, t.layout)
    };
    assert_eq!(failing(&[16; 2]).0, []);
    // The proof has only 16 bits of work in one of the rounds.
    let (rows, l) = failing(&[28; 2]);
    assert_ne!(rows, []);
    let digits = l.digits_start()..l.equality_start();
    assert!(rows.iter().all(|r| digits.contains(r)), "{rows:?}");
}

/// Permutations of the verifier's transcript, without the constant protocol
/// description. `soundcalc/soundcalc_wrapper/rvm.py` has the same formula.
fn transcript_permutations(policy: Policy) -> usize {
    let p = ok(policy.schedule());
    let blocks = |elements: usize| (3 * elements).div_ceil(12);
    // Draws after a message whose permutation already yields four.
    let extra = |draws: usize| draws.div_ceil(4) - 1;
    let (n, rows) = (p.log_degree as usize, policy.row_log());
    let folds: usize = p.folding_factors.iter().map(|&k| usize::from(k)).sum();
    let queries = p.num_queries.iter().map(|&q| usize::from(q));
    let rounds = p.folding_factors.len();
    if policy.one_tree() {
        // Statement, root, layers of the lookup argument (the coin of the
        // constraints follows the last), zerocheck, openings. One claimed
        // value, then as below.
        let layers = ok(crate::gkr::layers(rows));
        let gkr = 2 + (1..=layers).map(|i| 2 * i + 2).sum::<usize>();
        return blocks(8 + PUBLIC_WORDS)
            + 1
            + gkr
            + rows * blocks(DEGREE)
            + blocks(MAIN_OPENINGS)
            + 1
            + n
            + 2 * (rounds - 1)
            + blocks(1 << (n - folds))
            + queries.map(|q| 1 + extra(1 + q) + blocks(q)).sum::<usize>();
    }
    // Statement, two roots, zerocheck and openings.
    blocks(8 + PUBLIC_WORDS) + 2 + extra(1 + rows) + rows * blocks(DEGREE)
        + blocks(MAIN_OPENINGS) + blocks(AUX_OPENINGS)
        // Claimed values, folds, roots with their samples, final polynomial.
        + 2 + n + 2 * (rounds - 1) + blocks(1 << (n - folds))
        // Work, positions and answers.
        + queries.map(|q| 1 + extra(1 + q) + blocks(q)).sum::<usize>()
}

#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "slow; `make test` runs it with optimisation"
)]
fn transcript_cost_is_exact() {
    use starkryoshka_merkle::quaternary::{leaves, parents};
    use starkryoshka_transcript::poseidon2::permutations;
    let count = || permutations() - leaves() - parents();
    for row_log in [8, 11, 12] {
        let f = some(sample().finish(row_log));
        let key = insecure_key(&f);
        let proof = ok(prove(&key, statement(), &f.trace()));
        let before = count();
        assert!(key.description().is_ok());
        let description = count() - before;
        let before = count();
        assert_eq!(verify(&key, statement(), &proof), Ok(()));
        let native = count() - before - description;
        assert_eq!(native, transcript_permutations(key.policy) as u64);
        // The circuit has one more, for the last block of outputs.
        let mut reader = ProofReader::new(&proof);
        let (_, circuit) = ok(shrink(&key, statement(), &mut reader));
        assert_eq!(circuit.blocks.len() as u64, native);
    }
    let (key, trace) = one_tree();
    let proof = ok(prove(&key, statement(), &trace));
    let before = count();
    assert!(key.description().is_ok());
    let description = count() - before;
    let before = count();
    assert_eq!(verify(&key, statement(), &proof), Ok(()));
    let native = count() - before - description;
    assert_eq!(native, transcript_permutations(key.policy) as u64);
    // `soundcalc/tests/test_rvm.py` pins the same counts.
    for (policy, count) in [
        (Policy::BRIDGE_N22, 202),
        (Policy::SHRINK_N20, 201),
        (Policy::CORE_SHRINK_N19, 321),
    ] {
        assert_eq!(transcript_permutations(policy), count);
    }
}

/// The test program on the adapter machine.
fn adapter() -> Finished {
    some(sample().finish(Policy::BRIDGE_N22.row_log()))
}
fn adapter_key() -> Key {
    let f = adapter();
    Key {
        policy: Policy::BRIDGE_N22,
        ..insecure_key(&f)
    }
}

#[test]
fn core_shrink_machine_is_fixed() {
    let shrunk = ok(shrink_key(Policy::SHRINK_N20, &adapter_key()));
    assert_eq!(shrunk.layout, Layout::SHRINK_N20);
    assert_eq!(
        shrink_key(Policy::CORE_SHRINK_N19, &shrunk),
        Ok(Key::CORE_SHRINK)
    );
    // Another adapter only changes the statement.
    let mut other = adapter_key();
    other.layout.memory += 1;
    other.program[0] += Fp::ONE;
    let other = ok(shrink_key(Policy::SHRINK_N20, &other));
    assert_ne!(other.program, shrunk.program);
    assert_eq!(
        shrink_key(Policy::CORE_SHRINK_N19, &other),
        Ok(Key::CORE_SHRINK)
    );
    // Occupied rows, before the padding of the first.
    let mut blank = ProofReader::blank();
    let (_, circuit) = ok(shrink(&adapter_key(), statement(), &mut blank));
    assert_eq!(some(circuit.finish(14)).layout.used_rows(), 13_036);
    assert_eq!(Layout::SHRINK_N20.used_rows(), 16_013);
    assert_eq!(Key::CORE_SHRINK.layout.used_rows(), 8_146);
}

/// Machine regression vectors: the digests of
/// the fixed core key. A change here is a new L1 deployment.
#[test]
fn freeze_manifest_v1() {
    let hex = |b: [u8; 32]| {
        b.iter().fold(alloc::string::String::new(), |mut s, x| {
            use core::fmt::Write;
            let _ = write!(s, "{x:02x}");
            s
        })
    };
    let key = Key::CORE_SHRINK;
    let shrink = Key {
        policy: Policy::SHRINK_N20,
        layout: Layout::SHRINK_N20,
        program: [Fp::ZERO; 4],
    };
    assert_eq!(
        hex(encode(ok(shrink.description()))),
        "b1ccdf07af1373d6b5d37b87b0156fd600a6188f53ee83dacb601a8ab3a0a560"
    );
    assert_eq!(
        hex(encode(key.program)),
        "c3fcc7d05fd0d53c169ad17a2989e1c6597057ca78d4f5e730a05bfcba80c8e4"
    );
    assert_eq!(
        hex(encode(ok(key.description()))),
        "bfc42d004de95aa93a064a59bbc6b3613501a8101c9707eb1f1d43b772eb2e6e"
    );
}

/// Production proofs of the chain `n22 -> n20 -> n19`. Regenerate them with
/// `cargo test --release -p starkryoshka-rvm --all-features -- --ignored`.
fn fixture(name: &str) -> std::path::PathBuf {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("fixtures")
        .join(name)
}
const FIXTURES: [&str; 3] = ["adapter_n22.bin", "shrink_n20.bin", "core_n19.bin"];

fn timed_proof(key: &Key, public: PublicInputs, trace: &Trace) -> Vec<u8> {
    let start = std::time::Instant::now();
    let proof = ok(prove(key, public, trace));
    let time = start.elapsed();
    std::println!(
        "2^{} rows: {} bytes, {time:?}",
        key.layout.row_log,
        proof.len()
    );
    proof
}

#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "slow; `make test` runs it with optimisation"
)]
fn production_chain_verifies() {
    let mut inner = Proof {
        key: adapter_key(),
        public: statement(),
        bytes: ok(std::fs::read(fixture(FIXTURES[0]))),
    };
    let policies = [Policy::SHRINK_N20, Policy::CORE_SHRINK_N19];
    for (policy, name) in policies.into_iter().zip(&FIXTURES[1..]) {
        assert_eq!(verify(&inner.key, inner.public, &inner.bytes), Ok(()));
        let (key, public, trace) = wrap(policy, &inner);
        assert_eq!(failing_rows(&trace, public), []);
        let bytes = ok(std::fs::read(fixture(name)));
        inner = Proof { key, public, bytes };
    }
    assert_eq!(inner.key, Key::CORE_SHRINK);
    assert_eq!(verify(&inner.key, inner.public, &inner.bytes), Ok(()));
}

/// Hashes one evaluation domain of `2^27` elements.
#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "slow; `make test` runs it with optimisation"
)]
fn core_shrink_production_proof() {
    let inner = Proof {
        key: ok(shrink_key(Policy::SHRINK_N20, &adapter_key())),
        public: outer_statement(&adapter_key(), statement()),
        bytes: ok(std::fs::read(fixture(FIXTURES[1]))),
    };
    let (key, public, trace) = wrap(Policy::CORE_SHRINK_N19, &inner);
    let proof = timed_proof(&key, public, &trace);
    assert_eq!(verify(&key, public, &proof), Ok(()));
}

/// The statements of the shrink and core fixtures (zkVM byte, program key,
/// output hash) and the program digest of the shrink machine, for outer
/// layers that continue the chain without this crate's test program.
/// `RVM_WRITE_STATEMENT=1` rewrites them.
#[test]
fn chain_statement_fixtures() {
    let machine = ok(shrink_key(Policy::SHRINK_N20, &adapter_key()));
    let shrunk = outer_statement(&adapter_key(), statement());
    let core = outer_statement(&machine, shrunk);
    let encode_statement = |p: PublicInputs| {
        let mut bytes = std::vec![p.zkvm_id as u8];
        bytes.extend(p.program_vkey);
        bytes.extend(p.public_values_hash);
        bytes
    };
    let files = [
        ("shrink_n20.statement", encode_statement(shrunk)),
        ("shrink_n20.program", encode(machine.program).to_vec()),
        ("core_n19.statement", encode_statement(core)),
    ];
    for (name, bytes) in files {
        let path = fixture(name);
        if std::env::var("RVM_WRITE_STATEMENT").as_deref() == Ok("1") {
            ok(std::fs::write(&path, &bytes));
        }
        assert_eq!(ok(std::fs::read(path)), bytes, "{name}");
    }
}

#[test]
#[ignore = "takes minutes and writes the fixtures"]
fn regenerate_production_chain() {
    let (mut key, mut public, mut trace) = (adapter_key(), statement(), adapter().trace());
    ok(std::fs::create_dir_all(fixture("")));
    for (i, name) in FIXTURES.into_iter().enumerate() {
        let bytes = timed_proof(&key, public, &trace);
        assert_eq!(verify(&key, public, &bytes), Ok(()));
        ok(std::fs::write(fixture(name), &bytes));
        if i < 2 {
            let policy = [Policy::SHRINK_N20, Policy::CORE_SHRINK_N19][i];
            let inner = Proof { key, public, bytes };
            (key, public, trace) = wrap(policy, &inner);
        }
    }
}

/// Prove one layer of the production chain and compare it with its fixture.
/// `RVM_LAYER` is 0 for the adapter, 1 for the shrink and 2 for the core.
/// Run it alone under `/usr/bin/time -l` for the peak memory.
/// `RVM_WRITE_LAYER=1` replaces the fixture.
#[test]
#[ignore = "a measurement tool"]
fn measure_layer() {
    let layer: usize = ok(ok(std::env::var("RVM_LAYER")).parse());
    let (mut key, mut public, mut trace) = (adapter_key(), statement(), adapter().trace());
    for (i, policy) in [Policy::SHRINK_N20, Policy::CORE_SHRINK_N19]
        .into_iter()
        .take(layer)
        .enumerate()
    {
        let bytes = ok(std::fs::read(fixture(FIXTURES[i])));
        (key, public, trace) = wrap(policy, &Proof { key, public, bytes });
    }
    let proof = timed_proof(&key, public, &trace);
    assert_eq!(verify(&key, public, &proof), Ok(()));
    if std::env::var("RVM_WRITE_LAYER").as_deref() == Ok("1") {
        ok(std::fs::write(fixture(FIXTURES[layer]), &proof));
    }
    assert_eq!(ok(std::fs::read(fixture(FIXTURES[layer]))), proof);
}

/// Rows of the verifier of each schedule in the file `RVM_SCHEDULES`, one
/// per line: `n b0 m | k.. | d.. | q.. | w..`. Only soundcalc reads `m`.
#[test]
#[ignore = "a measurement tool"]
fn measure_schedules() {
    let path = ok(std::env::var("RVM_SCHEDULES"));
    let text = ok(std::fs::read_to_string(path));
    for line in text.lines().filter(|l| !l.trim().is_empty()) {
        let parts: Vec<Vec<u32>> = line
            .split('|')
            .map(|p| p.split_whitespace().map(|x| ok(x.parse())).collect())
            .collect();
        let leak = |v: &[u32]| -> &'static [u8] {
            let bytes: Vec<u8> = v.iter().map(|&x| ok(u8::try_from(x))).collect();
            alloc::boxed::Box::leak(bytes.into_boxed_slice())
        };
        let [n, b0] = [parts[0][0], parts[0][1]];
        let rounds = parts[1].len();
        let schedule = WhirParams {
            log_degree: n,
            log_inv_rate: b0,
            folding_factors: leak(&parts[1]),
            domain_shrink: leak(&parts[2]),
            num_queries: leak(&parts[3]),
            grinding_bits_queries: leak(&parts[4]),
            num_ood_samples: leak(&vec![1; rounds - 1]),
            ..ok(Policy::SHRINK_N20.schedule())
        };
        let layout = if n == 22 {
            adapter().layout
        } else {
            Layout::SHRINK_N20
        };
        let words = public_words(statement());
        let mut c = Circuit::new(words);
        crate::recursion::verify(
            &mut c,
            Checks::Legacy,
            layout,
            &schedule,
            [Fp::ZERO; 4],
            ([Fp::ZERO; 4], words),
            &mut ProofReader::blank(),
        );
        // The shrink adds one compression and a few equalities.
        let rows = c.finish(13).map_or(0, |f| f.layout.used_rows());
        std::println!("{line} => {rows}");
    }
}

/// A dedicated relation, proved by the same system and shrunk onto the
/// same machines as the generic one.
mod dedicated {
    use super::{
        Ef, Key, Layout, Native, Policy, ProofReader, Relation, RvmError, auxiliary, complete, ext,
        failing_rows, lift, ok, outer_statement, prove, public_words, run, selectors_agree, shrink,
        shrink_key, slot, some, verify, violations,
    };
    use crate::air::{Air, Arith, Inverse, PUBLIC_WORDS, Row, Terms};
    use crate::example::{Counter, statement, trace};
    use crate::layout::{bus, sel};
    use starkryoshka_field::Fp;

    fn key(policy: Policy) -> Key<Counter> {
        Key {
            policy,
            layout: Counter {
                row_log: policy.row_log(),
            },
            program: Counter::PROGRAM,
        }
    }

    #[test]
    fn dedicated_selectors_agree_on_boolean_points() {
        for row_log in [8, 10] {
            selectors_agree(&Counter { row_log });
        }
    }

    /// The counter relation without its tag.
    #[derive(Clone, Copy, Debug, PartialEq)]
    struct Untagged(Counter);

    impl Air for Untagged {
        type Id = [u8; 8];
        fn row_log(&self) -> usize {
            self.0.row_log()
        }
        fn is_valid(&self) -> bool {
            self.0.is_valid()
        }
        fn id(&self) -> Self::Id {
            self.0.id()
        }
        fn tag(&self) -> &'static [u8] {
            b""
        }
        fn selectors_at_row(&self, row: usize) -> [Ef; sel::COUNT] {
            self.0.selectors_at_row(row)
        }
        fn selectors_at_point<A: Arith>(&self, a: &mut A, point: &[A::V]) -> [A::V; sel::COUNT] {
            self.0.selectors_at_point(a, point)
        }
        fn public_sum<A: Arith>(
            &self,
            a: &mut A,
            public: &[A::V; PUBLIC_WORDS],
            beta: &[A::V; bus::WIDTH],
            gamma: A::V,
            inverse: &mut Inverse<'_, A>,
        ) -> Option<A::V> {
            self.0.public_sum(a, public, beta, gamma, inverse)
        }
        fn terms<A: Arith>(
            &self,
            a: &mut A,
            row: &Row<A::V>,
            s: &[A::V; sel::COUNT],
            r: &Relation<A::V>,
        ) -> Terms<A::V> {
            self.0.terms(a, row, s, r)
        }
        fn constraints<A: Arith>(
            &self,
            a: &mut A,
            row: &Row<A::V>,
            s: &[A::V; sel::COUNT],
            r: &Relation<A::V>,
            lookups: impl FnOnce(&mut A, &Terms<A::V>) -> A::V,
        ) -> A::V {
            self.0.constraints(a, row, s, r, lookups)
        }
    }

    #[test]
    fn a_dedicated_air_must_be_tagged() {
        let policy = Policy::insecure_test_only(10);
        assert!(key(policy).description().is_ok());
        let untagged = Key {
            policy,
            layout: Untagged(Counter { row_log: 10 }),
            program: Counter::PROGRAM,
        };
        assert_eq!(untagged.description(), Err(RvmError::Statement));
    }

    #[test]
    fn a_dedicated_air_proves_its_statement_only() {
        let key = key(Policy::insecure_test_only(10));
        let (public, t) = (statement(5, 1 << 10), trace(key.layout, 5));
        let words = public_words(public).map(Ef::from_base);
        let r = some(Relation::new(
            &mut Native,
            &key.layout,
            lift(key.program),
            &words,
            [ext(1000), ext(2000)],
            ext(3000),
            |_, x| x.inv(),
        ));
        assert_eq!(violations(&t, &some(auxiliary(&t, &r)), &r), []);
        let bytes = ok(prove(&key, public, &t));
        assert_eq!(verify(&key, public, &bytes), Ok(()));
        // Another end, start or relation is refused.
        for other in [statement(5, (1 << 10) - 1), statement(6, 1 << 10)] {
            assert!(verify(&key, other, &bytes).is_err());
        }
        let other = Key {
            layout: Counter { row_log: 11 },
            ..key
        };
        assert_eq!(verify(&other, public, &bytes), Err(RvmError::Statement));
        // A dedicated description never equals a generic one.
        let generic = Key {
            policy: key.policy,
            layout: Layout {
                row_log: 10,
                ..Layout::SHRINK_N20
            },
            program: key.program,
        };
        assert_ne!(key.description(), generic.description());
        // A skipped value violates the step on its row and the one before.
        let mut bad = t.clone();
        bad.main[slot(7, 0, 10)] += Fp::ONE;
        assert_eq!(violations(&bad, &some(auxiliary(&bad, &r)), &r), [6, 7]);
        assert_eq!(prove(&key, public, &bad), Err(RvmError::Relation));
        let forged = ok(run(&key, public, &bad, false));
        assert!(verify(&key, public, &forged).is_err());
    }

    #[test]
    #[cfg_attr(
        debug_assertions,
        ignore = "slow; `make test` runs it with optimisation"
    )]
    fn a_dedicated_air_is_shrunk_by_the_recursion_program() {
        let key = key(Policy::insecure_test_only(10));
        let public = statement(5, 1 << 10);
        let bytes = ok(prove(&key, public, &trace(key.layout, 5)));
        let (outer, circuit) = ok(shrink(&key, public, &mut ProofReader::new(&bytes)));
        assert_eq!(outer, outer_statement(&key, public));
        let policy = Policy::insecure_test_only(12);
        let f = ok(complete(policy, circuit));
        let next = Key {
            policy,
            layout: f.layout,
            program: f.program_digest(),
        };
        // The program does not depend on the proof.
        assert_eq!(shrink_key(policy, &key), Ok(next));
        let t = f.trace();
        assert_eq!(failing_rows(&t, outer), []);
        let bytes = ok(prove(&next, outer, &t));
        assert_eq!(verify(&next, outer, &bytes), Ok(()));
    }

    /// The production shrink of a dedicated adapter-height relation is the
    /// fixed n20 machine with its own program, and its verifier is the
    /// unchanged core machine.
    #[test]
    fn a_dedicated_air_shrinks_onto_the_fixed_machines() {
        let inner = key(Policy::BRIDGE_N22);
        let shrunk = ok(shrink_key(Policy::SHRINK_N20, &inner));
        assert_eq!(shrunk.layout, Layout::SHRINK_N20);
        assert_ne!(
            Some(shrunk.program),
            shrink_key(Policy::SHRINK_N20, &super::adapter_key())
                .ok()
                .map(|k| k.program)
        );
        assert_eq!(
            shrink_key(Policy::CORE_SHRINK_N19, &shrunk),
            Ok(Key::CORE_SHRINK)
        );
        let blank = &mut ProofReader::blank();
        let (_, circuit) = ok(shrink(
            &inner,
            statement(0, 1 << Policy::BRIDGE_N22.row_log()),
            blank,
        ));
        let used = some(circuit.finish(14)).layout.used_rows();
        super::std::println!("dedicated n22 verifier: {used} of 16,384 rows");
        assert!(used <= Layout::SHRINK_N20.used_rows());
    }

    /// The I-7 bridge: a generic adapter-height program verifies the
    /// dedicated proof, and its own proof takes the generic path. The
    /// registry chain is then one program longer.
    #[test]
    fn a_dedicated_air_bridges_through_a_generic_adapter() {
        use crate::registry::{Registry, chain_vkey, step};
        use starkryoshka_adapter_common::ZkVmId;
        let inner = key(Policy::BRIDGE_N22);
        let bridge = ok(shrink_key(Policy::BRIDGE_N22, &inner));
        let shrunk = ok(shrink_key(Policy::SHRINK_N20, &bridge));
        assert_eq!(shrunk.layout, Layout::SHRINK_N20);
        assert_eq!(
            shrink_key(Policy::CORE_SHRINK_N19, &shrunk),
            Ok(Key::CORE_SHRINK)
        );
        let public = statement(5, 1 << Policy::BRIDGE_N22.row_log());
        let mut outer = public;
        for program in [inner.program, bridge.program, shrunk.program] {
            assert_eq!(step(&program, &outer.program_vkey), {
                let next = outer_statement(&Key { program, ..inner }, outer);
                next.program_vkey
            });
            outer.program_vkey = step(&program, &outer.program_vkey);
        }
        let chain = [inner.program, bridge.program, shrunk.program];
        assert_eq!(chain_vkey(&chain, &public.program_vkey), outer.program_vkey);
        let mut registry = Registry::new();
        assert_eq!(registry.add_chain(ZkVmId::LeanVm, &chain), Ok(0));
        assert_eq!(
            registry.register(ZkVmId::LeanVm, 0, &public.program_vkey),
            Ok(outer.program_vkey)
        );
        assert_eq!(
            registry.lookup(&outer).map(|e| (e.chain, e.vkey)),
            Some((0, public.program_vkey))
        );
    }
}

/// Differential vectors of the L1 registry (`tarn/l1-verifier/contracts/registry`):
/// depth 2 and 3 chains from the production fixtures, an aliased key and
/// field-boundary lanes. `RVM_WRITE_STATEMENT=1 RVM_REGISTRY_VECTORS_OUTPUT=<path>` exports the
/// file; otherwise the checked-in file must match.
#[test]
fn registry_vectors_match_the_solidity_fixture() {
    use crate::proof::canonical;
    use crate::registry::{chain_vkey, step};
    use starkryoshka_field::MODULUS;
    use starkryoshka_transcript::poseidon2::encode;
    let hex = |b: &[u8; 32]| {
        b.iter()
            .fold(alloc::string::String::from("0x"), |mut s, x| {
                use core::fmt::Write;
                let _ = write!(s, "{x:02x}");
                s
            })
    };
    let read = |name: &str| ok(std::fs::read(fixture(name)));
    let shrink = some(starkryoshka_transcript::poseidon2::decode(&some(
        read("shrink_n20.program").as_slice().try_into().ok(),
    )));
    let adapter = adapter_key().program;
    let third = Key::CORE_SHRINK.program;
    let vk = statement().program_vkey;
    let mut small = vk;
    small[16..24].copy_from_slice(&7u64.to_be_bytes());
    let mut alias = vk;
    alias[16..24].copy_from_slice(&(MODULUS + 7).to_be_bytes());
    let top = [0xff; 32];
    let two = [adapter, shrink];
    let three = [adapter, shrink, third];
    assert_eq!(canonical(&alias), small);
    assert_eq!(chain_vkey(&two, &alias), chain_vkey(&two, &small));
    // The dedicated Counter chain of the Counter fixture.
    let counter = crate::example::Counter::PROGRAM;
    let counter_shrink = ok(shrink_key(
        Policy::SHRINK_N20,
        &Key {
            policy: Policy::BRIDGE_N22,
            layout: crate::example::Counter {
                row_log: Policy::BRIDGE_N22.row_log(),
            },
            program: counter,
        },
    ))
    .program;
    let counter_vk = crate::example::statement(5, 1 << Policy::BRIDGE_N22.row_log()).program_vkey;
    let v_counter = chain_vkey(&[counter, counter_shrink], &counter_vk);
    let statement = ok(std::fs::read(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../l1-verifier/fixtures/counter.statement"),
    ));
    assert_eq!(&statement[1..33], &v_counter[..]);
    let entries = [
        ("adapter", encode(adapter)),
        ("shrink", encode(shrink)),
        ("third", encode(third)),
        ("vk", vk),
        ("step", step(&adapter, &vk)),
        ("v2", chain_vkey(&two, &vk)),
        ("v3", chain_vkey(&three, &vk)),
        ("small", small),
        ("alias", alias),
        ("vSmall", chain_vkey(&two, &small)),
        ("top", top),
        ("topCanonical", canonical(&top)),
        ("vTop", chain_vkey(&two, &top)),
        ("counterAdapter", encode(counter)),
        ("counterShrink", encode(counter_shrink)),
        ("counterVk", counter_vk),
        ("vCounter", v_counter),
    ];
    // 256 random steps (xorshift64, fixed seed): canonical programs, keys
    // with any lanes, every fourth with a lane in the aliased range.
    let mut state = 0x9e37_79b9_7f4a_7c15_u64;
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    let mut steps = [const { alloc::vec::Vec::new() }; 3];
    for i in 0..256 {
        let program: [Fp; 4] = core::array::from_fn(|_| Fp::from_u64(next()));
        let mut key = [0u8; 32];
        for lane in key.as_chunks_mut::<8>().0 {
            *lane = next().to_be_bytes();
        }
        if i % 4 == 0 {
            let lane = 8 * (i / 4 % 4);
            let low = next() % ((1 << 32) - 1);
            key[lane..lane + 8].copy_from_slice(&(MODULUS + low).to_be_bytes());
        }
        steps[0].push(hex(&encode(program)));
        steps[1].push(hex(&key));
        steps[2].push(hex(&step(&program, &key)));
    }
    let mut json = alloc::string::String::from("{\n");
    for (name, list) in ["stepPrograms", "stepKeys", "stepOutputs"]
        .iter()
        .zip(&steps)
    {
        let _ = core::fmt::Write::write_fmt(
            &mut json,
            format_args!("  \"{name}\": [\"{}\"],\n", list.join("\", \"")),
        );
    }
    for (i, (k, v)) in entries.iter().enumerate() {
        let comma = if i + 1 == entries.len() { "" } else { "," };
        let _ = core::fmt::Write::write_fmt(
            &mut json,
            format_args!("  \"{k}\": \"{}\"{comma}\n", hex(v)),
        );
    }
    json += "}\n";
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../l1-verifier/fixtures/registry.json");
    if std::env::var("RVM_WRITE_STATEMENT").as_deref() == Ok("1")
        && let Ok(out) = std::env::var("RVM_REGISTRY_VECTORS_OUTPUT")
    {
        ok(std::fs::write(out, &json));
    }
    assert_eq!(ok(std::fs::read_to_string(path)), json);
}

/// The registry model on the production chain fixtures: the generic chain
/// `[adapter, shrink n20]` maps the adapter statement to the statement that
/// the core proves.
#[test]
fn the_registry_chain_matches_the_production_fixtures() {
    use crate::registry::{Registry, RegistryError, chain_vkey, step};
    use starkryoshka_transcript::poseidon2::encode;
    let read = |name: &str| ok(std::fs::read(fixture(name)));
    let decode = |b: &[u8]| {
        some(starkryoshka_transcript::poseidon2::decode(&some(
            b.try_into().ok(),
        )))
    };
    let statement_of = |b: Vec<u8>| -> PublicInputs {
        assert_eq!((b.len(), b[0]), (65, ZkVmId::LeanVm as u8));
        PublicInputs {
            zkvm_id: ZkVmId::LeanVm,
            program_vkey: some(b[1..33].try_into().ok()),
            public_values_hash: some(b[33..].try_into().ok()),
        }
    };
    let adapter = adapter_key().program;
    let shrink = decode(&read("shrink_n20.program"));
    let middle = statement_of(read("shrink_n20.statement"));
    let core = statement_of(read("core_n19.statement"));
    let vk = statement().program_vkey;
    assert_eq!(step(&adapter, &vk), middle.program_vkey);
    assert_eq!(chain_vkey(&[adapter, shrink], &vk), core.program_vkey);

    // The step is the eight-cell leaf digest that the shrink program uses.
    let cells: Vec<Ef> = adapter
        .iter()
        .chain(&crate::proof::lanes(&vk))
        .map(|&x| Ef::from_base(x))
        .collect();
    assert_eq!(step(&adapter, &vk), encode(leaf_digest(&cells)));

    let mut registry = Registry::new();
    let lean = ZkVmId::LeanVm;
    assert_eq!(
        registry.add_chain(lean, &[]),
        Err(RegistryError::ChainLength)
    );
    assert_eq!(
        registry.add_chain(lean, &[adapter; 9]),
        Err(RegistryError::ChainLength)
    );
    assert_eq!(registry.add_chain(lean, &[adapter, shrink]), Ok(0));
    assert_eq!(
        registry.add_chain(lean, &[adapter, shrink]),
        Err(RegistryError::DuplicateChain)
    );
    // No chain is a proper suffix of another of the same zkVM, either way.
    for suffix in [&[shrink][..], &[shrink, adapter, shrink][..]] {
        assert_eq!(
            registry.add_chain(lean, suffix),
            Err(RegistryError::SuffixChain)
        );
    }
    // Append-only: a second chain gets the next index; the first is kept.
    assert_eq!(registry.add_chain(lean, &[shrink, adapter]), Ok(1));
    assert_eq!(registry.chain(lean, 0), Some(&[adapter, shrink][..]));
    assert_eq!(
        registry.register(ZkVmId::Sp1, 0, &vk),
        Err(RegistryError::UnknownChain)
    );
    assert_eq!(
        registry.register(lean, 2, &vk),
        Err(RegistryError::UnknownChain)
    );
    assert_eq!(registry.lookup(&core), None);

    // Front-running with an alias of `vk` (a lane plus `p`) registers the
    // canonical key, so the honest registration finds it already there and
    // the entry is the one the honest party wanted.
    let mut alias = vk;
    let lane = u64::from_be_bytes(some(alias[24..].try_into().ok()));
    assert!(lane < (1 << 32) - 1);
    alias[24..].copy_from_slice(&(lane + starkryoshka_field::MODULUS).to_be_bytes());
    assert_ne!(alias, vk);
    assert_eq!(registry.register(lean, 0, &alias), Ok(core.program_vkey));
    // Registering the same entry again is idempotent.
    assert_eq!(registry.register(lean, 0, &vk), Ok(core.program_vkey));
    let entry = some(registry.lookup(&core));
    assert_eq!((entry.zkvm, entry.chain, entry.vkey), (lean as u8, 0, vk));
    assert_eq!(registry.key_of(lean, 0, &alias), Some(core.program_vkey));
    assert_eq!(registry.key_of(lean, 1, &vk), None);
    // The same key behind the other chain is another chain key.
    let v1 = ok(registry.register(lean, 1, &vk));
    assert_eq!(v1, chain_vkey(&[shrink, adapter], &vk));
    assert_eq!(registry.key_of(lean, 1, &vk), Some(v1));
    // Another zkVM, another key or a noncanonical form of V: the last is
    // read by its words, like the L1 verifier reads it.
    let other = PublicInputs {
        zkvm_id: ZkVmId::Sp1,
        ..core
    };
    assert_eq!(registry.lookup(&other), None);
    // A zkVM that shares the chain registers the same key independently:
    // entries are keyed by (zkvm, V), so neither locks the other out.
    assert_eq!(registry.add_chain(ZkVmId::Sp1, &[adapter, shrink]), Ok(0));
    assert_eq!(
        registry.register(ZkVmId::Sp1, 0, &vk),
        Ok(core.program_vkey)
    );
    let shared = some(registry.lookup(&other));
    assert_eq!((shared.zkvm, shared.chain), (ZkVmId::Sp1 as u8, 0));
    assert_eq!(some(registry.lookup(&core)).zkvm, lean as u8);
    let mut wrong = core;
    wrong.program_vkey[31] ^= 1;
    assert_eq!(registry.lookup(&wrong), None);
}
