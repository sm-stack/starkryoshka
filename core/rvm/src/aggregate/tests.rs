//! The aggregate relation, its commitment and cheating provers.

extern crate std;

mod checks;
mod four;
mod lean_air;
mod lean_certificate;
mod lean_export;

use super::{
    build::{circuit, commit, leaf as leaf_cells},
    *,
};
use crate::{
    air::{CHIP_CONSTRAINTS, CONSTRAINTS, Native, TRANSCRIPT_TAG, evaluate, lift, terms},
    circuit::{Circuit, Var, leaf_digest},
    gadgets::U,
    layout::{DEGREE, MAX_CELLS, PORTS, TERMS},
    proof::{prove, public_words, run, verify},
    recursion::{
        Checks, ProofReader, Statement, complete, outer_statement, shrink, shrink_key, shrink_with,
    },
    registry::Registry,
    tests::{ext, ok, selectors_agree, some},
    witness::{Trace, auxiliary, violations},
};
use alloc::{format, string::String, vec, vec::Vec};
use core::fmt::Write;
use starkryoshka_field::MODULUS;
use starkryoshka_transcript::poseidon2::decode;

/// Statement with arbitrary words.
fn public(zkvm_id: ZkVmId, seed: u64) -> PublicInputs {
    let word = |k| encode(core::array::from_fn(|i| Fp::from_u64(seed * k + i as u64)));
    PublicInputs {
        zkvm_id,
        program_vkey: word(1_000_003),
        public_values_hash: word(77_777_777_777),
    }
}

fn relation<M: Air>(t: &Trace<M>, words: &[Fp; PUBLIC_WORDS]) -> Relation<Ef> {
    some(Relation::new(
        &mut Native,
        &t.layout,
        lift(t.program),
        &words.map(Ef::from_base),
        [ext(1000), ext(2000)],
        ext(3000),
        |_, x| x.inv(),
    ))
}
/// Violated rows. The last row checks the bus.
fn failing<M: Air>(t: &Trace<M>, claim: PublicInputs) -> Vec<usize> {
    let r = relation(t, &public_words(claim));
    violations(t, &some(auxiliary(t, &r)), &r)
}

/// Two different programs of one shape.
struct Proof {
    key: Key,
    public: PublicInputs,
    bytes: Vec<u8>,
}
fn prove_child(constant: u64, public: PublicInputs) -> Proof {
    let mut c = Circuit::new(public_words(public));
    let head = c.absorb(&[ext(constant), ext(2), ext(3)]);
    let draw = c.draw();
    let k = c.base(Fp::from_u64(constant));
    let v = c.fma(head, draw, k);
    c.inverse(v);
    let f = some(c.finish(8));
    let key = Key {
        policy: Policy::insecure_test_only(8),
        layout: f.layout,
        program: f.program_digest(),
    };
    let bytes = ok(prove(&key, public, &f.trace()));
    assert_eq!(verify(&key, public, &bytes), Ok(()));
    Proof { key, public, bytes }
}
fn children() -> [Proof; ARITY] {
    let [a, b] = [(5, ZkVmId::Zisk, 1), (6, ZkVmId::Sp1, 2)]
        .map(|(constant, id, seed)| prove_child(constant, public(id, seed)));
    assert_eq!(a.key.layout, b.key.layout);
    assert_ne!(a.key.program, b.key.program);
    [a, b]
}
fn child(p: &Proof) -> Child<'_> {
    Child {
        program: p.key.program,
        public: p.public,
        proof: ProofReader::new(&p.bytes),
    }
}
fn leaves_of(children: &[Child; ARITY]) -> [AggregateLeaf; ARITY] {
    children.map(|c| AggregateLeaf::new(&c.program, c.public))
}

const POLICY: Policy = Policy::insecure_test_only(13);
fn machine(layout: Layout, claim: PublicInputs, children: [Child; ARITY]) -> Machine {
    let shape = (Policy::insecure_test_only(8), layout);
    ok(Machine::new(POLICY, ok(circuit(shape, claim, children))))
}

/// Used rows, digit rows, gate rows and memory rows of the shrink program for
/// `key`, before its padding to [`Layout::SHRINK_N20`].
fn footprint<M: Air>(key: &Key<M>) -> [usize; 4] {
    let blank = &mut ProofReader::blank();
    let (_, c) = ok(shrink(key, public(ZkVmId::Aggregate, 1), blank));
    let used = some(c.finish(14)).layout;
    for (used, room) in used.sizes().into_iter().zip(Layout::SHRINK_N20.sizes()) {
        assert!(used <= room);
    }
    [used.used_rows(), used.digits, used.gates, used.memory]
}

#[test]
fn aggregate_machine_is_fixed() {
    assert_eq!(key(), Ok(Aggregate::KEY));
    let air = Aggregate::KEY.layout;
    let l = air.layout;
    assert!(air.is_valid());
    assert_eq!((l.used_rows(), PORTS * l.memory), (16_630, 12_672));
    assert!(l.used_rows() <= 1 << 16 && PORTS * l.memory <= MAX_CELLS);
    // `soundcalc/tests/test_aggregate.py` reads these numbers.
    assert_eq!(l.transcript, 2 * air.restart + 1);

    // The unchanged machines above it.
    let shrunk = ok(shrink_key(Policy::SHRINK_N20, &Aggregate::KEY));
    assert_eq!(shrunk.layout, Layout::SHRINK_N20);
    assert_eq!(shrunk.program, Aggregate::SHRINK_PROGRAM);
    assert_eq!(
        shrink_key(Policy::CORE_SHRINK_N19, &shrunk),
        Ok(Key::CORE_SHRINK)
    );
    // Of 16,384 rows, 160 digit rows, 961 gate rows and 1,160 memory rows.
    assert_eq!(footprint(&Aggregate::KEY), [13_820, 158, 906, 600]);

    // Neither key accepts the schedule of the other.
    let descriptions = [
        ok(Aggregate::KEY.description()),
        ok(Key {
            policy: Policy::BRIDGE_N22,
            ..Aggregate::KEY
        }
        .description()),
        ok(Key {
            policy: Policy::AGG_BRIDGE_N22,
            layout: l,
            program: Aggregate::KEY.program,
        }
        .description()),
        ok(Key {
            layout: Aggregate {
                restart: air.restart + 1,
                ..air
            },
            ..Aggregate::KEY
        }
        .description()),
        ok(Child::key([Fp::ZERO; 4]).description()),
        ok(Key {
            policy: Policy::SHRINK_N20,
            ..Child::key([Fp::ZERO; 4])
        }
        .description()),
    ];
    for (i, a) in descriptions.iter().enumerate() {
        assert!(descriptions[..i].iter().all(|b| a != b));
    }
    for restart in [0, l.transcript, usize::MAX] {
        assert!(!Aggregate { restart, ..air }.is_valid());
    }
}

/// Degree of a polynomial from its values at `0, 1, ...`.
fn degree(mut values: Vec<Ef>) -> usize {
    let (mut order, mut last) = (0, 0);
    while !values.is_empty() {
        if values.iter().any(|&v| v != Ef::ZERO) {
            last = order;
        }
        values = values.windows(2).map(|w| w[1] - w[0]).collect();
        order += 1;
    }
    assert!(last + 1 < order, "too few values");
    last
}

/// The numbers that `soundcalc_wrapper/aggregate.py` charges, measured on the
/// constraint polynomial at random points.
#[test]
fn aggregate_relation_size() {
    relation_size(&Aggregate::KEY);
}

fn relation_size<M: Air>(key: &Key<M>) {
    let air = key.layout;
    let point = |seed: u64| {
        let cell = |i: usize| ext(seed * (i as u64 + 3) * (i as u64 + 7) + i as u64);
        let row = Row::new(
            cell,
            |i| cell(100 + i),
            |i| cell(200 + i),
            |i| cell(300 + i),
        );
        (
            row,
            core::array::from_fn::<_, { sel::COUNT }, _>(|i| cell(400 + i)),
        )
    };
    let relation = |beta, alpha| {
        some(Relation::new(
            &mut Native,
            &air,
            lift(key.program),
            &core::array::from_fn(|i| ext(50 + i as u64)),
            [beta, ext(2000)],
            alpha,
            |_, x| x.inv(),
        ))
    };
    let (row, s) = point(11);
    let at = |i: usize| Ef::from_u64(i as u64);
    // Every power of alpha batches one constraint.
    let values = (0..100).map(|i| evaluate(&air, &mut Native, &row, &s, &relation(ext(1), at(i))));
    assert_eq!(degree(values.collect()) + 1, CONSTRAINTS);
    assert_eq!((CONSTRAINTS, CHIP_CONSTRAINTS), (82, 68));
    // Along a line through two rows, with their selectors.
    let (other, t) = point(23);
    let r = relation(ext(1), ext(9));
    let values = (0..14).map(|i| {
        let mix = |a: Ef, b: Ef| a + at(i) * (b - a);
        let row = Row {
            main: core::array::from_fn(|c| mix(row.main[c], other.main[c])),
            next: core::array::from_fn(|c| mix(row.next[c], other.next[c])),
            sum: core::array::from_fn(|c| mix(row.sum[c], other.sum[c])),
            pairs: core::array::from_fn(|k| {
                core::array::from_fn(|c| mix(row.pairs[k][c], other.pairs[k][c]))
            }),
            sum_next: core::array::from_fn(|c| mix(row.sum_next[c], other.sum_next[c])),
        };
        let s = core::array::from_fn(|c| mix(s[c], t[c]));
        evaluate(&air, &mut Native, &row, &s, &r)
    });
    assert_eq!(degree(values.collect()), DEGREE);
    assert_eq!(DEGREE, 8);
    // Every row has this many lookup terms, of this degree in beta.
    let lookups = |beta| terms(&air, &row, &s, &relation(beta, ext(9)));
    assert!(lookups(ext(1)).num.iter().all(|&n| n != Ef::ZERO));
    assert_eq!(TERMS, 24);
    let most = (0..TERMS).map(|k| degree((0..12).map(|i| lookups(at(i)).den[k]).collect()));
    assert_eq!(most.max(), Some(7));
}

/// The whole relation: different programs, keys, zkVMs and outputs.
#[test]
fn heterogeneous_children_end_to_end() {
    let proofs = children();
    let layout = proofs[0].key.layout;
    let kids = [child(&proofs[0]), child(&proofs[1])];
    let leaves = leaves_of(&kids);
    let claim = ok(aggregate_statement(&leaves));
    let honest = machine(layout, claim, kids);
    let (key, trace) = (honest.key(POLICY), honest.trace());
    assert_eq!(failing(&trace, claim), []);
    // The program depends on neither proofs nor statements.
    let blank = machine(layout, claim, [Child::blank(); ARITY]);
    assert_eq!(blank.key(POLICY), key);
    selectors_agree(&key.layout);

    let bytes = ok(prove(&key, claim, &trace));
    assert_eq!(verify(&key, claim, &bytes), Ok(()));
    let mut moved = key;
    moved.layout.restart += 1;
    assert!(verify(&moved, claim, &bytes).is_err());
    let swapped = ok(aggregate_statement(&[leaves[1], leaves[0]]));
    assert_eq!(prove(&key, swapped, &trace), Err(RvmError::Relation));
    let forged = ok(run(&key, swapped, &trace, false));
    assert_eq!(verify(&key, swapped, &forged), Err(RvmError::Relation));

    // The recursion program verifies the relation, restart included.
    let (outer, c) = ok(shrink(&key, claim, &mut ProofReader::new(&bytes)));
    assert_eq!(outer, outer_statement(&key, claim));
    let shrunk = ok(complete(Policy::insecure_test_only(12), c));
    assert_eq!(failing(&shrunk.trace(), outer), []);
    // So does the one with every check, which the policy of a real aggregate
    // selects.
    let reader = &mut ProofReader::new(&bytes);
    let (_, c) = ok(shrink_with(Checks::Powers, &key, claim, reader));
    let strict = ok(complete(Policy::insecure_test_only(12), c));
    assert_eq!(failing(&strict.trace(), outer), []);
    assert_ne!(strict.program_digest(), shrunk.program_digest());
    let (_, c) = ok(shrink(&moved, claim, &mut ProofReader::new(&bytes)));
    let shrunk = ok(complete(Policy::insecure_test_only(12), c));
    assert_ne!(failing(&shrunk.trace(), outer_statement(&moved, claim)), []);
}

/// Only the honest claim about two valid children satisfies the relation.
#[test]
fn every_other_claim_is_rejected() {
    let proofs = children();
    let layout = proofs[0].key.layout;
    let kids = [child(&proofs[0]), child(&proofs[1])];
    let leaves = leaves_of(&kids);
    let hash = |leaves: &[AggregateLeaf]| PublicInputs {
        public_values_hash: ok(aggregate_public_hash(leaves)),
        ..ok(aggregate_statement(&leaves_of(&kids)))
    };
    let [a, b] = leaves;
    let mut claims = vec![
        ("order", hash(&[b, a])),
        ("first twice", hash(&[a, a])),
        ("second twice", hash(&[b, b])),
        ("four leaves", hash(&[a, b, a, b])),
    ];
    for i in 0..ARITY {
        let mut edit = |name, f: fn(&mut AggregateLeaf)| {
            let mut leaves = leaves;
            f(&mut leaves[i]);
            claims.push((name, hash(&leaves)));
        };
        edit("zkvm", |l| l.zkvm_id = ZkVmId::Airbender);
        edit("chain key", |l| l.chain_vkey[31] ^= 1);
        edit("first lane", |l| l.chain_vkey[7] ^= 1);
        edit("public values", |l| l.public_values_hash[31] ^= 1);
        edit("first value", |l| l.public_values_hash[7] ^= 1);
        // The key of a child without its last program.
        let mut leaves = leaves;
        leaves[i].chain_vkey = kids[i].public.program_vkey;
        claims.push(("short chain", hash(&leaves)));
    }
    let own = hash(&leaves);
    claims.push((
        "aggregate zkvm",
        PublicInputs {
            zkvm_id: ZkVmId::LeanVm,
            ..own
        },
    ));
    let mut other = own;
    other.program_vkey[31] ^= 1;
    claims.push(("aggregate key", other));
    for (name, claim) in claims {
        let m = machine(layout, claim, kids);
        let rows = failing(&m.trace(), claim);
        // Only the comparison with the public words fails.
        let l = m.trace().layout.layout;
        assert_ne!(rows, [], "{name}");
        assert!(
            rows.iter()
                .all(|r| (l.dots_start()..l.memory_start()).contains(r)),
            "{name}: {rows:?}"
        );
    }
}

/// A child is verified under the statement and program that enter its leaf.
#[test]
fn tampered_children_are_rejected() {
    let proofs = children();
    let layout = proofs[0].key.layout;
    let kids = [child(&proofs[0]), child(&proofs[1])];
    let mut bad_bytes = proofs[1].bytes.clone();
    let last = bad_bytes.len() - 1;
    bad_bytes[last] ^= 1;
    let mut cases = Vec::new();
    for i in 0..ARITY {
        let mut edit = |name, f: fn(&mut Child)| {
            let mut kids = kids;
            f(&mut kids[i]);
            cases.push((name, kids));
        };
        edit("zkvm", |c| c.public.zkvm_id = ZkVmId::LeanVm);
        edit("key", |c| c.public.program_vkey[31] ^= 1);
        edit("public values", |c| c.public.public_values_hash[31] ^= 1);
        edit("program", |c| c.program[3] += Fp::ONE);
    }
    let mut kids_with_bad_proof = kids;
    kids_with_bad_proof[1].proof = ProofReader::new(&bad_bytes);
    cases.push(("proof", kids_with_bad_proof));
    let mut exchanged = kids;
    (exchanged[0].proof, exchanged[1].proof) = (kids[1].proof, kids[0].proof);
    cases.push(("exchanged proofs", exchanged));
    for (name, kids) in cases {
        // The claim matches the altered child, so only its proof fails.
        let claim = ok(aggregate_statement(&leaves_of(&kids)));
        let trace = machine(layout, claim, kids).trace();
        assert_ne!(failing(&trace, claim), [], "{name}");
    }
}

/// The same statement twice is a valid batch, with a commitment of its own.
#[test]
fn duplicates_are_visible() {
    let [a, b] = children();
    let layout = a.key.layout;
    let twice = [child(&a), child(&a)];
    let claim = ok(aggregate_statement(&leaves_of(&twice)));
    assert_eq!(failing(&machine(layout, claim, twice).trace(), claim), []);
    let distinct = ok(aggregate_statement(&leaves_of(&[child(&a), child(&b)])));
    assert_ne!(claim, distinct);
}

#[test]
fn an_aggregate_is_not_a_child() {
    let mut nested = Child::blank();
    nested.public.zkvm_id = ZkVmId::Aggregate;
    for kids in [[Child::blank(), nested], [nested, Child::blank()]] {
        assert_eq!(aggregate(kids).err(), Some(RvmError::Statement));
    }
    // The circuit refuses it as well.
    let proofs = [
        prove_child(5, public(ZkVmId::Aggregate, 1)),
        prove_child(6, public(ZkVmId::Sp1, 2)),
    ];
    let kids = [child(&proofs[0]), child(&proofs[1])];
    let claim = PublicInputs {
        zkvm_id: ZkVmId::Aggregate,
        program_vkey: AGGREGATE_VKEY_V1,
        public_values_hash: ok(commitment(&leaves_of(&kids))),
    };
    let trace = machine(proofs[0].key.layout, claim, kids).trace();
    let l = trace.layout.layout;
    let rows = failing(&trace, claim);
    assert_eq!(rows.len(), 1);
    assert!((l.gates_start()..l.memory_start()).contains(&rows[0]));
}

/// No native helper commits to an aggregate, at any position.
#[test]
fn aggregate_leaves_are_rejected() {
    let leaf = |id| AggregateLeaf::new(&[Fp::TWO; 4], public(id, 1));
    let (plain, nested) = (leaf(ZkVmId::LeanVm), leaf(ZkVmId::Aggregate));
    for pair in [[nested, plain], [plain, nested], [nested, nested]] {
        assert_eq!(aggregate_public_hash(&pair), Err(RvmError::Statement));
        assert_eq!(aggregate_statement(&pair), Err(RvmError::Statement));
        assert_eq!(aggregate_l1_statement(&pair), Err(RvmError::Statement));
    }
    let last = [plain, plain, plain, nested];
    assert_eq!(aggregate_public_hash(&last), Err(RvmError::Statement));
    assert!(aggregate_public_hash(&[plain; 4]).is_ok());
}

/// The program of a child depends on the schedule of its bridge and not on its
/// own. With the weaker bridge it is the program of the single chain, so only
/// the leaf key tells a consumer which bridge was used.
#[test]
fn the_leaf_key_binds_the_bridge_schedule() {
    let program = |shrink, policy| {
        let bridge = Key {
            policy,
            layout: Aggregate::KEY.layout.layout,
            program: [Fp::TWO; 4],
        };
        ok(shrink_key(shrink, &bridge)).program
    };
    let weak = program(Policy::AGG_SHRINK_N20, Policy::BRIDGE_N22);
    let strong = program(Policy::AGG_SHRINK_N20, Policy::AGG_BRIDGE_N22);
    assert_ne!(weak, strong);
    // The program does not depend on the work of the proof that it makes.
    assert_eq!(weak, program(Policy::SHRINK_N20, Policy::BRIDGE_N22));
    assert_eq!(strong, program(Policy::SHRINK_N20, Policy::AGG_BRIDGE_N22));
}

/// Each first proof of VM ID 3 gives one of two bridge layouts, by its size.
/// Its leaf chain ends in the pinned program of that size, and its single chain
/// in neither. The key of the client does not matter.
#[cfg(feature = "gkr-keccak")]
#[test]
fn leaf_shrink_programs_cover_both_first_proof_sizes() {
    use crate::{
        gkr_keccak::{BlueprintSchedule, GkrKeccakMembership},
        leanpcs::{LeanPcsMembership, RateProfile},
        leanvm::LeanVm,
        proof::late,
        recursion::late::bridge,
    };
    fn check(air: &impl late::Air) -> bool {
        let word = |i: u64| Fp::from_u64(i.wrapping_mul(0x9e37_79b9_7f4a_7c15) % MODULUS);
        let digest = |i| core::array::from_fn(|k| word(4 * i + k as u64 + 1));
        assert_eq!(air.zkvm_id(), ZkVmId::LeanVm);
        let large = air.schedule() == late::N26;
        assert!(large || air.schedule() == late::N25);
        for seed in [0u8, 2] {
            let iv = [seed; 32];
            let seed = u64::from(seed);
            let key = late::Key {
                iv,
                bytecode: digest(seed),
                fixed: (digest(seed + 1), Fp::from_u64(seed)),
            };
            let public = PublicInputs {
                zkvm_id: air.zkvm_id(),
                program_vkey: ok(key.vk(air)),
                public_values_hash: [0; 32],
            };
            let (_, blank) = ok(bridge(air, &key, public, None));
            let bridge = ok(complete(Policy::AGG_BRIDGE_N22, blank));
            let last = |policy| {
                let bridge = Key {
                    policy,
                    layout: bridge.layout,
                    program: bridge.program_digest(),
                };
                ok(shrink_key(Policy::AGG_SHRINK_N20, &bridge)).program
            };
            let expected = [AGG_SHRINK_PROGRAM, AGG_SHRINK_N26_PROGRAM];
            assert_eq!(last(Policy::AGG_BRIDGE_N22), expected[usize::from(large)]);
            assert!(!expected.contains(&last(Policy::BRIDGE_N22)));
            let used = footprint(&Key {
                policy: Policy::AGG_BRIDGE_N22,
                layout: bridge.layout,
                program: bridge.program_digest(),
            });
            let expected = [[13_814, 158, 897, 599], [13_832, 158, 899, 600]];
            assert_eq!(used, expected[usize::from(large)]);
        }
        large
    }
    assert!(!check(&LeanVm));
    for rate in [RateProfile::Rate16, RateProfile::Rate4] {
        assert_eq!(check(&LeanPcsMembership(rate)), rate == RateProfile::Rate4);
        for size in BlueprintSchedule::ALL {
            let large = check(&GkrKeccakMembership(rate, size));
            assert_eq!(large, size == BlueprintSchedule::N26);
        }
    }
}

/// `AggregatePublic.sol` holds the same programs. The batch of an N26 and an
/// N25 leaf is the one of `testN26Leaf` in `Aggregate.t.sol`.
#[test]
fn leaf_shrink_programs_match_solidity() {
    let hex = |bytes: [u8; 32]| {
        bytes.iter().fold(String::from("0x"), |mut out, byte| {
            let _ = write!(out, "{byte:02x}");
            out
        })
    };
    let source = include_str!("../../../../contracts/contracts/src/AggregatePublic.sol");
    let source = source.split_whitespace().collect::<Vec<_>>().join(" ");
    let programs = [
        ("AGG_SHRINK_PROGRAM", AGG_SHRINK_PROGRAM),
        ("AGG_SHRINK_N26_PROGRAM", AGG_SHRINK_N26_PROGRAM),
    ];
    for (name, program) in programs {
        let line = format!("constant {name} = {};", hex(encode(program)));
        assert!(source.contains(&line), "{line}");
    }
    let leaf = |last, public_values_hash| {
        let below = [[0x11; 32], [0x22; 32]].map(|p| some(decode(&p)));
        AggregateLeaf {
            zkvm_id: ZkVmId::LeanVm,
            chain_vkey: chain_vkey(&[below[0], below[1], last], &[0x33; 32]),
            public_values_hash,
        }
    };
    let batch = [
        leaf(AGG_SHRINK_N26_PROGRAM, [0x44; 32]),
        leaf(AGG_SHRINK_PROGRAM, [0x55; 32]),
    ];
    assert_eq!(
        hex(ok(aggregate_public_hash(&batch))),
        "0xaf92dd3ddacbd08aad57f67e7b7cfcd2640a2ca302e39a6e93c2c2d13bc61487"
    );
}

/// Two transcripts. The second starts from `capacity`.
fn restarted(capacity: [Fp; 4]) -> Trace<Aggregate> {
    let mut c = Circuit::new(public_words(public(ZkVmId::LeanVm, 1)));
    c.absorb(&[ext(1), ext(2), ext(3), ext(4), ext(5)]);
    c.draw();
    c.restart();
    c.state[12..].copy_from_slice(&capacity);
    c.absorb(&[ext(6), ext(7)]);
    c.draw();
    ok(Machine::new(Policy::insecure_test_only(8), c)).trace()
}

/// The constraints fix the capacity at the restart, on that row alone.
#[test]
fn the_second_transcript_starts_empty() {
    let claim = public(ZkVmId::LeanVm, 1);
    let empty = [TRANSCRIPT_TAG, Fp::ZERO, Fp::ZERO, Fp::ZERO];
    let honest = restarted(empty);
    let air = honest.layout;
    assert_eq!((air.restart, air.layout.transcript), (2, 4));
    assert_eq!(failing(&honest, claim), []);
    let turn = 3 * (air.layout.hash + air.restart) + 2;
    for lane in 0..4 {
        let mut capacity = empty;
        capacity[lane] += Fp::ONE;
        assert_eq!(failing(&restarted(capacity), claim), [turn], "lane {lane}");
    }
    // A sponge that runs on is a transcript of the generic machine only.
    let mut c = Circuit::new(public_words(claim));
    c.absorb(&[ext(1), ext(2), ext(3), ext(4), ext(5)]);
    c.draw();
    let running = c.state[12..].first_chunk().copied();
    let chained = restarted(some(running));
    assert_eq!(failing(&chained, claim), [turn]);
    let generic = |t: &Trace<Aggregate>| Trace {
        main: t.main.clone(),
        layout: t.layout.layout,
        program: t.program,
    };
    assert_eq!(failing(&generic(&chained), claim), []);
    assert_eq!(failing(&generic(&honest), claim), [turn]);
    // Another relation has its restart elsewhere.
    for restart in [1, 3] {
        let mut moved = honest.clone();
        moved.layout.restart = restart;
        let other = 3 * (air.layout.hash + restart) + 2;
        let mut rows = vec![turn, other];
        rows.sort_unstable();
        assert_eq!(failing(&moved, claim), rows);
    }
    // The restart does not check the program digest a second time, and the
    // end of the program hash still does.
    let mut wrong = honest.clone();
    wrong.program[0] += Fp::ONE;
    assert_eq!(failing(&wrong, claim), [3 * air.layout.hash + 2]);
}

/// A backend is told which machine it proves. As the generic machine of the
/// same layout it would drop the constraint at the restart.
#[test]
fn backends_receive_the_restart() {
    use crate::accelerator::{ACCELERATOR, Accelerator, Job, Machine as Offered, Rows};
    use alloc::boxed::Box;
    use std::sync::Mutex;

    static OFFERED: Mutex<Vec<Offered>> = Mutex::new(Vec::new());
    /// Declines everything, so tests that share the process are unaffected.
    struct Recorder;
    impl Accelerator for Recorder {
        fn start(&self, job: Job<'_>) -> Result<Option<Box<dyn Rows>>, RvmError> {
            if let Job::Generic(machine, ..) = job {
                OFFERED
                    .lock()
                    .map_err(|_| RvmError::Relation)?
                    .push(*machine);
            }
            Ok(None)
        }
    }
    assert!(ACCELERATOR.set(Box::new(Recorder)).is_ok());

    let policy = Policy::insecure_test_only(9);
    let claim = public(ZkVmId::LeanVm, 9);
    let mut c = Circuit::new(public_words(claim));
    c.absorb(&[ext(11), ext(12), ext(13), ext(14), ext(15)]);
    c.draw();
    c.restart();
    c.absorb(&[ext(16), ext(17)]);
    c.draw();
    let machine = ok(Machine::new(policy, c));
    let (key, trace) = (machine.key(policy), machine.trace());
    let proof = ok(prove(&key, claim, &trace));
    assert_eq!(verify(&key, claim, &proof), Ok(()));
    let (air, layout) = (key.layout, key.layout.layout);
    let [aggregate, generic] = [Offered::Aggregate(air), Offered::Generic(layout)];
    let offered = some(OFFERED.lock().ok()).clone();
    assert!(offered.contains(&aggregate) && !offered.contains(&generic));
    four::offered_with_every_restart(&|| some(OFFERED.lock().ok()).clone());

    // The restart is a selector and a constraint of the aggregate only.
    let turn = 3 * (layout.hash + air.restart) + 2;
    let marked = aggregate.selectors_at_row(turn);
    assert_eq!(marked, air.selectors_at_row(turn));
    assert_eq!(marked[sel::HASH_LAST], Ef::ONE);
    assert_eq!(generic.selectors_at_row(turn)[sel::HASH_LAST], Ef::ZERO);
    let at = |start: u64| move |i| ext(start + i as u64);
    let row = Row::new(at(1), at(100), at(200), at(300));
    let r = relation(&trace, &public_words(claim));
    let value = aggregate.evaluate(&mut Native, &row, &marked, &r);
    assert_eq!(value, evaluate(&air, &mut Native, &row, &marked, &r));
    assert_ne!(value, generic.evaluate(&mut Native, &row, &marked, &r));
    assert_eq!((aggregate.layout(), generic.layout()), (&layout, &layout));
}

/// Verifying the second child on the running sponge of the first fails, and
/// the generic machine cannot complete a circuit with a restart.
#[test]
fn independent_proofs_need_the_restart() {
    let proofs = children();
    let claim = public(ZkVmId::LeanVm, 1);
    let build = |restart: bool| {
        let mut c = Circuit::new(public_words(claim));
        for (i, p) in proofs.iter().enumerate() {
            if restart && i > 0 {
                c.restart();
            }
            let schedule = ok(p.key.policy.schedule());
            let description = ok(p.key.description());
            let statement = (p.key.program, public_words(p.public));
            let reader = &mut ProofReader::new(&p.bytes);
            crate::recursion::verify(
                &mut c,
                Checks::Digits,
                p.key.layout,
                &schedule,
                description,
                statement,
                reader,
            );
        }
        c
    };
    let chained = some(build(false).finish(13)).trace();
    assert_ne!(failing(&chained, claim), []);
    let restarted = build(true);
    assert!(restarted.clone().finish(13).is_none());
    assert!(restarted.clone().finish_as(&Layout::SHRINK_N20).is_none());
    let trace = ok(Machine::new(POLICY, restarted)).trace();
    assert_eq!(failing(&trace, claim), []);
}

/// Statement cells with chosen values.
fn cells(c: &mut Circuit, words: &[Ef; 13]) -> Statement {
    let first = c.witnesses(words);
    Statement {
        program: core::array::from_fn(|i| first.at(i)),
        public: core::array::from_fn(|i| first.at(4 + i)),
    }
}
fn small_circuit(build: impl FnOnce(&mut Circuit)) -> (Vec<usize>, Layout) {
    let claim = public(ZkVmId::LeanVm, 1);
    let mut c = Circuit::new(public_words(claim));
    build(&mut c);
    let trace = some(c.finish(8)).trace();
    (failing(&trace, claim), trace.layout)
}

#[test]
fn base_elements_are_exact() {
    let boundary = [
        0,
        1,
        (1 << 28) - 1,
        1 << 28,
        1 << 56,
        MODULUS - (1 << 32),
        MODULUS - 1,
    ];
    let (rows, _) = small_circuit(|c| {
        for x in boundary {
            let x = c.witness(Ef::from_u64(x));
            c.base_element(x);
            c.base_power(x);
        }
        for x in [0, 255, u64::from(u16::MAX)] {
            let x = c.witness(Ef::from_u64(x));
            c.short(x);
        }
    });
    assert_eq!(rows, []);
    for limb in 1..3 {
        for x in boundary {
            let mut x = Ef::from_u64(x);
            x.0[limb] = Fp::ONE;
            for check in [Circuit::short, Circuit::base_element, Circuit::base_power] {
                let (rows, l) = small_circuit(|c| {
                    let x = c.witness(x);
                    check(c, x);
                });
                assert_eq!(rows.len(), 1);
                let checks = l.digits_start()..l.memory_start();
                assert!(checks.contains(&rows[0]));
            }
        }
    }
    let (rows, _) = small_circuit(|c| {
        let x = c.witness(Ef::from_u64(1 << 16));
        c.short(x);
    });
    assert_eq!(rows.len(), 1);
}

/// No packed word of a child may leave the base field.
#[test]
fn extension_words_are_rejected() {
    let words: [Ef; 13] = core::array::from_fn(|i| Ef::from_u64(3 + i as u64));
    let (rows, _) = small_circuit(|c| {
        let s = cells(c, &words);
        leaf_cells(c, &s);
    });
    assert_eq!(rows, []);
    for i in 0..13 {
        for limb in 1..3 {
            let mut words = words;
            words[i].0[limb] = Fp::TWO;
            let (rows, _) = small_circuit(|c| {
                let s = cells(c, &words);
                leaf_cells(c, &s);
            });
            assert_ne!(rows, [], "word {i}, limb {limb}");
        }
    }

    // The digest row of the child key leaves the high limbs of its second
    // cell open. Move a part of the zkVM there: the packed cell is the same
    // for zkVM 7 and 6. One gate notices.
    let mut packed = [Ef::ZERO; 2];
    for (forged, out) in [false, true].into_iter().zip(&mut packed) {
        let mut words = words;
        words[4] = Ef::from_u64(if forged { 6 } else { 7 });
        let (rows, l) = small_circuit(|c| {
            let s = cells(c, &words);
            let [key, middle, _] = leaf_cells(c, &s);
            if forged {
                for cell in [key.at(1), middle] {
                    let value = c.get(cell) + U;
                    c.forge(cell, value);
                }
            }
            *out = c.get(middle);
        });
        assert_eq!(rows.len(), usize::from(forged));
        let gates = l.gates_start()..l.memory_start();
        assert!(rows.iter().all(|r| gates.contains(r)));
    }
    assert_eq!(packed[0], packed[1]);
}

/// The circuit and the native helper agree, also on noncanonical lanes.
#[test]
fn the_circuit_computes_the_native_commitment() {
    let [a, b] = [(ZkVmId::LeanVm, 3), (ZkVmId::Zisk, 9)].map(|(id, seed)| {
        let mut p = public(id, seed);
        p.program_vkey[..8].copy_from_slice(&(MODULUS + 5).to_be_bytes());
        p.public_values_hash = [0xff; 32];
        (some(decode(&public(id, seed + 1).program_vkey)), p)
    });
    let claim = ok(aggregate_statement(
        &[a, b].map(|(program, p)| AggregateLeaf::new(&program, p)),
    ));
    let mut c = Circuit::new(public_words(claim));
    let leaves = [a, b].map(|(program, p)| {
        let mut words = [Ef::ZERO; 13];
        words[..4].copy_from_slice(&lift(program));
        words[4..].copy_from_slice(&public_words(p).map(Ef::from_base));
        let s = cells(&mut c, &words);
        leaf_cells(&mut c, &s)
    });
    commit(&mut c, leaves);
    let trace = some(c.finish(8)).trace();
    assert_eq!(failing(&trace, claim), []);
}

/// Vectors of the commitment for other implementations, see
/// `core/l1-verifier/fixtures/aggregate_public.json`. Set
/// `RVM_AGGREGATE_VECTORS_OUTPUT=<path>` to export the file.
#[test]
fn commitment_vectors() {
    let hex = |b: &[u8; 32]| {
        b.iter()
            .fold(String::from("0x"), |s, x| s + &format!("{x:02x}"))
    };
    let first = AggregateLeaf::new(
        &some(decode(&public(ZkVmId::LeanVm, 1).program_vkey)),
        public(ZkVmId::LeanVm, 2),
    );
    let second = AggregateLeaf::new(
        &some(decode(&public(ZkVmId::Sp1, 3).program_vkey)),
        public(ZkVmId::Sp1, 4),
    );
    // Lanes at `p - 1`, `p`, `p + 1` and `2^64 - 1`.
    let mut raw = [0; 32];
    for (lane, v) in
        raw.as_chunks_mut::<8>()
            .0
            .iter_mut()
            .zip([MODULUS - 1, MODULUS, MODULUS + 1, u64::MAX])
    {
        *lane = v.to_be_bytes();
    }
    let high = AggregateLeaf {
        zkvm_id: ZkVmId::Zisk,
        chain_vkey: raw,
        public_values_hash: raw,
    };
    let reduced = AggregateLeaf {
        chain_vkey: encode(lanes(&raw)),
        public_values_hash: encode(lanes(&raw)),
        ..high
    };
    let id = AggregateLeaf {
        zkvm_id: ZkVmId::Zisk,
        ..first
    };
    let cases: [(&str, &[AggregateLeaf]); 9] = [
        ("mixed", &[first, second]),
        ("reversed", &[second, first]),
        ("duplicate", &[first, first]),
        ("otherZkvm", &[id, second]),
        ("noncanonical", &[high, second]),
        ("canonical", &[reduced, second]),
        ("bothNoncanonical", &[high, high]),
        ("four", &[first, second, first, second]),
        ("fourReversedPairs", &[second, first, first, second]),
    ];
    let mut json = format!(
        "{{\n  \"zkvmId\": {},\n  \"programVkey\": \"{}\",\n  \"leafTag\": \"0x{:016x}\"",
        ZkVmId::Aggregate as u8,
        hex(&AGGREGATE_VKEY_V1),
        AGG_LEAF_V1.as_u64()
    );
    let mut hashes = Vec::new();
    for (name, leaves) in cases {
        let hash = ok(aggregate_public_hash(leaves));
        let list = |f: &dyn Fn(&AggregateLeaf) -> String| {
            leaves.iter().map(f).collect::<Vec<_>>().join(", ")
        };
        ok(write!(
            json,
            ",\n  \"{name}\": {{\n    \"zkvmIds\": [{}],\n    \"chainVkeys\": [{}],\n    \
             \"publicValuesHashes\": [{}],\n    \"hash\": \"{}\"\n  }}",
            list(&|l| format!("{}", l.zkvm_id as u8)),
            list(&|l| format!("\"{}\"", hex(&l.chain_vkey))),
            list(&|l| format!("\"{}\"", hex(&l.public_values_hash))),
            hex(&hash)
        ));
        hashes.push(hash);
    }
    json += "\n}\n";
    // Only the reduction modulo `p` identifies two of them.
    for i in 0..hashes.len() {
        for j in 0..i {
            assert_eq!(hashes[i] == hashes[j], (j, i) == (4, 5), "{j} {i}");
        }
    }
    for wrong in [&[][..], &[first], &[first, second, first]] {
        assert_eq!(aggregate_public_hash(wrong), Err(RvmError::Statement));
    }

    // The formula, written out for one pair.
    let (v, h) = (lanes(&first.chain_vkey), lanes(&first.public_values_hash));
    let (w, g) = (lanes(&second.chain_vkey), lanes(&second.public_values_hash));
    let want = leaf_digest(&[
        Ef::ZERO,
        Ef([Fp::ZERO, Fp::from_u64(0x4147_474c_0000_0001), Fp::TWO]),
        Ef([v[0], v[1], v[2]]),
        Ef([v[3], Fp::from_u64(3), h[0]]),
        Ef([h[1], h[2], h[3]]),
        Ef([w[0], w[1], w[2]]),
        Ef([w[3], Fp::ONE, g[0]]),
        Ef([g[1], g[2], g[3]]),
    ]);
    assert_eq!(hashes[0], encode(want));

    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../l1-verifier/fixtures/aggregate_public.json");
    if let Ok(out) = std::env::var("RVM_AGGREGATE_VECTORS_OUTPUT") {
        ok(std::fs::write(out, &json));
    }
    assert_eq!(ok(std::fs::read_to_string(path)), json);
}

/// One chain serves every combination of children.
#[test]
fn one_registration_covers_all_batches() {
    let (a, b) = (public(ZkVmId::LeanVm, 1), public(ZkVmId::Zisk, 2));
    let mut registry = Registry::new();
    let id = ZkVmId::Aggregate;
    assert_eq!(registry.add_chain(id, &Aggregate::programs()), Ok(0));
    let key = ok(registry.register(id, 0, &AGGREGATE_VKEY_V1));
    for (x, y) in [(a, b), (b, a), (a, a)] {
        let leaves = [x, y].map(|p| AggregateLeaf::new(&[Fp::TWO; 4], p));
        let claim = ok(aggregate_statement(&leaves));
        let l1 = ok(aggregate_l1_statement(&leaves));
        assert_eq!(l1.program_vkey, key);
        assert_eq!(some(registry.lookup(&l1)).vkey, AGGREGATE_VKEY_V1);
        // What the two shrink layers derive.
        let shrink = Key {
            policy: Policy::SHRINK_N20,
            layout: Layout::SHRINK_N20,
            program: Aggregate::SHRINK_PROGRAM,
        };
        let n20 = outer_statement(&Aggregate::KEY, claim);
        assert_eq!(outer_statement(&shrink, n20), l1);
    }
    assert_eq!(
        crate::registry::canonical(&AGGREGATE_VKEY_V1),
        AGGREGATE_VKEY_V1
    );
}

/// `formal/rvm` proves its theorems about the keys and circuits of this crate.
/// Set `UPDATE_LEAN_EXPORTS=1` to regenerate its `Compiled` modules.
#[test]
fn lean_export_in_sync() {
    lean_export::check();
}
