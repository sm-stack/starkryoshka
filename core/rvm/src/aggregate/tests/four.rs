//! [`Aggregate4`]: three restarts, two compressions and stronger first proofs.

use super::*;
use crate::aggregate::build::absorb_pair;

const POLICY4: Policy = Policy::insecure_test_only(14);
const SLOTS: core::ops::Range<usize> = 0..Aggregate4::ARITY;

/// Four different programs of one shape under four zkVMs.
fn four() -> [Proof; 4] {
    let cases = [
        (5, ZkVmId::Zisk, 1),
        (6, ZkVmId::Sp1, 2),
        (7, ZkVmId::LeanVm, 3),
        (8, ZkVmId::Airbender, 4),
    ];
    let proofs = cases.map(|(constant, id, seed)| prove_child(constant, public(id, seed)));
    for (i, a) in proofs.iter().enumerate() {
        assert_eq!(a.key.layout, proofs[0].key.layout);
        assert!(proofs[..i].iter().all(|b| a.key.program != b.key.program));
    }
    proofs
}
fn leaves4(children: &[Child; 4]) -> [AggregateLeaf; 4] {
    children.map(|c| AggregateLeaf::new(&c.program, c.public))
}
fn machine4(layout: Layout, claim: PublicInputs, children: &[Child; 4]) -> Machine<Aggregate4> {
    let shape = (Policy::insecure_test_only(8), layout);
    ok(Machine::four(POLICY4, ok(circuit(shape, claim, *children))))
}
/// The claim that belongs to these leaves, whatever their zkVMs are.
fn claim4(leaves: &[AggregateLeaf]) -> PublicInputs {
    PublicInputs {
        zkvm_id: ZkVmId::Aggregate,
        program_vkey: AGGREGATE_VKEY_V1,
        public_values_hash: ok(commitment(leaves)),
    }
}

#[test]
fn aggregate4_machine_is_fixed() {
    assert_eq!(key4(), Ok(Aggregate4::KEY));
    let air = Aggregate4::KEY.layout;
    let l = air.layout;
    assert!(air.is_valid());
    assert_eq!((l.used_rows(), PORTS * l.memory), (32_751, 24_672));
    assert!(l.used_rows() <= 1 << 16 && PORTS * l.memory <= MAX_CELLS);
    // Four standalone transcripts and the terminal block.
    assert_eq!(air.restarts, [201, 402, 603]);
    assert_eq!(
        (l.transcript, air.restarts[0]),
        (805, Aggregate::KEY.layout.restart)
    );

    // The unchanged machines above it.
    let shrunk = ok(shrink_key(Policy::SHRINK_N20, &Aggregate4::KEY));
    assert_eq!(shrunk.layout, Layout::SHRINK_N20);
    assert_eq!(shrunk.program, Aggregate4::SHRINK_PROGRAM);
    assert_eq!(
        shrink_key(Policy::CORE_SHRINK_N19, &shrunk),
        Ok(Key::CORE_SHRINK)
    );
    let blank = &mut ProofReader::blank();
    let (_, c) = ok(shrink(
        &Aggregate4::KEY,
        public(ZkVmId::Aggregate, 1),
        blank,
    ));
    let used = some(c.finish(14)).layout;
    assert_eq!(used.used_rows(), 13_113);
    for (used, room) in used.sizes().into_iter().zip(Layout::SHRINK_N20.sizes()) {
        assert!(used <= room);
    }

    // Neither size stands in for the other.
    for (a, b) in Aggregate4::programs().iter().zip(&Aggregate::programs()) {
        assert_ne!(a, b);
    }
    // Everything that fixes the relation is in its description.
    let describe = |policy, layout| {
        ok(Key {
            policy,
            layout,
            program: Aggregate4::KEY.program,
        }
        .description())
    };
    let mut descriptions = vec![
        describe(Policy::AGG_BRIDGE_N22, air),
        describe(Policy::BRIDGE_N22, air),
    ];
    for i in 0..3 {
        let mut moved = air;
        moved.restarts[i] += 1;
        descriptions.push(describe(Policy::AGG_BRIDGE_N22, moved));
    }
    let program = Aggregate4::KEY.program;
    let policy = Policy::AGG_BRIDGE_N22;
    let layout = Aggregate {
        layout: l,
        restart: 201,
    };
    descriptions.push(ok(Key {
        policy,
        layout,
        program,
    }
    .description()));
    descriptions.push(ok(Key {
        policy,
        layout: l,
        program,
    }
    .description()));
    for (i, a) in descriptions.iter().enumerate() {
        assert!(descriptions[..i].iter().all(|b| a != b), "{i}");
    }
}

/// Restarts are nonzero, strictly increasing and inside the transcript.
#[test]
fn restart_positions_are_checked() {
    let air = Aggregate4::KEY.layout;
    let end = air.layout.transcript;
    for restarts in [
        [0, 402, 603],
        [201, 201, 603],
        [201, 402, 402],
        [402, 201, 603],
        [201, 603, 402],
        [603, 402, 201],
        [201, 402, end],
        [201, 402, usize::MAX],
        [usize::MAX, 402, 603],
    ] {
        let layout = Aggregate4 { restarts, ..air };
        assert!(!layout.is_valid(), "{restarts:?}");
        let key = Key {
            layout,
            ..Aggregate4::KEY
        };
        assert_eq!(key.description(), Err(RvmError::Statement));
    }
    for restarts in [[1, 2, 3], [end - 3, end - 2, end - 1]] {
        assert!(Aggregate4 { restarts, ..air }.is_valid());
    }
    let layout = Layout {
        hash: 1,
        ..air.layout
    };
    assert!(!Aggregate4 { layout, ..air }.is_valid());
}

/// The program digest of the machine leaves the restarts open. Its description
/// has all three, and the shrink program fixes the description.
#[test]
fn the_shrink_program_binds_every_restart() {
    let machine = |blocks: [usize; 4]| {
        let mut c = Circuit::new(public_words(public(ZkVmId::LeanVm, 1)));
        for (i, blocks) in blocks.into_iter().enumerate() {
            if i > 0 {
                c.restart();
            }
            // Only the last message has padding, at the same cell every time.
            c.absorb(&vec![ext(1); 4 * blocks - usize::from(i == 3)]);
        }
        let policy = Policy::insecure_test_only(8);
        ok(Machine::four(policy, c)).key(policy)
    };
    let (a, b) = (machine([1, 2, 1, 1]), machine([2, 1, 1, 1]));
    assert_eq!(
        (a.layout.restarts, b.layout.restarts),
        ([1, 3, 4], [2, 3, 4])
    );
    assert_eq!((a.layout.layout, a.program), (b.layout.layout, b.program));
    assert_ne!(ok(a.description()), ok(b.description()));

    let shrunk = |key: &Key<Aggregate4>| ok(shrink_key(Policy::SHRINK_N20, key));
    let key = Aggregate4::KEY;
    assert_eq!(shrunk(&key).program, Aggregate4::SHRINK_PROGRAM);
    for i in 0..3 {
        for restart in [key.layout.restarts[i] - 1, key.layout.restarts[i] + 1] {
            let mut moved = key;
            moved.layout.restarts[i] = restart;
            assert_ne!(ok(moved.description()), ok(key.description()));
            let shrunk = shrunk(&moved);
            assert_eq!(shrunk.layout, Layout::SHRINK_N20);
            assert_ne!(shrunk.program, Aggregate4::SHRINK_PROGRAM, "{i}: {restart}");
        }
    }
}

/// The three marked rows raise neither the degree nor the number of
/// constraints that `soundcalc_wrapper/aggregate.py` charges.
#[test]
fn aggregate4_relation_size() {
    relation_size(&Aggregate4::KEY);
}

#[test]
fn four_children_end_to_end() {
    let proofs = four();
    let layout = proofs[0].key.layout;
    let kids = proofs.each_ref().map(child);
    let leaves = leaves4(&kids);
    let claim = ok(Aggregate4::statement(&leaves));
    let honest = machine4(layout, claim, &kids);
    let (key, trace) = (honest.key(POLICY4), honest.trace());
    assert_eq!(failing(&trace, claim), []);
    // The program depends on neither proofs nor statements.
    let blank = machine4(layout, claim, &[Child::blank(); 4]);
    assert_eq!(blank.key(POLICY4), key);
    selectors_agree(&key.layout);

    let bytes = ok(prove(&key, claim, &trace));
    assert_eq!(verify(&key, claim, &bytes), Ok(()));
    let swapped = ok(Aggregate4::statement(&[
        leaves[0], leaves[2], leaves[1], leaves[3],
    ]));
    assert_eq!(prove(&key, swapped, &trace), Err(RvmError::Relation));
    let forged = ok(run(&key, swapped, &trace, false));
    assert_eq!(verify(&key, swapped, &forged), Err(RvmError::Relation));

    // The recursion program verifies the relation, every restart included.
    let shrunk = |key: &Key<Aggregate4>| {
        let (outer, c) = ok(shrink(key, claim, &mut ProofReader::new(&bytes)));
        assert_eq!(outer, outer_statement(key, claim));
        failing(
            &ok(complete(Policy::insecure_test_only(12), c)).trace(),
            outer,
        )
    };
    assert_eq!(shrunk(&key), []);
    for i in 0..3 {
        let mut moved = key;
        moved.layout.restarts[i] += 1;
        assert!(verify(&moved, claim, &bytes).is_err());
        assert_ne!(shrunk(&moved), [], "restart {i}");
    }
}

/// Only the honest claim about four valid children satisfies the relation.
#[test]
fn every_other_claim_about_four_is_rejected() {
    let proofs = four();
    let layout = proofs[0].key.layout;
    let kids = proofs.each_ref().map(child);
    let leaves = leaves4(&kids);
    let mut claims = vec![
        ("first pair", claim4(&leaves[..2])),
        ("second pair", claim4(&leaves[2..])),
        (
            "six leaves",
            claim4(&[leaves.as_slice(), &leaves[2..]].concat()),
        ),
    ];
    for i in SLOTS {
        for j in 0..i {
            let mut swapped = leaves;
            swapped.swap(i, j);
            claims.push(("order", claim4(&swapped)));
            let mut twice = leaves;
            twice[i] = leaves[j];
            claims.push(("duplicate", claim4(&twice)));
        }
        let mut edit = |name, f: fn(&mut AggregateLeaf)| {
            let mut leaves = leaves;
            f(&mut leaves[i]);
            claims.push((name, claim4(&leaves)));
        };
        // Zisk, Sp1, LeanVm and Airbender take all other identifiers.
        edit("zkvm", |l| l.zkvm_id = ZkVmId::Aggregate);
        edit("chain key", |l| l.chain_vkey[31] ^= 1);
        edit("first lane", |l| l.chain_vkey[7] ^= 1);
        edit("public values", |l| l.public_values_hash[31] ^= 1);
        edit("first value", |l| l.public_values_hash[7] ^= 1);
        let mut short = leaves;
        short[i].chain_vkey = kids[i].public.program_vkey;
        claims.push(("short chain", claim4(&short)));
    }
    let own = claim4(&leaves);
    let mut other = own;
    other.program_vkey[31] ^= 1;
    claims.push(("aggregate key", other));
    claims.push((
        "aggregate zkvm",
        PublicInputs {
            zkvm_id: ZkVmId::LeanVm,
            ..own
        },
    ));
    let trace = machine4(layout, own, &kids).trace();
    assert_eq!(failing(&trace, own), []);
    let l = trace.layout.layout;
    for (name, claim) in claims {
        assert_ne!(claim, own, "{name}");
        let trace = machine4(layout, claim, &kids).trace();
        let rows = failing(&trace, claim);
        // Only the comparison with the public words fails.
        assert_ne!(rows, [], "{name}");
        let compared = l.dots_start()..l.memory_start();
        assert!(
            rows.iter().all(|r| compared.contains(r)),
            "{name}: {rows:?}"
        );
    }
}

/// Each child is verified under the statement and program in its own leaf.
#[test]
fn each_tampered_child_of_four_is_rejected() {
    type Edit = fn(&mut Child);

    let proofs = four();
    let layout = proofs[0].key.layout;
    let kids = proofs.each_ref().map(child);
    let bad: [Vec<u8>; 4] = proofs.each_ref().map(|p| {
        let mut bytes = p.bytes.clone();
        let last = bytes.len() - 1;
        bytes[last] ^= 1;
        bytes
    });
    let rejects = |name: &str, kids: [Child; 4]| {
        // The claim matches the altered child, so only its proof fails.
        let claim = claim4(&leaves4(&kids));
        assert_ne!(
            failing(&machine4(layout, claim, &kids).trace(), claim),
            [],
            "{name}"
        );
    };
    for i in SLOTS {
        let edits: [(&str, Edit); 4] = [
            ("zkvm", |c| {
                c.public.zkvm_id = if c.public.zkvm_id == ZkVmId::LeanVm {
                    ZkVmId::Zisk
                } else {
                    ZkVmId::LeanVm
                };
            }),
            ("key", |c| c.public.program_vkey[31] ^= 1),
            ("public values", |c| c.public.public_values_hash[31] ^= 1),
            ("program", |c| c.program[3] += Fp::ONE),
        ];
        for (name, edit) in edits {
            let mut kids = kids;
            edit(&mut kids[i]);
            rejects(name, kids);
        }
        let mut damaged = kids;
        damaged[i].proof = ProofReader::new(&bad[i]);
        rejects("proof", damaged);
        let mut exchanged = kids;
        exchanged[i].proof = kids[(i + 1) % 4].proof;
        rejects("proof of another child", exchanged);
    }
}

/// An aggregate is refused in every slot, by the helpers and by the circuit.
#[test]
fn an_aggregate_is_no_child_of_four() {
    let proofs = four();
    let nested = prove_child(9, public(ZkVmId::Aggregate, 9));
    let layout = proofs[0].key.layout;
    assert_eq!(nested.key.layout, layout);
    for i in SLOTS {
        let mut kids = [Child::blank(); 4];
        kids[i].public.zkvm_id = ZkVmId::Aggregate;
        assert_eq!(aggregate4(kids).err(), Some(RvmError::Statement));
        let leaves = leaves4(&kids);
        assert_eq!(aggregate_public_hash(&leaves), Err(RvmError::Statement));
        assert_eq!(Aggregate4::statement(&leaves), Err(RvmError::Statement));
        assert_eq!(Aggregate4::l1_statement(&leaves), Err(RvmError::Statement));

        // A valid proof of such a statement, with the claim that commits to it.
        let mut kids = proofs.each_ref().map(child);
        kids[i] = child(&nested);
        let claim = claim4(&leaves4(&kids));
        let trace = machine4(layout, claim, &kids).trace();
        let l = trace.layout.layout;
        let rows = failing(&trace, claim);
        assert_eq!(rows.len(), 1, "slot {i}");
        assert!((l.gates_start()..l.memory_start()).contains(&rows[0]));
    }
}

const EMPTY: [Fp; 4] = [TRANSCRIPT_TAG, Fp::ZERO, Fp::ZERO, Fp::ZERO];
/// Transcript blocks of one child in the production machine.
const CHILD: usize = 201;

/// Four transcripts of [`CHILD`] blocks, so that the restarts are those of
/// [`Aggregate4::KEY`]. A forged capacity replaces that of one of them. `None`
/// lets the sponge run on.
fn four_transcripts(forged: Option<(usize, Option<[Fp; 4]>)>) -> Trace<Aggregate4> {
    let mut c = Circuit::new(public_words(public(ZkVmId::LeanVm, 1)));
    for i in 0..4 {
        if i > 0 {
            let running = c.state;
            c.restart();
            assert_eq!(c.state[12..], EMPTY);
            if let Some((_, capacity)) = forged.filter(|&(slot, _)| slot + 1 == i) {
                let running = some(running[12..].first_chunk().copied());
                c.state[12..].copy_from_slice(&capacity.unwrap_or(running));
            }
        }
        // The padding of the last block is the only constraint of the program.
        let message: Vec<_> = (1..4 * CHILD).map(|k| ext((1000 * i + k) as u64)).collect();
        c.absorb(&message);
        c.draw();
    }
    ok(Machine::four(Policy::insecure_test_only(12), c)).trace()
}
/// The generic machine of the same layout, which has no restarts.
fn without_restarts(t: &Trace<Aggregate4>) -> Trace {
    Trace {
        main: t.main.clone(),
        layout: t.layout.layout,
        program: t.program,
    }
}

/// The constraints fix the capacity at each restart, on that row alone. A
/// prover who gets a forged one accepted there could depend on other children.
#[test]
fn each_of_the_transcripts_starts_empty() {
    let claim = public(ZkVmId::LeanVm, 1);
    let honest = four_transcripts(None);
    let air = honest.layout;
    assert_eq!(air.restarts, Aggregate4::KEY.layout.restarts);
    assert_eq!(
        air.layout.transcript,
        Aggregate4::KEY.layout.layout.transcript
    );
    assert_eq!(failing(&honest, claim), []);
    let turns = air.restarts.map(|block| 3 * (air.layout.hash + block) + 2);
    assert_eq!(failing(&without_restarts(&honest), claim), turns);

    let policy = Policy::insecure_test_only(12);
    let key = |t: &Trace<Aggregate4>| Key {
        policy,
        layout: t.layout,
        program: t.program,
    };
    assert_eq!(
        verify(
            &key(&honest),
            claim,
            &ok(prove(&key(&honest), claim, &honest))
        ),
        Ok(())
    );
    for (slot, turn) in turns.into_iter().enumerate() {
        for lane in 0..4 {
            let mut capacity = EMPTY;
            capacity[lane] += Fp::ONE;
            let forged = four_transcripts(Some((slot, Some(capacity))));
            assert_eq!(forged.layout, air);
            assert_eq!(
                failing(&forged, claim),
                [turn],
                "restart {slot}, lane {lane}"
            );
        }
        // The sponge of the previous child runs on. A cheating prover gets no
        // proof of it past the verifier.
        let chained = four_transcripts(Some((slot, None)));
        assert_eq!(key(&chained), key(&honest));
        assert_eq!(failing(&chained, claim), [turn]);
        assert_eq!(
            prove(&key(&chained), claim, &chained),
            Err(RvmError::Relation)
        );
        let forged = ok(run(&key(&chained), claim, &chained, false));
        assert_eq!(
            verify(&key(&honest), claim, &forged),
            Err(RvmError::Relation)
        );

        // A relation that restarts a block later or earlier has other rows.
        for restart in [air.restarts[slot] - 1, air.restarts[slot] + 1] {
            let mut moved = honest.clone();
            moved.layout.restarts[slot] = restart;
            let mut rows = vec![turn, 3 * (air.layout.hash + restart) + 2];
            rows.sort_unstable();
            assert_eq!(failing(&moved, claim), rows);
        }
    }
    // The program digest is checked once, at the end of its hash.
    let mut wrong = honest.clone();
    wrong.program[0] += Fp::ONE;
    assert_eq!(failing(&wrong, claim), [3 * air.layout.hash + 2]);
}

/// Neither machine completes a circuit with another number of transcripts.
#[test]
fn the_number_of_transcripts_is_fixed() {
    let policy = Policy::insecure_test_only(8);
    for restarts in 0..6 {
        let mut c = Circuit::new(public_words(public(ZkVmId::LeanVm, 1)));
        for i in 0..=restarts {
            if i > 0 {
                c.restart();
            }
            c.absorb(&[ext(i)]);
            c.draw();
        }
        assert_eq!(Machine::new(policy, c.clone()).is_ok(), restarts == 1);
        assert_eq!(Machine::four(policy, c.clone()).is_ok(), restarts == 3);
        assert_eq!(c.finish(8).is_some(), restarts == 0);
    }
}

/// Called by `backends_receive_the_restart`, which owns the global backend.
pub(super) fn offered_with_every_restart(offered: &dyn Fn() -> Vec<crate::accelerator::Machine>) {
    use crate::accelerator::Machine as Offered;

    let policy = Policy::insecure_test_only(9);
    let claim = public(ZkVmId::LeanVm, 9);
    let mut c = Circuit::new(public_words(claim));
    for i in 0..4 {
        if i > 0 {
            c.restart();
        }
        c.absorb(&[ext(21 + i), ext(22), ext(23), ext(24), ext(25)]);
        c.draw();
    }
    let machine = ok(Machine::four(policy, c));
    let (key, trace) = (machine.key(policy), machine.trace());
    assert_eq!(verify(&key, claim, &ok(prove(&key, claim, &trace))), Ok(()));
    let (air, layout) = (key.layout, key.layout.layout);
    let [this, generic] = [Offered::Aggregate4(air), Offered::Generic(layout)];
    assert!(offered().contains(&this) && !offered().contains(&generic));

    let at = |start: u64| move |i| ext(start + i as u64);
    let row = Row::new(at(1), at(100), at(200), at(300));
    let r = relation(&trace, &public_words(claim));
    for block in air.restarts {
        let turn = 3 * (layout.hash + block) + 2;
        let marked = this.selectors_at_row(turn);
        assert_eq!(marked, air.selectors_at_row(turn));
        assert_eq!(marked[sel::HASH_LAST], Ef::ONE);
        assert_eq!(generic.selectors_at_row(turn)[sel::HASH_LAST], Ef::ZERO);
        let value = this.evaluate(&mut Native, &row, &marked, &r);
        assert_eq!(value, evaluate(&air, &mut Native, &row, &marked, &r));
        assert_ne!(value, generic.evaluate(&mut Native, &row, &marked, &r));
    }
    assert_eq!(this.layout(), &layout);
}

/// The circuit and the native helper agree on four leaves in every order of
/// their pairs, also on noncanonical lanes.
#[test]
fn the_circuit_computes_the_native_commitment_of_four() {
    let ids = [ZkVmId::LeanVm, ZkVmId::Zisk, ZkVmId::Sp1, ZkVmId::Airbender];
    let children = core::array::from_fn::<_, 4, _>(|i| {
        let mut p = public(ids[i], 3 + 5 * i as u64);
        p.program_vkey[..8].copy_from_slice(&(MODULUS + 5).to_be_bytes());
        if i % 2 == 0 {
            p.public_values_hash = [0xff; 32];
        }
        (some(decode(&public(ids[i], 40 + i as u64).program_vkey)), p)
    });
    let leaves = children.map(|(program, p)| AggregateLeaf::new(&program, p));
    let satisfied = |claim: PublicInputs| {
        let mut c = Circuit::new(public_words(claim));
        let cells = children.map(|(program, p)| {
            let mut words = [Ef::ZERO; 13];
            words[..4].copy_from_slice(&lift(program));
            words[4..].copy_from_slice(&public_words(p).map(Ef::from_base));
            let s = cells(&mut c, &words);
            leaf_cells(&mut c, &s)
        });
        commit(&mut c, cells);
        failing(&some(c.finish(9)).trace(), claim).is_empty()
    };
    assert!(satisfied(ok(Aggregate4::statement(&leaves))));
    for wrong in [[1, 0, 2, 3], [0, 1, 3, 2], [2, 3, 0, 1], [0, 1, 0, 1]] {
        let wrong = wrong.map(|i: usize| leaves[i]);
        assert!(!satisfied(ok(Aggregate4::statement(&wrong))));
    }
    assert!(!satisfied(claim4(&leaves[..2])));
    assert!(!satisfied(claim4(&leaves[2..])));

    // The formula, written out for two pairs.
    let cell = |l: &AggregateLeaf| {
        let (v, h) = (lanes(&l.chain_vkey), lanes(&l.public_values_hash));
        let id = Fp::from_u64(l.zkvm_id as u64);
        [
            Ef([v[0], v[1], v[2]]),
            Ef([v[3], id, h[0]]),
            Ef([h[1], h[2], h[3]]),
        ]
    };
    let step = |s: Digest, l: &AggregateLeaf, r: &AggregateLeaf| {
        let frame = Fp::from_u64(0x4147_474c_0000_0001);
        let head = [Ef([s[0], s[1], s[2]]), Ef([s[3], frame, Fp::from_u64(4)])];
        leaf_digest(&[head.as_slice(), &cell(l), &cell(r)].concat())
    };
    let first = step([Fp::ZERO; 4], &leaves[0], &leaves[1]);
    let want = step(first, &leaves[2], &leaves[3]);
    assert_eq!(ok(aggregate_public_hash(&leaves)), encode(want));
}

/// The digest row leaves the high limbs of its second cell open. Between the
/// two pairs they would move into the tag and the count. One gate notices.
#[test]
fn the_state_between_pairs_stays_in_the_base_field() {
    let mut packed = Vec::new();
    for shift in [0, 2] {
        let (rows, l) = small_circuit(|c| {
            let leaf = |c: &mut Circuit, k| {
                let first = c.witnesses(&[ext(k), ext(k + 1), ext(k + 2)]);
                core::array::from_fn(|i| first.at(i))
            };
            let pairs = [[leaf(c, 1), leaf(c, 5)], [leaf(c, 9), leaf(c, 13)]];
            // The count of the second pair is off by `shift`, and the open limb
            // of the state makes up for it.
            let [frame, wrong] = [4, 4 - shift]
                .map(|count| c.constant(Ef([Fp::ZERO, AGG_LEAF_V1, Fp::from_u64(count)])));
            let state = absorb_pair(c, None, frame, &pairs[0]);
            let honest = c.get(state.at(1));
            c.forge(
                state.at(1),
                honest + Ef([Fp::ZERO, Fp::ZERO, Fp::from_u64(shift)]),
            );
            let digest = absorb_pair(c, Some(state), wrong, &pairs[1]);
            packed.push(c.get(digest));
        });
        assert_eq!(rows.len(), usize::from(shift != 0));
        let gates = l.gates_start()..l.memory_start();
        assert!(rows.iter().all(|r| gates.contains(r)));
    }
    assert_eq!(packed[0], packed[1]);
}

/// One chain serves every batch of four. It is not the chain of a pair.
#[test]
fn one_registration_covers_all_batches_of_four() {
    let (a, b) = (public(ZkVmId::LeanVm, 1), public(ZkVmId::Zisk, 2));
    let id = ZkVmId::Aggregate;
    let mut registry = Registry::new();
    assert_eq!(registry.add_chain(id, &Aggregate::programs()), Ok(0));
    assert_eq!(registry.add_chain(id, &Aggregate4::programs()), Ok(1));
    let two = ok(registry.register(id, 0, &AGGREGATE_VKEY_V1));
    let key = ok(registry.register(id, 1, &AGGREGATE_VKEY_V1));
    assert_ne!(key, two);
    for batch in [[a, b, a, b], [b, a, a, a], [a, a, a, a]] {
        let leaves = batch.map(|p| AggregateLeaf::new(&[Fp::TWO; 4], p));
        let claim = ok(Aggregate4::statement(&leaves));
        let l1 = ok(Aggregate4::l1_statement(&leaves));
        assert_eq!(l1.program_vkey, key);
        assert_eq!(some(registry.lookup(&l1)).vkey, AGGREGATE_VKEY_V1);
        let shrink = Key {
            policy: Policy::SHRINK_N20,
            layout: Layout::SHRINK_N20,
            program: Aggregate4::SHRINK_PROGRAM,
        };
        let n20 = outer_statement(&Aggregate4::KEY, claim);
        assert_eq!(outer_statement(&shrink, n20), l1);
    }
}

/// Which first proofs a batch of four admits, and what tells them apart.
#[cfg(feature = "gkr-keccak")]
mod first_proofs {
    use super::*;
    use crate::{
        gkr_keccak::{BlueprintSchedule, GkrKeccakMembership},
        leanpcs::{LeanPcsMembership, RateProfile},
        leanvm::LeanVm,
        proof::late::{AGG4_N25, AGG4_N26, Air as Late, MoreWork, N22, N25, N26, Schedule},
    };

    /// A relation with a chosen schedule and zkVM, for the rule alone.
    struct Stub(ZkVmId, Schedule);
    impl Late for Stub {
        type Shape = &'static [u8];
        fn zkvm_id(&self) -> ZkVmId {
            self.0
        }
        fn schedule(&self) -> Schedule {
            self.1
        }
        fn shape(&self) -> Self::Shape {
            b"stub"
        }
        fn evaluate<A: Arith>(
            &self,
            a: &mut A,
            _: &late::Openings<A::V>,
            _: &late::Relation<A::V>,
        ) -> A::V {
            a.zero()
        }
    }

    fn client() -> late::Key {
        let word = |i: u64| Fp::from_u64(i.wrapping_mul(0x9e37_79b9_7f4a_7c15) % MODULUS);
        late::Key {
            iv: [3; 32],
            bytecode: [1, 2, 3, 4].map(word),
            fixed: ([5, 6, 7, 8].map(word), word(9)),
        }
    }

    #[test]
    fn the_work_of_each_first_proof_is_admitted_or_refused() {
        assert_eq!(AGG4_N25.grinding_bits_queries, [18; 4]);
        assert_eq!(AGG4_N26.grinding_bits_queries, [22; 5]);
        for (strong, weak) in [(AGG4_N25, N25), (AGG4_N26, N26)] {
            let grinding_bits_queries = weak.grinding_bits_queries;
            assert_eq!(
                weak,
                Schedule {
                    grinding_bits_queries,
                    ..strong
                }
            );
        }
        // Weak first proofs: leanVM and leanPCS Rate16 fit, no other of them.
        assert!(Aggregate4::admits(&LeanVm));
        let rates = [RateProfile::Rate16, RateProfile::Rate4];
        for rate in rates {
            let weak = LeanPcsMembership(rate);
            assert_eq!(Aggregate4::admits(&weak), rate == RateProfile::Rate16);
            assert!(Aggregate4::admits(&some(MoreWork::new(weak))));
            for size in BlueprintSchedule::ALL {
                let weak = GkrKeccakMembership(rate, size);
                assert!(!Aggregate4::admits(&weak));
                let strong = some(MoreWork::new(weak));
                assert!(Aggregate4::admits(&strong));
                assert_eq!(strong.shape(), weak.shape());
                assert_eq!(leaf_programs4(&weak, &client()), Err(RvmError::Statement));
                // Already stronger, or without a stronger schedule.
                assert_eq!(MoreWork::new(strong), None);
            }
        }
        for (id, schedule, admitted) in [
            (ZkVmId::Sp1, N26, false),
            (ZkVmId::Sp1, AGG4_N26, true),
            (ZkVmId::Sp1, AGG4_N25, false),
            (ZkVmId::Zisk, N22, true),
            (ZkVmId::LeanVm, N22, false),
            (ZkVmId::LeanVm, N25, false),
            (ZkVmId::Zisk, N25, false),
            (ZkVmId::Airbender, AGG4_N25, false),
            (ZkVmId::Aggregate, AGG4_N25, false),
        ] {
            assert_eq!(Aggregate4::admits(&Stub(id, schedule)), admitted);
        }
        assert!(MoreWork::new(Stub(ZkVmId::Zisk, N22)).is_none());
    }

    /// The work is part of the client key, of the first program and of the
    /// bridge program, so a leaf key fixes it. The last program is the same for
    /// both amounts: a list of last programs, which is enough for a pair,
    /// would let weak first proofs into a batch of four.
    #[test]
    fn the_leaf_key_binds_the_work_and_the_last_program_does_not() {
        fn check(weak: impl Late + Copy, last: Digest) {
            let key = client();
            let strong = some(MoreWork::new(weak));
            let programs = ok(leaf_programs4(&strong, &key));
            let vk = ok(key.vk(&strong));
            assert_ne!(vk, ok(key.vk(&weak)));

            let public = PublicInputs {
                zkvm_id: weak.zkvm_id(),
                program_vkey: ok(key.vk(&weak)),
                public_values_hash: [0; 32],
            };
            let compile = |policy| {
                let bridged = crate::recursion::late::bridge(&weak, &key, public, None);
                let bridge = ok(complete(policy, ok(bridged).1));
                let bridge = Key {
                    policy,
                    layout: bridge.layout,
                    program: bridge.program_digest(),
                };
                let shrink = ok(shrink_key(Policy::AGG_SHRINK_N20, &bridge));
                [ok(key.program(&weak)), bridge.program, shrink.program]
            };
            let refused = compile(Policy::AGG_BRIDGE_N22);
            assert_ne!(programs[0], refused[0]);
            assert_ne!(programs[1], refused[1]);
            assert_eq!((programs[2], refused[2]), (last, last));
            let leaf = chain_vkey(&programs, &vk);
            assert_ne!(leaf, chain_vkey(&refused, &public.program_vkey));
            // Neither part alone passes for the other work.
            assert_ne!(leaf, chain_vkey(&refused, &vk));
            assert_ne!(leaf, chain_vkey(&programs, &public.program_vkey));

            // The bridge schedule is what the last program shows.
            assert_ne!(compile(Policy::BRIDGE_N22)[2], last);
        }
        let gkr_keccak = |size| GkrKeccakMembership(RateProfile::Rate16, size);
        check(gkr_keccak(BlueprintSchedule::N25), AGG_SHRINK_PROGRAM);
        check(gkr_keccak(BlueprintSchedule::N26), AGG_SHRINK_N26_PROGRAM);
        // leanVM fits with either amount of work, under different leaf keys.
        let key = client();
        let [weak, strong] = [
            ok(leaf_programs4(&LeanVm, &key)),
            ok(leaf_programs4(&some(MoreWork::new(LeanVm)), &key)),
        ];
        assert_eq!(
            (weak[2], strong[2]),
            (AGG_SHRINK_PROGRAM, AGG_SHRINK_PROGRAM)
        );
        assert!(weak[0] != strong[0] && weak[1] != strong[1]);
    }
}
