//! The recursive machine: vectors, and proofs for the other language. `interop/rvm.blood` has the same halves, and writes
//! the same bytes.
use crate::{
    exchange::record,
    machine::{self, Late, SMALL, Wrapped, sample, wrap},
    vectors::{Rng, encode, hashed, line},
};
use starkryoshka_adapter_common::{PublicInputs, ZkVmId};
use starkryoshka_field::{Ef, Fp};
use starkryoshka_l1_verifier::vmless;
use starkryoshka_rvm::{
    Key, Policy, RvmError,
    accelerator::Machine,
    air::{self, Air, Native, PUBLIC_WORDS, Relation, Row, Terms, lift},
    example::{self, Counter},
    fixed, gadgets, gkr,
    layout::{COLS, Layout, sel, selectors_at_point, selectors_at_row},
    poly,
    proof::{
        MAIN_OPENINGS,
        late::{self, Air as LateAir, FixedCommitment, MoreWork, N22, N25, N26, prove_with_fixed},
        native, prove, public_words, verify,
    },
    recursion::{complete, late::bridge, outer_statement, shrink_key},
    registry::{self, Registry, RegistryError},
    witness::{Trace, auxiliary, violations},
};
use starkryoshka_transcript::poseidon2::{self, Digest};

pub fn words(values: impl IntoIterator<Item = u64>) -> Vec<u8> {
    values.into_iter().flat_map(u64::to_be_bytes).collect()
}
pub fn sizes(l: &Layout) -> Vec<u8> {
    words(l.sizes().map(|x| x as u64))
}
pub fn digests(list: &[Digest]) -> Vec<u8> {
    list.iter().flat_map(|&d| poseidon2::encode(d)).collect()
}
pub fn lanes(rng: &mut Rng) -> Digest {
    core::array::from_fn(|_| rng.fp())
}
pub fn cubics<const N: usize>(rng: &mut Rng) -> [Ef; N] {
    core::array::from_fn(|_| rng.ef())
}
pub fn statement_bytes(public: &PublicInputs) -> Vec<u8> {
    let mut out = vec![public.zkvm_id as u8];
    out.extend(public.program_vkey);
    out.extend(public.public_values_hash);
    out
}
pub fn late_bytes(key: &late::Key) -> Vec<u8> {
    let mut out = digests(&[key.bytecode]);
    out.extend(key.iv);
    out.extend(digests(&[key.fixed.0]));
    out.extend(key.fixed.1.to_be_bytes());
    out
}

/// Deterministic results.
pub fn vectors() {
    let mut rng = Rng(0x72_766d);
    arithmetic(&mut rng);
    layouts(&mut rng);
    relations(&mut rng);
    programs(&mut rng);
    fixed_machine(&mut rng);
    registries(&mut rng);
    late_keys(&mut rng);
}

fn arithmetic(rng: &mut Rng) {
    let state: [Ef; 16] = cubics(rng);
    let (mut outer, mut inner) = (state, state);
    gadgets::external(&mut outer);
    gadgets::internal(&mut inner);
    let mut out = [outer, inner].concat();
    for round in 0..8 {
        out.extend(gadgets::full(&state, round));
    }
    out.extend(state.map(gadgets::sbox));
    hashed("rvm.gadgets", &encode(&out));
    let mut keys: Vec<Fp> = (0..8)
        .flat_map(|r| (0..16).map(move |l| gadgets::full_key(r, l)))
        .collect();
    keys.extend((0..22).map(gadgets::partial_key));
    hashed("rvm.round_keys", &encode(&keys));

    hashed("rvm.eq_table", &encode(&poly::eq_table(&cubics::<9>(rng))));
    let mut values: [Ef; 9] = cubics(rng);
    poly::interpolate(&mut values).unwrap();
    line("rvm.interpolate", &encode(&values));

    let mut out = Vec::new();
    for _ in 0..16 {
        let (v, u) = (cubics(rng), cubics(rng));
        out.extend(gkr::combine(&v));
        out.push(gkr::descend(&v, u, rng.ef()));
    }
    hashed("rvm.gkr.nodes", &encode(&out));
    let layers = (0..24).map(|log| gkr::layers(log).map_or(99, |n| n as u64));
    line("rvm.gkr.layers", &words(layers));
}

fn layouts(rng: &mut Rng) {
    let base = machine::program(&mut rng.next())
        .1
        .finish(8)
        .unwrap()
        .layout;
    line("rvm.layout", &sizes(&base));
    let mut out = Vec::new();
    for (i, size) in base.sizes().into_iter().enumerate() {
        for other in [
            0,
            size.wrapping_sub(1),
            size + 1,
            size + 4,
            1 << 20,
            1 << 63,
        ] {
            let mut s = base.sizes().map(|x| x as u64);
            s[i] = other as u64;
            out.push(u8::from(machine::layout(s).is_valid()));
        }
    }
    line("rvm.layout.valid", &out);
    for (name, l) in [
        ("sample", base),
        ("shrink", Layout::SHRINK_N20),
        ("core", Key::CORE_SHRINK.layout),
    ] {
        let starts = [
            l.program_start(),
            l.ext_start(),
            l.digits_start(),
            l.equality_start(),
            l.dots_start(),
            l.sboxes_start(),
            l.gates_start(),
            l.memory_start(),
            l.used_rows(),
            l.tape_in(),
            l.tape_out(),
            l.heap(),
        ];
        line(
            &format!("rvm.layout.{name}"),
            &words(starts.map(|x| x as u64)),
        );
        let rows: Vec<Ef> = (0..l.rows())
            .flat_map(|r| selectors_at_row(&l, r))
            .collect();
        hashed(&format!("rvm.selectors.{name}"), &encode(&rows));
        let point: Vec<Ef> = (0..l.row_log).map(|_| rng.ef()).collect();
        let at = selectors_at_point(&mut Native, &l, &point);
        hashed(&format!("rvm.selectors.{name}.point"), &encode(&at));
    }
    for (name, policy, layout) in [
        ("shrink", Policy::SHRINK_N20, Layout::SHRINK_N20),
        ("aggregate", Policy::AGG_SHRINK_N20, Layout::SHRINK_N20),
        ("core", Policy::CORE_SHRINK_N19, Key::CORE_SHRINK.layout),
        ("mixed", Policy::CORE_SHRINK_N19, Layout::SHRINK_N20),
        ("test", Policy::insecure_test_only(base.row_log), base),
    ] {
        let program = lanes(rng);
        let key = Key {
            policy,
            layout,
            program,
        };
        let description = key.description().map_or(vec![0], |d| digests(&[d]));
        line(&format!("rvm.description.{name}"), &description);
    }
}

fn terms_of(t: &Terms<Ef>) -> Vec<Ef> {
    [t.num, t.den].concat()
}

/// Rows of random values, whose selectors are zero half of the time.
fn relations(rng: &mut Rng) {
    let layout = Layout::SHRINK_N20;
    let counter = Counter { row_log: 9 };
    let core = Key::CORE_SHRINK;
    let one_tree_counter = Key {
        policy: Policy::insecure_one_tree_test_only(9),
        layout: counter,
        program: Counter::PROGRAM,
    };
    let (mut generic, mut dedicated, mut one_tree) = (Vec::new(), Vec::new(), Vec::new());
    for _ in 0..32 {
        let values: [Ef; 64 + 20 + 3 + 36 + 3] = cubics(rng);
        let row = Row {
            main: core::array::from_fn(|i| values[i]),
            next: core::array::from_fn(|i| values[64 + i]),
            sum: core::array::from_fn(|i| values[84 + i]),
            pairs: core::array::from_fn(|k| core::array::from_fn(|i| values[87 + 3 * k + i])),
            sum_next: core::array::from_fn(|i| values[123 + i]),
        };
        let s: [Ef; sel::COUNT] = core::array::from_fn(|_| {
            let x = rng.ef();
            if rng.next() % 2 == 0 { Ef::ZERO } else { x }
        });
        let public: [Fp; PUBLIC_WORDS] = core::array::from_fn(|_| rng.fp());
        let (program, bus, alpha) = (lanes(rng), cubics(rng), rng.ef());
        let lifted = public.map(Ef::from_base);
        let of = |air: &dyn Fn() -> Option<Relation<Ef>>| air().unwrap();
        let invert = |_: &mut Native, x: Ef| x.inv();
        let a = &mut Native;
        let r = of(&|| {
            Relation::new(
                &mut Native,
                &layout,
                lift(program),
                &lifted,
                bus,
                alpha,
                invert,
            )
        });
        generic.push(r.public);
        generic.extend(terms_of(&air::terms(&layout, &row, &s, &r)));
        generic.push(Machine::Generic(layout).evaluate(a, &row, &s, &r));
        let r = of(&|| {
            Relation::new(
                &mut Native,
                &counter,
                lift(program),
                &lifted,
                bus,
                alpha,
                invert,
            )
        });
        dedicated.push(r.public);
        dedicated.extend(terms_of(&air::terms(&counter, &row, &s, &r)));
        dedicated.push(air::evaluate(&counter, a, &row, &s, &r));

        let (term, lambda, point) = (cubics(rng), rng.ef(), cubics::<13>(rng));
        let main: [Ef; MAIN_OPENINGS] = core::array::from_fn(|i| values[i]);
        one_tree
            .push(native::air(&core, &public, bus, alpha, &term, lambda, &point, &main).unwrap());
        one_tree.push(
            native::air(
                &one_tree_counter,
                &public,
                bus,
                alpha,
                &term,
                lambda,
                &point[..9],
                &main,
            )
            .unwrap(),
        );
        one_tree.push(native::public_sum(&core, &public, bus).unwrap());
        one_tree.push(native::leaf_weight(alpha));
        one_tree.push(native::functional(&point, alpha, &cubics::<19>(rng)));
        one_tree.push(native::value(&main, alpha));
        one_tree.extend(native::statement(&core, &public).unwrap());
    }
    hashed("rvm.air.generic", &encode(&generic));
    hashed("rvm.air.counter", &encode(&dedicated));
    hashed("rvm.air.one_tree", &encode(&one_tree));
}

/// Both tables of a trace and the rows that violate its relation.
fn trace_lines<M: Air>(name: &str, t: &Trace<M>, public: PublicInputs, rng: &mut Rng) {
    hashed(&format!("rvm.trace.{name}.main"), &encode(&t.main));
    let relation = Relation::new(
        &mut Native,
        &t.layout,
        lift(t.program),
        &public_words(public).map(Ef::from_base),
        cubics(rng),
        rng.ef(),
        |_, x| x.inv(),
    )
    .unwrap();
    let aux = auxiliary(t, &relation).unwrap();
    hashed(&format!("rvm.trace.{name}.aux"), &encode(&aux));
    let rows = violations(t, &aux, &relation);
    line(
        &format!("rvm.trace.{name}.violations"),
        &words([rows.len() as u64]),
    );
}

fn key_line(name: &str, key: &Result<Key, RvmError>) {
    let bytes = key.as_ref().map_or(vec![0], |k| {
        [sizes(&k.layout), digests(&[k.program])].concat()
    });
    line(&format!("rvm.key.{name}"), &bytes);
}

/// Compiled programs, their traces, and the keys of the machines above them.
fn programs(rng: &mut Rng) {
    let (small, public, trace) = sample(&mut rng.next(), 8, Policy::insecure_test_only);
    key_line("sample", &Ok(small));
    trace_lines("sample", &trace, public, rng);
    let counter = Counter { row_log: 8 };
    trace_lines(
        "counter",
        &example::trace(counter, 1 << 40),
        example::statement(1 << 40, 256),
        rng,
    );
    let mut wrong = public;
    wrong.public_values_hash[0] ^= 1;
    trace_lines("wrong", &trace, wrong, rng);

    let test = Policy::insecure_test_only(12);
    key_line("recursive", &shrink_key(test, &small));
    key_line(
        "too_small",
        &shrink_key(Policy::insecure_test_only(8), &small),
    );
    let dedicated = Key {
        policy: Policy::insecure_test_only(8),
        layout: counter,
        program: Counter::PROGRAM,
    };
    key_line("dedicated", &shrink_key(test, &dedicated));
    for (name, adapter, policy) in [
        ("shrink", Policy::BRIDGE_N22, Policy::SHRINK_N20),
        ("aggregate", Policy::AGG_BRIDGE_N22, Policy::AGG_SHRINK_N20),
    ] {
        let (_, circuit) = machine::program(&mut rng.next());
        let f = complete(adapter, circuit).unwrap();
        let inner = Key {
            policy: adapter,
            layout: f.layout,
            program: f.program_digest(),
        };
        key_line(&format!("{name}.inner"), &Ok(inner));
        let key = shrink_key(policy, &inner);
        key_line(name, &key);
        if name == "shrink" {
            key_line("core", &shrink_key(Policy::CORE_SHRINK_N19, &key.unwrap()));
        }
    }
}

fn fixed_machine(rng: &mut Rng) {
    line("rvm.fixed.image", &digests(&[fixed::IMAGE]));
    let rows: Vec<Ef> = (0..1 << fixed::LOG).flat_map(fixed::at_row).collect();
    hashed("rvm.fixed.selectors", &encode(&rows));
    let mut out = Vec::new();
    for _ in 0..16 {
        let public = core::array::from_fn(|_| rng.fp());
        out.extend(fixed::statement(&public));
        out.push(fixed::terminal(&public, &cubics(rng)));
    }
    hashed("rvm.fixed.terminal", &encode(&out));
}

/// Random operations on few programs and keys, so that every refusal occurs.
fn registries(rng: &mut Rng) {
    let programs: [Digest; 3] = core::array::from_fn(|_| lanes(rng));
    let vkeys: [[u8; 32]; 3] = core::array::from_fn(|_| rng.digest());
    let mut out = registry::step(&programs[0], &vkeys[0]).to_vec();
    out.extend(registry::chain_vkey(&programs, &vkeys[1]));
    out.extend(registry::chain_vkey(&[], &vkeys[1]));
    let code = |e: RegistryError| match e {
        RegistryError::ChainLength => 1,
        RegistryError::DuplicateChain => 2,
        RegistryError::SuffixChain => 3,
        RegistryError::UnknownChain => 4,
        RegistryError::AlreadyRegistered => 5,
    };
    let mut r = Registry::new();
    for _ in 0..200 {
        let zkvm = [ZkVmId::Zisk, ZkVmId::LeanVm][(rng.next() % 2) as usize];
        let (index, vkey) = ((rng.next() % 6) as u32, vkeys[(rng.next() % 3) as usize]);
        if rng.next() % 2 == 0 {
            let n = rng.next() % 10;
            let n = if n < 6 { n % 4 } else { n };
            let chain: Vec<Digest> = (0..n)
                .map(|_| programs[(rng.next() % 3) as usize])
                .collect();
            match r.add_chain(zkvm, &chain) {
                Ok(index) => out.extend([0, index as u8]),
                Err(e) => out.push(code(e)),
            }
        } else {
            match r.register(zkvm, index, &vkey) {
                Ok(key) => {
                    out.extend(key);
                    let public = PublicInputs {
                        zkvm_id: zkvm,
                        program_vkey: key,
                        public_values_hash: [0; 32],
                    };
                    let entry = r.lookup(&public).unwrap();
                    out.extend([entry.zkvm, entry.chain as u8]);
                    out.extend(entry.vkey);
                }
                Err(e) => out.push(code(e)),
            }
        }
        out.extend(r.key_of(zkvm, index, &vkey).unwrap_or_default());
        out.extend(digests(r.chain(zkvm, index).unwrap_or_default()));
    }
    hashed("rvm.registry", &out);
}

/// Keys of relations with four tables, and the programs that verify their proofs.
fn late_keys(rng: &mut Rng) {
    for (name, schedule) in [("small", SMALL), ("n22", N22), ("n25", N25), ("n26", N26)] {
        let air = Late([rng.next() as u8], schedule);
        let made = if name == "small" {
            None
        } else {
            Some((lanes(rng), rng.fp()))
        };
        let (key, public) = machine::late_key(&air, &mut rng.next(), made).unwrap();
        late_line(name, &air, &key, public);
        let shape = air.0;
        if let Some(strong) = MoreWork::new(air) {
            let public = PublicInputs {
                program_vkey: key.vk(&strong).unwrap(),
                ..public
            };
            late_line(&format!("{name}.more"), &strong, &key, public);
        } else {
            line(&format!("rvm.late.{name}.more"), &shape);
        }
    }
}
fn late_line(name: &str, air: &impl LateAir, key: &late::Key, public: PublicInputs) {
    let mut out = digests(&[key.program(air).unwrap(), key.fixed.0]);
    out.extend(key.vk(air).unwrap());
    line(&format!("rvm.late.{name}"), &out);
    let (outer, circuit) = bridge(air, key, public, None).unwrap();
    let f = circuit.finish(14).unwrap();
    let out = [
        statement_bytes(&outer),
        sizes(&f.layout),
        digests(&[f.program_digest()]),
    ];
    line(&format!("rvm.late.{name}.bridge"), &out.concat());
}

/// Proofs of every kind of machine.
pub fn proofs(rng: &mut Rng) {
    for (name, log) in [("two", 8), ("one", 9)] {
        let policy = policy_of(name).unwrap();
        let (key, public, trace) = sample(&mut rng.next(), log, policy);
        let bytes = prove(&key, public, &trace).unwrap();
        generic_record(name, &key, &public, &bytes);
        if name == "two" {
            let inner = Wrapped { key, public, bytes };
            let (key, outer, trace) = wrap(Policy::insecure_test_only(12), &inner).unwrap();
            let bytes = prove(&key, outer, &trace).unwrap();
            generic_record("recursive", &inner.key, &public, &bytes);
        }
    }
    let (air, start) = (Counter { row_log: 8 }, rng.next() >> 1);
    let public = example::statement(start, 256);
    let bytes = prove(&counter_key(), public, &example::trace(air, start)).unwrap();
    record("rvm.counter", &[&statement_bytes(&public), &bytes]);
    late_proofs(rng);
    chain(rng);
}

fn policy_of(name: &str) -> Option<fn(usize) -> Policy> {
    Some(match name {
        "two" | "recursive" => |log| Policy::insecure_test_only(log),
        "one" => |log| Policy::insecure_one_tree_test_only(log),
        "adapter" => |_| Policy::BRIDGE_N22,
        "shrink" => |_| Policy::SHRINK_N20,
        "core" => |_| Policy::CORE_SHRINK_N19,
        "agg_bridge" => |_| Policy::AGG_BRIDGE_N22,
        "agg_shrink" => |_| Policy::AGG_SHRINK_N20,
        _ => return None,
    })
}
fn counter_key() -> Key<Counter> {
    Key {
        policy: Policy::insecure_test_only(8),
        layout: Counter { row_log: 8 },
        program: Counter::PROGRAM,
    }
}
pub fn generic_record(name: &str, key: &Key, public: &PublicInputs, bytes: &[u8]) {
    let fields = [
        statement_bytes(public),
        digests(&[key.program]),
        sizes(&key.layout),
        bytes.to_vec(),
    ];
    record(
        &format!("rvm.{name}"),
        &fields.each_ref().map(Vec::as_slice),
    );
}

fn late_proofs(rng: &mut Rng) {
    let air = Late([rng.next() as u8], SMALL);
    let (key, public) = machine::late_key(&air, &mut rng.next(), None).unwrap();
    let handle = FixedCommitment::new(&air, machine::counters()).unwrap();
    let bytes = prove_with_fixed(&air, &key, public, &air, &handle).unwrap();
    let fields = [
        air.0.to_vec(),
        statement_bytes(&public),
        late_bytes(&key),
        bytes,
    ];
    record("rvm.late", &fields.each_ref().map(Vec::as_slice));
    let [shape, statement, key_bytes, bytes] = fields;
    let (outer, circuit) = bridge(&air, &key, public, Some(&bytes)).unwrap();
    let f = circuit.finish(14).unwrap();
    let key = Key {
        policy: Policy::insecure_test_only(14),
        layout: f.layout,
        program: f.program_digest(),
    };
    let bytes = prove(&key, outer, &f.trace()).unwrap();
    record("rvm.bridge", &[&shape, &statement, &key_bytes, &bytes]);
}

/// The production machines: an adapter of `2^22` cells, the two machines above it, and the fixed core of the L1 verifier.
fn chain(rng: &mut Rng) {
    let (key, public, trace) = sample(&mut rng.next(), 16, |_| Policy::BRIDGE_N22);
    let bytes = prove(&key, public, &trace).unwrap();
    drop(trace);
    generic_record("adapter", &key, &public, &bytes);
    let mut inner = Wrapped { key, public, bytes };
    for (name, policy) in [
        ("shrink", Policy::SHRINK_N20),
        ("core", Policy::CORE_SHRINK_N19),
    ] {
        let (key, public, trace) = wrap(policy, &inner).unwrap();
        hashed(&format!("rvm.{name}.trace"), &encode(&trace.main));
        let bytes = prove(&key, public, &trace).unwrap();
        generic_record(name, &key, &public, &bytes);
        if name == "core" {
            let (public, table) =
                fixed::materialize(inner.key.program, inner.public, &inner.bytes).unwrap();
            hashed("rvm.fixed.table", &encode(&table));
            let bytes = vmless::prove_core(public, &table).unwrap();
            record("rvm.fixed", &[&statement_bytes(&public), &bytes]);
        }
        inner = Wrapped { key, public, bytes };
    }
}

pub fn read_statement(bytes: &[u8]) -> Option<PublicInputs> {
    let bytes: &[u8; 65] = bytes.try_into().ok()?;
    let ids = [
        ZkVmId::Zisk,
        ZkVmId::Sp1,
        ZkVmId::Airbender,
        ZkVmId::LeanVm,
        ZkVmId::Aggregate,
    ];
    Some(PublicInputs {
        zkvm_id: ids.into_iter().find(|&id| id as u8 == bytes[0])?,
        program_vkey: core::array::from_fn(|i| bytes[1 + i]),
        public_values_hash: core::array::from_fn(|i| bytes[33 + i]),
    })
}
fn read_digest(bytes: &[u8]) -> Option<Digest> {
    poseidon2::decode(bytes.try_into().ok()?)
}
fn read_layout(bytes: &[u8]) -> Option<Layout> {
    let (words, rest) = bytes.as_chunks::<8>();
    let sizes: [[u8; 8]; 13] = words.try_into().ok()?;
    rest.is_empty()
        .then(|| machine::layout(sizes.map(u64::from_be_bytes)))
}
pub fn read_late_key(key: &[u8]) -> Option<late::Key> {
    let key: &[u8; 104] = key.try_into().ok()?;
    let first = Fp::from_be_bytes(key[96..].try_into().ok()?)?;
    Some(late::Key {
        bytecode: read_digest(&key[..32])?,
        iv: key[32..64].try_into().ok()?,
        fixed: (read_digest(&key[64..96])?, first),
    })
}
fn read_late(shape: &[u8], key: &[u8]) -> Option<(Late, late::Key)> {
    Some((Late(shape.try_into().ok()?, SMALL), read_late_key(key)?))
}

/// Whether a record of this module holds. `None` for a malformed one.
pub fn holds(kind: &str, f: &[Vec<u8>]) -> Option<bool> {
    let name = kind.strip_prefix("rvm.")?;
    match (name, f) {
        ("counter", [public, proof]) => {
            Some(verify(&counter_key(), read_statement(public)?, proof).is_ok())
        }
        ("late", [shape, public, key, proof]) => {
            let (air, key) = read_late(shape, key)?;
            Some(late::verify(&air, &key, read_statement(public)?, proof).is_ok())
        }
        ("bridge", [shape, public, key, proof]) => {
            let (air, key) = read_late(shape, key)?;
            let (outer, circuit) = bridge(&air, &key, read_statement(public)?, None).ok()?;
            let f = circuit.finish(14)?;
            let key = Key {
                policy: Policy::insecure_test_only(14),
                layout: f.layout,
                program: f.program_digest(),
            };
            Some(verify(&key, outer, proof).is_ok())
        }
        ("fixed", [public, proof]) => {
            Some(vmless::verify_core(read_statement(public)?, proof).is_ok())
        }
        (_, [public, program, sizes, proof]) => {
            let (public, layout) = (read_statement(public)?, read_layout(sizes)?);
            let key = Key {
                policy: policy_of(name)?(layout.row_log.min(18)),
                layout,
                program: read_digest(program)?,
            };
            if name == "recursive" {
                let outer = shrink_key(Policy::insecure_test_only(12), &key).ok()?;
                return Some(verify(&outer, outer_statement(&key, public), proof).is_ok());
            }
            if name == "core" && key != Key::CORE_SHRINK {
                return Some(false);
            }
            Some(verify(&key, public, proof).is_ok())
        }
        _ => None,
    }
}

const _: () = assert!(COLS == 64);
