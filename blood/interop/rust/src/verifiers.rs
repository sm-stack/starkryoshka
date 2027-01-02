//! The L1 verifier and the verifiers of SP1 and `ZisK`: vectors, and proofs for the other language.
//! `interop/verifiers.blood` has the same halves, and writes the same bytes.
use crate::{
    bridges::programs,
    exchange::record,
    rvm::{
        cubics, digests, generic_record, lanes, late_bytes, read_late_key, read_statement,
        statement_bytes, words,
    },
    vectors::{Rng, encode, hashed, line},
};
use rayon::prelude::*;
use starkryoshka_adapter_common::{PublicInputs, ZkVmId};
use starkryoshka_field::Ef;
use starkryoshka_l1_verifier::{
    self as l1,
    layout::{self, Tree, sel},
    vmless::{self, CheckedCore},
};
use starkryoshka_rvm::{
    Key, Policy, RvmError,
    air::Native,
    example::{self, Counter},
    fixed,
    proof::{
        MAIN_OPENINGS,
        late::{self, Early, Lookup, MoreWork, Openings, Point, Relation},
        prove,
    },
    recursion::{ProofReader, complete, late::bridge, shrink, shrink_key},
    registry::chain_vkey,
};
use starkryoshka_sp1_verifier::{self as sp1, PROGRAM, Shrink};
use starkryoshka_zisk_verifier::{self as zisk, Vadcop};

pub const ROM: [u64; 4] = [
    7_446_428_795_450_488_681,
    14_079_471_120_546_152_230,
    10_336_116_091_114_721_665,
    560_677_452_129_968_275,
];
/// Outer proofs that are checked in.
const ROUTES: [&str; 9] = [
    "production",
    "counter",
    "leanvm",
    "leanpcs",
    "gkr_keccak",
    "sdk_blueprint",
    "sdk_blueprint_keccak",
    "aggregate",
    "aggregate4",
];

/// A file of a Rust crate. The harness runs in the directory of the Blood workspace.
pub fn file(path: &str) -> Vec<u8> {
    std::fs::read(format!("../{path}")).unwrap()
}
fn route(name: &str) -> (PublicInputs, Vec<u8>) {
    let base = "core/l1-verifier/fixtures";
    let public = read_statement(&file(&format!("{base}/{name}.statement"))).unwrap();
    (public, file(&format!("{base}/vmless/{name}.bin")))
}

/// What a verifier says about copies with one changed byte each, at up to `count` places.
fn answers(
    name: &str,
    bytes: &[u8],
    count: usize,
    check: impl Fn(&[u8]) -> Result<(), String> + Sync,
) {
    let step = bytes.len().div_ceil(count);
    let out: Vec<String> = (0..bytes.len())
        .into_par_iter()
        .step_by(step)
        .map(|at| {
            let mut copy = bytes.to_vec();
            copy[at] ^= 1 << (at / step % 8);
            check(&copy).map_or_else(|e| e, |()| "accepted".into()) + "\n"
        })
        .collect();
    assert!(check(bytes).is_ok());
    hashed(name, out.concat().as_bytes());
}

/// Deterministic results.
pub fn vectors() {
    let mut rng = Rng(0x76_6572_6966_79);
    l1_layout();
    l1_relation(&mut rng);
    for name in ROUTES {
        let (public, proof) = route(name);
        let check = |p: &[u8]| vmless::verify(public, p).map_err(|e| e.to_string());
        answers(&format!("l1.errors.{name}"), &proof, 400, check);
    }
    code();
    let shrink = file("adapters/sp1-verifier/fixtures/shrink.words");
    let check = |p: &[u8]| {
        sp1::verify(PROGRAM, p)
            .map(drop)
            .map_err(|e| e.to_string())
    };
    answers("sp1.errors", &shrink, 48, check);
    late_air("sp1", &Shrink, &mut rng);
    let leaf = file("adapters/zisk-verifier/fixtures/poseidon2_leaf.bin");
    let check = |p: &[u8]| {
        zisk::verify(&ROM, p)
            .map(drop)
            .map_err(|e| e.to_string())
    };
    answers("zisk.errors", &leaf, 1000, check);
    let outputs = core::array::from_fn(|_| rng.next() as u32);
    line("zisk.outputs", &zisk::outputs_hash(&outputs));
    late_air("zisk", &Vadcop, &mut rng);
}

fn l1_layout() {
    let mut out = vec![layout::NT, layout::NP, layout::USED, layout::ZEROCHECK];
    for layer in 0..=layout::LAYERS {
        out.extend([layout::nodes(layer), layout::layer_row(layer)]);
        out.extend((0..2 * layer).map(|j| layout::round(layer, j)));
    }
    for (tree, queries) in Tree::ALL.into_iter().zip([14, 10]) {
        out.extend((0..=queries).map(|j| tree.chain(j)));
    }
    line("l1.layout", &words(out.into_iter().map(|x| x as u64)));
    let selectors = layout::selectors();
    let rows: Vec<u8> = (0..layout::ROWS)
        .flat_map(|row| selectors.map(|s| u8::from(l1::contains(s, row))))
        .collect();
    hashed("l1.selectors", &rows);
}

/// The constraints on random rows, whose selectors are zero half of the time.
fn l1_relation(rng: &mut Rng) {
    let out: [Ef; 64] = core::array::from_fn(|_| {
        let open: [Ef; layout::OPENINGS] = cubics(rng);
        let s: [Ef; sel::COUNT] = core::array::from_fn(|_| {
            let x = rng.ef();
            if rng.next() % 2 == 0 { Ef::ZERO } else { x }
        });
        let roots: [[Ef; 4]; 2] = core::array::from_fn(|_| lanes(rng).map(Ef::from_base));
        l1::evaluate_with(
            &core::array::from_fn(|i| open[i]),
            &core::array::from_fn(|i| open[layout::COLS + i]),
            &core::array::from_fn(|i| open[layout::COLS + layout::NEXT.len() + i]),
            &s,
            &roots,
            rng.ef(),
        )
    });
    hashed("l1.relation", &encode(&out));
}

/// The decompressed program of the SP1 verifier.
fn code() {
    let compressed = file("adapters/sp1-verifier/src/verifier.z");
    let code = miniz_oxide::inflate::decompress_to_vec_zlib(&compressed).unwrap();
    line("sp1.code.len", &words([code.len() as u64]));
    hashed("sp1.code", &code);
}

fn random_openings(rng: &mut Rng) -> Openings {
    core::array::from_fn(|_| cubics::<MAIN_OPENINGS>(rng))
}
fn lookup(rng: &mut Rng) -> Lookup {
    let (beta, gamma) = (rng.ef(), rng.ef());
    let mut powers = [Ef::ONE; 193];
    for i in 1..powers.len() {
        powers[i] = powers[i - 1] * beta;
    }
    Lookup { powers, gamma }
}

/// Programs and keys above a relation, and its values and prover samples on random rows.
fn late_air(name: &str, air: &impl late::Air, rng: &mut Rng) {
    let key = late::Key {
        bytecode: lanes(rng),
        iv: rng.digest(),
        fixed: (lanes(rng), rng.fp()),
    };
    for (name, bytes) in programs(format!("{name}.key"), air, &key, true) {
        line(&name, &bytes);
    }
    let mut out = Vec::new();
    for _ in 0..8 {
        let bus = lookup(rng);
        let early = Early { bus, rho: rng.ef() };
        let [z, w, quotient] = cubics(rng);
        let relation = Relation {
            point: Point {
                early,
                z,
                w,
                quotient,
            },
            bus: lookup(rng),
            alpha: rng.ef(),
            public: cubics(rng),
        };
        let (start, step) = (random_openings(rng), random_openings(rng));
        out.push(air.evaluate(&mut Native, &start, &relation));
        for omit in 0..3 {
            let mut at = start;
            out.extend(air.samples(&mut Native, &mut at, &step, &relation, omit));
        }
    }
    hashed(&format!("{name}.relation"), &encode(&out));
}

/// Proofs of one chain up to what the L1 contract verifies.
pub fn proofs(name: &str, rng: &mut Rng) {
    match name {
        "l1" => counter(rng),
        "sp1" => sp1_chain(),
        _ => zisk_chain(),
    }
}

/// The dedicated example circuit over `2^22` cells, from a random start.
fn counter(rng: &mut Rng) {
    let log = Policy::BRIDGE_N22.row_log();
    let key = Key {
        policy: Policy::BRIDGE_N22,
        layout: Counter { row_log: log },
        program: Counter::PROGRAM,
    };
    let start = rng.next() >> 1;
    let public = example::statement(start, 1 << log);
    let bytes = prove(&key, public, &example::trace(key.layout, start)).unwrap();
    hashed("l1.counter", &bytes);
    let (public, circuit) = shrink(&key, public, &mut ProofReader::new(&bytes)).unwrap();
    let f = complete(Policy::SHRINK_N20, circuit).unwrap();
    let key = Key {
        policy: Policy::SHRINK_N20,
        layout: f.layout,
        program: f.program_digest(),
    };
    normalized(&key, public, &prove(&key, public, &f.trace()).unwrap());
}

/// Record the n20 proof, the fixed core over it and the outer proof.
fn normalized(key: &Key, public: PublicInputs, bytes: &[u8]) -> PublicInputs {
    generic_record("shrink", key, &public, bytes);
    let (outer, table) = fixed::materialize(key.program, public, bytes).unwrap();
    hashed("rvm.fixed.table", &encode(&table));
    let core = vmless::prove_core(outer, &table).unwrap();
    record("rvm.fixed", &[&statement_bytes(&outer), &core]);
    let last = CheckedCore::new(outer, &core).unwrap().prove().unwrap();
    assert_eq!(last, vmless::prove(outer, &core).unwrap());
    record("l1.outer", &[&statement_bytes(&outer), &last]);
    outer
}

/// Record the first proof and its bridge, and go on with the n20 proof.
fn above(name: &str, air: &impl late::Air, key: &late::Key, public: PublicInputs, first: &[u8]) {
    let all = [
        digests(&[key.program(air).unwrap()]),
        key.vk(air).unwrap().to_vec(),
    ];
    line(&format!("{name}.registered"), &all.concat());
    let (statement, key_bytes) = (statement_bytes(&public), late_bytes(key));
    record(&format!("{name}.first"), &[&statement, &key_bytes, first]);
    let (bound, circuit) = bridge(air, key, public, Some(first)).unwrap();
    let f = complete(Policy::BRIDGE_N22, circuit).unwrap();
    let adapter = Key {
        policy: Policy::BRIDGE_N22,
        layout: f.layout,
        program: f.program_digest(),
    };
    let bytes = prove(&adapter, bound, &f.trace()).unwrap();
    generic_record("adapter", &adapter, &bound, &bytes);
    let (inner, circuit) = shrink(&adapter, bound, &mut ProofReader::new(&bytes)).unwrap();
    let f = complete(Policy::SHRINK_N20, circuit).unwrap();
    let small = shrink_key(Policy::SHRINK_N20, &adapter).unwrap();
    assert_eq!(f.program_digest(), small.program);
    let outer = normalized(&small, inner, &prove(&small, inner, &f.trace()).unwrap());
    let chain = [key.program(air).unwrap(), adapter.program, small.program];
    assert_eq!(outer.program_vkey, chain_vkey(&chain, &public.program_vkey));
}

fn sp1_chain() {
    let proof = file("adapters/sp1-verifier/fixtures/shrink.words");
    let (exec, prepared, key, fixed) =
        sp1::Execution::prepare_registered(PROGRAM, &proof).unwrap();
    line("sp1.rows", &words([exec.rows() as u64]));
    record("sp1.shrink", &[&exec.hash(), &proof]);
    let public = PublicInputs {
        zkvm_id: ZkVmId::Sp1,
        program_vkey: key.vk(&Shrink).unwrap(),
        public_values_hash: exec.hash(),
    };
    let first =
        late::prove_prepared(&Shrink, &key, public, &exec, Some(&fixed), prepared).unwrap();
    drop(fixed);
    above("sp1", &Shrink, &key, public, &first);
    let more = MoreWork::new(Shrink).unwrap();
    let all = [
        digests(&[key.program(&more).unwrap()]),
        key.vk(&more).unwrap().to_vec(),
    ];
    line("sp1.more", &all.concat());
}

fn zisk_chain() {
    let proof = file("adapters/zisk-verifier/fixtures/poseidon2_leaf.bin");
    let exec = zisk::Execution::new(ROM, &proof).unwrap();
    line("zisk.rows", &words(exec.counts().map(|n| n as u64)));
    record("zisk.leaf", &[&exec.hash(), &proof]);
    let (key, fixed) = exec.checked_registration_with_fixed().unwrap();
    let public = PublicInputs {
        zkvm_id: ZkVmId::Zisk,
        program_vkey: key.vk(&Vadcop).unwrap(),
        public_values_hash: exec.hash(),
    };
    let first = late::prove_with_fixed(&Vadcop, &key, public, &exec, &fixed).unwrap();
    drop(fixed);
    above("zisk", &Vadcop, &key, public, &first);
}

/// Whether a record of this module holds. `None` for a malformed one.
pub fn holds(kind: &str, f: &[Vec<u8>]) -> Option<bool> {
    let first = |air: &dyn Fn(&late::Key, PublicInputs) -> Result<(), RvmError>,
                 public: &[u8],
                 key: &[u8]| {
        Some(air(&read_late_key(key)?, read_statement(public)?).is_ok())
    };
    match (kind, f) {
        ("l1.outer", [public, proof]) => {
            Some(vmless::verify(read_statement(public)?, proof).is_ok())
        }
        ("sp1.shrink", [hash, proof]) => {
            Some(sp1::verify(PROGRAM, proof).is_ok_and(|h| h[..] == hash[..]))
        }
        ("zisk.leaf", [hash, proof]) => Some(
            zisk::verify(&ROM, proof).is_ok_and(|out| zisk::outputs_hash(&out)[..] == hash[..]),
        ),
        ("sp1.first", [public, key, proof]) => {
            first(&|k, p| late::verify(&Shrink, k, p, proof), public, key)
        }
        ("zisk.first", [public, key, proof]) => {
            first(&|k, p| late::verify(&Vadcop, k, p, proof), public, key)
        }
        _ => None,
    }
}
