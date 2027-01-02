//! Bridges of client proofs and both aggregates. `interop/bridge_bench.blood` runs the same work under the same names. Times
//! are milliseconds.
//!
//! Every machine starts from a proof that is checked in, so that a run of one benchmark has the memory of that one alone.
use crate::{
    bench::{self, time},
    rvm_bench::{MS, prover, read_digest},
};
use starkryoshka_adapter_common::{PublicInputs, ZkVmId};
use starkryoshka_field::Fp;
use starkryoshka_leanvm_verifier::vectors as guest;
use starkryoshka_rvm::{
    Key, Policy, RvmError,
    aggregate::{Aggregate, Aggregate4, Child, aggregate, aggregate4},
    air::Air,
    gkr_keccak, leanpcs,
    leanvm::{self, LeanVm},
    proof::late::{self, Commitment, FixedCommitment, Prover, prove_with_fixed},
    recursion::{ProofReader, complete, late::bridge},
    registry::chain_vkey,
    witness::Trace,
};
use starkryoshka_transcript::poseidon2::Digest;
use std::hint::black_box;

const PARTS: [&str; 9] = [
    "record",
    "tables",
    "n25_prove",
    "n25_verify",
    "n25_bytes",
    "n22_witness",
    "n22_prove",
    "n22_verify",
    "n22_bytes",
];
const TOP: [&str; 4] = ["witness", "prove", "verify", "bytes"];

fn selected(prefix: &str, parts: &[&str]) -> bool {
    parts
        .iter()
        .any(|p| bench::selected(&format!("{prefix}_{p}")))
}

macro_rules! fixture {
    ($name:literal) => {
        include_bytes!(concat!("../../../../core/l1-verifier/fixtures/", $name))
    };
}

/// The checked-in registration of a first proof, that proof, and the key of this client from its fixed commitment.
struct Registered {
    key: &'static [u8],
    n25: &'static [u8],
}

pub fn run() {
    if selected("bridge_leanvm", &PARTS) {
        let (head, opening) = guest::OPENING.split_first_chunk().unwrap();
        let (root, claims) = (read_digest(head), guest::claims().unwrap());
        let files = Registered {
            key: fixture!("leanvm.key"),
            n25: fixture!("leanvm.n25"),
        };
        client(
            "bridge_leanvm",
            &files,
            || leanvm::Execution::new(guest::PROOF, &claims, *guest::GUEST_IV, root, opening),
            |_| LeanVm,
            |_, fixed| late::Key {
                bytecode: root,
                iv: *guest::GUEST_IV,
                fixed,
            },
        );
    }
    if selected("bridge_leanpcs", &PARTS) {
        let (vk, public, proof) = leanpcs::fixture::client().unwrap();
        let files = Registered {
            key: fixture!("leanpcs.key"),
            n25: fixture!("leanpcs.n25"),
        };
        client(
            "bridge_leanpcs",
            &files,
            || leanpcs::Execution::new(&vk, &public, &proof),
            leanpcs::Execution::air,
            leanpcs::Execution::key,
        );
    }
    if selected("bridge_gkr_keccak", &PARTS) {
        let (public, proof) = gkr_keccak::fixture::client().unwrap();
        let files = Registered {
            key: fixture!("gkr_keccak.key"),
            n25: fixture!("gkr_keccak.n25"),
        };
        client(
            "bridge_gkr_keccak",
            &files,
            || gkr_keccak::Execution::new(&public, &proof),
            gkr_keccak::Execution::air,
            gkr_keccak::Execution::key,
        );
    }
    let first: &[u8] = fixture!("aggregate_leanvm.n20");
    if selected("aggregate2", &TOP) {
        let second = fixture!("aggregate_gkr_keccak.n20");
        let c = children(fixture!("aggregate.json"), [first, second]);
        top("aggregate2", &Aggregate::KEY, || {
            let (public, machine) = aggregate(c).unwrap();
            (public, machine.trace())
        });
    }
    if selected("aggregate4", &TOP) {
        let strong = fixture!("aggregate4_gkr_keccak.n20");
        let c = children(fixture!("aggregate4.json"), [first, strong, strong, first]);
        top("aggregate4", &Aggregate4::KEY, || {
            let (public, machine) = aggregate4(c).unwrap();
            (public, machine.trace())
        });
    }
}

/// Record a client's verification, build the tables, prove them, and prove the bridge of the checked-in proof of the same
/// tables.
fn client<E: Prover + Sync, A: late::Air + Sync>(
    prefix: &str,
    files: &Registered,
    record: impl Fn() -> Result<E, RvmError>,
    air: impl Fn(&E) -> A,
    key: impl Fn(&E, Commitment) -> late::Key,
) {
    let name = |what: &str| format!("{prefix}_{what}");
    time(
        &name("record"),
        5,
        MS,
        || (),
        |()| {
            black_box(record().unwrap());
        },
    );
    let exec = record().unwrap();
    let (air, file) = (air(&exec), files.key);
    let word = |at: usize| -> [u8; 32] { file[at..at + 32].try_into().unwrap() };
    let first = Fp::from_be_bytes(file[32..40].try_into().unwrap()).unwrap();
    let key = key(&exec, (read_digest(&word(0)), first));
    let public = PublicInputs {
        zkvm_id: ZkVmId::LeanVm,
        program_vkey: word(40),
        public_values_hash: word(72),
    };
    time(
        &name("tables"),
        3,
        MS,
        || (),
        |()| {
            black_box(exec.base().unwrap());
        },
    );
    if bench::selected(&name("n25_prove")) {
        let [fixed, _] = exec.base().unwrap().columns;
        let handle = FixedCommitment::new(&air, fixed).unwrap();
        time(
            &name("n25_prove"),
            1,
            MS,
            || (),
            |()| {
                let proof = prove_with_fixed(&air, &key, public, &exec, &handle).unwrap();
                assert_eq!(proof, files.n25);
            },
        );
    }
    time(
        &name("n25_verify"),
        50,
        MS,
        || (),
        |()| {
            late::verify(&air, &key, public, black_box(files.n25)).unwrap();
        },
    );
    if bench::selected(&name("n25_bytes")) {
        println!("{} {}", name("n25_bytes"), files.n25.len());
    }
    if !selected(
        prefix,
        &["n22_witness", "n22_prove", "n22_verify", "n22_bytes"],
    ) {
        return;
    }
    let outer = || {
        let policy = Policy::BRIDGE_N22;
        let (public, circuit) = bridge(&air, &key, public, Some(files.n25)).unwrap();
        let f = complete(policy, circuit).unwrap();
        let key = Key {
            policy,
            layout: f.layout,
            program: f.program_digest(),
        };
        (key, public, f.trace())
    };
    time(
        &name("n22_witness"),
        3,
        MS,
        || (),
        |()| {
            black_box(outer());
        },
    );
    let (key, public, trace) = outer();
    prover(&name("n22"), 2, &key, public, &trace);
}

/// The leaves that a file lists, in order: three programs, then the keys of the first proof and of its public values.
fn children<const K: usize>(list: &[u8], proofs: [&'static [u8]; K]) -> [Child<'static>; K] {
    let words: Vec<[u8; 32]> = std::str::from_utf8(list)
        .unwrap()
        .split("\"0x")
        .skip(1)
        .map(|part| {
            core::array::from_fn(|i| u8::from_str_radix(&part[2 * i..2 * i + 2], 16).unwrap())
        })
        .collect();
    core::array::from_fn(|i| {
        let w = &words[5 * i..5 * i + 5];
        let digest = |k: usize| -> Digest { read_digest(&w[k]) };
        Child {
            program: digest(2),
            public: PublicInputs {
                zkvm_id: ZkVmId::LeanVm,
                program_vkey: chain_vkey(&[digest(0), digest(1)], &w[3]),
                public_values_hash: w[4],
            },
            proof: ProofReader::new(proofs[i]),
        }
    })
}

fn top<M: Air>(prefix: &str, key: &Key<M>, build: impl Fn() -> (PublicInputs, Trace<M>)) {
    time(
        &format!("{prefix}_witness"),
        3,
        MS,
        || (),
        |()| {
            black_box(build());
        },
    );
    if selected(prefix, &TOP[1..]) {
        let (public, trace) = build();
        prover(prefix, 2, key, public, &trace);
    }
}
