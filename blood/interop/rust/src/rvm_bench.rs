//! The recursive machine. `interop/rvm_bench.blood` runs the same work under the same names. Times are milliseconds.
//!
//! The machines above the adapter start from proofs that are checked in, so that a run of one benchmark has the memory of
//! that one alone.
use crate::{
    bench::{self, time},
    machine::{self, Late, SMALL, Wrapped, sample, wrap},
};
use starkryoshka_adapter_common::{PublicInputs, ZkVmId};
use starkryoshka_beep::recursive;
use starkryoshka_field::Fp;
use starkryoshka_rvm::{
    Key, Policy,
    air::Air,
    fixed,
    layout::Layout,
    proof::{
        lanes,
        late::{self, FixedCommitment, prove_with_fixed},
        native, prove, public_words, verify,
    },
    witness::Trace,
};
use starkryoshka_transcript::poseidon2;
use std::hint::black_box;

pub const MS: u64 = 1_000_000;

fn selected(prefix: &str) -> bool {
    ["witness", "prove", "verify", "bytes", "prefix"]
        .iter()
        .any(|p| bench::selected(&format!("{prefix}_{p}")))
}

pub fn run() {
    if selected("rvm_small") {
        let (key, public, trace) = sample(&mut 1, 8, Policy::insecure_test_only);
        prover("rvm_small", 20, &key, public, &trace);
    }
    if selected("rvm_n22") {
        time(
            "rvm_n22_witness",
            3,
            MS,
            || (),
            |()| {
                black_box(adapter());
            },
        );
        let (key, public, trace) = adapter();
        prover("rvm_n22", 2, &key, public, &trace);
    }
    wrapped("rvm_n20", 2, Policy::SHRINK_N20, adapter_proof);
    wrapped("rvm_n19", 3, Policy::CORE_SHRINK_N19, shrink_proof);
    fixed_core();
    late_tables();
}

fn adapter() -> (Key, PublicInputs, Trace) {
    sample(&mut 1, 16, |_| Policy::BRIDGE_N22)
}

pub fn prover<M: Air>(
    prefix: &str,
    runs: u32,
    key: &Key<M>,
    public: PublicInputs,
    trace: &Trace<M>,
) {
    let name = |what: &str| format!("{prefix}_{what}");
    time(
        &name("prove"),
        runs,
        MS,
        || (),
        |()| {
            black_box(prove(key, public, trace).unwrap());
        },
    );
    if bench::selected(&name("verify")) || bench::selected(&name("bytes")) {
        let proof = prove(key, public, trace).unwrap();
        time(
            &name("verify"),
            50,
            MS,
            || (),
            |()| {
                verify(key, public, black_box(&proof)).unwrap();
            },
        );
        println!("{} {}", name("bytes"), proof.len());
    }
}

/// A machine that verifies another proof. Its witness is the circuit with the values of that proof, and the trace.
fn wrapped(prefix: &str, runs: u32, policy: Policy, inner: fn() -> Wrapped) {
    if !selected(prefix) {
        return;
    }
    let inner = inner();
    time(
        &format!("{prefix}_witness"),
        3,
        MS,
        || (),
        |()| {
            black_box(wrap(policy, &inner).unwrap());
        },
    );
    let (key, public, trace) = wrap(policy, &inner).unwrap();
    prover(prefix, runs, &key, public, &trace);
}

pub fn read_digest(bytes: &[u8; 32]) -> poseidon2::Digest {
    poseidon2::decode(bytes).unwrap()
}

/// The key of `adapter_n22.bin`.
fn adapter_proof() -> Wrapped {
    let word = |v: [u64; 4]| poseidon2::encode(v.map(Fp::from_u64));
    Wrapped {
        key: Key {
            policy: Policy::BRIDGE_N22,
            layout: machine::layout(ADAPTER_SIZES),
            program: ADAPTER_PROGRAM.map(Fp::from_u64),
        },
        public: PublicInputs {
            zkvm_id: ZkVmId::LeanVm,
            program_vkey: word([1, 2, 3, 4]),
            public_values_hash: word([11, 22, 33, 44]),
        },
        bytes: include_bytes!("../../../../core/rvm/fixtures/adapter_n22.bin").to_vec(),
    }
}
const ADAPTER_SIZES: [u64; 13] = [16, 10, 7, 35, 1, 2, 1, 3, 1, 1, 14, 1, 12];
const ADAPTER_PROGRAM: [u64; 4] = [
    15453465223704734714,
    1702905000081724102,
    6186053070633337238,
    12765057198726839543,
];

fn shrink_proof() -> Wrapped {
    let statement = include_bytes!("../../../../core/rvm/fixtures/shrink_n20.statement");
    Wrapped {
        key: Key {
            policy: Policy::SHRINK_N20,
            layout: Layout::SHRINK_N20,
            program: read_digest(include_bytes!(
                "../../../../core/rvm/fixtures/shrink_n20.program"
            )),
        },
        public: PublicInputs {
            zkvm_id: ZkVmId::LeanVm,
            program_vkey: core::array::from_fn(|i| statement[1 + i]),
            public_values_hash: core::array::from_fn(|i| statement[33 + i]),
        },
        bytes: include_bytes!("../../../../core/rvm/fixtures/shrink_n20.bin").to_vec(),
    }
}

/// The fixed core of the L1 verifier: the table, and its proof with the commitment of BEEP.
fn fixed_core() {
    if !selected("rvm_fixed") {
        return;
    }
    let inner = shrink_proof();
    let build = || fixed::materialize_proved(&inner.key, inner.public, &inner.bytes).unwrap();
    time(
        "rvm_fixed_witness",
        3,
        MS,
        || (),
        |()| {
            black_box(build());
        },
    );
    let (public, table) = build();
    let mut statement = [0; 65];
    statement[0] = public.zkvm_id as u8;
    statement[1..33].copy_from_slice(&public.program_vkey);
    statement[33..].copy_from_slice(&public.public_values_hash);
    time(
        "rvm_fixed_prefix",
        3,
        MS,
        || (),
        |()| {
            black_box(fixed::prefix(public, &table, lanes(&[1; 32])).unwrap());
        },
    );
    let prove = || {
        let oracle = recursive::Commitment::new(&statement, &table).unwrap();
        let p = fixed::prefix(public, &table, lanes(&oracle.seed())).unwrap();
        let (mut out, tape) = oracle.open(&p.public, p.state, p.weights, p.value).unwrap();
        out.extend(p.bytes);
        out.extend(tape);
        out
    };
    if bench::selected("rvm_fixed_prove") {
        // The first proof computes the points of the domains.
        black_box(prove());
        time(
            "rvm_fixed_prove",
            2,
            MS,
            || (),
            |()| {
                black_box(prove());
            },
        );
    }
    if bench::selected("rvm_fixed_verify") || bench::selected("rvm_fixed_bytes") {
        let proof = prove();
        let words = public_words(public);
        time(
            "rvm_fixed_verify",
            50,
            MS,
            || (),
            |()| {
                let raw = black_box(&proof[..recursive::PUBLIC]);
                let r = recursive::reduce(&statement, raw, |m, c| {
                    native::functional(&m[9..22], m[106], c)
                })
                .unwrap();
                black_box(fixed::terminal(&words, &r.machine));
            },
        );
        println!("rvm_fixed_bytes {}", proof.len());
    }
}

/// The small relation of four tables. Most of the time is the work of its two openings.
fn late_tables() {
    if !selected("rvm_late") {
        return;
    }
    let air = Late([23], SMALL);
    let (key, public) = machine::late_key(&air, &mut 1, None).unwrap();
    let handle = FixedCommitment::new(&air, machine::counters()).unwrap();
    let prove = || prove_with_fixed(&air, &key, public, &air, &handle).unwrap();
    time(
        "rvm_late_prove",
        10,
        MS,
        || (),
        |()| {
            black_box(prove());
        },
    );
    let proof = prove();
    time(
        "rvm_late_verify",
        50,
        MS,
        || (),
        |()| {
            late::verify(&air, &key, public, black_box(&proof)).unwrap();
        },
    );
    println!("rvm_late_bytes {}", proof.len());
}
