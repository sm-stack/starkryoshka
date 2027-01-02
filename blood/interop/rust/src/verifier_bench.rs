//! The L1 verifier and the chains of SP1 and `ZisK`. `interop/verifier_bench.blood` runs the same work under the same names.
//! Times are milliseconds.
//!
//! Every layer starts from a proof that is checked in, so that a run of one benchmark has the memory of that one alone.
use crate::{
    bench::{self, time},
    machine::{Wrapped, wrap},
    rvm_bench::{MS, prover, read_digest},
};
use starkryoshka_adapter_common::{PublicInputs, ZkVmId};
use starkryoshka_field::Fp;
use starkryoshka_l1_verifier::vmless::{self, CheckedCore};
use starkryoshka_rvm::{
    Key, Policy,
    proof::late,
    recursion::{complete, late::bridge},
};
use starkryoshka_sp1_verifier::{self as sp1, PROGRAM, Shrink};
use starkryoshka_zisk_verifier::{self as zisk, Vadcop};
use std::hint::black_box;

const MACHINE: [&str; 4] = ["witness", "prove", "verify", "bytes"];
const ROM: [u64; 4] = [
    7_446_428_795_450_488_681,
    14_079_471_120_546_152_230,
    10_336_116_091_114_721_665,
    560_677_452_129_968_275,
];

fn selected(prefix: &str, parts: &[&str]) -> bool {
    parts
        .iter()
        .any(|p| bench::selected(&format!("{prefix}_{p}")))
}
fn run_for(name: &str, runs: u32, mut work: impl FnMut()) {
    time(name, runs, MS, || (), |()| work());
}
fn bytes(prefix: &str, proof: &[u8]) {
    if selected(prefix, &["bytes"]) {
        println!("{prefix}_bytes {}", proof.len());
    }
}

macro_rules! l1_fixture {
    ($name:literal) => {
        include_bytes!(concat!("../../../../core/l1-verifier/fixtures/", $name))
    };
}
macro_rules! adapter {
    ($name:literal) => {
        include_bytes!(concat!("../../../../adapters/", $name))
    };
}

pub fn run() {
    if selected("l1", &["check", "prove", "verify", "bytes"]) {
        l1();
    }
    sp1();
    zisk();
}

/// The n17 proof over the fixed core of an aggregate: check that core and fill the table, prove it, and verify the result.
fn l1() {
    let (core, proof) = (
        l1_fixture!("aggregate.n19"),
        l1_fixture!("vmless/aggregate.bin"),
    );
    let raw = l1_fixture!("aggregate.statement");
    let public = PublicInputs {
        zkvm_id: ZkVmId::Aggregate,
        program_vkey: raw[1..33].try_into().unwrap(),
        public_values_hash: raw[33..].try_into().unwrap(),
    };
    run_for("l1_check", 50, || {
        black_box(CheckedCore::new(public, core).unwrap());
    });
    if selected("l1", &["prove"]) {
        let checked = || Some(CheckedCore::new(public, core).unwrap());
        // The first proof computes the points of the domains.
        assert_eq!(checked().unwrap().prove().unwrap(), proof);
        time("l1_prove", 2, MS, checked, |c| {
            assert_eq!(c.take().unwrap().prove().unwrap(), proof);
        });
    }
    run_for("l1_verify", 500, || {
        vmless::verify(public, black_box(proof)).unwrap();
    });
    bytes("l1", proof);
}

/// The registered key of a chain and its statement.
fn registered(name: &str) -> (PublicInputs, late::Key) {
    let line = include_str!("../../fixtures/verifier_keys.txt")
        .lines()
        .find(|l| l.split(' ').next() == Some(name))
        .unwrap();
    let parts: Vec<Vec<u8>> = line
        .split(' ')
        .skip(1)
        .map(|t| {
            (0..t.len())
                .step_by(2)
                .map(|i| u8::from_str_radix(&t[i..i + 2], 16).unwrap())
                .collect()
        })
        .collect();
    let (public, key) = (&parts[0], &parts[1]);
    let word = |b: &[u8]| -> [u8; 32] { b.try_into().unwrap() };
    let public = PublicInputs {
        zkvm_id: if name == "sp1" {
            ZkVmId::Sp1
        } else {
            ZkVmId::Zisk
        },
        program_vkey: word(&public[1..33]),
        public_values_hash: word(&public[33..]),
    };
    let first = Fp::from_be_bytes(key[96..].try_into().unwrap()).unwrap();
    let key = late::Key {
        bytecode: read_digest(&word(&key[..32])),
        iv: word(&key[32..64]),
        fixed: (read_digest(&word(&key[64..96])), first),
    };
    (public, key)
}

fn sp1() {
    let words = adapter!("sp1-verifier/fixtures/shrink.words");
    let first = adapter!("sp1-verifier/fixtures/sp1.n26");
    run_for("sp1_native", 5, || {
        black_box(sp1::verify(PROGRAM, words).unwrap());
    });
    run_for("sp1_tables", 2, || {
        black_box(sp1::Execution::prepare_proof(PROGRAM, words).unwrap());
    });
    run_for("sp1_register", 2, || {
        black_box(sp1::Execution::registration_with_fixed(PROGRAM).unwrap());
    });
    if selected("sp1_first", &["prove"]) {
        let (public, pinned) = registered("sp1");
        let (exec, prepared, key, fixed) =
            sp1::Execution::prepare_registered(PROGRAM, words).unwrap();
        assert_eq!(key.fixed, pinned.fixed);
        let mut prepared = Some(prepared);
        run_for("sp1_first_prove", 1, || {
            let tables = prepared.take().unwrap();
            let proof = late::prove_prepared(&Shrink, &key, public, &exec, Some(&fixed), tables);
            assert_eq!(proof.unwrap(), first);
        });
    }
    layers(
        "sp1",
        &Shrink,
        first,
        adapter!("sp1-verifier/fixtures/sp1.n22"),
    );
}

fn zisk() {
    let leaf = adapter!("zisk-verifier/fixtures/poseidon2_leaf.bin");
    let first = adapter!("zisk-verifier/fixtures/zisk.n22");
    run_for("zisk_native", 50, || {
        black_box(zisk::verify(&ROM, leaf).unwrap());
    });
    run_for("zisk_tables", 20, || {
        black_box(zisk::Execution::new(ROM, leaf).unwrap());
    });
    if selected("zisk", &["register"]) || selected("zisk_first", &["prove"]) {
        let (public, pinned) = registered("zisk");
        let exec = zisk::Execution::new(ROM, leaf).unwrap();
        run_for("zisk_register", 3, || {
            black_box(exec.checked_registration_with_fixed().unwrap());
        });
        if selected("zisk_first", &["prove"]) {
            let (key, fixed) = exec.checked_registration_with_fixed().unwrap();
            assert_eq!(key.fixed, pinned.fixed);
            run_for("zisk_first_prove", 2, || {
                let proof = late::prove_with_fixed(&Vadcop, &key, public, &exec, &fixed);
                assert_eq!(proof.unwrap(), first);
            });
        }
    }
    let n22 = adapter!("zisk-verifier/fixtures/zisk.bridge.n22");
    layers("zisk", &Vadcop, first, n22);
}

/// The verifier of a first proof, its bridge and the shrink machine above it.
fn layers(name: &str, air: &impl late::Air, first: &[u8], n22: &[u8]) {
    let (public, key) = registered(name);
    run_for(&format!("{name}_first_verify"), 50, || {
        late::verify(air, &key, public, black_box(first)).unwrap();
    });
    bytes(&format!("{name}_first"), first);
    let machine = |proof: Option<&[u8]>| {
        let (bound, circuit) = bridge(air, &key, public, proof).unwrap();
        let f = complete(Policy::BRIDGE_N22, circuit).unwrap();
        let key = Key {
            policy: Policy::BRIDGE_N22,
            layout: f.layout,
            program: f.program_digest(),
        };
        (key, bound, f)
    };
    let prefix = format!("{name}_bridge");
    if selected(&prefix, &MACHINE) {
        run_for(&format!("{prefix}_witness"), 3, || {
            black_box(machine(Some(first)).2.trace());
        });
        if selected(&prefix, &MACHINE[1..]) {
            let (key, bound, f) = machine(Some(first));
            prover(&prefix, 2, &key, bound, &f.trace());
        }
    }
    let prefix = format!("{name}_shrink");
    if selected(&prefix, &MACHINE) {
        let (key, public, _) = machine(None);
        let bytes = n22.to_vec();
        let inner = Wrapped { key, public, bytes };
        run_for(&format!("{prefix}_witness"), 3, || {
            black_box(wrap(Policy::SHRINK_N20, &inner).unwrap());
        });
        if selected(&prefix, &MACHINE[1..]) {
            let (key, public, trace) = wrap(Policy::SHRINK_N20, &inner).unwrap();
            prover(&prefix, 1, &key, public, &trace);
        }
    }
}
