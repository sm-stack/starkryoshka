//! Client-side proving: leanPCS, the Keccak GKR and the leanSPHINCS circuit.
//! `interop/client_bench.blood` runs the same work under the same names. Times are milliseconds.
use crate::{
    bench::{self, time},
    entropy,
};
use starkryoshka_leanpcs::{
    E, HashSuite, PcsClaim, Poseidon2Goldilocks, Poseidon2Rate4, Shake256_320,
    prover::{commit, open},
};
use starkryoshka_sdk::{Blueprint, CircuitBuilder, Inputs, LeanSphincsParams, verify_lean_sphincs};
use std::{hint::black_box, time::Instant};

const MS: u64 = 1_000_000;

fn selected(names: &[String]) -> bool {
    names.iter().any(|name| bench::selected(name))
}

/// Enough rounds for a stable minimum without spending a minute on one line.
fn rounds(log: usize) -> u32 {
    [3, 5, 9][usize::from(log < 20) + usize::from(log < 18)]
}

pub fn run() {
    pcs::<Poseidon2Rate4>("rate4");
    pcs::<Poseidon2Goldilocks>("rate16");
    pcs::<Shake256_320>("shake");
    for log in [6, 8, 10, 12] {
        gkr::<Poseidon2Rate4>("rate4", log);
        gkr::<Poseidon2Goldilocks>("rate16", log);
        gkr::<Shake256_320>("shake", log);
    }
    sphincs::<Poseidon2Rate4>("rate4");
    sphincs::<Poseidon2Goldilocks>("rate16");
    sphincs::<Shake256_320>("shake");
}

/// Commit to `2^n` words, open at one point, verify.
fn pcs<H: HashSuite>(suite: &str) {
    for n in [16, 18, 20] {
        let name = |what: &str| format!("leanpcs_{suite}_{what}_{n}");
        if !selected(&["commit", "open", "verify"].map(name)) {
            continue;
        }
        let words: Vec<u64> = (0..1u64 << n)
            .map(|i| i.wrapping_mul(0x9e37_79b9_7f4a_7c15))
            .collect();
        let point: Vec<E> = (0..n).map(|i| E::new(i + 2, i * i, 7)).collect();
        let value = starkryoshka_leanvm_verifier::pcs::multilinear_eval(
            &words.iter().map(|&w| E::new(w, 0, 0)).collect::<Vec<_>>(),
            &point,
        )
        .unwrap();
        let runs = rounds(n as usize);
        time(
            &name("commit"),
            runs,
            MS,
            || words.clone(),
            |w| {
                black_box(commit::<H>(std::mem::take(w)).unwrap().root());
            },
        );
        let committed = || Some(commit::<H>(words.clone()).unwrap());
        time(&name("open"), runs, MS, committed, |c| {
            black_box(open(c.take().unwrap(), &point, value).unwrap());
        });
        let c = committed().unwrap();
        let root = c.root();
        let proof = open(c, &point, value).unwrap();
        let claim = PcsClaim::<H> { root, point, value };
        time(
            &name("verify"),
            20,
            MS,
            || (),
            |()| {
                starkryoshka_leanpcs::verify(&claim, black_box(&proof)).unwrap();
            },
        );
        println!("{} {}", name("bytes"), proof.len());
    }
}

/// A chain of `2^log` permutations from the private word `start` to a public one.
pub fn chain(log: usize, start: u64) -> (Blueprint, Inputs, Vec<u64>) {
    let mut c = CircuitBuilder::new();
    let mut word = c.private_word64();
    for _ in 0..1 << log {
        word = c.keccak256(&[word])[0];
    }
    let expected = c.public_word64();
    c.assert_eq_word64(word, expected);
    let circuit = c.compile().unwrap();
    assert_eq!(circuit.batch_size(), 1 << log);
    let mut value = start;
    for _ in 0..1 << log {
        let mut state = [0; 25];
        (state[0], state[1], state[16]) = (value, 1, 1 << 63);
        tiny_keccak::keccakf(&mut state);
        value = state[0];
    }
    let inputs = Inputs {
        words: vec![start],
        bits: vec![],
    };
    (circuit, inputs, vec![value])
}

fn gkr<H: HashSuite>(suite: &str, log: usize) {
    let prefix = format!("gkr_{suite}_{}", 1 << log);
    if selected(&LABELS.map(|what| format!("{prefix}_{what}"))) {
        let (circuit, inputs, public) = chain(log, 42);
        circuit_benches::<H>(
            &prefix,
            if log < 10 { 8 } else { 4 },
            &circuit,
            &inputs,
            &public,
        );
    }
}

const LABELS: [&str; 6] = [
    "prove",
    "verify",
    "bytes",
    "preprocess",
    "prove_indexed",
    "verify_indexed",
];

/// The mean over the masks of seeds `1..=seeds` of the best of two runs. The masks decide how long the searches for
/// nonces take, so a minimum over fresh masks would measure luck.
fn seeded(name: &str, seeds: u64, work: impl Fn()) {
    if !selected(&[name.to_owned()]) {
        return;
    }
    let total: u128 = (1..=seeds)
        .map(|seed| {
            entropy::set(seed);
            let run = || {
                let start = Instant::now();
                work();
                start.elapsed().as_nanos()
            };
            run().min(run())
        })
        .sum();
    println!("{name} {:.3}", total as f64 / (seeds * MS) as f64);
}

fn circuit_benches<H: HashSuite>(
    prefix: &str,
    runs: u64,
    circuit: &Blueprint,
    inputs: &Inputs,
    public: &[u64],
) {
    let name = |what: &str| format!("{prefix}_{what}");
    seeded(&name("prove"), runs, || {
        black_box(circuit.prove::<H>(inputs, public).unwrap());
    });
    entropy::set(1);
    if selected(&["verify", "bytes"].map(name)) {
        let proof = circuit.prove::<H>(inputs, public).unwrap();
        time(
            &name("verify"),
            20,
            MS,
            || (),
            |()| {
                circuit.verify(public, black_box(&proof)).unwrap();
            },
        );
        let bytes = H::Sponge::encode(proof.root).as_ref().len();
        println!(
            "{} {}",
            name("bytes"),
            bytes + 24 * proof.stream.len() + proof.opening.len()
        );
    }
    time(
        &name("preprocess"),
        2,
        MS,
        || (),
        |()| {
            black_box(circuit.preprocess::<H>().unwrap().vk().commitment());
        },
    );
    if selected(&["prove_indexed", "verify_indexed", "bytes_indexed"].map(name)) {
        let key = circuit.preprocess::<H>().unwrap();
        seeded(&name("prove_indexed"), runs, || {
            black_box(key.prove_succinct(inputs, public).unwrap());
        });
        entropy::set(1);
        let (vk, proof) = (key.vk(), key.prove_succinct(inputs, public).unwrap());
        time(
            &name("verify_indexed"),
            20,
            MS,
            || (),
            |()| {
                vk.verify_succinct(public, black_box(&proof)).unwrap();
            },
        );
        println!("{} {}", name("bytes_indexed"), proof.to_bytes().len());
    }
}
use starkryoshka_leanpcs::Duplex;

fn hex(line: &str) -> Vec<u8> {
    (0..line.len() / 2)
        .map(|i| u8::from_str_radix(&line[2 * i..2 * i + 2], 16).unwrap())
        .collect()
}
fn words(bytes: &[u8]) -> Vec<u64> {
    bytes
        .chunks(8)
        .map(|chunk| {
            let mut word = [0; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            u64::from_le_bytes(word)
        })
        .collect()
}

/// The leanSPHINCS:160-v1 verifier as a circuit, with upstream's known signature.
pub fn standard_signature() -> (Blueprint, Inputs, Vec<u64>) {
    let p = LeanSphincsParams::STANDARD;
    let mut c = CircuitBuilder::new();
    let key = core::array::from_fn(|_| c.public_word64());
    let message = core::array::from_fn(|_| c.public_word64());
    let signature: Vec<_> = (0..p.signature_bytes().div_ceil(8))
        .map(|_| c.private_word64())
        .collect();
    verify_lean_sphincs(&mut c, p, key, message, &signature);
    let circuit = c.compile().unwrap();
    let mut data =
        include_str!("../../../../core/gkr-keccak/src/edsl/lean_sphincs_160.hex").lines();
    let mut public = words(&hex(data.next().unwrap()));
    let inputs = Inputs {
        words: words(&hex(data.next().unwrap())),
        bits: vec![],
    };
    let message: Vec<u8> = (0..40u8)
        .map(|i| i.wrapping_mul(7).wrapping_add(3))
        .collect();
    public.extend(words(&message));
    (circuit, inputs, public)
}

fn sphincs<H: HashSuite>(suite: &str) {
    let prefix = format!("sphincs_{suite}");
    if selected(&LABELS.map(|what| format!("{prefix}_{what}"))) {
        let (circuit, inputs, public) = standard_signature();
        circuit_benches::<H>(&prefix, 4, &circuit, &inputs, &public);
    }
}
