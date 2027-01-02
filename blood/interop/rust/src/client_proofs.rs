//! Proofs of the client crates with fixed randomness, and deterministic vectors of them.
//! `interop/client.blood` has the same halves, and writes the same bytes.
use crate::{
    client::{chain, standard_signature},
    entropy,
    exchange::record,
    leanvm::witness_lines,
    vectors::{Rng, hashed, line},
};
use rayon::prelude::*;
use starkryoshka_gkr_keccak::{prover::prove as prove_membership, verify as verify_membership};
use starkryoshka_leanpcs::{
    Duplex, E, HashSuite, PcsClaim, Poseidon2Goldilocks, Poseidon2Rate4, Shake256_320, h40,
    pcs_statement,
    prover::{PublicTable, commit, open, open_batched},
    schedule, shake320, sponge_block, verify, verify_batched,
    witness::{generate_compact, generate_leanpcs},
};
use starkryoshka_sdk::{
    Blueprint, BlueprintVk, GkrKeccakMembership, Inputs, KeccakMode, Proof, Secret, Statement,
    SuccinctProof, blueprint_keccak_hash, merkle_membership, shielded_spend,
};
use std::sync::OnceLock;

fn le(words: &[u64]) -> Vec<u8> {
    words.iter().flat_map(|w| w.to_le_bytes()).collect()
}
fn integers(bytes: &[u8]) -> Option<Vec<u64>> {
    let (words, rest) = bytes.as_chunks();
    rest.is_empty()
        .then(|| words.iter().map(|w| u64::from_le_bytes(*w)).collect())
}
fn element(rng: &mut Rng) -> E {
    E::new(rng.next(), rng.next(), rng.next())
}
fn scalars(bytes: &[u8]) -> Option<Vec<E>> {
    let words = integers(bytes)?;
    let (parts, rest) = words.as_chunks::<3>();
    rest.is_empty()
        .then(|| parts.iter().map(|&[a, b, c]| E::new(a, b, c)).collect())
}
fn evaluate(words: &[u64], point: &[E]) -> E {
    let table: Vec<E> = words.iter().map(|&w| E::new(w, 0, 0)).collect();
    starkryoshka_leanpcs::multilinear_eval(&table, point).unwrap()
}

pub fn secret(rng: &mut Rng, depth: usize) -> Secret {
    Secret {
        secret: rng.digest(),
        siblings: (0..depth).map(|_| rng.digest()).collect(),
        path_bits: (0..depth).map(|_| rng.next() & 1 == 1).collect(),
    }
}
fn statement_bytes(s: &Statement) -> Vec<u8> {
    [
        &s.root[..],
        &s.nullifier,
        &[s.depth, u8::from(s.mode == KeccakMode::Shake256_320)],
    ]
    .concat()
}
fn mode(i: usize) -> KeccakMode {
    [KeccakMode::Keccak256, KeccakMode::Shake256_320][i]
}

const SPEND_DEPTH: usize = 8;
const NAMES: [&str; 3] = ["spend", "chain", "sphincs"];
/// A transfer, 64 chained hashes and the verifier of leanSPHINCS.
pub fn circuits() -> &'static [Blueprint; 3] {
    static CIRCUITS: OnceLock<[Blueprint; 3]> = OnceLock::new();
    CIRCUITS.get_or_init(|| {
        [
            shielded_spend(SPEND_DEPTH, KeccakMode::Keccak256).unwrap(),
            chain(6, 42).0,
            standard_signature().0,
        ]
    })
}

fn keccak(input: &[u64]) -> [u64; 4] {
    let block = sponge_block(&le(input), 1);
    core::array::from_fn(|i| u64::from_le_bytes(block.as_chunks().0[i]))
}
fn tag(name: &[u8; 8]) -> u64 {
    u64::from_le_bytes(*name)
}
/// Inputs of a random transfer.
pub fn transfer(rng: &mut Rng) -> (Inputs, Vec<u64>) {
    let mut four = || -> [u64; 4] { core::array::from_fn(|_| rng.next()) };
    let (secret, salt) = (four(), four());
    let note = |owner: &[u64; 4], amount: u64, salt: &[u64; 4]| {
        keccak(&[&[tag(b"note/v1_")][..], owner, &[amount], salt].concat())
    };
    let owner = keccak(&[&[tag(b"owner/v1")][..], &secret].concat());
    let amounts = [four()[0] >> 8, four()[0] >> 8, four()[0] >> 8];
    let total = amounts.iter().sum();
    let mut root = note(&owner, total, &salt);
    let nullifier = keccak(&[&[tag(b"null/v1_")][..], &secret, &root].concat());
    let mut words = [&secret[..], &[total], &salt].concat();
    for _ in 0..SPEND_DEPTH {
        let sibling = four();
        words.extend(sibling);
        root = keccak(&[root, sibling].concat());
    }
    let mut public = [root, nullifier].concat();
    for &amount in &amounts[..2] {
        let (owner, salt) = (four(), four());
        words.extend([&owner[..], &[amount], &salt].concat());
        public.extend(note(&owner, amount, &salt));
    }
    public.push(amounts[2]);
    let bits = vec![false; SPEND_DEPTH];
    (Inputs { words, bits }, public)
}

/// Write proofs of every kind in every suite.
pub fn prove(seed: u64) {
    entropy::set(seed);
    let mut rng = Rng(seed ^ 0x636c_6965_6e74);
    suite::<Poseidon2Rate4>("rate4", &mut rng);
    suite::<Poseidon2Goldilocks>("rate16", &mut rng);
    suite::<Shake256_320>("shake", &mut rng);
    graphs::<Poseidon2Rate4>("rate4", &mut rng);
    graphs::<Poseidon2Goldilocks>("rate16", &mut rng);
}

/// Every cell of recorded verifications. Their graph is the program of a bridge, and depends on the order in which a verifier
/// computes: paths with each batch size, then circuits with few and with many permutations.
fn graphs<H: HashSuite>(name: &str, rng: &mut Rng) {
    for depth in [0, 1, 2, 6, 14, 30, 32] {
        let w = secret(rng, depth);
        let s = GkrKeccakMembership::statement(mode(depth % 4 / 2), &w).unwrap();
        let proof = prove_membership::<H>(&s, &w).unwrap();
        let graph = generate_leanpcs(false, || verify_membership(&s, &proof));
        witness_lines(&format!("gkr.{name}.{depth}"), &graph.unwrap());
    }
    let start = rng.next();
    let (many, chained, end) = chain(13, start);
    let (_, signature, signed) = standard_signature();
    let (spent, public) = transfer(rng);
    for (label, circuit, inputs, public) in [
        ("spend", &circuits()[0], spent, public),
        ("sphincs", &circuits()[2], signature, signed),
        ("many", &many, chained, end),
    ] {
        let key = circuit.preprocess::<H>().unwrap();
        let (vk, proof) = (key.vk(), key.prove_succinct(&inputs, &public).unwrap());
        let graph = generate_compact(|| vk.verify_succinct(&public, &proof));
        witness_lines(&format!("gkr.{name}.{label}"), &graph.unwrap());
    }
}

fn suite<H: HashSuite>(name: &str, rng: &mut Rng) {
    let tables: [Vec<u64>; 2] =
        core::array::from_fn(|_| (0..1 << 16).map(|_| rng.next()).collect());
    let points: [Vec<E>; 2] = core::array::from_fn(|_| (0..16).map(|_| element(rng)).collect());
    let values = [0, 1].map(|i| evaluate(&tables[i], &points[i]));
    let committed = commit::<H>(tables[0].clone()).unwrap();
    let claim = PcsClaim::<H> {
        root: committed.root(),
        point: points[0].clone(),
        value: values[0],
    };
    let proof = open(committed, &claim.point, claim.value).unwrap();
    record(
        &format!("leanpcs.{name}"),
        &[&claim.encode().unwrap(), &proof],
    );
    let public = PublicTable::<H>::new(tables[1].clone()).unwrap();
    let other = PcsClaim {
        root: public.root(),
        point: points[1].clone(),
        value: values[1],
    };
    let committed = commit::<H>(tables[0].clone()).unwrap();
    let (proof, _) = open_batched(committed, &public, [&claim, &other]).unwrap();
    record(
        &format!("leanpcs.paired.{name}"),
        &[&claim.encode().unwrap(), &other.encode().unwrap(), &proof],
    );

    for i in 0..2 {
        let w = secret(rng, 5 + i);
        let s = GkrKeccakMembership::statement(mode(i), &w).unwrap();
        let proof = prove_membership::<H>(&s, &w).unwrap();
        direct_record(
            &format!("gkr.membership.{name}"),
            &statement_bytes(&s),
            &proof,
        );
    }
    let (_, signature, signed) = standard_signature();
    let start = rng.next();
    let (_, chained, end) = chain(6, start);
    let (spent, public) = transfer(rng);
    for (i, (inputs, public)) in [(spent, public), (chained, end), (signature, signed)]
        .iter()
        .enumerate()
    {
        let (circuit, label) = (&circuits()[i], NAMES[i]);
        let proof = circuit.prove::<H>(inputs, public).unwrap();
        direct_record(&format!("gkr.{label}.{name}"), &le(public), &proof);
        let key = circuit.preprocess::<H>().unwrap();
        let proof = key.prove_succinct(inputs, public).unwrap();
        record(
            &format!("gkr.indexed.{name}"),
            &[&key.vk().to_bytes(), &le(public), &proof.to_bytes()],
        );
    }
}

fn direct_record<H: HashSuite>(kind: &str, statement: &[u8], proof: &Proof<H>) {
    let stream: Vec<u8> = proof.stream.iter().flat_map(|x| le(&x.limbs())).collect();
    let root = H::Sponge::encode(proof.root);
    record(kind, &[statement, root.as_ref(), &stream, &proof.opening]);
}

/// Whether a record of this module holds. `None` for a malformed one.
pub fn holds(kind: &str, f: &[Vec<u8>]) -> Option<bool> {
    let (kind, suite) = kind.rsplit_once('.')?;
    match suite {
        "rate4" => holds_in::<Poseidon2Rate4>(kind, f),
        "rate16" => holds_in::<Poseidon2Goldilocks>(kind, f),
        "shake" => holds_in::<Shake256_320>(kind, f),
        _ => None,
    }
}

fn holds_in<H: HashSuite>(kind: &str, f: &[Vec<u8>]) -> Option<bool> {
    let claim = |bytes: &[u8]| PcsClaim::<H>::decode(bytes).ok();
    Some(match (kind, f) {
        ("leanpcs", [a, proof]) => verify(&claim(a)?, proof).is_ok(),
        ("leanpcs.paired", [a, b, proof]) => {
            verify_batched([&claim(a)?, &claim(b)?], proof).is_ok()
        }
        ("gkr.indexed", [vk, public, proof]) => {
            let vk = BlueprintVk::<H>::from_bytes(vk).ok()?;
            let proof = SuccinctProof::from_bytes(proof).ok()?;
            vk.verify_succinct(&integers(public)?, &proof).is_ok()
        }
        (_, [statement, root, stream, opening]) => {
            let proof = Proof::<H> {
                root: H::Sponge::decode(root)?,
                stream: scalars(stream)?,
                opening: opening.clone(),
            };
            let name = kind.strip_prefix("gkr.")?;
            if name == "membership" {
                let (root, rest) = statement.split_first_chunk()?;
                let (nullifier, rest) = rest.split_first_chunk()?;
                let &[depth, i @ 0..=1] = rest else {
                    return None;
                };
                let s = Statement {
                    root: *root,
                    nullifier: *nullifier,
                    depth,
                    mode: mode(i.into()),
                };
                verify_membership(&s, &proof).is_ok()
            } else {
                let i = NAMES.iter().position(|&n| n == name)?;
                circuits()[i].verify(&integers(statement)?, &proof).is_ok()
            }
        }
        _ => return None,
    })
}

/// One line per record on standard input, with the SHAKE256-320 digest of every field.
pub fn digests() {
    let text = std::io::read_to_string(std::io::stdin()).unwrap();
    let lines: Vec<String> = text
        .lines()
        .collect::<Vec<_>>()
        .par_iter()
        .map(|line| {
            let mut parts = line.split(' ');
            let mut out = parts.next().unwrap().to_owned();
            for field in parts {
                let digest = shake320(field.as_bytes());
                out += " ";
                out += &crate::vectors::hex(&digest);
            }
            out
        })
        .collect();
    for line in lines {
        println!("{line}");
    }
}

/// Deterministic results of the client crates.
pub fn vectors() {
    schedules::<Poseidon2Rate4>("rate4");
    schedules::<Poseidon2Goldilocks>("rate16");
    schedules::<Shake256_320>("shake");
    let mut rng = Rng(0x636c_6965_6e74);
    for len in [0usize, 1, 135, 136, 137, 300] {
        let bytes: Vec<u8> = (0..len).map(|_| rng.next() as u8).collect();
        line(
            &format!("leanpcs.hashes.{len}"),
            &[
                &shake320(&bytes)[..],
                &h40(b"leanPCS-claim", &bytes),
                &sponge_block(&bytes, 1)[..32],
            ]
            .concat(),
        );
    }
    statements::<Poseidon2Rate4>("rate4", &mut rng);
    statements::<Shake256_320>("shake", &mut rng);
    for depth in [0, 1, 2, 7, 32] {
        for i in 0..2 {
            let s = GkrKeccakMembership::statement(mode(i), &secret(&mut rng, depth)).unwrap();
            line(&format!("gkr.statement.{depth}.{i}"), &statement_bytes(&s));
        }
    }
    for len in [0usize, 1, 13, 14, 40] {
        let words: Vec<u64> = (0..len).map(|_| rng.next()).collect();
        line(
            &format!("gkr.public_hash.{len}"),
            &blueprint_keccak_hash(&words),
        );
    }
    for depth in [0, 1, 5, 32] {
        for i in 0..2 {
            blueprint(
                &format!("membership.{depth}.{i}"),
                &merkle_membership(depth, mode(i)).unwrap(),
            );
            blueprint(
                &format!("spend.{depth}.{i}"),
                &shielded_spend(depth, mode(i)).unwrap(),
            );
        }
    }
    for log in [6, 8, 10, 13] {
        blueprint(&format!("chain.{log}"), &chain(log, 42).0);
    }
    for (name, circuit) in NAMES.iter().zip(circuits()) {
        index::<Poseidon2Rate4>(&format!("{name}.rate4"), circuit);
        index::<Poseidon2Goldilocks>(&format!("{name}.rate16"), circuit);
        index::<Shake256_320>(&format!("{name}.shake"), circuit);
    }
    blueprint("sphincs", &circuits()[2]);
}

fn schedules<H: HashSuite>(name: &str) {
    let mut out = Vec::new();
    for n in 16..=32 {
        let c = schedule::<H>(n).unwrap();
        let list = |xs: &[usize]| xs.iter().map(|&x| x as u64).collect::<Vec<_>>();
        for part in [list(&c.folds), list(c.queries), list(&c.log_inv_rates)] {
            out.push(part.len() as u64);
            out.extend(part);
        }
        out.extend(c.fold_grind.iter().map(|&x| u64::from(x)));
    }
    hashed(&format!("leanpcs.schedules.{name}"), &le(&out));
}

fn statements<H: HashSuite>(name: &str, rng: &mut Rng) {
    let claims: Vec<PcsClaim<H>> = (16..32)
        .map(|n| PcsClaim {
            root: H::Sponge::leaf(&[starkryoshka_leanpcs::K(rng.next()); 64]),
            point: (0..n).map(|_| element(rng)).collect(),
            value: element(rng),
        })
        .collect();
    for count in [1, 2, 16] {
        line(
            &format!("leanpcs.statement.{name}.{count}"),
            &pcs_statement(&claims[..count]).unwrap(),
        );
    }
}

fn blueprint(name: &str, circuit: &Blueprint) {
    let sizes = [
        circuit.batch_size(),
        circuit.permutations(),
        circuit.committed_n(),
    ];
    line(
        &format!("gkr.blueprint.{name}"),
        &[&circuit.verifying_key()[..], &le(&sizes.map(|x| x as u64))].concat(),
    );
}

fn index<H: HashSuite>(name: &str, circuit: &Blueprint) {
    line(
        &format!("gkr.index.{name}"),
        &circuit.preprocess::<H>().unwrap().vk().to_bytes(),
    );
}
