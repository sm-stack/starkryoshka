//! Openings and grinding nonces that one language proves and the other verifies.
//! `interop/exchange.blood` has the same two halves. A record is a line `kind field field ...` with
//! every field in hexadecimal and `-` for an empty one.
use crate::{
    client_proofs, cores, leanvm,
    vectors::{Rng, encode, hex},
};
use rayon::prelude::*;
use starkryoshka_field::{Ef, Element, Fp};
use starkryoshka_merkle::{
    FRONTIER_DEPTH, MerkleMultiProof, MerkleTree, MerkleVerifier, ScratchNode,
    quaternary::{self, Poseidon2Merkle4, Scratch},
    verify_frontier_root,
};
use starkryoshka_transcript::{
    Digest, Keccak256Hasher as K,
    poseidon2::{self, Poseidon2},
    protocol::{Coins, Suite},
};

pub fn record(kind: &str, fields: &[&[u8]]) {
    print!("{kind}");
    for f in fields {
        print!(" {}", if f.is_empty() { "-".into() } else { hex(f) });
    }
    println!();
}
/// Sorted, distinct positions below `n`.
fn pick(rng: &mut Rng, n: u64) -> Vec<u64> {
    let mut out: Vec<u64> = (0..7).map(|_| rng.next() % n).collect();
    out.sort_unstable();
    out.dedup();
    out
}
fn words(values: &[u64]) -> Vec<u8> {
    values.iter().flat_map(|x| x.to_be_bytes()).collect()
}
/// Length-prefixed payloads.
fn pack<'a>(payloads: impl Iterator<Item = &'a [u8]>) -> Vec<u8> {
    let mut out = Vec::new();
    for p in payloads {
        out.extend((p.len() as u32).to_be_bytes());
        out.extend(p);
    }
    out
}
fn flatten(digests: &[poseidon2::Digest]) -> Vec<u8> {
    digests.iter().flat_map(|d| poseidon2::encode(*d)).collect()
}

/// Write records for everything that a proof of this workspace opens.
pub fn prove(seed: u64) {
    let mut rng = Rng(seed);
    for height in [0u32, 1, 3, 6, 10] {
        let payloads: Vec<Vec<u8>> = (0..1 << height)
            .map(|_| {
                let n = rng.next() % 80;
                (0..n).map(|_| rng.next() as u8).collect()
            })
            .collect();
        let views: Vec<&[u8]> = payloads.iter().map(Vec::as_slice).collect();
        let id = height as u8 + 1;
        let tree = MerkleTree::<K>::from_leaf_payloads(id, &views).unwrap();
        let indices = pick(&mut rng, 1 << height);
        let opened = pack(indices.iter().map(|&i| views[i as usize]));
        let path = tree.open_multi(&indices).unwrap();
        let (height_bytes, root, at) = (height.to_be_bytes(), tree.root(), words(&indices));
        record(
            "binary",
            &[
                &[id],
                &height_bytes,
                &root,
                &at,
                &opened,
                path.as_flattened(),
            ],
        );
        if height >= FRONTIER_DEPTH {
            let path = tree
                .open_multi_to_frontier(&indices, FRONTIER_DEPTH)
                .unwrap();
            let frontier = tree.frontier_bytes(FRONTIER_DEPTH).unwrap();
            record(
                "frontier",
                &[
                    &[id],
                    &height_bytes,
                    &root,
                    &at,
                    &opened,
                    path.as_flattened(),
                    &frontier,
                ],
            );
        }
    }
    for height in 0..5 {
        quaternary(&mut rng, "base", height, Rng::fp);
        quaternary(&mut rng, "cubic", height, Rng::ef);
    }
    for bits in [0, 7, 14] {
        let base = rng.digest();
        ground::<K>("grind.keccak", bits, base, |d| d.to_vec());
        let base = core::array::from_fn(|_| rng.fp());
        ground::<Poseidon2>("grind.stage_a", bits, base, |d| {
            poseidon2::encode(d).to_vec()
        });
    }
    leanvm::prove(seed);
}

fn quaternary<T: Element>(rng: &mut Rng, name: &str, height: u32, draw: impl Fn(&mut Rng) -> T) {
    let count = 1usize << (2 * height);
    let used = count / 2 + 1;
    let width = 1 + rng.next() % 40;
    let rows: Vec<Vec<T>> = (0..used)
        .map(|_| (0..width).map(|_| draw(rng)).collect())
        .collect();
    let leaves: Vec<_> = rows
        .iter()
        .enumerate()
        .map(|(i, r)| quaternary::leaf(i as u64, r).unwrap())
        .collect();
    let tree = Poseidon2Merkle4::build_padded(leaves.clone(), count).unwrap();
    let indices = pick(rng, used as u64);
    let opened: Vec<Vec<u8>> = indices.iter().map(|&i| encode(&rows[i as usize])).collect();
    let hashes: Vec<_> = indices.iter().map(|&i| leaves[i as usize]).collect();
    let (root, at) = (poseidon2::encode(tree.root()), words(&indices));
    let path = flatten(&tree.open(&indices).unwrap());
    record(
        &format!("quaternary.{name}"),
        &[
            &height.to_be_bytes(),
            &root,
            &at,
            &pack(opened.iter().map(Vec::as_slice)),
            &path,
        ],
    );
    record(
        "quaternary.encoded",
        &[&height.to_be_bytes(), &root, &at, &flatten(&hashes), &path],
    );
}

fn ground<S: Suite>(kind: &str, bits: u32, base: S::Digest, show: impl Fn(S::Digest) -> Vec<u8>) {
    let mut t = S::session(0, base, b"exchange").unwrap();
    let nonce = t.grind(bits, bits).unwrap();
    record(
        kind,
        &[
            &bits.to_be_bytes(),
            &show(base),
            &nonce.to_be_bytes(),
            &show(t.state()),
        ],
    );
}

/// Check the records on standard input, and that no tampered copy passes.
pub fn verify() {
    let text = std::io::read_to_string(std::io::stdin()).unwrap();
    let lines: Vec<&str> = text.lines().collect();
    let tampered: Vec<Result<usize, String>> = lines.par_iter().map(|line| checked(line)).collect();
    for (i, result) in tampered.iter().enumerate() {
        if let Err(e) = result {
            eprintln!("record {i}: {e}");
            std::process::exit(1);
        }
    }
    let tampered: usize = tampered.into_iter().flatten().sum();
    println!(
        "verified {} records, rejected {tampered} tampered copies",
        lines.len()
    );
}

/// The number of tampered copies of a good record.
fn checked(line: &str) -> Result<usize, String> {
    let mut parts = line.split(' ');
    let kind = parts.next().unwrap();
    let fields: Vec<Vec<u8>> = parts.map(unhex).collect();
    if !holds(kind, &fields) {
        return Err(format!("rejected {kind}"));
    }
    // A verifier fixes the difficulty, so a nonce says nothing about that field.
    let copies: Vec<(usize, Vec<u8>)> = (usize::from(kind.starts_with("grind"))..fields.len())
        .flat_map(|field| changed(&fields[field]).into_iter().map(move |c| (field, c)))
        .collect();
    copies.par_iter().try_for_each(|(field, copy)| {
        let mut fields = fields.clone();
        fields[*field].clone_from(copy);
        if holds(kind, &fields) {
            return Err(format!("accepted tampered field {field} of {kind}"));
        }
        Ok(())
    })?;
    Ok(copies.len())
}

fn unhex(text: &str) -> Vec<u8> {
    let digits = if text == "-" { "" } else { text };
    (0..digits.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&digits[i..i + 2], 16).unwrap())
        .collect()
}

/// Copies with one flipped bit at up to 64 places, one without its tail and one with a longer tail.
fn changed(bytes: &[u8]) -> Vec<Vec<u8>> {
    let mut out: Vec<Vec<u8>> = (0..bytes.len())
        .step_by(bytes.len().div_ceil(64).max(1))
        .enumerate()
        .map(|(i, at)| {
            let mut copy = bytes.to_vec();
            copy[at] ^= 1 << (i % 8);
            copy
        })
        .collect();
    if !bytes.is_empty() {
        out.push(bytes[..bytes.len().saturating_sub(32)].to_vec());
    }
    out.push([bytes, &[0; 32]].concat());
    out
}

fn holds(kind: &str, fields: &[Vec<u8>]) -> bool {
    let f: Vec<&[u8]> = fields.iter().map(Vec::as_slice).collect();
    match (kind, f.as_slice()) {
        ("binary", &[id, height, root, at, opened, path]) => {
            binary(id, height, root, at, opened, path, None)
        }
        ("frontier", &[id, height, root, at, opened, path, nodes]) => {
            binary(id, height, root, at, opened, path, Some(nodes))
        }
        ("quaternary.base", &[a, b, c, d, e]) => opening([a, b, c, d, e], Fp::from_be_bytes),
        ("quaternary.cubic", &[a, b, c, d, e]) => opening([a, b, c, d, e], Ef::from_be_bytes),
        ("quaternary.encoded", &[a, b, c, d, e]) => hashed_opening([a, b, c, d, e]),
        ("grind.keccak", &[bits, base, nonce, state]) => exact(base)
            .zip(exact(state))
            .and_then(|(b, s)| works::<K>(bits, b, nonce, s)),
        ("grind.stage_a", &[bits, base, nonce, state]) => lanes(base)
            .zip(lanes(state))
            .and_then(|(b, s)| works::<Poseidon2>(bits, b, nonce, s)),
        _ => leanvm::holds(kind, fields)
            .or_else(|| cores::holds(kind, fields))
            .or_else(|| crate::rvm::holds(kind, fields))
            .or_else(|| crate::bridges::holds(kind, fields))
            .or_else(|| crate::verifiers::holds(kind, fields))
            .or_else(|| client_proofs::holds(kind, fields)),
    }
    .unwrap_or(false)
}

fn exact<const N: usize>(bytes: &[u8]) -> Option<[u8; N]> {
    bytes.try_into().ok()
}
fn lanes(bytes: &[u8]) -> Option<poseidon2::Digest> {
    poseidon2::decode(&exact(bytes)?)
}
fn integers(bytes: &[u8]) -> Option<Vec<u64>> {
    bytes
        .chunks(8)
        .map(|c| Some(u64::from_be_bytes(exact(c)?)))
        .collect()
}
fn digests(bytes: &[u8]) -> Option<Vec<Digest>> {
    bytes.chunks(32).map(exact).collect()
}
fn unpack(mut bytes: &[u8]) -> Option<Vec<&[u8]>> {
    let mut out = Vec::new();
    while !bytes.is_empty() {
        let (n, rest) = bytes.split_at_checked(4)?;
        let (payload, rest) = rest.split_at_checked(u32::from_be_bytes(exact(n)?) as usize)?;
        out.push(payload);
        bytes = rest;
    }
    Some(out)
}
/// Canonical elements of `N` bytes each.
fn elements<T, const N: usize>(bytes: &[u8], decode: fn(&[u8; N]) -> Option<T>) -> Option<Vec<T>> {
    bytes.chunks(N).map(|c| decode(&exact(c)?)).collect()
}

fn binary(
    id: &[u8],
    height: &[u8],
    root: &[u8],
    at: &[u8],
    opened: &[u8],
    path: &[u8],
    frontier: Option<&[u8]>,
) -> Option<bool> {
    let ([id], height, root) = (exact(id)?, u32::from_be_bytes(exact(height)?), exact(root)?);
    let (at, opened, path) = (integers(at)?, unpack(opened)?, digests(path)?);
    let proof = MerkleMultiProof::<K>::new(&at, &opened, &path);
    let verifier = MerkleVerifier::<K>::new(id, height);
    let mut scratch = vec![ScratchNode::default(); at.len()];
    let Some(frontier) = frontier else {
        return Some(verifier.verify(&root, &proof, &mut scratch).is_ok());
    };
    let nodes = digests(frontier)?;
    verify_frontier_root::<K>(id, FRONTIER_DEPTH, &nodes, &root).ok()?;
    let node = |i: u64| nodes.get(i as usize).copied();
    Some(
        verifier
            .verify_to_frontier(FRONTIER_DEPTH, node, &proof, &mut scratch)
            .is_ok(),
    )
}

fn opening<T: Element, const N: usize>(
    f: [&[u8]; 5],
    decode: fn(&[u8; N]) -> Option<T>,
) -> Option<bool> {
    let [height, root, at, opened, path] = f;
    let tree = quaternary::Tree {
        height: u32::from_be_bytes(exact(height)?),
        root: lanes(root)?,
    };
    let rows: Option<Vec<Vec<T>>> = unpack(opened)?
        .into_iter()
        .map(|p| elements(p, decode))
        .collect();
    let rows = rows?;
    let views: Vec<&[T]> = rows.iter().map(Vec::as_slice).collect();
    let path: Option<Vec<_>> = path.chunks(32).map(lanes).collect();
    let at = integers(at)?;
    Some(
        tree.verify(&at, &views, &path?, &mut vec![Scratch::default(); at.len()])
            .is_ok(),
    )
}

fn hashed_opening(f: [&[u8]; 5]) -> Option<bool> {
    let [height, root, at, leaves, path] = f;
    let tree = quaternary::Tree {
        height: u32::from_be_bytes(exact(height)?),
        root: lanes(root)?,
    };
    let leaves: Option<Vec<_>> = leaves.chunks(32).map(lanes).collect();
    let at = integers(at)?;
    Some(
        tree.verify_encoded(
            &at,
            &leaves?,
            &digests(path)?,
            &mut vec![Scratch::default(); at.len()],
        )
        .is_ok(),
    )
}

fn works<S: Suite>(bits: &[u8], base: S::Digest, nonce: &[u8], state: S::Digest) -> Option<bool> {
    let bits = u32::from_be_bytes(exact(bits)?);
    let mut t = S::session(0, base, b"exchange").ok()?;
    t.verify_grinding(bits, bits, u64::from_be_bytes(exact(nonce)?))
        .ok()?;
    Some(t.state() == state)
}
