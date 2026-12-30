//! Independent byte-oriented reference. The standard vector is from
//! leanVM 6a633f64 `lean_sphincs/tests/lean_sphincs/known_answer.hex`
//! (MIT OR Apache-2.0), seed byte i = (37*i+11) mod 256.
use super::{Builder, LeanSphincsParams as Params, reached, verify_lean_sphincs};
use crate::{
    blueprint::{Blueprint, Inputs},
    edsl::Op,
};
use alloc::{vec, vec::Vec};
use core::array::from_fn;
use starkryoshka_leanpcs::Poseidon2Rate4;
use tiny_keccak::{Hasher, Keccak};

type Node = [u8; 20];
fn hash(parts: &[&[u8]]) -> [u8; 32] {
    let mut h = Keccak::v256();
    for p in parts {
        h.update(p);
    }
    let mut out = [0; 32];
    h.finalize(&mut out);
    out
}
#[derive(Clone, Copy)]
struct Address {
    seed: Node,
    layer: u8,
    tree: u64,
    leaf: u32,
}
impl Address {
    fn th(self, kind: u8, x: u32, y: u32, data: &[u8]) -> Node {
        let leaf = if kind == 2 { 0 } else { self.leaf };
        let d = hash(&[
            &self.seed,
            &[self.layer],
            &self.tree.to_be_bytes(),
            &[kind],
            &leaf.to_be_bytes(),
            &x.to_be_bytes(),
            &y.to_be_bytes(),
            data,
        ]);
        from_fn(|i| d[i])
    }
    fn fold(self, kind: u8, mut i: u32, mut node: Node, path: &[u8]) -> Node {
        for (z, s) in (1..).zip(path.as_chunks::<20>().0) {
            let pair = if i & 1 == 0 { [node, *s] } else { [*s, node] };
            i >>= 1;
            node = self.th(kind, z, i, pair.as_flattened());
        }
        node
    }
    fn chain(self, i: u32, steps: core::ops::Range<u32>, v: Node) -> Node {
        steps.fold(v, |x, j| self.th(0, i, j, &x))
    }
    fn code(self, node: Node, counter: &[u8], p: Params) -> Option<Vec<u8>> {
        let enc = self.th(7, 0, 0, &[&node[..], counter].concat());
        let digits: Vec<_> = enc
            .into_iter()
            .flat_map(|x| [x >> 4, x & 15])
            .take(p.chains)
            .collect();
        (digits.iter().copied().map(usize::from).sum::<usize>() == p.target).then_some(digits)
    }
}
fn digest(r: &[u8], pk: &[u8], m: &[u8]) -> [u8; 32] {
    hash(&[r, pk, b"\0\x12leanSPHINCS:160-v1", m])
}
// Bottom tree and leaf index of a message digest.
fn position(p: Params, d: &[u8; 32]) -> Option<(u64, u32)> {
    let offset = (p.a * p.k).div_ceil(8);
    Some((
        u64::from(u32::from_be_bytes(d[offset..offset + 4].try_into().ok()?))
            % (1 << (p.heights[1] + p.heights[2])),
        u32::from(d[offset + 4]) % (1 << p.heights[0]),
    ))
}
fn forest_index(p: Params, d: &[u8; 32], c: usize) -> Option<u32> {
    Some(
        (c * p.a..(c + 1) * p.a).fold(u32::try_from(c).ok()?, |x, j| {
            2 * x + u32::from(d[j / 8] >> (7 - j % 8) & 1)
        }),
    )
}
fn verify(p: Params, pk: &[u8], m: &[u8], sig: &[u8]) -> Option<Vec<u8>> {
    verify_targets(p, [p.target; 3], pk, m, sig)
}
// Per-layer digit sums in place of p.target.
fn verify_targets(
    p: Params,
    targets: [usize; 3],
    pk: &[u8],
    m: &[u8],
    mut sig: &[u8],
) -> Option<Vec<u8>> {
    let d = digest(sig.split_off(..20)?, pk, m);
    let (tree, leaf) = position(p, &d)?;
    let mut key = Address {
        seed: pk[..20].try_into().ok()?,
        layer: 0,
        tree,
        leaf,
    };
    let mut roots = Vec::new();
    for c in 0..p.k {
        let idx = forest_index(p, &d, c)?;
        let node = key.th(3, 0, idx, sig.split_off(..20)?);
        roots.extend(key.fold(3, idx, node, sig.split_off(..20 * p.a)?));
    }
    let mut signed = key.th(4, 0, 0, &roots);
    let mut digits = Vec::new();
    for (layer, h) in (0u8..).zip(p.heights) {
        key.layer = layer;
        if layer != 0 {
            key.leaf = u32::try_from(key.tree % (1 << h)).ok()?;
            key.tree >>= h;
        }
        let target = targets[usize::from(layer)];
        let code = key.code(signed, sig.split_off(..4)?, Params { target, ..p })?;
        let mut ends = Vec::new();
        for (i, &x) in (0..).zip(&code) {
            ends.extend(key.chain(i, u32::from(x)..15, sig.split_off(..20)?.try_into().ok()?));
        }
        digits.extend(code);
        signed = key.fold(
            2,
            key.leaf,
            key.th(1, 0, 0, &ends),
            sig.split_off(..20 * h)?,
        );
    }
    (sig.is_empty() && pk[20..] == signed).then_some(digits)
}

// Deterministic, synthetic signer. Paths use fixed siblings, so each layer
// signs whatever root lies below it. Only the top leaf fixes PK.root: keep
// leaf zero and choose R to address it. Targets are digit sums per layer.
fn sign(p: Params, targets: [usize; 3], msg: &[u8]) -> Option<(Vec<u8>, Vec<u8>)> {
    let secret = |layer: u8, i: u32| Some([layer * 40 + u8::try_from(i).ok()?; 20]);
    let chains = u32::try_from(p.chains).ok()?;
    let climb = |k: Address| {
        let ends = (0..chains)
            .map(|i| Some(k.chain(i, 0..15, secret(k.layer, i)?)))
            .collect::<Option<Vec<_>>>()?;
        let path = vec![9; 20 * p.heights[usize::from(k.layer)]];
        Some((
            k.fold(2, k.leaf, k.th(1, 0, 0, ends.as_flattened()), &path),
            path,
        ))
    };
    let mut key = Address {
        seed: [3; 20],
        layer: 2,
        tree: 0,
        leaf: 0,
    };
    let pk = [key.seed, climb(key)?.0].concat();
    let (r, d) = (0u32..).find_map(|n| {
        let mut r = [0; 20];
        r[..4].copy_from_slice(&n.to_le_bytes());
        let d = digest(&r, &pk, msg);
        (position(p, &d)?.0 >> p.heights[1] == 0).then_some((r, d))
    })?;
    (key.tree, key.leaf) = position(p, &d)?;
    key.layer = 0;
    let mut sig = r.to_vec();
    let mut roots = Vec::new();
    for c in 0..p.k {
        let idx = forest_index(p, &d, c)?;
        let (leaf, path) = ([u8::try_from(c).ok()?; 20], vec![7; 20 * p.a]);
        roots.extend(key.fold(3, idx, key.th(3, 0, idx, &leaf), &path));
        sig.extend(leaf);
        sig.extend(path);
    }
    let mut signed = key.th(4, 0, 0, &roots);
    for (layer, h) in (0u8..).zip(p.heights) {
        key.layer = layer;
        if layer > 0 {
            key.leaf = u32::try_from(key.tree % (1 << h)).ok()?;
            key.tree >>= h;
        }
        let target = targets[usize::from(layer)];
        let (counter, digits) = (0u32..).find_map(|n| {
            let code = key.code(signed, &n.to_be_bytes(), Params { target, ..p })?;
            Some((n, code))
        })?;
        sig.extend(counter.to_be_bytes());
        for (i, x) in (0..).zip(digits) {
            sig.extend(key.chain(i, 0..u32::from(x), secret(layer, i)?));
        }
        let (root, path) = climb(key)?;
        sig.extend(path);
        signed = root;
    }
    Some((pk, sig))
}
fn words(b: &[u8]) -> Vec<u64> {
    b.chunks(8)
        .map(|x| {
            let mut out = [0; 8];
            out[..x.len()].copy_from_slice(x);
            u64::from_le_bytes(out)
        })
        .collect()
}
// The circuit is compiled before any key, message or signature is known.
fn circuit(p: Params) -> Result<Blueprint, &'static str> {
    let mut c = Builder::new();
    let key = from_fn(|_| c.public_word64());
    let message = from_fn(|_| c.public_word64());
    let s: Vec<_> = (0..p.signature_bytes().div_ceil(8))
        .map(|_| c.private_word64())
        .collect();
    verify_lean_sphincs(&mut c, p, key, message, &s);
    c.compile().map_err(|_| "compile")
}
fn inputs(sig: &[u8]) -> Inputs {
    Inputs {
        words: words(sig),
        bits: vec![],
    }
}
struct Case {
    pk: Vec<u8>,
    m: Vec<u8>,
    sig: Vec<u8>,
}
/// All cases share one circuit and one indexed key.
fn exercise(p: Params, cases: &[Case]) -> Result<Blueprint, &'static str> {
    let bp = circuit(p)?;
    let index = bp
        .preprocess::<Poseidon2Rate4>()
        .map_err(|_| "preprocess")?;
    let vk = index.vk();
    let mut seen = Vec::new();
    for Case { pk, m, sig } in cases {
        let digits = verify(p, pk, m, sig).ok_or("native")?;
        assert!(!seen.contains(&digits), "repeated digit vector");
        seen.push(digits);
        let public = [words(pk), words(m)].concat();
        let w = inputs(sig);
        assert!(bp.eval_native(&w, &public));
        let direct = bp
            .prove::<Poseidon2Rate4>(&w, &public)
            .map_err(|_| "prove")?;
        bp.verify(&public, &direct).map_err(|_| "verify")?;
        let indexed = index.prove_succinct(&w, &public).map_err(|_| "indexed")?;
        vk.verify_succinct(&public, &indexed)
            .map_err(|_| "indexed verify")?;
        for i in 0..public.len() {
            let mut bad = public.clone();
            bad[i] ^= 1;
            assert!(bp.verify(&bad, &direct).is_err());
            assert!(vk.verify_succinct(&bad, &indexed).is_err());
        }
    }
    let Case { pk, m, sig } = &cases[0];
    let reject = |w: &Inputs, public: &[u64]| {
        assert!(!bp.eval_native(w, public));
        assert!(bp.prove::<Poseidon2Rate4>(w, public).is_err());
        assert!(index.prove_succinct(w, public).is_err());
    };
    // Offsets in the unpadded byte stream, independently of circuit packing.
    let counter = 20 * (1 + p.k * (p.a + 1));
    for (i, offset) in [
        (0, 0),  // PK.seed
        (0, 20), // PK.root
        (1, 0),  // message
        (2, 0),  // R
        (2, 20), // FORS secret
        (2, 40), // FORS authentication path
        (2, counter),
        (2, counter + 4),                 // first WOTS chain
        (2, counter + 4 + 20 * p.chains), // first hypertree path
        (2, sig.len() - 1),               // final hypertree path
    ] {
        let mut values = [pk.clone(), m.clone(), sig.clone()];
        values[i][offset] ^= 1;
        let [key, msg, signature] = values;
        assert!(verify(p, &key, &msg, &signature).is_none());
        reject(&inputs(&signature), &[words(&key), words(&msg)].concat());
    }
    // The four padding bytes of the last signature word must be zero.
    let public = [words(pk), words(m)].concat();
    for bit in [32, 63] {
        let mut w = inputs(sig);
        *w.words.last_mut().ok_or("signature")? ^= 1 << bit;
        reject(&w, &public);
    }
    // Salts that miss the digit sum by one in a single layer. All hashes
    // and the root still agree under the signer's targets, so each layer's
    // own sum check must reject.
    for layer in 0..3 {
        let mut targets = [p.target; 3];
        targets[layer] -= 1;
        let (pk, sig) = sign(p, targets, m).ok_or("sign")?;
        assert!(verify_targets(p, targets, &pk, m, &sig).is_some());
        assert!(verify(p, &pk, m, &sig).is_none());
        reject(&inputs(&sig), &[words(&pk), words(m)].concat());
    }
    // With all layers off by one, a circuit with that target accepts the
    // same inputs. Only the sum checks separate the two circuits.
    let other = Params {
        target: p.target - 1,
        ..p
    };
    let (pk, sig) = sign(p, [other.target; 3], m).ok_or("sign")?;
    let public = [words(&pk), words(m)].concat();
    let off_target = circuit(other)?;
    assert!(off_target.eval_native(&inputs(&sig), &public));
    assert_ne!(off_target.verifying_key(), bp.verifying_key());
    reject(&inputs(&sig), &public);
    Ok(bp)
}
fn signed(p: Params, byte: u8) -> Result<Case, &'static str> {
    let m = vec![byte; 40];
    let (pk, sig) = sign(p, [p.target; 3], &m).ok_or("sign")?;
    Ok(Case { pk, m, sig })
}
#[test]
fn sphincs_digit_thresholds() -> Result<(), &'static str> {
    let mut c = Builder::new();
    let digit = c.private_word64();
    let table = reached(&mut c, digit);
    assert_eq!(table.len(), 15);
    for bit in table {
        let expected = c.public_word64();
        c.assert_eq_word64(bit.0, expected);
    }
    let selections = c.ops.iter().filter(|op| matches!(op, Op::Select(..)));
    assert_eq!(selections.count(), 11);
    let bp = c.compile().map_err(|_| "compile")?;
    for digit in 0..16 {
        let mut public: Vec<_> = (0..15)
            .map(|j| if digit <= j { u64::MAX } else { 0 })
            .collect();
        let w = Inputs {
            words: vec![digit],
            bits: vec![],
        };
        assert!(bp.eval_native(&w, &public));
        for j in 0..15 {
            public[j] = !public[j];
            assert!(!bp.eval_native(&w, &public));
            public[j] = !public[j];
        }
    }
    Ok(())
}
#[test]
fn tiny_signature() -> Result<(), &'static str> {
    let p = Params::TEST;
    exercise(p, &[signed(p, 11)?, signed(p, 12)?])?;
    Ok(())
}
#[test]
fn standard_signature() -> Result<(), &'static str> {
    let mut data = include_str!("lean_sphincs_160.hex").lines().map(|line| {
        line.as_bytes()
            .as_chunks::<2>()
            .0
            .iter()
            .map(|b| u8::from_str_radix(core::str::from_utf8(b).ok()?, 16).ok())
            .collect::<Option<Vec<_>>>()
    });
    let pk = data.next().flatten().ok_or("key")?;
    let sig = data.next().flatten().ok_or("sig")?;
    let m = (0..40u8)
        .map(|i| i.wrapping_mul(7).wrapping_add(3))
        .collect();
    let p = Params::STANDARD;
    // The upstream vector and a synthetic signature under another key.
    let bp = exercise(p, &[Case { pk, m, sig }, signed(p, 11)?])?;
    std::println!(
        "permutations={} batch={} n={}",
        bp.permutations(),
        bp.batch_size(),
        bp.committed_n()
    );
    assert_eq!(
        (bp.permutations(), bp.batch_size(), bp.committed_n()),
        (2045, 4096, 20)
    );
    Ok(())
}
