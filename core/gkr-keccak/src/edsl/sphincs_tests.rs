//! Independent byte-oriented reference. The standard vector is from
//! leanVM 6a633f64 `lean_sphincs/tests/lean_sphincs/known_answer.hex`
//! (MIT OR Apache-2.0), seed byte i = (37*i+11) mod 256.
use super::{Builder, LeanSphincsParams as Params, verify_lean_sphincs};
use crate::blueprint::Inputs;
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
fn verify(p: Params, pk: &[u8], m: &[u8], mut sig: &[u8]) -> Option<Vec<u8>> {
    let d = digest(sig.split_off(..20)?, pk, m);
    let offset = (p.a * p.k).div_ceil(8);
    let mut key = Address {
        seed: pk[..20].try_into().ok()?,
        layer: 0,
        tree: u64::from(u32::from_be_bytes(d[offset..offset + 4].try_into().ok()?))
            % (1 << (p.heights[1] + p.heights[2])),
        leaf: u32::from(d[offset + 4]) % (1 << p.heights[0]),
    };
    let mut roots = Vec::new();
    for c in 0..p.k {
        let idx = (c * p.a..(c + 1) * p.a).fold(u32::try_from(c).ok()?, |x, j| {
            2 * x + u32::from(d[j / 8] >> (7 - j % 8) & 1)
        });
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
        let code = key.code(signed, sig.split_off(..4)?, p)?;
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

// Deterministic, synthetic signer for the tiny profile. Keep one leaf in
// each tree, with fixed siblings, and choose R to address those leaves.
fn sign(msg: &[u8]) -> Option<(Vec<u8>, Vec<u8>)> {
    let p = Params::TEST;
    let key = Address {
        seed: [3; 20],
        tree: 0,
        leaf: 0,
        layer: 0,
    };
    let mut roots = Vec::new();
    let mut fors = Vec::new();
    for i in [0, 4] {
        let secret = [u8::try_from(i).ok()?; 20];
        fors.extend(secret);
        fors.extend([7; 40]);
        roots.extend(key.fold(3, i, key.th(3, 0, i, &secret), &[7; 40]));
    }
    let mut signed = key.th(4, 0, 0, &roots);
    let mut layers = Vec::new();
    for layer in 0..3 {
        let k = Address { layer, ..key };
        let (counter, digits) =
            (0u32..).find_map(|n| k.code(signed, &n.to_be_bytes(), p).map(|d| (n, d)))?;
        layers.extend(counter.to_be_bytes());
        let mut ends = Vec::new();
        for (i, x) in (0..).zip(digits) {
            let secret = [layer * 4 + u8::try_from(i).ok()?; 20];
            layers.extend(k.chain(i, 0..u32::from(x), secret));
            ends.extend(k.chain(i, 0..15, secret));
        }
        layers.extend([9; 20]);
        signed = k.fold(2, 0, k.th(1, 0, 0, &ends), &[9; 20]);
    }
    let pk = [key.seed, signed].concat();
    let r = (0u32..).find_map(|n| {
        let mut r = [0; 20];
        r[..4].copy_from_slice(&n.to_le_bytes());
        let d = digest(&r, &pk, msg);
        (d[0] < 16 && d[4].trailing_zeros() >= 2 && d[5] & 1 == 0).then_some(r)
    })?;
    Some((pk, [r.to_vec(), fors, layers].concat()))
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
fn exercise(p: Params, pk: &[u8], m: &[u8], sig: &[u8]) -> Result<(), &'static str> {
    let digits = verify(p, pk, m, sig).ok_or("native")?;
    let mut c = Builder::new();
    let key = from_fn(|_| c.public_word64());
    let message = from_fn(|_| c.public_word64());
    let w = Inputs {
        words: words(sig),
        bits: vec![],
    };
    let s: Vec<_> = w.words.iter().map(|_| c.private_word64()).collect();
    verify_lean_sphincs(&mut c, p, key, message, &s, &digits);
    let bp = c.compile().map_err(|_| "compile")?;
    if p.k == 17 {
        assert_eq!(bp.permutations(), 920);
    }
    let public = [words(pk), words(m)].concat();
    let proof = bp
        .prove::<Poseidon2Rate4>(&w, &public)
        .map_err(|_| "prove")?;
    bp.verify(&public, &proof).map_err(|_| "verify")?;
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
        let mut values = [pk.to_vec(), m.to_vec(), sig.to_vec()];
        values[i][offset] ^= 1;
        let [key, msg, signature] = values;
        assert!(verify(p, &key, &msg, &signature).is_none());
        let bad = [words(&key), words(&msg)].concat();
        let inputs = Inputs {
            words: words(&signature),
            bits: vec![],
        };
        assert!(!bp.eval_native(&inputs, &bad));
        assert!(bp.prove::<Poseidon2Rate4>(&inputs, &bad).is_err());
        if i < 2 {
            assert!(bp.verify(&bad, &proof).is_err());
        }
    }
    // Digits are derived, not serialized. Preserve the digit sum so that
    // rejection exercises the encoding check inside a well-formed circuit.
    let mut wrong = digits;
    let other = (1..p.chains)
        .find(|&j| wrong[j] != wrong[0])
        .ok_or("constant code")?;
    wrong.swap(0, other);
    let mut c = Builder::new();
    let key = from_fn(|_| c.public_word64());
    let message = from_fn(|_| c.public_word64());
    let s: Vec<_> = w.words.iter().map(|_| c.private_word64()).collect();
    verify_lean_sphincs(&mut c, p, key, message, &s, &wrong);
    let altered = c.compile().map_err(|_| "altered code")?;
    assert!(!altered.eval_native(&w, &public));
    assert!(altered.verify(&public, &proof).is_err());
    Ok(())
}
#[test]
fn tiny_signature() -> Result<(), &'static str> {
    let m = [11; 40];
    let (pk, sig) = sign(&m).ok_or("sign")?;
    exercise(Params::TEST, &pk, &m, &sig)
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
    let m: Vec<_> = (0..40u8)
        .map(|i| i.wrapping_mul(7).wrapping_add(3))
        .collect();
    exercise(Params::STANDARD, &pk, &m, &sig)
}
