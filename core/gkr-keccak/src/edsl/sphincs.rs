//! leanSPHINCS:160-v1. Addresses use FIPS 205 compressed big-endian
//! fields. The circuit depends only on the parameters. WOTS+C digits stay
//! private: every chain computes all 15 steps and keeps the state until the
//! step index reaches its digit. Each layer checks the digit sum.
use super::{Bit, CircuitBuilder as Builder, Word64 as Word};
use alloc::vec::Vec;

/// FORS and three-layer WOTS+C parameters with 20-byte nodes.
#[derive(Clone, Copy)]
pub struct LeanSphincsParams {
    /// Number of FORS trees.
    pub k: usize,
    /// Height of each FORS tree.
    pub a: usize,
    /// Hypertree heights from the bottom up.
    pub heights: [usize; 3],
    /// Number of base-16 chains per layer.
    pub chains: usize,
    /// Required digit sum per layer.
    pub target: usize,
}
impl LeanSphincsParams {
    /// leanSPHINCS:160-v1, 6772 signature bytes.
    pub const STANDARD: Self = Self {
        k: 17,
        a: 10,
        heights: [5, 5, 20],
        chains: 40,
        target: 375,
    };
    /// Insecure reduced test geometry.
    pub const TEST: Self = Self {
        k: 2,
        a: 2,
        heights: [1; 3],
        chains: 4,
        target: 30,
    };
    // At most 40 digits of at most 15, so a layer's sum is at most 600 and
    // its additions cannot overflow.
    fn valid(self) -> bool {
        (1..=27).contains(&self.k)
            && (1..=20).contains(&self.a)
            && self.k * self.a <= 216
            && (1..=8).contains(&self.heights[0])
            && self.heights.iter().all(|h| (1..=32).contains(h))
            && self.heights[1] + self.heights[2] <= 32
            && (1..=40).contains(&self.chains)
            && self.target <= 15 * self.chains
    }
    /// Serialized length excluding word padding, for supported geometries.
    #[must_use]
    pub fn signature_bytes(self) -> usize {
        if !self.valid() {
            return 0;
        }
        20 * (1 + self.k * (1 + self.a) + 3 * self.chains + self.heights.iter().sum::<usize>()) + 12
    }
}
#[derive(Clone, Copy)]
enum Byte {
    Literal(u8),
    Wire(Word, usize),
}
use Byte::{Literal, Wire};
fn bytes(x: &[Word]) -> Vec<Byte> {
    x.iter()
        .flat_map(|&w| (0..8).map(move |i| Wire(w, 8 * i)))
        .collect()
}
fn word(c: &mut Builder, b: &[Byte]) -> Word {
    let mut parts = Vec::new();
    let mut literal = 0;
    for (i, &x) in b.iter().enumerate() {
        match x {
            Literal(v) => literal |= u64::from(v) << (8 * i),
            Wire(w, s) => parts.push((w, s, 8 * i, 8)),
        }
    }
    if let [(w, 0, 0, 8), ..] = parts.as_slice()
        && parts.len() == 8
        && parts
            .iter()
            .all(|&(v, s, d, _)| s == d && v.0 == w.0 && v.1 == w.1)
    {
        return *w;
    }
    c.pack(&parts, literal)
}
fn hash(c: &mut Builder, mut b: Vec<Byte>) -> Vec<Byte> {
    b.push(Literal(1));
    b.resize(b.len().next_multiple_of(136), Literal(0));
    let zero = c.const_word64(0);
    let mut state = [zero; 25];
    let end = c.const_word64(1 << 63);
    let blocks = b.len() / 136;
    for (i, block) in b.as_chunks::<136>().0.iter().enumerate() {
        for (x, part) in state.iter_mut().zip(block.as_chunks::<8>().0) {
            let w = word(c, part);
            *x = if i == 0 { w } else { c.xor(*x, w, zero) };
        }
        if i + 1 == blocks {
            state[16] = c.xor(state[16], end, zero);
            let ids = c.ids(state);
            let first = c.emit(super::Op::Permute(ids, false));
            return bytes(&core::array::from_fn::<_, 4, _>(|j| {
                Word(first.0, first.1 + j)
            }));
        }
        state = c.keccak_f1600(state);
    }
    bytes(&state[..4])
}
fn be(w: Word, n: usize) -> Vec<Byte> {
    (0..n).rev().map(|i| Wire(w, i * 8)).collect()
}
fn number(x: usize) -> Vec<Byte> {
    x.to_be_bytes()
        .iter()
        .rev()
        .take(4)
        .rev()
        .copied()
        .map(Literal)
        .collect()
}
struct Key<'a> {
    seed: &'a [Byte],
    layer: u8,
    tree: Word,
    leaf: Word,
}
impl Key<'_> {
    fn th(
        &self,
        c: &mut Builder,
        kind: u8,
        height: usize,
        index: &[Byte],
        data: &[Byte],
    ) -> Vec<Byte> {
        let mut input = self.seed.to_vec();
        input.push(Literal(self.layer));
        input.extend(be(self.tree, 8));
        input.push(Literal(kind));
        input.extend(if kind == 2 {
            number(0)
        } else {
            be(self.leaf, 4)
        });
        input.extend(number(height));
        input.extend(index);
        input.extend(data);
        hash(c, input)[..20].to_vec()
    }
    fn path(
        &self,
        c: &mut Builder,
        kind: u8,
        mut idx: Word,
        mut node: Vec<Byte>,
        path: &[Byte],
    ) -> Vec<Byte> {
        for (level, sib) in path.as_chunks::<20>().0.iter().enumerate() {
            let bit = c.bit(idx, 0);
            let mut left = Vec::new();
            let mut right = Vec::new();
            let zero = c.const_word64(0);
            for (a, b) in node.chunks(8).zip(sib.chunks(8)) {
                let x = word(c, a);
                let y = word(c, b);
                let l = c.select_word64(bit, x, y);
                let xy = c.xor(x, y, zero);
                let r = c.xor(xy, l, zero);
                left.extend(bytes(&[l]));
                right.extend(bytes(&[r]));
            }
            idx = c.pack(&[(idx, 1, 0, 31)], 0);
            node = self.th(
                c,
                kind,
                level + 1,
                &be(idx, 4),
                &[&left[..20], &right[..20]].concat(),
            );
        }
        node
    }
}
fn take<'a>(b: &mut &'a [Byte], len: usize) -> &'a [Byte] {
    let (x, y) = b.split_at(len);
    *b = y;
    x
}
fn field(c: &mut Builder, d: &[Byte], start: usize, len: usize, base: u64) -> Word {
    let parts: Vec<_> = (start..start + len)
        .rev()
        .enumerate()
        .filter_map(|(i, j)| {
            if let Wire(w, s) = d[j / 8] {
                Some((w, s + 7 - j % 8, i, 1))
            } else {
                None
            }
        })
        .collect();
    c.pack(&parts, base)
}
/// Entry j is set when the digit is at most j, using 11 selections. Adding
/// bit b above a table t gives t AND NOT b, then NOT b, then t OR NOT b.
/// The last part is the XOR of t and the other two, so it needs no product.
fn reached(c: &mut Builder, digit: Word) -> Vec<Bit> {
    let zero = c.const_word64(0);
    let ones = c.const_word64(u64::MAX);
    let mut table: Vec<Word> = Vec::new();
    for i in 0..4 {
        let bit = c.bit(digit, i);
        let clear = c.xor(bit.0, ones, zero);
        let mut next: Vec<_> = table
            .iter()
            .map(|&t| c.select_word64(bit, t, zero))
            .collect();
        let upper: Vec<_> = table
            .iter()
            .zip(&next)
            .map(|(&t, &low)| c.xor(t, low, clear))
            .collect();
        next.push(clear);
        next.extend(upper);
        table = next;
    }
    table.into_iter().map(Bit).collect()
}
/// Verify little-endian packed PK.seed || PK.root, message and signature.
/// The last signature word must be zero padded. The wiring and verifying
/// key depend only on the parameters, so one key covers every signature.
#[allow(
    clippy::too_many_lines,
    reason = "follow the three stages of the wire format"
)]
pub fn verify_lean_sphincs(
    c: &mut Builder,
    p: LeanSphincsParams,
    pk: [Word; 5],
    message: [Word; 5],
    signature: &[Word],
) {
    if !p.valid() || signature.len() != p.signature_bytes().div_ceil(8) {
        c.invalid = true;
        return;
    }
    let pk = bytes(&pk);
    let (seed, root) = pk.split_at(20);
    let sig = bytes(signature);
    let (mut sig, pad) = sig.split_at(p.signature_bytes());
    let zero = c.const_word64(0);
    let padding = word(c, pad);
    c.assert_eq_word64(padding, zero);
    let mut input = take(&mut sig, 20).to_vec();
    input.extend(&pk);
    input.extend(b"\0\x12leanSPHINCS:160-v1".iter().copied().map(Literal));
    input.extend(bytes(&message));
    let d = hash(c, input);
    let md = (p.k * p.a).div_ceil(8) * 8;
    let h = p.heights[1] + p.heights[2];
    let mut tree = field(c, &d, md + 32 - h, h, 0);
    let mut leaf = field(c, &d, md + 40 - p.heights[0], p.heights[0], 0);
    let key = Key {
        seed,
        tree,
        leaf,
        layer: 0,
    };
    let mut roots = Vec::new();
    for i in 0..p.k {
        let idx = field(c, &d, i * p.a, p.a, (i as u64) << p.a);
        let node = key.th(c, 3, 0, &be(idx, 4), take(&mut sig, 20));
        roots.extend(key.path(c, 3, idx, node, take(&mut sig, 20 * p.a)));
    }
    let mut signed = key.th(c, 4, 0, &number(0), &roots);
    let target = c.const_word64(p.target as u64);
    for (layer, height) in (0u8..3).zip(p.heights) {
        if layer > 0 {
            leaf = c.pack(&[(tree, 0, 0, height)], 0);
            tree = c.pack(&[(tree, height, 0, 64 - height)], 0);
        }
        let key = Key {
            seed,
            layer,
            tree,
            leaf,
        };
        signed.extend(take(&mut sig, 4));
        let encoding = key.th(c, 7, 0, &number(0), &signed);
        let mut ends = Vec::new();
        let mut sum = zero;
        for i in 0..p.chains {
            let actual = field(c, &encoding, 4 * i, 4, 0);
            sum = c.checked_add64(sum, actual);
            let mut step: Vec<_> = take(&mut sig, 20).chunks(8).map(|b| word(c, b)).collect();
            for (j, active) in reached(c, actual).into_iter().enumerate() {
                let next = key.th(c, 0, i, &number(j), &bytes(&step)[..20]);
                for (x, b) in step.iter_mut().zip(next.chunks(8)) {
                    let y = word(c, b);
                    *x = c.select_word64(active, *x, y);
                }
            }
            ends.extend(&bytes(&step)[..20]);
        }
        c.assert_eq_word64(sum, target);
        let node = key.th(c, 1, 0, &number(0), &ends);
        signed = key.path(c, 2, leaf, node, take(&mut sig, height * 20));
    }
    for (a, b) in signed.chunks(8).zip(root.chunks(8)) {
        let x = word(c, a);
        let y = word(c, b);
        c.assert_eq_word64(x, y);
    }
}

#[cfg(all(test, feature = "prover"))]
#[path = "sphincs_tests.rs"]
mod tests;
