//! Typed binary circuits. Handles belong to one builder.
use crate::{KeccakMode, blueprint::Blueprint, words};
use alloc::vec::Vec;
use core::{
    array::from_fn,
    sync::atomic::{AtomicUsize, Ordering},
};

/// A packed word, with bit zero least significant.
#[derive(Clone, Copy)]
pub struct Word64(usize, usize);
/// One private Boolean, broadcast to all 64 bits.
#[derive(Clone, Copy)]
pub struct Bit(Word64);
/// Four consecutive little-endian words.
pub type Digest32 = [Word64; 4];

#[derive(Clone)]
pub(crate) enum Op {
    Private,
    Bit,
    Public,
    Constant(u64),
    Permute([usize; 25], bool),
    Pack(Vec<[usize; 4]>, u64),
    Extract(usize, usize),
    Hash(KeccakMode, Vec<usize>),
    Select(usize, usize, usize),
    Xor(usize, usize, usize),
    Add(usize, usize),
    Difference(usize, usize),
    Equal(usize, usize),
}
impl Op {
    pub(crate) fn width(&self) -> usize {
        match self {
            Self::Equal(..) => 0,
            Self::Hash(..) | Self::Permute(_, false) => 4,
            Self::Permute(_, true) => 25,
            Self::Add(..) => 3,
            _ => 1,
        }
    }
}
/// Construction error.
#[derive(Debug, PartialEq, Eq)]
pub enum BuildError {
    /// Foreign handle, invalid depth, mismatched path or oversized hash.
    Invalid,
    /// The circuit exceeds the fixed witness or constraint budget.
    Capacity,
}
/// Straight-line circuit builder. Errors are reported at compilation.
pub struct CircuitBuilder {
    id: usize,
    next: usize,
    invalid: bool,
    ops: Vec<Op>,
}
impl Default for CircuitBuilder {
    fn default() -> Self {
        Self::new()
    }
}
impl CircuitBuilder {
    /// Start an empty circuit.
    #[must_use]
    pub fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        Self {
            id: NEXT.fetch_add(1, Ordering::Relaxed),
            next: 0,
            invalid: false,
            ops: Vec::new(),
        }
    }
    fn emit(&mut self, op: Op) -> Word64 {
        let word = Word64(self.id, self.next);
        self.next += op.width();
        self.ops.push(op);
        word
    }
    fn ids<const N: usize>(&mut self, w: [Word64; N]) -> [usize; N] {
        w.map(|x| {
            self.invalid |= x.0 != self.id;
            x.1
        })
    }
    /// Consume the next private bit.
    pub fn private_bit(&mut self) -> Bit {
        Bit(self.emit(Op::Bit))
    }
    /// Consume the next private word.
    pub fn private_word64(&mut self) -> Word64 {
        self.emit(Op::Private)
    }
    /// Consume the next four private words.
    pub fn private_digest(&mut self) -> Digest32 {
        from_fn(|_| self.private_word64())
    }
    /// Consume the next public word.
    pub fn public_word64(&mut self) -> Word64 {
        self.emit(Op::Public)
    }
    /// Consume the next four public words.
    pub fn public_digest(&mut self) -> Digest32 {
        from_fn(|_| self.public_word64())
    }
    /// Pin a literal.
    pub fn const_word64(&mut self, x: u64) -> Word64 {
        self.emit(Op::Constant(x))
    }
    /// Pin a byte string.
    pub fn const_digest(&mut self, x: [u8; 32]) -> Digest32 {
        words(x).map(|v| self.const_word64(v))
    }
    /// Apply the raw permutation in x + 5y order.
    pub fn keccak_f1600(&mut self, state: [Word64; 25]) -> [Word64; 25] {
        let ids = self.ids(state);
        let start = self.emit(Op::Permute(ids, true));
        from_fn(|i| Word64(start.0, start.1 + i))
    }
    pub(crate) fn pack(&mut self, parts: &[(Word64, usize, usize, usize)], literal: u64) -> Word64 {
        let fields = parts
            .iter()
            .map(|&(word, src, dst, len)| {
                self.invalid |= !(1..=64).contains(&len) || src > 64 - len || dst > 64 - len;
                [self.ids([word])[0], src, dst, len]
            })
            .collect();
        self.emit(Op::Pack(fields, literal))
    }
    /// Extract one bit as a broadcast selector. Invalid indices fail compilation.
    pub fn bit(&mut self, x: Word64, i: usize) -> Bit {
        self.invalid |= i >= 64;
        let [id] = self.ids([x]);
        Bit(self.emit(Op::Extract(id, i)))
    }
    fn xor(&mut self, a: Word64, b: Word64, zero: Word64) -> Word64 {
        let [x, y, z] = self.ids([a, b, zero]);
        self.emit(Op::Xor(x, y, z))
    }
    fn sponge(&mut self, mode: KeccakMode, input: &[Word64]) -> [Word64; 25] {
        let zero = self.const_word64(0);
        let mut state = [zero; 25];
        let (blocks, tail) = input.as_chunks::<17>();
        let mut last = [zero; 17];
        last[..tail.len()].copy_from_slice(tail);
        last[tail.len()] = self.const_word64(u64::from(mode.suffix()));
        let end = self.const_word64(1 << 63);
        last[16] = self.xor(last[16], end, zero);
        for block in blocks.iter().chain([&last]) {
            for (lane, &x) in state.iter_mut().zip(block) {
                *lane = self.xor(*lane, x, zero);
            }
            state = self.keccak_f1600(state);
        }
        state
    }
    /// All forty bytes of SHAKE256-320.
    pub fn shake256_320(&mut self, input: &[Word64]) -> [Word64; 5] {
        let state = self.sponge(KeccakMode::Shake256_320, input);
        from_fn(|i| state[i])
    }
    /// Sponge over whole little-endian words with the selected suffix.
    pub fn hash(&mut self, mode: KeccakMode, input: &[Word64]) -> Digest32 {
        if input.len() >= 17 {
            let state = self.sponge(mode, input);
            return from_fn(|i| state[i]);
        }
        let ids = input.iter().map(|&w| self.ids([w])[0]).collect();
        let start = self.emit(Op::Hash(mode, ids));
        from_fn(|i| Word64(start.0, start.1 + i))
    }
    /// Original Keccak-256.
    pub fn keccak256(&mut self, input: &[Word64]) -> Digest32 {
        self.hash(KeccakMode::Keccak256, input)
    }
    /// First 32 bytes of SHAKE256-320.
    pub fn shake256_320_trunc32(&mut self, input: &[Word64]) -> Digest32 {
        self.hash(KeccakMode::Shake256_320, input)
    }
    /// Return b if set, otherwise a.
    pub fn select_word64(&mut self, bit: Bit, a: Word64, b: Word64) -> Word64 {
        let [t, x, y] = self.ids([bit.0, a, b]);
        self.emit(Op::Select(t, x, y))
    }
    /// Select all four words with the same bit.
    pub fn select_digest(&mut self, bit: Bit, a: Digest32, b: Digest32) -> Digest32 {
        from_fn(|i| self.select_word64(bit, a[i], b[i]))
    }
    /// Fold leaf first. True places the current digest on the right.
    pub fn merkle_root(
        &mut self,
        mode: KeccakMode,
        mut leaf: Digest32,
        siblings: &[Digest32],
        bits: &[Bit],
    ) -> Digest32 {
        self.invalid |= siblings.len() != bits.len();
        for (&s, &t) in siblings.iter().zip(bits) {
            let left = self.select_digest(t, leaf, s);
            // A swap preserves XOR. Reuse the first four mux products.
            let right: Digest32 = from_fn(|i| {
                let [a, b, c] = self.ids([leaf[i], s[i], left[i]]);
                self.emit(Op::Xor(a, b, c))
            });
            leaf = self.hash(mode, &[left, right].concat());
        }
        leaf
    }
    /// Exact unsigned addition. Overflow makes the relation unsatisfiable.
    pub fn checked_add64(&mut self, a: Word64, b: Word64) -> Word64 {
        let [x, y] = self.ids([a, b]);
        self.emit(Op::Add(x, y))
    }
    /// Require word equality.
    pub fn assert_eq_word64(&mut self, a: Word64, b: Word64) {
        let [x, y] = self.ids([a, b]);
        self.emit(Op::Equal(x, y));
    }
    /// Require digest equality.
    pub fn assert_eq_digest(&mut self, a: Digest32, b: Digest32) {
        for (x, y) in a.into_iter().zip(b) {
            self.assert_eq_word64(x, y);
        }
    }
    /// Require a <= b using a derived unsigned difference witness.
    pub fn assert_le64(&mut self, a: Word64, b: Word64) {
        let [x, y] = self.ids([a, b]);
        let d = self.emit(Op::Difference(x, y));
        let sum = self.checked_add64(a, d);
        self.assert_eq_word64(sum, b);
    }
    /// Freeze the wiring and compute its verifying key.
    /// # Errors
    /// Rejects invalid construction or a circuit too large for one table.
    pub fn compile(self) -> Result<Blueprint, BuildError> {
        if self.invalid {
            return Err(BuildError::Invalid);
        }
        Blueprint::compile(self.ops, self.next)
    }
    fn path(&mut self, depth: usize, mode: KeccakMode, leaf: Digest32) {
        let siblings: Vec<_> = (0..depth).map(|_| self.private_digest()).collect();
        let bits: Vec<_> = (0..depth).map(|_| self.private_bit()).collect();
        let root = self.merkle_root(mode, leaf, &siblings, &bits);
        let expected = self.public_digest();
        self.assert_eq_digest(root, expected);
    }
}
/// Membership with the same leaf and nullifier tags as V2.
/// # Errors
/// Rejects depths above 32.
pub fn merkle_membership(depth: usize, mode: KeccakMode) -> Result<Blueprint, BuildError> {
    if depth > 32 {
        return Err(BuildError::Invalid);
    }
    let mut c = CircuitBuilder::new();
    let secret = c.private_digest();
    let leaf_tag = c.const_digest(crate::domain(false));
    let null_tag = c.const_digest(crate::domain(true));
    let leaf = c.hash(mode, &[leaf_tag, secret].concat());
    let nullifier = c.hash(mode, &[null_tag, secret].concat());
    c.path(depth, mode, leaf);
    let expected = c.public_digest();
    c.assert_eq_digest(nullifier, expected);
    c.compile()
}
/// One input note and two output commitments with an explicit fee.
/// # Errors
/// Rejects depths above 32.
pub fn shielded_spend(depth: usize, mode: KeccakMode) -> Result<Blueprint, BuildError> {
    if depth > 32 {
        return Err(BuildError::Invalid);
    }
    let mut c = CircuitBuilder::new();
    let note = c.const_word64(u64::from_le_bytes(*b"note/v1_"));
    let null = c.const_word64(u64::from_le_bytes(*b"null/v1_"));
    let sk = c.private_digest();
    let tag = c.const_word64(u64::from_le_bytes(*b"owner/v1"));
    let owner = c.hash(mode, &[&[tag][..], &sk].concat());
    let value = c.private_word64();
    let salt = c.private_digest();
    let leaf = c.hash(mode, &[&[note][..], &owner, &[value], &salt].concat());
    let nf = c.hash(mode, &[&[null][..], &sk, &leaf].concat());
    c.path(depth, mode, leaf);
    let expected = c.public_digest();
    c.assert_eq_digest(nf, expected);
    let [a, b] = from_fn(|_| {
        let key = c.private_digest();
        let amount = c.private_word64();
        let nonce = c.private_digest();
        let commitment = c.hash(mode, &[&[note][..], &key, &[amount], &nonce].concat());
        let output = c.public_digest();
        c.assert_eq_digest(commitment, output);
        amount
    });
    let fee = c.public_word64();
    let outputs = c.checked_add64(a, b);
    let total = c.checked_add64(outputs, fee);
    c.assert_eq_word64(total, value);
    c.compile()
}

/// Unsigned integer with a range-constrained upper limb.
#[derive(Clone, Copy)]
pub struct Word96 {
    lo: Word64,
    hi32: Word64,
}
impl Word96 {
    /// Least significant limb first.
    #[must_use]
    pub fn words(self) -> [Word64; 2] {
        [self.lo, self.hi32]
    }
}
impl CircuitBuilder {
    /// Require a canonical 32-bit high limb.
    pub fn word96(&mut self, lo: Word64, hi32: Word64) -> Word96 {
        self.ids([lo]);
        let low = self.pack(&[(hi32, 0, 0, 32)], 0);
        self.assert_eq_word64(hi32, low);
        Word96 { lo, hi32 }
    }
    /// Consume two private words, least significant first.
    pub fn private_word96(&mut self) -> Word96 {
        let [a, b] = from_fn(|_| self.private_word64());
        self.word96(a, b)
    }
    /// Consume two public words, least significant first.
    pub fn public_word96(&mut self) -> Word96 {
        let [a, b] = from_fn(|_| self.public_word64());
        self.word96(a, b)
    }
    /// Add three base-2^32 digits. Each intermediate fits in 33 bits.
    pub fn checked_add96(&mut self, a: Word96, b: Word96) -> Word96 {
        let mut carry = self.const_word64(0);
        let mut digits = [carry; 2];
        for (i, d) in digits.iter_mut().enumerate() {
            let x = self.pack(&[(a.lo, 32 * i, 0, 32)], 0);
            let y = self.pack(&[(b.lo, 32 * i, 0, 32)], 0);
            let xy = self.checked_add64(x, y);
            *d = self.checked_add64(xy, carry);
            carry = self.pack(&[(*d, 32, 0, 1)], 0);
        }
        let lo = self.pack(&[(digits[0], 0, 0, 32), (digits[1], 0, 32, 32)], 0);
        let high = self.checked_add64(a.hi32, b.hi32);
        let hi = self.checked_add64(high, carry);
        self.word96(lo, hi)
    }
    /// Require matching limbs.
    pub fn assert_eq_word96(&mut self, a: Word96, b: Word96) {
        self.assert_eq_word64(a.lo, b.lo);
        self.assert_eq_word64(a.hi32, b.hi32);
    }
    /// Require unsigned a <= b. The high difference is zero exactly
    /// when the low limbs decide the comparison.
    pub fn assert_le96(&mut self, a: Word96, b: Word96) {
        let [x, y] = self.ids([a.hi32, b.hi32]);
        let d = self.emit(Op::Difference(x, y));
        let sum = self.checked_add64(a.hi32, d);
        self.assert_eq_word64(sum, b.hi32);
        let bias = self.const_word64(u64::from(u32::MAX));
        let biased = self.checked_add64(d, bias);
        let less = self.bit(biased, 32);
        let lhs = self.select_word64(less, a.lo, b.lo);
        self.assert_le64(lhs, b.lo);
    }
    /// Return b if set, otherwise a.
    pub fn select_word96(&mut self, t: Bit, a: Word96, b: Word96) -> Word96 {
        Word96 {
            lo: self.select_word64(t, a.lo, b.lo),
            hi32: self.select_word64(t, a.hi32, b.hi32),
        }
    }
    fn frontier_count(&mut self, count: Word64, depth: usize) {
        self.invalid |= depth > 64;
        if depth < 64 {
            let max = self.const_word64((1 << depth) - 1);
            self.assert_le64(count, max);
        }
    }
    /// Root of a non-full frontier. Empty leaves are zero digests.
    /// Authenticate `count` separately as a public input. Empty subtrees can
    /// otherwise be presented as occupied, exhausting capacity without changing
    /// the root. Use [`Self::merkle_frontier_root_bound`] for a single commitment.
    pub fn merkle_frontier_root(
        &mut self,
        mode: KeccakMode,
        frontier: &[Digest32],
        count: Word64,
    ) -> Digest32 {
        self.frontier_count(count, frontier.len());
        let mut empty = [0u8; 32];
        let mut node = self.const_digest(empty);
        for (i, &left) in frontier.iter().enumerate() {
            let set = self.bit(count, i);
            let zero = self.const_digest(empty);
            let a = self.select_digest(set, node, left);
            let b = self.select_digest(set, zero, node);
            node = self.hash(mode, &[a, b].concat());
            empty = mode.hash(&crate::pair(empty, empty));
        }
        node
    }
    /// Commit to a non-full frontier and its exact count. Hash the eight
    /// bytes `front/v1`, the raw 32-byte root and the little-endian u64 count.
    /// Check against the trusted commitment before updating the frontier.
    pub fn merkle_frontier_root_bound(
        &mut self,
        mode: KeccakMode,
        frontier: &[Digest32],
        count: Word64,
    ) -> Digest32 {
        let root = self.merkle_frontier_root(mode, frontier, count);
        let tag = self.const_word64(u64::from_le_bytes(*b"front/v1"));
        self.hash(mode, &[tag, root[0], root[1], root[2], root[3], count])
    }
    /// Append the final leaf of a full tree and return its root. The
    /// terminal count 2^64 does not require a Word64 representation.
    pub fn merkle_frontier_close(
        &mut self,
        mode: KeccakMode,
        frontier: &[Digest32],
        count: Word64,
        mut node: Digest32,
    ) -> Digest32 {
        let depth = frontier.len();
        self.invalid |= depth > 64;
        let max = self.const_word64(if depth >= 64 {
            u64::MAX
        } else {
            (1 << depth) - 1
        });
        self.assert_eq_word64(count, max);
        self.ids(node);
        for &left in frontier {
            node = self.hash(mode, &[left, node].concat());
        }
        node
    }
    /// Append and return the new count. Reject a count that cannot
    /// be represented by the frontier (including a completely full tree).
    pub fn merkle_frontier_append(
        &mut self,
        mode: KeccakMode,
        frontier: &mut [Digest32],
        count: Word64,
        mut node: Digest32,
    ) -> Word64 {
        let one = self.const_word64(1);
        let next = self.checked_add64(count, one);
        self.frontier_count(next, frontier.len());
        let zero = self.const_word64(0);
        let depth = frontier.len();
        for (i, slot) in frontier.iter_mut().enumerate() {
            let old = self.bit(count, i);
            let new = self.bit(next, i);
            let write = Bit(self.select_word64(old, new.0, zero));
            let left = *slot;
            *slot = self.select_digest(write, left, node);
            if i + 1 < depth {
                node = self.hash(mode, &[left, node].concat());
            }
        }
        next
    }
}

mod sphincs;
pub use sphincs::{LeanSphincsParams, verify_lean_sphincs};

#[test]
fn pack_requires_nonempty_in_bounds_fields() {
    for (src, dst, len) in [(0, 0, 0), (0, 0, 65), (1, 0, 64), (0, 63, 2), (0, 0, 64)] {
        let mut c = CircuitBuilder::new();
        let x = c.private_word64();
        c.pack(&[(x, src, dst, len)], 0);
        assert_eq!(c.compile().is_ok(), (src, dst, len) == (0, 0, 64));
    }
}

#[cfg(all(test, feature = "prover"))]
mod constraint_tests;

#[cfg(test)]
mod lean_export;
