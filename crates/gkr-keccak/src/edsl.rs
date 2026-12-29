//! Typed, single-block binary circuits. Handles belong to one builder.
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

pub(crate) enum Op {
    Private,
    Bit,
    Public,
    Constant(u64),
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
            Self::Hash(..) => 4,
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
    /// Hash at most sixteen words with the selected suffix.
    pub fn hash(&mut self, mode: KeccakMode, input: &[Word64]) -> Digest32 {
        self.invalid |= input.len() > 16;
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
    let owner = c.private_digest();
    let value = c.private_word64();
    let salt = c.private_digest();
    let leaf = c.hash(mode, &[&[note][..], &owner, &[value], &salt].concat());
    let nf = c.hash(mode, &[&[null][..], &owner, &salt].concat());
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
