// CREDIT: the pruning idea is scaraven's (https://github.com/scaraven).

//! Proof transport and Fiat-Shamir.
//!
//! A proof is bytes read by two cursors until they meet: 24 bytes a scalar, 32 a digest, 8 a word. The front cursor
//! reads every absorbed value, in transcript order. The back cursor reads the Merkle openings from the end, a token at
//! a time: a row, its words little-endian, or a 32-byte sibling, each the last bytes left. An opening is the rows at
//! the distinct positions, ascending, then each sibling no path gives, bottom level first, left to right.

use crate::count::{Op, add, bump};
use crate::field::{E, K};
use crate::hash::Digest;
use crate::multilinear::poly_eval;
use crate::sponge::{OuterDigest, Sponge, digest, digest_words, hash_leaf, hash_pair};
use crate::{VerifierError, require};
use alloc::{vec, vec::Vec};

/// Round-by-round target (bits): every verifier message's error is at most `2^-SECURITY_BITS`. Outside the PCS an
/// error is `N / |E|`, with no list factor as the root's OOD sample binds the commitment to one polynomial: `N < 2^64`
/// (at most the bus fingerprint's `2^(mu + 2)`, `mu <= MAX_STACKED_LOG`) and `|E| = 2^192`, so no such message grinds.
pub const SECURITY_BITS: u32 = 128;

pub struct Transcript<'a> {
    /// The bytes between the cursors.
    proof: &'a [u8],
    sponge: Sponge,
}

impl<'a> Transcript<'a> {
    pub fn new(proof: &'a [u8], fiat_shamir_iv: Digest, public_input: Digest) -> Self {
        Self {
            proof,
            sponge: Sponge::new(fiat_shamir_iv.words(), public_input.words()),
        }
    }

    #[cfg(feature = "witness")]
    pub(crate) fn observe(&mut self, x: E) {
        self.sponge.observe(x);
    }

    pub fn sample(&mut self) -> E {
        let sample = self.sponge.sample();
        #[cfg(feature = "witness")]
        let sample = crate::witness::source(sample, crate::witness::Input::Challenge);
        sample
    }

    pub fn samples(&mut self, count: usize) -> Vec<E> {
        (0..count).map(|_| self.sample()).collect()
    }

    fn bytes<const N: usize>(&mut self) -> Result<[u8; N], VerifierError> {
        let (bytes, rest) = self.proof.split_first_chunk().ok_or(VerifierError::ProofExhausted)?;
        self.proof = rest;
        Ok(*bytes)
    }

    fn word(&mut self) -> Result<K, VerifierError> {
        Ok(K(u64::from_le_bytes(self.bytes()?)))
    }

    /// The last `n` bytes left, for the back cursor.
    fn back(&mut self, n: usize) -> Result<&'a [u8], VerifierError> {
        let at = self.proof.len().checked_sub(n).ok_or(VerifierError::ProofExhausted)?;
        let (rest, token) = self.proof.split_at(at);
        self.proof = rest;
        Ok(token)
    }

    fn next(&mut self) -> Result<E, VerifierError> {
        let x = E::new(self.word()?.limb(), self.word()?.limb(), self.word()?.limb());
        #[cfg(feature = "witness")]
        let x = crate::witness::source(x, crate::witness::Input::Scalar);
        Ok(x)
    }

    /// A digest of the outer tree, its four words observed as two scalars.
    pub fn next_digest(&mut self) -> Result<OuterDigest, VerifierError> {
        let value = digest(&self.bytes()?).ok_or(VerifierError::DigestEncoding)?;
        #[cfg(feature = "witness")]
        crate::witness::digest(value);
        let [w0, w1, w2, w3] = digest_words(value);
        self.sponge.observe(E::new(w0, w1, 0));
        self.sponge.observe(E::new(w2, w3, 0));
        Ok(value)
    }

    pub fn next_scalar(&mut self) -> Result<E, VerifierError> {
        let value = self.next()?;
        self.sponge.observe(value);
        Ok(value)
    }

    pub fn next_scalars(&mut self, count: usize) -> Result<Vec<E>, VerifierError> {
        (0..count).map(|_| self.next_scalar()).collect()
    }

    /// The nonce is absorbed with its own tag, and the permutation that draws the next challenge must leave its first
    /// lane with the low `bits` bits zero. A grind of zero bits is nothing: no nonce, no permutation.
    pub fn grind_check(&mut self, bits: u32) -> Result<(), VerifierError> {
        if bits == 0 {
            return Ok(());
        }
        let nonce = self.next()?;
        let pow = self.sponge.absorb_nonce(nonce);
        bump(Op::Grinds);
        add(Op::GrindBits, u64::from(bits));
        let mask = 1u64.checked_shl(bits).map_or(u64::MAX, |bit| bit - 1);
        require(pow & mask == 0, VerifierError::GrindingNonce)
    }

    /// The leaves at `queries` in a tree of `2^height` leaves, authenticated against `root`: each leaf is
    /// `leaf_words - row_words` zeros, then the row the proof carries. Every
    /// query is below `2^height`, as sampling makes it: a larger one would open the leaf at its residue. An empty
    /// list of queries is an error: it would read nothing and authenticate nothing.
    pub fn merkle(
        &mut self,
        root: OuterDigest,
        height: usize,
        queries: &[u64],
        row_words: usize,
        leaf_words: usize,
    ) -> Result<Vec<Vec<K>>, VerifierError> {
        require(!queries.is_empty(), VerifierError::EmptyOpening)?;
        let zeros = leaf_words
            .checked_sub(row_words)
            .ok_or(VerifierError::ArithmeticOverflow)?;
        let row_bytes = row_words.checked_mul(8).ok_or(VerifierError::ArithmeticOverflow)?;
        let mut positions = queries.to_vec();
        positions.sort_unstable();
        positions.dedup();
        add(Op::Leaves, positions.len() as u64);
        let mut leaves = Vec::with_capacity(positions.len());
        for position in positions {
            let mut leaf = vec![K::ZERO; zeros];
            let (row, _) = self.back(row_bytes)?.as_chunks();
            leaf.extend(row.iter().map(|&word| K(u64::from_le_bytes(word))));
            leaves.push((position, leaf));
        }
        // Level by level, ascending, every node the paths climb through beside its sibling, read where no path gives it.
        let mut nodes: Vec<(u64, OuterDigest)> = leaves.iter().map(|(q, leaf)| (*q, hash_leaf(leaf))).collect();
        #[cfg(feature = "witness")]
        let mut levels = Vec::new();
        for _ in 0..height {
            #[cfg(feature = "witness")]
            let mut level = std::collections::BTreeMap::new();
            let mut parents = Vec::with_capacity(nodes.len());
            let mut rest = nodes.iter().copied().peekable();
            while let Some((index, node)) = rest.next() {
                let sibling = if let Some((_, sibling)) = rest.next_if(|&(next, _)| next == index ^ 1) {
                    sibling
                } else {
                    bump(Op::Siblings);
                    let bytes = self.back(32)?.try_into().map_err(|_| VerifierError::ProofExhausted)?;
                    digest(bytes).ok_or(VerifierError::DigestEncoding)?
                };
                #[cfg(feature = "witness")]
                {
                    level.insert(index, node);
                    level.insert(index ^ 1, sibling);
                }
                let (left, right) = if index % 2 == 0 {
                    (node, sibling)
                } else {
                    (sibling, node)
                };
                parents.push((index >> 1, hash_pair(left, right)));
            }
            #[cfg(feature = "witness")]
            levels.push(level);
            nodes = parents;
        }
        require(
            nodes.iter().all(|&(_, node)| node == root),
            VerifierError::MerkleRootMismatch,
        )?;
        let row = |query: &u64| {
            leaves
                .get(leaves.partition_point(|(position, _)| position < query))
                .map(|(_, leaf)| leaf.clone())
                .ok_or(VerifierError::MerkleRootMismatch)
        };
        let rows = queries.iter().map(row).collect::<Result<Vec<_>, _>>()?;
        #[cfg(feature = "witness")]
        crate::witness::paths(zeros, queries, &levels, &rows);
        Ok(rows)
    }

    /// returns q(X) := c0 + c1X + c2X^2 + ...
    pub fn sumcheck_round_poly(
        &mut self,
        count: usize,
        claim: E,
        eq_factor: Option<E>,
    ) -> Result<Vec<E>, VerifierError> {
        Ok(match eq_factor {
            // `q(0) + q(1) == claim`. The transcript contains c0, c2, c3 ...
            None => {
                let constant = self.next_scalar()?;
                let tail = self.next_scalars(count.checked_sub(2).ok_or(VerifierError::ArithmeticOverflow)?)?;
                [vec![constant, claim + tail.iter().sum()], tail].concat()
            }
            // `(1 + r) q(0) + r q(1) == claim`. The transcript contains c1, c2, c3 ... (r := eq_factor)
            Some(eq_factor) => {
                let tail = self.next_scalars(count.checked_sub(1).ok_or(VerifierError::ArithmeticOverflow)?)?;
                [vec![claim + eq_factor * tail.iter().sum::<E>()], tail].concat()
            }
        })
    }

    /// The cursors meet, nothing of the proof left unread.
    pub fn finish(self) -> Result<(), VerifierError> {
        require(self.proof.is_empty(), VerifierError::ProofNotConsumed)
    }
}

pub fn sumcheck(
    transcript: &mut Transcript,
    mut claim: E,
    count: usize,
    equalities: &[Option<E>],
) -> Result<(Vec<E>, E), VerifierError> {
    let mut point = Vec::with_capacity(equalities.len());
    for &equality in equalities {
        let message = transcript.sumcheck_round_poly(count, claim, equality)?;
        let challenge = transcript.sample();
        point.push(challenge);
        claim = poly_eval(&message, challenge);
    }
    Ok((point, claim))
}
