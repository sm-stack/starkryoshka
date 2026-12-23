//! Case A `leanVM` proof transcript (verifier front+back cursor & prover builder)
//! backed by Goldilocks Poseidon2 (`t = 16`, `rate = 12`).

use alloc::vec;
use alloc::vec::Vec;

use crate::VerifierError;
use crate::field::{E, K};
use crate::poseidon2::{
    CaseASponge, Digest, NoopSink, PermSink, decode_digest, encode_digest, hash_leaf, hash_pair,
};
use crate::trace::LeanVmTrace;

/// One query's full binary Merkle authentication path (bottom level first).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MerklePath {
    /// Queried leaf index.
    pub leaf_index: u64,
    /// Full leaf image (including any zero prefix).
    pub leaf: Vec<K>,
    /// Sibling digests from depth `height` up to depth `1`.
    pub siblings: Vec<Digest>,
}

/// Verifier transcript with front cursor (absorbed messages) and back cursor (Merkle openings).
pub struct Transcript<'a, 't> {
    proof: &'a [u8],
    initial_len: usize,
    sponge: CaseASponge,
    trace: &'t mut LeanVmTrace,
    checked: bool,
}

impl<'a, 't> Transcript<'a, 't> {
    /// Start a Case A verifier transcript from program IV, public input digest, and proof bytes.
    pub fn new(
        proof: &'a [u8],
        fiat_shamir_iv: Digest,
        public_input: Digest,
        trace: &'t mut LeanVmTrace,
        checked: bool,
    ) -> Self {
        let sponge = CaseASponge::new(fiat_shamir_iv, public_input, trace);
        Self {
            proof,
            initial_len: proof.len(),
            sponge,
            trace,
            checked,
        }
    }

    /// Whether verification checks are enforced.
    #[must_use]
    pub const fn checked(&self) -> bool {
        self.checked
    }

    /// Mutable access to the execution trace for recording binary-field ops.
    pub fn trace(&mut self) -> &mut LeanVmTrace {
        self.trace
    }

    /// Sample one uniform `E` challenge from the Poseidon2 sponge.
    pub fn sample(&mut self) -> E {
        self.sponge.sample(self.trace)
    }

    /// Sample `count` uniform `E` challenges.
    pub fn samples(&mut self, count: usize) -> Vec<E> {
        (0..count).map(|_| self.sample()).collect()
    }

    fn front_bytes<const N: usize>(&mut self) -> Result<[u8; N], VerifierError> {
        if self.proof.len() < N {
            return Err(VerifierError::ProofExhausted);
        }
        let (head, rest) = self.proof.split_at(N);
        self.proof = rest;
        let mut out = [0u8; N];
        out.copy_from_slice(head);
        Ok(out)
    }

    fn back_slice(&mut self, n: usize) -> Result<&'a [u8], VerifierError> {
        let at = self
            .proof
            .len()
            .checked_sub(n)
            .ok_or(VerifierError::ProofExhausted)?;
        let (rest, token) = self.proof.split_at(at);
        self.proof = rest;
        Ok(token)
    }

    /// Read a 32-byte canonical Goldilocks Poseidon2 digest and observe its two halves.
    ///
    /// # Errors
    /// Fails on truncation or noncanonical Goldilocks limbs.
    pub fn next_digest(&mut self) -> Result<Digest, VerifierError> {
        let raw = self.front_bytes::<32>()?;
        let digest = decode_digest(&raw).ok_or(VerifierError::NonCanonicalDigest)?;
        self.sponge.observe_digest(digest, self.trace);
        Ok(digest)
    }

    /// Read a 24-byte binary extension scalar `E` and observe it in the sponge.
    ///
    /// # Errors
    /// Fails on truncation.
    pub fn next_scalar(&mut self) -> Result<E, VerifierError> {
        let raw = self.front_bytes::<24>()?;
        let value = E::from_bytes(raw);
        self.sponge.observe(value, self.trace);
        Ok(value)
    }

    /// Read and observe `count` scalars.
    ///
    /// # Errors
    /// Fails on truncation.
    pub fn next_scalars(&mut self, count: usize) -> Result<Vec<E>, VerifierError> {
        let mut out = Vec::with_capacity(count);
        for _ in 0..count {
            out.push(self.next_scalar()?);
        }
        Ok(out)
    }

    /// Read an 8-byte grinding nonce, absorb it into Poseidon2, and verify `bits` low zero bits.
    ///
    /// # Errors
    /// Fails on truncation or insufficient proof of work.
    pub fn grind_check(&mut self, bits: u32) -> Result<(), VerifierError> {
        if bits == 0 {
            return Ok(());
        }
        let nonce = u64::from_le_bytes(self.front_bytes::<8>()?);
        let work_lane = self.sponge.absorb_nonce(nonce, self.trace);
        if self.checked && work_lane.as_u64().trailing_zeros() < bits {
            return Err(VerifierError::GrindingNonce);
        }
        Ok(())
    }

    /// Authenticate a pruned binary Poseidon2 Merkle multiproof from the back cursor.
    ///
    /// # Errors
    /// Fails on truncation, noncanonical sibling digests, or root mismatch.
    pub fn merkle(
        &mut self,
        root: Digest,
        height: usize,
        queries: &[u64],
        row_words: usize,
        leaf_words: usize,
    ) -> Result<Vec<Vec<K>>, VerifierError> {
        if row_words > leaf_words {
            return Err(VerifierError::WhirShape);
        }
        let mut positions = queries.to_vec();
        positions.sort_unstable();
        positions.dedup();
        let mut leaves = Vec::with_capacity(positions.len());
        let row_bytes = row_words
            .checked_mul(8)
            .ok_or(VerifierError::ProofExhausted)?;
        for position in positions {
            let mut leaf = vec![K::ZERO; leaf_words - row_words];
            let slice = self.back_slice(row_bytes)?;
            for &word in slice.as_chunks::<8>().0 {
                leaf.push(K::from_bytes(word));
            }
            leaves.push((position, leaf));
        }

        let mut nodes: Vec<(u64, Digest)> = leaves
            .iter()
            .map(|(q, leaf)| (*q, hash_leaf(leaf, self.trace)))
            .collect();

        for _ in 0..height {
            let mut next_nodes = Vec::with_capacity(nodes.len());
            let mut i = 0;
            while i < nodes.len() {
                let (index, node) = nodes[i];
                let sibling = if i + 1 < nodes.len() && nodes[i + 1].0 == (index ^ 1) {
                    let s = nodes[i + 1].1;
                    i += 2;
                    s
                } else {
                    i += 1;
                    let raw = self.back_slice(32)?;
                    let mut buf = [0u8; 32];
                    buf.copy_from_slice(raw);
                    decode_digest(&buf).ok_or(VerifierError::NonCanonicalDigest)?
                };
                let (left, right) = if index & 1 == 0 {
                    (node, sibling)
                } else {
                    (sibling, node)
                };
                next_nodes.push((index >> 1, hash_pair(left, right, self.trace)));
            }
            nodes = next_nodes;
        }

        if self.checked && !nodes.iter().all(|&(_, node)| node == root) {
            return Err(VerifierError::MerkleRootMismatch);
        }

        let mut rows = Vec::with_capacity(queries.len());
        for &query in queries {
            let pos = leaves
                .binary_search_by_key(&query, |entry| entry.0)
                .map_err(|_| VerifierError::MerkleRootMismatch)?;
            rows.push(leaves[pos].1.clone());
        }
        Ok(rows)
    }

    /// Read a sumcheck round polynomial `q(X) = c_0 + c_1 X + ...` of `count` coefficients,
    /// recovering the omitted coefficient from `claim`.
    ///
    /// # Errors
    /// Fails on truncation or invalid `count < 2`.
    pub fn sumcheck_round_poly(
        &mut self,
        count: usize,
        claim: E,
        eq_factor: Option<E>,
    ) -> Result<Vec<E>, VerifierError> {
        if count < 2 {
            return Err(VerifierError::WhirShape);
        }
        match eq_factor {
            None => {
                let constant = self.next_scalar()?;
                let tail = self.next_scalars(count - 2)?;
                let mut sum_tail = E::ZERO;
                for &c in &tail {
                    sum_tail = self.trace.add_e(sum_tail, c);
                }
                let c1 = self.trace.add_e(claim, sum_tail);
                let mut poly = Vec::with_capacity(count);
                poly.push(constant);
                poly.push(c1);
                poly.extend_from_slice(&tail);
                Ok(poly)
            }
            Some(r) => {
                let tail = self.next_scalars(count - 1)?;
                let mut sum_tail = E::ZERO;
                for &c in &tail {
                    sum_tail = self.trace.add_e(sum_tail, c);
                }
                let prod = self.trace.mul_e(r, sum_tail);
                let c0 = self.trace.add_e(claim, prod);
                let mut poly = Vec::with_capacity(count);
                poly.push(c0);
                poly.extend_from_slice(&tail);
                Ok(poly)
            }
        }
    }

    /// Finish verification and ensure exact consumption of the proof buffer.
    ///
    /// # Errors
    /// Fails if unread bytes remain between the front and back cursors.
    pub fn finish(self) -> Result<(), VerifierError> {
        if !self.proof.is_empty() {
            return Err(VerifierError::ProofNotConsumed);
        }
        self.trace.stats.proof_bytes = self.initial_len;
        Ok(())
    }
}

/// Evaluate a polynomial `coeffs` (constant first) at `point`, recording ops in `trace`.
pub fn traced_poly_eval(coeffs: &[E], point: E, trace: &mut LeanVmTrace) -> E {
    let mut acc = E::ZERO;
    for &c in coeffs.iter().rev() {
        let p = trace.mul_e(acc, point);
        acc = trace.add_e(p, c);
    }
    acc
}

/// Run a multi-round sumcheck on `transcript`, recording every field op in `trace`.
///
/// # Errors
/// Propagates transcript errors.
pub fn sumcheck(
    transcript: &mut Transcript<'_, '_>,
    mut claim: E,
    count: usize,
    equalities: &[Option<E>],
) -> Result<(Vec<E>, E), VerifierError> {
    let mut point = Vec::with_capacity(equalities.len());
    for &equality in equalities {
        let message = transcript.sumcheck_round_poly(count, claim, equality)?;
        let challenge = transcript.sample();
        point.push(challenge);
        claim = traced_poly_eval(&message, challenge, transcript.trace());
    }
    Ok((point, claim))
}

/// Binary Goldilocks Poseidon2 Merkle tree for Case A proving.
#[derive(Clone, Debug)]
pub struct BinaryPoseidonTree {
    /// Bottom-up levels: `levels[0]` are leaves, `levels[height][0]` is the root.
    levels: Vec<Vec<Digest>>,
}

impl BinaryPoseidonTree {
    /// Build a complete binary Merkle tree over `leaves` (`leaves.len()` must be a power of two).
    ///
    /// # Errors
    /// Fails if `leaves` is empty or not a power of two.
    pub fn build<F>(num_leaves: usize, leaf_fn: F) -> Result<Self, VerifierError>
    where
        F: Fn(usize) -> Vec<K>,
    {
        if !num_leaves.is_power_of_two() {
            return Err(VerifierError::NotPowerOfTwo);
        }
        let mut sink = NoopSink;
        let mut current: Vec<Digest> = (0..num_leaves)
            .map(|i| hash_leaf(&leaf_fn(i), &mut sink))
            .collect();
        let mut levels = Vec::new();
        levels.push(current.clone());
        while current.len() > 1 {
            let next: Vec<Digest> = current
                .as_chunks::<2>()
                .0
                .iter()
                .map(|pair| hash_pair(pair[0], pair[1], &mut sink))
                .collect();
            levels.push(next.clone());
            current = next;
        }
        Ok(Self { levels })
    }

    /// Root digest of the tree.
    #[must_use]
    pub fn root(&self) -> Digest {
        self.levels
            .last()
            .and_then(|top| top.first().copied())
            .unwrap_or([starkryoshka_field::Fp::ZERO; 4])
    }

    /// Tree height (`log2(num_leaves)`).
    #[must_use]
    pub fn height(&self) -> usize {
        self.levels.len().saturating_sub(1)
    }

    /// Emit a pruned back-cursor opening matching [`Transcript::merkle`].
    #[must_use]
    pub fn open<R, F>(&self, positions: &[u64], row_fn: F) -> Vec<u8>
    where
        R: IntoIterator<Item = K>,
        F: Fn(usize) -> R,
    {
        let mut nodes: Vec<usize> = positions
            .iter()
            .filter_map(|&p| usize::try_from(p).ok())
            .collect();
        nodes.sort_unstable();
        nodes.dedup();

        let mut tokens: Vec<Vec<u8>> = nodes
            .iter()
            .map(|&q| row_fn(q).into_iter().flat_map(K::to_bytes).collect())
            .collect();

        for level in 0..self.height() {
            for &i in &nodes {
                if nodes.binary_search(&(i ^ 1)).is_err() {
                    tokens.push(encode_digest(self.levels[level][i ^ 1]).to_vec());
                }
            }
            nodes.dedup_by_key(|i| *i >> 1);
            for i in &mut nodes {
                *i >>= 1;
            }
        }
        tokens.into_iter().rev().flatten().collect()
    }
}

/// Prover-side Case A transcript matching [`Transcript`] byte for byte.
pub struct ProverTranscript {
    sponge: CaseASponge,
    front: Vec<u8>,
    openings: Vec<Vec<u8>>,
}

impl ProverTranscript {
    /// Initialize a Case A prover transcript.
    #[must_use]
    pub fn new(fiat_shamir_iv: Digest, public_input: Digest) -> Self {
        let mut sink = NoopSink;
        Self {
            sponge: CaseASponge::new(fiat_shamir_iv, public_input, &mut sink),
            front: Vec::new(),
            openings: Vec::new(),
        }
    }

    /// Sample one uniform `E` challenge.
    pub fn sample(&mut self) -> E {
        let mut sink = NoopSink;
        self.sponge.sample(&mut sink)
    }

    /// Sample `count` uniform `E` challenges.
    pub fn samples(&mut self, count: usize) -> Vec<E> {
        (0..count).map(|_| self.sample()).collect()
    }

    /// Send and observe a 32-byte canonical Poseidon2 digest.
    pub fn add_digest(&mut self, digest: Digest) {
        let mut sink = NoopSink;
        self.sponge.observe_digest(digest, &mut sink);
        self.front.extend_from_slice(&encode_digest(digest));
    }

    /// Send and observe a 24-byte binary extension scalar `E`.
    pub fn add_scalar(&mut self, value: E) {
        let mut sink = NoopSink;
        self.sponge.observe(value, &mut sink);
        self.front.extend_from_slice(&value.to_bytes());
    }

    /// Send and observe a slice of scalars.
    pub fn add_scalars(&mut self, values: &[E]) {
        for &v in values {
            self.add_scalar(v);
        }
    }

    /// Send a sumcheck round polynomial, omitting the coefficient fixed by the claim.
    pub fn add_round_poly(&mut self, coeffs: &[E], has_eq: bool) {
        let fixed = usize::from(!has_eq);
        for (i, &c) in coeffs.iter().enumerate() {
            if i != fixed {
                self.add_scalar(c);
            }
        }
    }

    /// Append a pruned binary Merkle opening to the back stream.
    pub fn add_merkle_opening(&mut self, opening: Vec<u8>) {
        self.openings.push(opening);
    }

    /// Grind an 8-byte nonce satisfying `bits` low zero bits in Poseidon2 lane 0.
    ///
    /// # Errors
    /// Fails if no nonce is found within `u64::MAX` attempts.
    pub fn grind(&mut self, bits: u32) -> Result<(), VerifierError> {
        if bits == 0 {
            return Ok(());
        }
        let mut sink = NoopSink;
        for nonce in 0..u64::MAX {
            let mut probe = self.sponge.clone();
            let lane = probe.absorb_nonce(nonce, &mut sink);
            if lane.as_u64().trailing_zeros() >= bits {
                self.sponge = probe;
                self.front.extend_from_slice(&nonce.to_le_bytes());
                return Ok(());
            }
        }
        Err(VerifierError::GrindingNonce)
    }

    /// Finalize into the canonical front || reversed-openings proof byte vector.
    #[must_use]
    pub fn into_proof(mut self) -> Vec<u8> {
        for opening in self.openings.into_iter().rev() {
            self.front.extend_from_slice(&opening);
        }
        self.front
    }
}

/// Helper to make `PermSink` usable inside tests without extra imports.
pub fn count_perms<F>(f: F) -> usize
where
    F: FnOnce(&mut dyn PermSink),
{
    let mut trace = LeanVmTrace::counts_only();
    f(&mut trace);
    trace.stats.poseidon2_perms
}
