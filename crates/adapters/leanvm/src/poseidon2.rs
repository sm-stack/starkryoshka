//! Case A Goldilocks Poseidon2 (`t = 16`, `rate = 12`) outer hash and duplex sponge
//! for `leanVM` proofs.
//!
//! Swaps only `leanVM`'s outer Merkle tree and Fiat-Shamir sponge from Keccak-256 to
//! Goldilocks Poseidon2 so Stage A verifies every outer hash natively in Goldilocks.
//!
//! Encoding invariants:
//! - Every 192-bit `E = (c0, c1, c2)` maps bijectively into four 48-bit Goldilocks base
//!   elements (`< 2^48 < p_GL`).
//! - Every challenge squeezes six canonical 32-bit limbs (rejecting `Fp(p_GL - 1)` so
//!   every limb is exact uniform in `0..2^32` because `2^32 | (p_GL - 1)`).
//! - Binary Merkle nodes and leaves use distinct domain-separated capacities with
//!   Davies-Meyer feed-forward on the four digest lanes.

use crate::field::{E, K};
use starkryoshka_field::Fp;
use starkryoshka_transcript::poseidon2::{Poseidon2, RATE};

/// Width of the Goldilocks Poseidon2 permutation (`t = 16`, `rate = 12`, `cap = 4`).
pub const WIDTH: usize = 16;

/// Four-lane Goldilocks Poseidon2 digest (32 canonical big-endian bytes on the wire).
pub type Digest = [Fp; 4];

const MASK48: u64 = (1u64 << 48) - 1;
const MASK32: u64 = (1u64 << 32) - 1;
const MASK16: u64 = (1u64 << 16) - 1;

/// Domain tag for `leanVM` Case A leaf hashing (`"LEAN"` || 1).
pub const DOMAIN_LEAF: u64 = 0x4c45_414e_0000_0001;
/// Domain tag for `leanVM` Case A binary node compression (`"LEAN"` || 2).
pub const DOMAIN_NODE: u64 = 0x4c45_414e_0000_0002;
/// Domain tag for `leanVM` Case A Fiat-Shamir sponge init (`"LEAN"` || 3).
pub const DOMAIN_SPONGE: u64 = 0x4c45_414e_0000_0003;
/// Domain tag for `leanVM` Case A stacked bytecode IV hashing (`"LEAN"` || 4).
pub const DOMAIN_BYTECODE: u64 = 0x4c45_414e_0000_0004;

/// Observation tag matching `leanVM`'s `DS_OBSERVE`.
pub const DS_OBSERVE: u64 = 1;
/// Grinding nonce tag matching `leanVM`'s `DS_POW_NONCE`.
pub const DS_POW_NONCE: u64 = 4;

/// Maximum buffered scalars per overwrite-duplex permutation: two `(48b×4, tag)` tuples
/// occupy 10 of the 12 rate lanes, leaving lanes 10..12 zero.
pub const RATE_SCALARS: usize = 2;

/// Reject `p_GL - 1 = 0xffff_ffff_0000_0000` when extracting exact uniform 32-bit limbs.
const REJECT_LANE: u64 = starkryoshka_field::MODULUS - 1;

/// Recorded width-16 Goldilocks Poseidon2 permutation `(input_state, output_state)`
/// for Stage A arithmetization witnesses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PermRecord {
    /// 16-lane state entering the permutation.
    pub input: [Fp; WIDTH],
    /// 16-lane state leaving the permutation.
    pub output: [Fp; WIDTH],
}

/// Optional observer recording every Poseidon2 permutation performed by the verifier.
pub trait PermSink {
    /// Record one executed width-16 Poseidon2 permutation.
    fn record_perm(&mut self, input: [Fp; WIDTH], output: [Fp; WIDTH]);
}

/// No-op sink for standalone verification without witness recording.
#[derive(Clone, Copy, Debug, Default)]
pub struct NoopSink;

impl PermSink for NoopSink {
    fn record_perm(&mut self, _input: [Fp; WIDTH], _output: [Fp; WIDTH]) {}
}

/// Execute one width-16 Poseidon2 permutation and optionally record it.
pub fn permute_with(state: &mut [Fp; WIDTH], sink: &mut dyn PermSink) {
    let input = *state;
    Poseidon2::permute(state);
    sink.record_perm(input, *state);
}

/// Injectively pack a 192-bit `E` element into four 48-bit Goldilocks base elements.
#[must_use]
pub const fn pack_e(value: E) -> [Fp; 4] {
    let l0 = value.c0 & MASK48;
    let l1 = (value.c0 >> 48) | ((value.c1 & MASK32) << 16);
    let l2 = (value.c1 >> 32) | ((value.c2 & MASK16) << 32);
    let l3 = value.c2 >> 16;
    [
        Fp::from_u64(l0),
        Fp::from_u64(l1),
        Fp::from_u64(l2),
        Fp::from_u64(l3),
    ]
}

/// Inverse of [`pack_e`]; reconstructs `E` from four 48-bit limbs.
#[must_use]
pub const fn unpack_e(limbs: [Fp; 4]) -> E {
    let [a, b, c, d] = [
        limbs[0].as_u64(),
        limbs[1].as_u64(),
        limbs[2].as_u64(),
        limbs[3].as_u64(),
    ];
    let c0 = (a & MASK48) | ((b & MASK16) << 48);
    let c1 = ((b >> 16) & MASK32) | ((c & MASK32) << 32);
    let c2 = ((c >> 32) & MASK16) | ((d & MASK48) << 16);
    E::new(c0, c1, c2)
}

/// Encode a digest into 32 canonical big-endian bytes.
#[must_use]
pub fn encode_digest(digest: Digest) -> [u8; 32] {
    starkryoshka_transcript::poseidon2::encode(digest)
}

/// Decode 32 canonical big-endian bytes into a digest, rejecting noncanonical lanes.
#[must_use]
pub fn decode_digest(bytes: &[u8; 32]) -> Option<Digest> {
    starkryoshka_transcript::poseidon2::decode(bytes)
}

/// Domain-separated Goldilocks Poseidon2 sponge hash over arbitrary bytes (6 bytes = 48 bits/lane).
#[must_use]
pub fn hash_bytes_domain(domain: u64, data: &[u8], sink: &mut dyn PermSink) -> Digest {
    let mut state = [Fp::ZERO; WIDTH];
    state[RATE] = Fp::from_u64(DOMAIN_BYTECODE);
    state[RATE + 1] = Fp::from_u64(domain);
    state[RATE + 2] = Fp::from_u64(data.len() as u64);

    let mut lane = 0usize;
    for chunk in data.chunks(6) {
        let mut v = 0u64;
        for (i, &b) in chunk.iter().enumerate() {
            v |= u64::from(b) << (8 * i);
        }
        state[lane] = Fp::from_u64(v);
        lane += 1;
        if lane == RATE {
            permute_with(&mut state, sink);
            lane = 0;
        }
    }
    if lane > 0 || data.is_empty() {
        for slot in &mut state[lane..RATE] {
            *slot = Fp::ZERO;
        }
        permute_with(&mut state, sink);
    }
    [state[0], state[1], state[2], state[3]]
}

/// Convert a digest into two 128-bit `E` halves (matching `leanVM`'s `Digest::halves`).
#[must_use]
pub const fn digest_halves(digest: Digest) -> (E, E) {
    (
        E::new(digest[0].as_u64(), digest[1].as_u64(), 0),
        E::new(digest[2].as_u64(), digest[3].as_u64(), 0),
    )
}

/// Compress two child digests into one parent digest using Poseidon2 + Davies-Meyer.
pub fn hash_pair(left: Digest, right: Digest, sink: &mut dyn PermSink) -> Digest {
    let mut state = [Fp::ZERO; WIDTH];
    state[..4].copy_from_slice(&left);
    state[4..8].copy_from_slice(&right);
    state[12] = Fp::from_u64(DOMAIN_NODE);
    let feed = [state[0], state[1], state[2], state[3]];
    permute_with(&mut state, sink);
    [
        state[0] + feed[0],
        state[1] + feed[1],
        state[2] + feed[2],
        state[3] + feed[3],
    ]
}

/// Hash a leaf slice of `K` words into a digest via overwrite-duplex Poseidon2.
///
/// Packs 9 `u64` words (576 bits) injectively into 12 48-bit Goldilocks rate lanes per
/// block, binding `words.len()` in capacity lane 13, with Davies-Meyer on the final block.
pub fn hash_leaf(words: &[K], sink: &mut dyn PermSink) -> Digest {
    let mut state = [Fp::ZERO; WIDTH];
    state[12] = Fp::from_u64(DOMAIN_LEAF);
    state[13] = Fp::from_u64(words.len() as u64);

    if words.is_empty() {
        permute_with(&mut state, sink);
        return [state[0], state[1], state[2], state[3]];
    }

    let mut feed = [Fp::ZERO; 4];
    for chunk in words.chunks(9) {
        state[..RATE].fill(Fp::ZERO);
        for (group, dst) in chunk.chunks(3).zip(state[..RATE].as_chunks_mut::<4>().0) {
            let w0 = group[0].0;
            let w1 = group.get(1).map_or(0, |w| w.0);
            let w2 = group.get(2).map_or(0, |w| w.0);
            dst.copy_from_slice(&pack_e(E::new(w0, w1, w2)));
        }
        feed = [state[0], state[1], state[2], state[3]];
        permute_with(&mut state, sink);
    }
    [
        state[0] + feed[0],
        state[1] + feed[1],
        state[2] + feed[2],
        state[3] + feed[3],
    ]
}

/// Overwrite-duplex Fiat-Shamir sponge over Goldilocks Poseidon2 (`t = 16`, `rate = 12`).
#[derive(Clone, Debug)]
pub struct CaseASponge {
    state: [Fp; WIDTH],
    pending: [(E, u64); RATE_SCALARS],
    n_pending: usize,
    squeeze_pos: usize,
    squeezed_valid: bool,
}

impl CaseASponge {
    /// Seed from a program IV digest and a public-input digest.
    pub fn new(fiat_shamir_iv: Digest, public_input: Digest, sink: &mut dyn PermSink) -> Self {
        let mut state = [Fp::ZERO; WIDTH];
        state[..4].copy_from_slice(&fiat_shamir_iv);
        state[4..8].copy_from_slice(&public_input);
        state[12] = Fp::from_u64(DOMAIN_SPONGE);
        permute_with(&mut state, sink);
        Self {
            state,
            pending: [(E::ZERO, 0); RATE_SCALARS],
            n_pending: 0,
            squeeze_pos: 0,
            squeezed_valid: true,
        }
    }

    fn duplex(&mut self, sink: &mut dyn PermSink) {
        self.state[..RATE].fill(Fp::ZERO);
        for (i, &(value, tag)) in self.pending[..self.n_pending].iter().enumerate() {
            let base = 5 * i;
            self.state[base..base + 4].copy_from_slice(&pack_e(value));
            self.state[base + 4] = Fp::from_u64(tag);
        }
        permute_with(&mut self.state, sink);
        self.n_pending = 0;
        self.squeeze_pos = 0;
        self.squeezed_valid = true;
    }

    /// Observe a binary extension element `E`.
    pub fn observe(&mut self, value: E, sink: &mut dyn PermSink) {
        self.squeezed_valid = false;
        if self.n_pending == RATE_SCALARS {
            self.duplex(sink);
        }
        self.pending[self.n_pending] = (value, DS_OBSERVE);
        self.n_pending += 1;
    }

    /// Observe a 4-lane Goldilocks digest as its two 128-bit `E` halves.
    pub fn observe_digest(&mut self, digest: Digest, sink: &mut dyn PermSink) {
        let (low, high) = digest_halves(digest);
        self.observe(low, sink);
        self.observe(high, sink);
    }

    /// Squeeze one exact uniform 32-bit limb, rejecting `p_GL - 1`.
    fn next_u32(&mut self, sink: &mut dyn PermSink) -> u32 {
        loop {
            if !self.squeezed_valid || self.squeeze_pos >= RATE {
                self.duplex(sink);
            }
            let lane = self.state[self.squeeze_pos].as_u64();
            self.squeeze_pos += 1;
            if lane != REJECT_LANE {
                #[allow(clippy::cast_possible_truncation)]
                return lane as u32;
            }
        }
    }

    /// Sample one exact uniform `E` element (six 32-bit limbs).
    pub fn sample(&mut self, sink: &mut dyn PermSink) -> E {
        if self.n_pending > 0 || !self.squeezed_valid {
            self.duplex(sink);
        }
        let w0 = u64::from(self.next_u32(sink));
        let w1 = u64::from(self.next_u32(sink));
        let w2 = u64::from(self.next_u32(sink));
        let w3 = u64::from(self.next_u32(sink));
        let w4 = u64::from(self.next_u32(sink));
        let w5 = u64::from(self.next_u32(sink));
        E::new(w0 | (w1 << 32), w2 | (w3 << 32), w4 | (w5 << 32))
    }

    /// Absorb a grinding nonce in its own tagged block and return lane 0 for low-bit work check.
    ///
    /// Advances `squeeze_pos = 1` so subsequent challenges do not reuse the work lane.
    pub fn absorb_nonce(&mut self, nonce: u64, sink: &mut dyn PermSink) -> Fp {
        if self.n_pending > 0 {
            self.duplex(sink);
        }
        self.state[..RATE].fill(Fp::ZERO);
        self.state[0] = Fp::from_u64(nonce & MASK32);
        self.state[1] = Fp::from_u64(nonce >> 32);
        self.state[2] = Fp::from_u64(DS_POW_NONCE);
        permute_with(&mut self.state, sink);
        self.n_pending = 0;
        self.squeeze_pos = 1;
        self.squeezed_valid = true;
        self.state[0]
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pack_e_is_bijective_on_arbitrary_192_bits() {
        for sample in [
            E::ZERO,
            E::ONE,
            E::new(u64::MAX, u64::MAX, u64::MAX),
            E::new(
                0x950e_87d7_f560_6615,
                0x2c61_275c_9e6b_6cf8,
                0x1f00_bca0_042d_b923,
            ),
        ] {
            let limbs = pack_e(sample);
            for limb in limbs {
                assert!(limb.as_u64() < (1u64 << 48));
            }
            assert_eq!(unpack_e(limbs), sample);
        }
    }

    #[test]
    fn leaf_and_node_domain_separation() {
        let mut sink = NoopSink;
        let a = hash_leaf(&[K(1), K(2), K(3)], &mut sink);
        let b = hash_leaf(&[K(1), K(2), K(3), K(0)], &mut sink);
        assert_ne!(a, b);
        let p0 = hash_pair(a, b, &mut sink);
        let p1 = hash_pair(b, a, &mut sink);
        assert_ne!(p0, p1);
        assert_eq!(decode_digest(&encode_digest(p0)), Some(p0));
    }
}
