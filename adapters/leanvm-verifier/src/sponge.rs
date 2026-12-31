//! Outer Merkle tree and Fiat-Shamir sponge for leanVM over Goldilocks Poseidon2.
//!
//! This replaces upstream's Keccak in those two places and nowhere else. It follows
//! `patches/leanvm-521e2b2-poseidon2-outer.patch`, except that a digest with a noncanonical lane is an error here.

use crate::count::{Op, add, bump};
use crate::field::{E, K};
use starkryoshka_field::Fp;
use starkryoshka_transcript::poseidon2::{Poseidon2, decode, encode};

const WIDTH: usize = 16;
const RATE: usize = 12;
/// Scalars a permutation absorbs, five lanes each: four of the value and a tag.
const RATE_SCALARS: usize = 2;
const DOMAIN_LEAF: u64 = 0x4c45_414e_0000_0001;
const DOMAIN_NODE: u64 = 0x4c45_414e_0000_0002;
const DOMAIN_SPONGE: u64 = 0x4c45_414e_0000_0003;
const DS_OBSERVE: u64 = 1;
const DS_POW_NONCE: u64 = 4;
const MASK48: u64 = (1 << 48) - 1;
const MASK32: u64 = (1 << 32) - 1;
const MASK16: u64 = (1 << 16) - 1;

/// An outer digest, four canonical lanes.
pub type OuterDigest = [Fp; 4];

/// Four 48-bit lanes that hold 192 bits.
#[must_use]
pub const fn pack(words: [u64; 3]) -> [Fp; 4] {
    let [c0, c1, c2] = words;
    [
        Fp::from_u64(c0 & MASK48),
        Fp::from_u64((c0 >> 48) | ((c1 & MASK32) << 16)),
        Fp::from_u64((c1 >> 32) | ((c2 & MASK16) << 32)),
        Fp::from_u64(c2 >> 16),
    ]
}

/// The digest that 32 bytes encode, `None` if a lane is not canonical.
#[must_use]
pub fn digest(bytes: &[u8; 32]) -> Option<OuterDigest> {
    decode(bytes)
}

/// The words the transcript observes for a digest: those of its encoding.
#[must_use]
pub fn digest_words(digest: OuterDigest) -> [u64; 4] {
    let bytes = encode(digest);
    core::array::from_fn(|i| u64::from_le_bytes(bytes.as_chunks().0[i]))
}

#[cfg(feature = "witness")]
pub(crate) struct Pack(());
#[cfg(feature = "witness")]
fn packed_message(value: E) -> [Fp; 4] {
    crate::witness::packed_message(value, Pack(()))
}
#[cfg(not(feature = "witness"))]
fn packed_message(value: E) -> [Fp; 4] {
    pack(value.limbs())
}

fn feed_forward(state: &[Fp; WIDTH], input: [Fp; 4]) -> OuterDigest {
    core::array::from_fn(|i| state[i] + input[i])
}

/// Merkle pair compression.
#[must_use]
pub fn hash_pair(left: OuterDigest, right: OuterDigest) -> OuterDigest {
    let mut state = [Fp::ZERO; WIDTH];
    state[..4].copy_from_slice(&left);
    state[4..8].copy_from_slice(&right);
    state[RATE] = Fp::from_u64(DOMAIN_NODE);
    bump(Op::Poseidon2Node);
    Poseidon2::permute(&mut state);
    feed_forward(&state, left)
}

/// A leaf of `words`, nine to a permutation. The capacity holds their number.
#[must_use]
pub fn hash_leaf(words: &[K]) -> OuterDigest {
    let mut state = [Fp::ZERO; WIDTH];
    state[RATE] = Fp::from_u64(DOMAIN_LEAF);
    state[RATE + 1] = Fp::from_u64(words.len() as u64);
    let mut input = [Fp::ZERO; 4];
    add(Op::LeafWords, words.len() as u64);
    for block in words.chunks(9) {
        state[..RATE].fill(Fp::ZERO);
        for (lanes, group) in state[..RATE].as_chunks_mut::<4>().0.iter_mut().zip(block.chunks(3)) {
            *lanes = pack(core::array::from_fn(|i| group.get(i).map_or(0, |word| word.limb())));
        }
        input.copy_from_slice(&state[..4]);
        bump(Op::Poseidon2Leaf);
        Poseidon2::permute(&mut state);
    }
    feed_forward(&state, input)
}

/// The duplex sponge, in overwrite mode.
///
/// A challenge takes six lanes, 32 bits of each. A lane of `p - 1` is skipped: the low bits of the others are uniform.
#[derive(Clone, Debug)]
pub struct Sponge {
    state: [Fp; WIDTH],
    pending: [E; RATE_SCALARS],
    n_pending: usize,
    /// Output lanes already used, `RATE` when none is left.
    cursor: usize,
    /// The challenge that a grind's permutation drew.
    ground: Option<E>,
}

impl Sponge {
    /// One permutation of 512 bits, the IV and the public input.
    #[must_use]
    pub fn new(iv: [u64; 4], input: [u64; 4]) -> Self {
        let mut state = [Fp::ZERO; WIDTH];
        state[..4].copy_from_slice(&pack([iv[0], iv[1], iv[2]]));
        state[4..8].copy_from_slice(&pack([iv[3], input[0], input[1]]));
        state[8..12].copy_from_slice(&pack([input[2], input[3], 0]));
        state[RATE] = Fp::from_u64(DOMAIN_SPONGE);
        bump(Op::Poseidon2Sponge);
        #[cfg(feature = "witness")]
        crate::witness::permutation(state, None, None);
        Poseidon2::permute(&mut state);
        Self {
            state,
            pending: [E::ZERO; RATE_SCALARS],
            n_pending: 0,
            cursor: 0,
            ground: None,
        }
    }

    fn duplex(&mut self) {
        self.state[..RATE].fill(Fp::ZERO);
        let waiting = &self.pending[..self.n_pending];
        for (lanes, value) in self.state[..RATE].chunks_mut(5).zip(waiting) {
            lanes[..4].copy_from_slice(&packed_message(*value));
            lanes[4] = Fp::from_u64(DS_OBSERVE);
        }
        bump(Op::Poseidon2Sponge);
        #[cfg(feature = "witness")]
        crate::witness::permutation(self.state, Some(waiting), None);
        Poseidon2::permute(&mut self.state);
        self.n_pending = 0;
        self.cursor = 0;
    }

    /// Absorb a scalar. The outputs drawn so far are the last of their permutation.
    pub fn observe(&mut self, value: E) {
        bump(Op::Observe);
        self.ground = None;
        if self.n_pending == RATE_SCALARS {
            self.duplex();
        }
        self.pending[self.n_pending] = value;
        self.n_pending += 1;
    }

    fn limb(&mut self) -> u64 {
        loop {
            if self.cursor == RATE {
                self.duplex();
            }
            let lane = self.state[self.cursor];
            #[cfg(feature = "witness")]
            crate::witness::draw(self.cursor, lane == Fp::MINUS_ONE);
            self.cursor += 1;
            if lane != Fp::MINUS_ONE {
                return lane.as_u64() & MASK32;
            }
        }
    }

    fn squeeze(&mut self) -> E {
        bump(Op::Squeeze);
        let mut word = || self.limb() | self.limb() << 32;
        E::new(word(), word(), word())
    }

    /// Draw a challenge.
    pub fn sample(&mut self) -> E {
        if let Some(challenge) = self.ground.take() {
            return challenge;
        }
        if self.n_pending > 0 {
            self.duplex();
        }
        self.squeeze()
    }

    /// Absorb a nonce in a block of its own. Returns the lane of the work check, which no challenge uses, and keeps
    /// the next challenge.
    pub fn absorb_nonce(&mut self, nonce: E) -> u64 {
        if self.n_pending > 0 {
            self.duplex();
        }
        self.state[..RATE].fill(Fp::ZERO);
        self.state[..4].copy_from_slice(&packed_message(nonce));
        self.state[4] = Fp::from_u64(DS_POW_NONCE);
        bump(Op::Poseidon2Sponge);
        #[cfg(feature = "witness")]
        crate::witness::permutation(self.state, None, Some(nonce));
        Poseidon2::permute(&mut self.state);
        self.cursor = 1;
        let work = self.state[0].as_u64();
        self.ground = Some(self.squeeze());
        work
    }
}

/// Eight leaves of `width` words. The rate is overwritten in every block, so
/// only the capacity and the final digest leave the permutation.
#[cfg(feature = "witness")]
pub(crate) fn leaves(rows: &[u64], width: usize) -> [OuterDigest; 8] {
    if width == 0 {
        return [hash_leaf(&[]); 8];
    }
    let mut s = [[Fp::ZERO; 8]; WIDTH];
    s[RATE] = [Fp::from_u64(DOMAIN_LEAF); 8];
    s[RATE + 1] = [Fp::from_u64(width as u64); 8];
    let mut start = 0;
    loop {
        let take = (width - start).min(9);
        for (lane, row) in rows.chunks_exact(width).enumerate() {
            let mut block = [0; 9];
            block[..take].copy_from_slice(&row[start..start + take]);
            for (group, &words) in s[..RATE]
                .as_chunks_mut::<4>()
                .0
                .iter_mut()
                .zip(block.as_chunks::<3>().0)
            {
                for (out, word) in group.iter_mut().zip(pack(words)) {
                    out[lane] = word;
                }
            }
        }
        start += take;
        if start == width {
            break;
        }
        let capacity = Poseidon2::permute_x8::<RATE>(&s);
        s[RATE..].copy_from_slice(&capacity);
    }
    let out = Poseidon2::permute_x8::<0>(&s);
    core::array::from_fn(|l| core::array::from_fn(|i| out[i][l] + s[i][l]))
}

/// Eight parents of sixteen adjacent children.
#[cfg(feature = "witness")]
pub(crate) fn pairs(children: &[OuterDigest]) -> [OuterDigest; 8] {
    let mut s = [[Fp::ZERO; 8]; WIDTH];
    for (i, slot) in s[..8].iter_mut().enumerate() {
        *slot = core::array::from_fn(|l| children[2 * l + i / 4][i % 4]);
    }
    s[RATE] = [Fp::from_u64(DOMAIN_NODE); 8];
    let out = Poseidon2::permute_x8::<0>(&s);
    core::array::from_fn(|l| core::array::from_fn(|i| out[i][l] + children[2 * l][i]))
}

#[cfg(feature = "witness")]
impl Sponge {
    /// Search in increasing windows and replay only the minimum on the
    /// transcript so that the cursor and saved squeeze are exact.
    pub fn grind(&mut self, mask: u64) -> Option<E> {
        use rayon::prelude::*;
        const BATCH: u64 = 1 << 14;
        if self.n_pending > 0 {
            self.duplex();
        }
        if let Some(a) = crate::opening::ACCELERATOR.get()
            && let Some(n) = a.grind(core::array::from_fn(|i| self.state[RATE + i]), mask).ok()?
        {
            let nonce = E::new(n, 0, 0);
            return (self.absorb_nonce(nonce) & mask == 0).then_some(nonce);
        }
        let mut template = [[Fp::ZERO; 8]; WIDTH];
        for (slot, &v) in template[RATE..].iter_mut().zip(&self.state[RATE..]) {
            *slot = [v; 8];
        }
        template[4] = [Fp::from_u64(DS_POW_NONCE); 8];
        for window in 0..=u64::MAX / BATCH {
            let found = (0..BATCH / 8).into_par_iter().find_map_first(|i| {
                let mut s = template;
                let base = window * BATCH + 8 * i;
                s[0] = core::array::from_fn(|l| Fp::from_u64((base + l as u64) & MASK48));
                s[1] = [Fp::from_u64(base >> 48); 8];
                Poseidon2::permute_x8::<0>(&s)[0]
                    .iter()
                    .position(|v| v.as_u64() & mask == 0)
                    .map(|l| base + l as u64)
            });
            if let Some(n) = found {
                let nonce = E::new(n, 0, 0);
                return (self.absorb_nonce(nonce) & mask == 0).then_some(nonce);
            }
        }
        None
    }
}

/// Order of the base-field lanes in a leaf's wire image.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LeafOrder {
    Descending,
    Ascending,
}

impl LeafOrder {
    pub fn lane(self, index: usize, width: usize) -> usize {
        match self {
            Self::Ascending => index,
            Self::Descending => width - 1 - index,
        }
    }
}

pub const DOMAIN_LEANPCS_SEED: u64 = 0x4c45_414e_0000_0004;
pub const DOMAIN_MEMBERSHIP: u64 = 0x4c45_414e_0000_0005;

impl Sponge {
    /// Fixed-length application transcripts start with their own capacity tag.
    pub fn tagged(tag: u64, header: u64) -> Self {
        #[cfg(feature = "witness")]
        crate::witness::tagged(tag, header);
        let mut state = [Fp::ZERO; WIDTH];
        state[RATE] = Fp::from_u64(tag);
        state[RATE + 1] = Fp::from_u64(header);
        Self {
            state,
            pending: [E::ZERO; 2],
            n_pending: 0,
            cursor: RATE,
            ground: None,
        }
    }

    /// Bind version, dimensions, rate and the entire claim before any proof messages.
    pub fn claim(root: OuterDigest, point: &[E], value: E, rate: usize) -> Self {
        let mut s = Self::tagged(
            DOMAIN_LEANPCS_SEED,
            1 | ((point.len() as u64) << 8) | ((rate as u64) << 16),
        );
        s.observe_root(root);
        for x in point.iter().chain([&value]) {
            s.observe(*x);
        }
        s
    }
}

/// Hash and transcript operations shared by the two WHIR transports.
pub trait Duplex: Sized + Clone {
    type Root: Copy + Eq + Send + Sync;
    type Bytes: AsRef<[u8]>;
    const ROOT_BYTES: usize;
    const ROOT_PADDING: usize = 0;
    fn encode(root: Self::Root) -> Self::Bytes;
    fn decode(bytes: &[u8]) -> Option<Self::Root>;
    fn outer(_root: Self::Root) -> Option<OuterDigest> {
        None
    }
    fn leaf(words: &[K]) -> Self::Root;
    fn pair(left: Self::Root, right: Self::Root) -> Self::Root;
    fn observe(&mut self, x: E);
    fn observe_root(&mut self, root: Self::Root);
    fn sample(&mut self) -> E;
    fn absorb_nonce(&mut self, x: E) -> u64;
    #[cfg(feature = "witness")]
    fn grind(&mut self, mask: u64) -> Option<E> {
        for i in 0..=u64::MAX {
            let mut trial = self.clone();
            let nonce = E::new(i, 0, 0);
            if trial.absorb_nonce(nonce) & mask == 0 {
                *self = trial;
                return Some(nonce);
            }
        }
        None
    }
    #[cfg(feature = "witness")]
    fn leaves(rows: &[u64], width: usize) -> [Self::Root; 4] {
        core::array::from_fn(|i| {
            Self::leaf(
                &rows[i * width..][..width]
                    .iter()
                    .copied()
                    .map(K)
                    .collect::<alloc::vec::Vec<_>>(),
            )
        })
    }
    #[cfg(feature = "witness")]
    fn pairs(nodes: &[Self::Root]) -> [Self::Root; 4] {
        core::array::from_fn(|i| Self::pair(nodes[2 * i], nodes[2 * i + 1]))
    }
    /// The widest batches of the tree builder, by default two halves.
    #[cfg(feature = "witness")]
    fn leaves_x8(rows: &[u64], width: usize) -> [Self::Root; 8] {
        let half = 4 * width;
        let halves = [
            Self::leaves(&rows[..half], width),
            Self::leaves(&rows[half..2 * half], width),
        ];
        core::array::from_fn(|i| halves[i / 4][i % 4])
    }
    #[cfg(feature = "witness")]
    fn pairs_x8(nodes: &[Self::Root]) -> [Self::Root; 8] {
        let halves = [Self::pairs(&nodes[..8]), Self::pairs(&nodes[8..16])];
        core::array::from_fn(|i| halves[i / 4][i % 4])
    }
}

impl Duplex for Sponge {
    type Root = OuterDigest;
    type Bytes = [u8; 32];
    const ROOT_BYTES: usize = 32;
    fn encode(root: OuterDigest) -> Self::Bytes {
        encode(root)
    }
    fn decode(bytes: &[u8]) -> Option<OuterDigest> {
        digest(bytes.try_into().ok()?)
    }
    fn outer(root: OuterDigest) -> Option<OuterDigest> {
        Some(root)
    }
    fn leaf(words: &[K]) -> OuterDigest {
        hash_leaf(words)
    }
    fn pair(l: OuterDigest, r: OuterDigest) -> OuterDigest {
        hash_pair(l, r)
    }
    fn observe(&mut self, x: E) {
        self.observe(x);
    }
    fn observe_root(&mut self, root: OuterDigest) {
        let [a, b, c, d] = digest_words(root);
        self.observe(E::new(a, b, 0));
        self.observe(E::new(c, d, 0));
    }
    fn sample(&mut self) -> E {
        self.sample()
    }
    fn absorb_nonce(&mut self, x: E) -> u64 {
        self.absorb_nonce(x)
    }
    #[cfg(feature = "witness")]
    fn grind(&mut self, mask: u64) -> Option<E> {
        self.grind(mask)
    }
    #[cfg(feature = "witness")]
    fn leaves_x8(rows: &[u64], width: usize) -> [OuterDigest; 8] {
        leaves(rows, width)
    }
    #[cfg(feature = "witness")]
    fn pairs_x8(nodes: &[OuterDigest]) -> [OuterDigest; 8] {
        pairs(nodes)
    }
}

#[cfg(all(test, feature = "witness"))]
mod tests {
    use super::*;
    use alloc::vec::Vec;

    /// The Poseidon2 hashes under the default batches of eight, with four-way
    /// batches that accept only slices of the exact length.
    #[derive(Clone)]
    struct Strict;
    impl Duplex for Strict {
        type Root = OuterDigest;
        type Bytes = [u8; 32];
        const ROOT_BYTES: usize = 32;
        fn encode(root: OuterDigest) -> [u8; 32] {
            encode(root)
        }
        fn decode(bytes: &[u8]) -> Option<OuterDigest> {
            Sponge::decode(bytes)
        }
        fn leaf(words: &[K]) -> OuterDigest {
            hash_leaf(words)
        }
        fn pair(left: OuterDigest, right: OuterDigest) -> OuterDigest {
            hash_pair(left, right)
        }
        fn observe(&mut self, _: E) {}
        fn observe_root(&mut self, _: OuterDigest) {}
        fn sample(&mut self) -> E {
            E::ZERO
        }
        fn absorb_nonce(&mut self, _: E) -> u64 {
            0
        }
        fn leaves(rows: &[u64], width: usize) -> [OuterDigest; 4] {
            assert_eq!(rows.len(), 4 * width);
            core::array::from_fn(|i| Self::leaf(&words(&rows[i * width..][..width])))
        }
        fn pairs(nodes: &[OuterDigest]) -> [OuterDigest; 4] {
            assert_eq!(nodes.len(), 8);
            core::array::from_fn(|i| Self::pair(nodes[2 * i], nodes[2 * i + 1]))
        }
    }

    fn words(row: &[u64]) -> Vec<K> {
        row.iter().copied().map(K).collect()
    }

    #[test]
    fn batches_of_eight_match_single_hashes() {
        for width in [0, 1, 8, 9, 10, 48, 64, 96] {
            let rows: Vec<_> = (1..=8 * width as u64)
                .map(|i| i.wrapping_mul(0x91b4_fd31_5fac_0913))
                .collect();
            let expected: [_; 8] = core::array::from_fn(|i| hash_leaf(&words(&rows[i * width..][..width])));
            assert_eq!(Sponge::leaves_x8(&rows, width), expected, "width {width}");
            assert_eq!(Strict::leaves_x8(&rows, width), expected, "width {width}");
        }
        let nodes: [OuterDigest; 16] = core::array::from_fn(|i| hash_leaf(&[K(i as u64)]));
        let expected: [_; 8] = core::array::from_fn(|i| hash_pair(nodes[2 * i], nodes[2 * i + 1]));
        assert_eq!(Sponge::pairs_x8(&nodes), expected);
        assert_eq!(Strict::pairs_x8(&nodes), expected);
    }
}
