//! leanEthereum/leanPCS 67e63be3 verifier transcript, MIT OR Apache-2.0.
//! SHAKE hashes trees and seeds. WHIR draws use the upstream Keccak overwrite duplex.
use crate::{Duplex, E, HashSuite, K, LeafOrder, PcsClaim, PcsError, shake320, tables};
use alloc::vec::Vec;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shake256_320;
impl HashSuite for Shake256_320 {
    type Root = [u8; 40];
    type Sponge = Keccak;
    const LOG_INV_RATE: usize = 1;
    const LEAF_ORDER: LeafOrder = LeafOrder::Descending;
    const SCHEDULES: &'static [tables::Schedule; 17] = &tables::SHAKE;
    fn claim_seed(c: &PcsClaim<Self>) -> Result<Keccak, PcsError> {
        let seed = shake320(&c.encode()?);
        Ok(Keccak::seeded(seed))
    }
    fn tagged(tag: u64, header: u64) -> Result<Keccak, PcsError> {
        let mut bytes = [0; 32];
        bytes[..16].copy_from_slice(b"leanpcs/app/v2__");
        bytes[16..24].copy_from_slice(&tag.to_le_bytes());
        bytes[24..].copy_from_slice(&header.to_le_bytes());
        Ok(Keccak::seeded(shake320(&bytes)))
    }
}
impl Keccak {
    fn seeded(seed: [u8; 40]) -> Self {
        let mut state = [0; 25];
        for (lane, w) in state.iter_mut().zip(seed.as_chunks().0) {
            *lane = u64::from_le_bytes(*w);
        }
        tiny_keccak::keccakf(&mut state);
        Keccak {
            state,
            pending: 0,
            ground: None,
        }
    }
}

#[derive(Clone)]
pub struct Keccak {
    state: [u64; 25],
    pending: usize,
    ground: Option<E>,
}
impl Keccak {
    fn duplex(&mut self) {
        self.state[self.pending..16].fill(0);
        tiny_keccak::keccakf(&mut self.state);
        self.pending = 0;
    }
    fn absorb(&mut self, x: E, tag: u64) {
        if self.pending == 16 {
            self.duplex();
        }
        let [a, b, c] = x.limbs();
        self.state[self.pending..][..4].copy_from_slice(&[a, b, c, tag]);
        self.pending += 4;
    }
    fn challenge(&self) -> E {
        let s = &self.state;
        E::new(s[0] ^ s[3], s[1] ^ s[3], s[2])
    }
}
#[cfg(feature = "prover")]
fn permute_pair(states: &mut [[u64; 25]; 2]) {
    if !starkryoshka_prover_isa::keccak_pair(states, &starkryoshka_leanvm_verifier::KECCAK_RC) {
        for state in states {
            tiny_keccak::keccakf(state);
        }
    }
}

// Both leaf rows and parent inputs consist of whole little-endian lanes.
// Absorb directly into the two states, including a separate padding block
// when the last message lane exactly fills SHAKE256's 136-byte rate.
#[cfg(feature = "prover")]
fn hash_four(width: usize, word: impl Fn(usize, usize) -> u64) -> [[u8; 40]; 4] {
    let mut out = [[0; 40]; 4];
    for (pair, digests) in out.as_chunks_mut::<2>().0.iter_mut().enumerate() {
        let mut states = [[0; 25]; 2];
        for start in (0..=width).step_by(17) {
            let take = (width - start).min(17);
            for (i, state) in states.iter_mut().enumerate() {
                for (j, lane) in state[..take].iter_mut().enumerate() {
                    *lane ^= word(2 * pair + i, start + j);
                }
                if take < 17 {
                    state[take] ^= 0x1f;
                    state[16] ^= 1 << 63;
                }
            }
            permute_pair(&mut states);
        }
        for (digest, state) in digests.iter_mut().zip(states) {
            for (chunk, lane) in digest.as_chunks_mut::<8>().0.iter_mut().zip(state) {
                *chunk = lane.to_le_bytes();
            }
        }
    }
    out
}

impl Duplex for Keccak {
    type Root = [u8; 40];
    type Bytes = [u8; 40];
    const ROOT_BYTES: usize = 40;
    const ROOT_PADDING: usize = 8;
    fn encode(root: Self::Root) -> Self::Bytes {
        root
    }
    fn decode(bytes: &[u8]) -> Option<Self::Root> {
        bytes.try_into().ok()
    }
    fn leaf(words: &[K]) -> Self::Root {
        shake320(&words.iter().flat_map(|x| x.to_bytes()).collect::<Vec<_>>())
    }
    fn pair(a: Self::Root, b: Self::Root) -> Self::Root {
        shake320([a, b].as_flattened())
    }
    #[cfg(feature = "prover")]
    fn leaves(rows: &[u64], width: usize) -> [Self::Root; 4] {
        hash_four(width, |i, j| rows[i * width + j])
    }
    #[cfg(feature = "prover")]
    fn pairs(nodes: &[Self::Root]) -> [Self::Root; 4] {
        hash_four(10, |i, j| {
            u64::from_le_bytes(nodes[2 * i + j / 5].as_chunks::<8>().0[j % 5])
        })
    }
    #[cfg(feature = "prover")]
    fn grind(&mut self, mask: u64) -> Option<E> {
        use rayon::prelude::*;
        const WINDOW: u64 = 1 << 14;
        // Prepare the overwrite duplex once. Absorb flushes a full block
        // first, so the nonce can be at any of the four scalar offsets.
        let mut template = self.clone();
        template.absorb(E::ZERO, 4);
        let lane = template.pending - 4;
        template.state[template.pending..16].fill(0);
        for window in 0..=u64::MAX / WINDOW {
            let found = (0..WINDOW / 2).into_par_iter().find_map_first(|i| {
                let base = window * WINDOW + 2 * i;
                let mut states = [template.state; 2];
                states[0][lane] = base;
                states[1][lane] = base + 1;
                permute_pair(&mut states);
                states.iter().position(|s| s[3] & mask == 0).map(|j| base + j as u64)
            });
            if let Some(n) = found {
                let nonce = E::new(n, 0, 0);
                return (self.absorb_nonce(nonce) & mask == 0).then_some(nonce);
            }
        }
        None
    }
    fn observe(&mut self, x: E) {
        self.absorb(x, 1);
    }
    fn observe_root(&mut self, root: Self::Root) {
        let w = |i: usize| u64::from_le_bytes(root.as_chunks().0[i]);
        self.observe(E::new(w(0), w(1), w(2)));
        self.observe(E::new(w(3), w(4), 0));
    }
    fn sample(&mut self) -> E {
        self.ground.take().unwrap_or_else(|| {
            self.duplex();
            self.challenge()
        })
    }
    fn absorb_nonce(&mut self, x: E) -> u64 {
        self.absorb(x, 4);
        self.duplex();
        self.ground = Some(self.challenge());
        self.state[3]
    }
}

#[cfg(all(test, feature = "prover"))]
mod tests {
    use super::*;

    #[test]
    fn paired_hashes_match_scalar_padding() {
        for width in [0, 1, 16, 17, 18, 34, 64, 96] {
            let words: Vec<_> = (0..4 * width)
                .map(|i| (i as u64).wrapping_mul(0x9064_fd31_a85c_0917))
                .collect();
            let leaves = Keccak::leaves(&words, width);
            for (i, &leaf) in leaves.iter().enumerate() {
                let row: Vec<_> = words[i * width..][..width].iter().copied().map(K).collect();
                assert_eq!(leaf, Keccak::leaf(&row));
            }
            let children = [leaves, leaves.map(|d| d.map(|b| b ^ 0x5a))];
            let nodes = children.as_flattened();
            assert_eq!(
                Keccak::pairs(nodes),
                core::array::from_fn(|i| Keccak::pair(nodes[2 * i], nodes[2 * i + 1]))
            );
        }
    }

    #[test]
    fn minimum_nonce_and_squeeze_match_scalar() {
        for pending in 0..=4 {
            let mut start = Keccak::seeded([0x53; 40]);
            for i in 0..pending {
                start.observe(E::new(i, i + 1, 2 * i));
            }
            for mask in [0, 7, 0x7fff] {
                let mut fast = start.clone();
                let winner = fast.grind(mask);
                let mut scalar = start.clone();
                let first = (0..=u64::MAX).map(|i| E::new(i, 0, 0)).find(|&x| {
                    scalar = start.clone();
                    scalar.absorb_nonce(x) & mask == 0
                });
                assert_eq!(winner, first);
                assert_eq!(fast.sample(), scalar.sample());
                assert_eq!(fast.sample(), scalar.sample());
            }
        }
    }
}
