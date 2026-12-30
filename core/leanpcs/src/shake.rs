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
