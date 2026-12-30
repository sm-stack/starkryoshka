//! Three chain steps after the resolved claim. The SHAKE chain uses domain
//! 0x02 throughout, including the circuit IV. The Poseidon duplex observes
//! the same fields and keeps the public words as graph sources.
use super::{IV_TAG, NAME};
use crate::{E, Error, scalar::Channel, statement::Statement};
use starkryoshka_leanpcs::{Duplex, HashSuite, Poseidon2, element_of_bytes};
use starkryoshka_leanvm_verifier::sponge::{DOMAIN_MEMBERSHIP, Sponge};

pub trait AppSuite: HashSuite {
    type State;
    fn start(index: Self::Root, public: &Statement, words: [E; 5]) -> Self::State;
    fn root(state: &mut Self::State, root: Self::Root) -> E;
    fn pair(state: &mut Self::State, values: [E; 5]) -> [E; 2];
    fn label(index: Self::Root, public: &Statement) -> Vec<u8>;
}
impl<const LIGHT: bool> AppSuite for Poseidon2<LIGHT> {
    type State = Sponge;
    fn label(index: Self::Root, public: &Statement) -> Vec<u8> {
        [NAME, IV_TAG, Sponge::encode(index).as_ref(), &public.resolved_claim()].concat()
    }
    fn start(index: Self::Root, public: &Statement, words: [E; 5]) -> Sponge {
        let mut s = Sponge::tagged(DOMAIN_MEMBERSHIP, Self::LOG_INV_RATE as u64);
        // Fixed lengths make the final zero padding unambiguous.
        let label = Self::label(index, public);
        for part in label[..label.len() - 40].chunks(24) {
            let mut block = [0; 24];
            block[..part.len()].copy_from_slice(part);
            s.observe(element_of_bytes(&block));
        }
        for w in words {
            s.observe(w);
        }
        s
    }
    fn root(s: &mut Sponge, root: Self::Root) -> E {
        s.observe_root(root);
        s.sample()
    }
    fn pair(s: &mut Sponge, values: [E; 5]) -> [E; 2] {
        for x in values {
            s.observe(x);
        }
        [s.sample(), s.sample()]
    }
}

#[cfg(feature = "shake")]
mod shake {
    use super::{AppSuite, E, IV_TAG, NAME, Statement, element_of_bytes};
    use starkryoshka_leanpcs::{Shake256_320, element_bytes, sponge_block};
    fn seed(input: &[u8]) -> [u8; 40] {
        let out = sponge_block(input, 2);
        std::array::from_fn(|i| out[i])
    }
    fn step(state: &mut [u8; 40], msg: &[u8]) -> [E; 2] {
        let block = sponge_block(&[&state[..], msg].concat(), 2);
        state.copy_from_slice(&block[..40]);
        std::array::from_fn(|i| element_of_bytes(&block[16..].as_chunks().0[i]))
    }
    impl AppSuite for Shake256_320 {
        type State = [u8; 40];
        fn label(index: Self::Root, public: &Statement) -> Vec<u8> {
            [NAME, &seed(&[IV_TAG, &index].concat()), &public.resolved_claim()].concat()
        }
        fn start(index: Self::Root, public: &Statement, _: [E; 5]) -> Self::State {
            seed(&Self::label(index, public))
        }
        fn root(s: &mut Self::State, root: Self::Root) -> E {
            step(s, &root)[0]
        }
        fn pair(s: &mut Self::State, values: [E; 5]) -> [E; 2] {
            step(s, values.map(element_bytes).as_flattened())
        }
    }
}

pub(super) struct Stream<'a, H: AppSuite> {
    state: H::State,
    public: [E; 5],
    bytes: &'a [u8],
    roots: Vec<H::Root>,
    revealed: [E; 5],
    count: usize,
}
impl<'a, H: AppSuite> Stream<'a, H> {
    pub fn new(index: H::Root, public: &Statement, bytes: &'a [u8]) -> Self {
        let words = public.words();
        #[cfg(feature = "witness")]
        let words = words.map(starkryoshka_leanpcs::witness::public);
        let words = words.map(E::from);
        Self {
            state: H::start(index, public, words),
            public: words,
            bytes,
            roots: Vec::new(),
            revealed: [E::ZERO; 5],
            count: 0,
        }
    }
    pub fn roots(self) -> Result<[H::Root; 2], Error> {
        self.roots.try_into().map_err(|_| Error::Transcript)
    }
}

fn challenge(x: E) -> E {
    #[cfg(feature = "witness")]
    let x = starkryoshka_leanpcs::witness::challenge(x);
    x
}
impl<H: AppSuite> Channel<E> for Stream<'_, H> {
    fn statement(&mut self) -> [E; 5] {
        self.public
    }
    fn next_root(&mut self) -> Result<[E; 2], Error> {
        let (bytes, tail) = self
            .bytes
            .split_at_checked(H::Sponge::ROOT_BYTES)
            .ok_or(Error::Transcript)?;
        let root = H::Sponge::decode(bytes).ok_or(Error::Transcript)?;
        self.bytes = tail;
        #[cfg(feature = "witness")]
        if let Some(d) = H::Sponge::outer(root) {
            starkryoshka_leanpcs::witness::digest(d);
        }
        self.roots.push(root);
        let mut halves = [0; 48];
        halves[48 - bytes.len()..].copy_from_slice(bytes);
        Ok(std::array::from_fn(|i| element_of_bytes(&halves.as_chunks().0[i])))
    }
    fn sample(&mut self) -> E {
        challenge(H::root(&mut self.state, self.roots[self.roots.len() - 1]))
    }
    fn next(&mut self) -> Result<E, Error> {
        let (bytes, tail) = self.bytes.split_first_chunk().ok_or(Error::Transcript)?;
        self.bytes = tail;
        let x = element_of_bytes(bytes);
        #[cfg(feature = "witness")]
        let x = if H::Sponge::ROOT_BYTES == 32 {
            starkryoshka_leanpcs::witness::scalar(x)
        } else {
            x
        };
        self.revealed[self.count] = x;
        self.count += 1;
        Ok(x)
    }
    fn sample_pair(&mut self) -> [E; 2] {
        H::pair(&mut self.state, self.revealed).map(challenge)
    }
    fn finish(&mut self) -> Result<(), Error> {
        if self.bytes.is_empty() {
            Ok(())
        } else {
            Err(Error::Transcript)
        }
    }
}
