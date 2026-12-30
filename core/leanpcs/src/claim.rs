//! Claim elements are big-endian. Proof scalars and leaf words remain little-endian.
use crate::{Duplex, E, HashSuite, PcsError};
use alloc::{vec, vec::Vec};

pub const VERSION: u8 = 1;
pub const MIN_VARIABLES: usize = 16;
pub const MAX_VARIABLES: usize = 32;

pub fn element_bytes(x: E) -> [u8; 24] {
    let mut bytes = x.to_bytes();
    bytes.reverse();
    bytes
}
pub fn element_of_bytes(bytes: &[u8; 24]) -> E {
    let words = bytes.as_chunks::<8>().0;
    let word = |i: usize| u64::from_be_bytes(words[i]);
    E::new(word(2), word(1), word(0))
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PcsClaim<H: HashSuite> {
    pub root: H::Root,
    pub point: Vec<E>,
    pub value: E,
}
impl<H: HashSuite> PcsClaim<H> {
    pub fn n(&self) -> usize {
        self.point.len()
    }
    pub fn encode(&self) -> Result<Vec<u8>, PcsError> {
        if !(MIN_VARIABLES..=MAX_VARIABLES).contains(&self.n()) {
            return Err(PcsError::CommittedSize);
        }
        let mut data = vec![VERSION, u8::try_from(self.n()).map_err(|_| PcsError::CommittedSize)?];
        data.extend(H::Sponge::encode(self.root).as_ref());
        data.extend(self.point.iter().chain([&self.value]).flat_map(|&x| element_bytes(x)));
        Ok(data)
    }
    pub fn decode(bytes: &[u8]) -> Result<Self, PcsError> {
        let (&[version, n], rest) = bytes.split_first_chunk().ok_or(PcsError::LengthMismatch)?;
        let n = usize::from(n);
        if version != VERSION || !(MIN_VARIABLES..=MAX_VARIABLES).contains(&n) {
            return Err(PcsError::CommittedSize);
        }
        let (root, rest) = rest
            .split_at_checked(H::Sponge::ROOT_BYTES)
            .ok_or(PcsError::LengthMismatch)?;
        if rest.len() != 24 * (n + 1) {
            return Err(PcsError::LengthMismatch);
        }
        let root = H::Sponge::decode(root).ok_or(PcsError::DigestEncoding)?;
        let elements = rest.as_chunks().0;
        Ok(Self {
            root,
            point: elements[..n].iter().map(element_of_bytes).collect(),
            value: element_of_bytes(&elements[n]),
        })
    }
}
