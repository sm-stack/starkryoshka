//! Leaf order, rate, work schedule and claim transcript are one protocol choice.
use crate::{Duplex, LeafOrder, PcsClaim, PcsError, tables};
use starkryoshka_leanvm_verifier::sponge::{OuterDigest, Sponge};

#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub enum RateProfile {
    #[default]
    Rate16,
    Rate4,
}

pub trait HashSuite: Sized + Copy + Eq + core::fmt::Debug {
    type Root: Copy + Eq + core::fmt::Debug + Sync + Send;
    type Sponge: Duplex<Root = Self::Root>;
    const LEAF_ORDER: LeafOrder;
    const LOG_INV_RATE: usize;
    const SCHEDULES: &'static [tables::Schedule; 17];
    /// Application-specific duplex, separate from the PCS claim transcript.
    fn tagged(_tag: u64, _header: u64) -> Result<Self::Sponge, PcsError> {
        Err(PcsError::CommittedSize)
    }
    fn claim_seed(claim: &PcsClaim<Self>) -> Result<Self::Sponge, PcsError>;
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Poseidon2<const LIGHT: bool = false>;
pub type Poseidon2Goldilocks = Poseidon2<false>;
pub type Poseidon2Rate4 = Poseidon2<true>;

impl<const LIGHT: bool> Poseidon2<LIGHT> {
    pub const PROFILE: RateProfile = if LIGHT { RateProfile::Rate4 } else { RateProfile::Rate16 };
}
impl<const LIGHT: bool> HashSuite for Poseidon2<LIGHT> {
    type Root = OuterDigest;
    type Sponge = Sponge;
    const LEAF_ORDER: LeafOrder = LeafOrder::Ascending;
    const LOG_INV_RATE: usize = match Self::PROFILE {
        RateProfile::Rate16 => 4,
        RateProfile::Rate4 => 2,
    };
    const SCHEDULES: &'static [tables::Schedule; 17] = if LIGHT { &tables::RATE4 } else { &tables::RATE16 };
    fn tagged(tag: u64, header: u64) -> Result<Sponge, PcsError> {
        Ok(Sponge::tagged(tag, header))
    }
    fn claim_seed(c: &PcsClaim<Self>) -> Result<Sponge, PcsError> {
        Ok(Sponge::claim(c.root, &c.point, c.value, Self::LOG_INV_RATE))
    }
}

/// First rate block of the SHAKE256 sponge with the given delimited suffix.
/// Used also by the app's domain-0x02 chain.
pub fn sponge_block(data: &[u8], suffix: u8) -> [u8; 136] {
    let mut state = [0; 25];
    let (blocks, tail) = data.as_chunks::<136>();
    let mut last = [0; 136];
    last[..tail.len()].copy_from_slice(tail);
    last[tail.len()] = suffix;
    last[135] ^= 128;
    for block in blocks.iter().chain([&last]) {
        for (lane, word) in state.iter_mut().zip(block.as_chunks().0) {
            *lane ^= u64::from_le_bytes(*word);
        }
        tiny_keccak::keccakf(&mut state);
    }
    let mut out = [0; 136];
    for (bytes, lane) in out.as_chunks_mut::<8>().0.iter_mut().zip(state) {
        *bytes = lane.to_le_bytes();
    }
    out
}
pub fn shake320(data: &[u8]) -> [u8; 40] {
    let block = sponge_block(data, 0x1f);
    core::array::from_fn(|i| block[i])
}
