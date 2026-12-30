//! Reference model of the L1 program-chain registry, interface I-5 of
//! `docs/architecture.md`.
//!
//! Every shrink layer replaces the program key of its statement by
//! [`step`]: the digest of the inner program and the inner key, the same as
//! [`crate::recursion::outer_statement`]. The statement that the L1 verifier proves
//! therefore carries, for an inner verification key `vk` and the programs
//! `P_1, ..., P_d` of the layers below the core, innermost first,
//!
//! ```text
//! V = step(P_d, ... step(P_2, step(P_1, vk)))
//! ```
//!
//! A key's identity is its [`canonical`] form: the encoding of its four
//! words. `step` reads only the words, so keys with the same words have the
//! same `V`, and the registry stores and returns the canonical form.
//!
//! Each zkVM has an append-only list of chains (for example a direct
//! shrink, depth 2, and later an I-7 bridge, depth 3). A chain never
//! changes once added, and a registered key never changes either.
//!
//! Entries are keyed by `(zkvm, V)`, so zkVMs that share a chain cannot
//! lock each other out. Within one zkVM no chain may be a proper suffix of
//! another: if `[P_2, ..., P_d]` and `[P_1, ..., P_d]` were both chains, the
//! key `step(P_1, vk)` behind the first would have the same `V` as `vk`
//! behind the second.

use starkryoshka_field::Fp;
use starkryoshka_merkle::quaternary::LEAF;
use starkryoshka_transcript::poseidon2::{Digest, Poseidon2, encode};

pub use crate::proof::{canonical, lanes};

/// Registered depth-32 Rate16 route under VM ID 3, chain index four.
pub const GKR_KECCAK: &str = "gkr-keccak";

/// Longest chain the registry admits.
pub const MAX_DEPTH: usize = 8;

/// The program key after one layer whose inner program is `program`: the
/// eight-cell Poseidon2 leaf digest of the program's four lanes and the
/// key's four [`lanes`], encoded. It is `merkle::quaternary::leaf(0, ·)` of
/// those cells as extension elements: two blocks of twelve lanes, each cell
/// followed by two zeros, from the capacity [`LEAF`], and the first four
/// lanes of the second block added to the output.
#[must_use]
pub fn step(program: &Digest, vkey: &[u8; 32]) -> [u8; 32] {
    let words = lanes(vkey);
    let cells: [Fp; 8] = core::array::from_fn(|i| if i < 4 { program[i] } else { words[i - 4] });
    let mut s = [Fp::ZERO; 16];
    s[12..].copy_from_slice(&LEAF);
    let mut last = [Fp::ZERO; 4];
    for block in cells.as_chunks::<4>().0 {
        for (j, &cell) in block.iter().enumerate() {
            s[3 * j] = cell;
            s[3 * j + 1] = Fp::ZERO;
            s[3 * j + 2] = Fp::ZERO;
        }
        last.copy_from_slice(&s[..4]);
        Poseidon2::permute(&mut s);
    }
    encode(core::array::from_fn(|i| s[i] + last[i]))
}

/// The program key that the L1 verifier proves for `vkey` behind `programs`,
/// innermost first.
#[must_use]
pub fn chain_vkey(programs: &[Digest], vkey: &[u8; 32]) -> [u8; 32] {
    programs.iter().fold(*vkey, |v, program| step(program, &v))
}

#[cfg(feature = "prover")]
pub use model::{Entry, Registry, RegistryError};

#[cfg(feature = "prover")]
mod model {
    use super::{MAX_DEPTH, canonical, chain_vkey};
    use alloc::{collections::BTreeMap, vec::Vec};
    use starkryoshka_adapter_common::{PublicInputs, ZkVmId};
    use starkryoshka_transcript::poseidon2::Digest;

    /// Why a chain or a key was refused.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum RegistryError {
        /// A chain with no programs or more than [`MAX_DEPTH`].
        ChainLength,
        /// The zkVM already has this chain.
        DuplicateChain,
        /// The chain is a proper suffix of one of the zkVM's chains, or one
        /// of them is a proper suffix of it.
        SuffixChain,
        /// The zkVM has no chain of this index.
        UnknownChain,
        /// This chain key of this zkVM is already registered for another
        /// chain or key (a Poseidon2 collision).
        AlreadyRegistered,
    }

    /// What a chain key stands for.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct Entry {
        /// The zkVM.
        pub zkvm: u8,
        /// The index of the chain in the zkVM's list.
        pub chain: u32,
        /// The canonical verification key.
        pub vkey: [u8; 32],
    }

    /// The registry: an append-only list of chains per zkVM, every
    /// registered chain key by `(zkvm, V)`, and the reverse map
    /// `(zkvm, chain, canonical vk) -> V`.
    #[derive(Clone, Debug, Default)]
    pub struct Registry {
        chains: BTreeMap<u8, Vec<Vec<Digest>>>,
        keys: BTreeMap<(u8, [u8; 32]), Entry>,
        reverse: BTreeMap<(u8, u32, [u8; 32]), [u8; 32]>,
    }

    /// Whether `a` is a proper suffix of `b`.
    fn proper_suffix(a: &[Digest], b: &[Digest]) -> bool {
        a.len() < b.len() && b.ends_with(a)
    }

    impl Registry {
        /// An empty registry.
        #[must_use]
        pub fn new() -> Self {
            Self::default()
        }

        /// Append a chain for `zkvm` (governance only on L1) and return its
        /// index.
        ///
        /// # Errors
        /// Refuses an empty or too long chain, one the zkVM already has, and
        /// one that is a proper suffix of another of its chains or has one
        /// as a proper suffix.
        pub fn add_chain(
            &mut self,
            zkvm: ZkVmId,
            programs: &[Digest],
        ) -> Result<u32, RegistryError> {
            if programs.is_empty() || programs.len() > MAX_DEPTH {
                return Err(RegistryError::ChainLength);
            }
            let list = self.chains.entry(zkvm as u8).or_default();
            if list.iter().any(|c| c == programs) {
                return Err(RegistryError::DuplicateChain);
            }
            if list
                .iter()
                .any(|c| proper_suffix(c, programs) || proper_suffix(programs, c))
            {
                return Err(RegistryError::SuffixChain);
            }
            let index = u32::try_from(list.len()).map_err(|_| RegistryError::ChainLength)?;
            list.push(programs.to_vec());
            Ok(index)
        }

        /// The programs of a chain.
        #[must_use]
        pub fn chain(&self, zkvm: ZkVmId, index: u32) -> Option<&[Digest]> {
            let list = self.chains.get(&(zkvm as u8))?;
            list.get(usize::try_from(index).ok()?).map(Vec::as_slice)
        }

        /// Register `vkey` behind chain `index` of `zkvm` and return its
        /// chain key `V`. Anyone may register. The stored key is canonical,
        /// so registering an alias first changes nothing, and registering
        /// the same entry again returns the same `V`.
        ///
        /// # Errors
        /// Refuses an unknown chain, and a chain key of this zkVM that is
        /// already registered for another chain or key.
        pub fn register(
            &mut self,
            zkvm: ZkVmId,
            index: u32,
            vkey: &[u8; 32],
        ) -> Result<[u8; 32], RegistryError> {
            let programs = self.chain(zkvm, index).ok_or(RegistryError::UnknownChain)?;
            let entry = Entry {
                zkvm: zkvm as u8,
                chain: index,
                vkey: canonical(vkey),
            };
            let v = chain_vkey(programs, &entry.vkey);
            match self.keys.get(&(entry.zkvm, v)) {
                Some(stored) if *stored == entry => return Ok(v),
                Some(_) => return Err(RegistryError::AlreadyRegistered),
                None => {}
            }
            self.keys.insert((entry.zkvm, v), entry);
            self.reverse.insert((entry.zkvm, index, entry.vkey), v);
            Ok(v)
        }

        /// The entry behind a statement that the L1 verifier accepted, if its
        /// program key is registered for its zkVM. The key is read by its
        /// words, as the L1 verifier reads it.
        #[must_use]
        pub fn lookup(&self, statement: &PublicInputs) -> Option<Entry> {
            let key = (statement.zkvm_id as u8, canonical(&statement.program_vkey));
            self.keys.get(&key).copied()
        }

        /// The chain key registered for `vkey` behind chain `index` of
        /// `zkvm`: what a consumer that pins all three gives the L1 verifier.
        #[must_use]
        pub fn key_of(&self, zkvm: ZkVmId, index: u32, vkey: &[u8; 32]) -> Option<[u8; 32]> {
            self.reverse
                .get(&(zkvm as u8, index, canonical(vkey)))
                .copied()
        }
    }
}
