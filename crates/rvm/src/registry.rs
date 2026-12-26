//! Reference model of the L1 program-chain registry, interface I-5 of
//! `docs/l1-backbone-interface.md`.
//!
//! Every shrink layer replaces the program key of its statement by
//! [`step`]: the digest of the inner program and the inner key, the same as
//! [`crate::recursion::outer_statement`]. The statement that Stage B proves
//! therefore carries, for an inner verification key `vk` and the programs
//! `P_1, ..., P_d` of the layers below the core, innermost first,
//!
//! ```text
//! V = step(P_d, ... step(P_2, step(P_1, vk)))
//! ```
//!
//! The chain of each zkVM is fixed: `[adapter, shrink n20]` for the generic
//! machine, `[dedicated AIR, bridge n24, shrink n20]` for a dedicated
//! relation behind the I-7 bridge. Registering `(zkvm, vk)` computes `V`
//! once; verification looks `V` up.

use starkryoshka_adapter_common::{PublicInputs, ZkVmId};
use starkryoshka_field::Ef;
use starkryoshka_transcript::poseidon2::{Digest, encode};

use crate::proof::public_words;

/// The program key after one layer whose inner program is `program`:
/// `H(program, lanes(vkey))`, lanes reduced modulo `p` as in
/// [`public_words`].
#[must_use]
pub fn step(program: &Digest, vkey: &[u8; 32]) -> [u8; 32] {
    let words = public_words(PublicInputs {
        zkvm_id: ZkVmId::LeanVm,
        program_vkey: *vkey,
        public_values_hash: [0; 32],
    });
    let mut cells = [Ef::ZERO; 8];
    for (cell, &lane) in cells.iter_mut().zip(program.iter().chain(&words[1..5])) {
        *cell = Ef::from_base(lane);
    }
    // Eight cells at index 0 always form a leaf.
    encode(starkryoshka_merkle::quaternary::leaf(0, &cells).unwrap_or_default())
}

/// The program key that Stage B proves for `vkey` behind `programs`,
/// innermost first.
#[must_use]
pub fn chain_vkey(programs: &[Digest], vkey: &[u8; 32]) -> [u8; 32] {
    programs.iter().fold(*vkey, |v, program| step(program, &v))
}

#[cfg(feature = "prover")]
pub use model::{Registry, RegistryError};

#[cfg(feature = "prover")]
mod model {
    use super::chain_vkey;
    use alloc::{collections::BTreeMap, vec::Vec};
    use starkryoshka_adapter_common::{PublicInputs, ZkVmId};
    use starkryoshka_transcript::poseidon2::Digest;

    /// Why a registration was refused.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum RegistryError {
        /// The zkVM has no chain.
        UnknownZkVm,
        /// Another `(zkvm, vk)` already has this chain key.
        Collision,
    }

    /// The registry: an immutable chain per zkVM, and every registered key.
    #[derive(Clone, Debug, Default)]
    pub struct Registry {
        chains: BTreeMap<u8, Vec<Digest>>,
        keys: BTreeMap<[u8; 32], (u8, [u8; 32])>,
    }

    impl Registry {
        /// A registry with these chains, which never change.
        #[must_use]
        pub fn new(chains: impl IntoIterator<Item = (ZkVmId, Vec<Digest>)>) -> Self {
            Self {
                chains: chains.into_iter().map(|(id, c)| (id as u8, c)).collect(),
                keys: BTreeMap::new(),
            }
        }

        /// Register `vkey` for `zkvm` and return its chain key `V`.
        ///
        /// # Errors
        /// Refuses a zkVM without a chain and a key that collides.
        pub fn register(
            &mut self,
            zkvm: ZkVmId,
            vkey: [u8; 32],
        ) -> Result<[u8; 32], RegistryError> {
            let chain = self
                .chains
                .get(&(zkvm as u8))
                .ok_or(RegistryError::UnknownZkVm)?;
            let v = chain_vkey(chain, &vkey);
            match self.keys.get(&v) {
                Some(&entry) if entry != (zkvm as u8, vkey) => Err(RegistryError::Collision),
                _ => {
                    self.keys.insert(v, (zkvm as u8, vkey));
                    Ok(v)
                }
            }
        }

        /// The registered `(zkvm, vk)` behind a statement that Stage B
        /// accepted, if its zkVM matches.
        #[must_use]
        pub fn lookup(&self, statement: &PublicInputs) -> Option<[u8; 32]> {
            let &(zkvm, vkey) = self.keys.get(&statement.program_vkey)?;
            (zkvm == statement.zkvm_id as u8).then_some(vkey)
        }
    }
}
