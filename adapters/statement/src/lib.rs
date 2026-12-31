//! Public statement shared by zkVM adapters and the L1 verifier.
#![cfg_attr(not(feature = "std"), no_std)]

/// Stable adapter identifiers for the Solidity ABI.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(u8)]
pub enum ZkVmId {
    /// `ZisK`.
    Zisk = 0,
    /// SP1.
    Sp1 = 1,
    /// Airbender.
    Airbender = 2,
    /// `leanVM` (binary tower `GF(2^64) -> GF(2^192)`, Goldilocks Poseidon2 outer hash).
    LeanVm = 3,
    /// An ordered batch of wrapped statements, see `starkryoshka_rvm::aggregate`.
    /// It is not an adapter: its proof verifies other normalized proofs.
    Aggregate = 4,
}

/// Public inputs bound by the wrapper proof, in transcript order.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PublicInputs {
    /// Inner proof system.
    pub zkvm_id: ZkVmId,
    /// Verification key identifying the guest program.
    pub program_vkey: [u8; 32],
    /// Commitment to the program's public values.
    pub public_values_hash: [u8; 32],
}

#[cfg(test)]
mod tests {
    use super::ZkVmId;

    #[test]
    fn adapter_ids_match_solidity_abi() {
        assert_eq!(ZkVmId::Zisk as u8, 0);
        assert_eq!(ZkVmId::Sp1 as u8, 1);
        assert_eq!(ZkVmId::Airbender as u8, 2);
        assert_eq!(ZkVmId::LeanVm as u8, 3);
        assert_eq!(ZkVmId::Aggregate as u8, 4);
    }
}
