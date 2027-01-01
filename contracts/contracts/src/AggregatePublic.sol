// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {Poseidon2Goldilocks as P2} from "./Poseidon2Goldilocks.sol";

/// @title Public values of a flat aggregate
/// @notice Recomputes the `publicValuesHash` of an aggregate from the statements it joins, equal to
/// `aggregate_public_hash` of `core/rvm/src/aggregate.rs`. The L1 statement of every aggregate is
/// `(ZKVM_ID, chain key of AGGREGATE_VKEY, batchHash(leaves))`.
/// @dev Keys and hashes are read as four big-endian 64-bit lanes modulo the Goldilocks prime `p`.
/// Byte strings that are equal modulo `p` therefore commit alike. Never use the raw bytes of a leaf
/// that a caller supplied as an identifier, for instance against replays.
///
/// The hash says which statements a proof covers and not whether they are acceptable. Check every
/// leaf against an allowlist, as `StarkryoshkaAggregateApp` does for batches of two and
/// `StarkryoshkaAggregate4App` for batches of four.
///
/// **The two need separate allowlists.** `batchHash` serves both, but most first proofs below a batch
/// of four need more work than those of a pair, and neither the hash nor the last program of a leaf
/// chain shows it. Take their leaf keys from `leaf_programs4` of `core/rvm/src/aggregate/build.rs`.
library AggregatePublic {
    /// @notice One proved statement of a batch.
    struct Leaf {
        /// VM ID of the statement.
        uint8 vmId;
        /// Chain key of all programs below the aggregate, see `leafChainKey`.
        bytes32 chainKey;
        /// Hash of the public values.
        bytes32 publicValuesHash;
    }

    /// @notice VM ID of an aggregate (`ZkVmId::Aggregate`).
    uint8 internal constant ZKVM_ID = 4;
    /// @notice Inner key of every aggregate (`AGGREGATE_VKEY_V1`). Register this value, not zero.
    bytes32 internal constant AGGREGATE_VKEY = "starkryoshka/rvm/aggregate/v1";
    /// @notice Domain tag of the batch commitment (`AGG_LEAF_V1`).
    uint256 internal constant LEAF_TAG = 0x4147474c00000001;
    /// @notice VM ID of leanVM, leanPCS and gkr-keccak chains (`ZkVmId::LeanVm`).
    uint8 internal constant LEAN_VM_ID = 3;
    /// @notice Last program of a leaf chain of `LEAN_VM_ID` with an N25 first proof.
    /// @dev It verifies one bridge layout, and only under `AGG_BRIDGE_N22`. A bridge under the weaker
    /// `BRIDGE_N22` needs another shrink program, so the last program of a leaf chain tells which of
    /// the two was used. It does not tell which client system the chain wraps, nor how much work the
    /// first proof has, so it does not qualify a leaf for a batch of four. ZisK and SP1 have other bridge
    /// layouts, so neither constant fits them. See `docs/architecture.md`.
    bytes32 internal constant AGG_SHRINK_PROGRAM = 0xeb65bf07d65b217143321c04468e5bce456c91d24bd50751c8d7c337ceaa4d29;
    /// @notice The same for an N26 first proof, whose bridge has a larger layout.
    bytes32 internal constant AGG_SHRINK_N26_PROGRAM =
        0xfa4a4c73615fd8e990a2a902866e012e4c3fd2a6afadb5cbaef45529160d0ded;

    /// @dev The batch is empty or has an odd number of leaves.
    error InvalidBatchLength();
    /// @dev A leaf is itself an aggregate.
    error NestedAggregate();

    /// @notice The nine canonical lanes `V0..V3, vmId, h0..h3` that a leaf adds to the commitment, equal
    /// to `AggregateLeaf::cells`.
    /// @dev The commitment compresses both leaves of a pair at once. There is no digest of one leaf.
    function leafHash(uint8 vmId, bytes32 chainKey, bytes32 publicValuesHash)
        internal
        pure
        returns (uint256[9] memory lanes)
    {
        if (vmId == ZKVM_ID) revert NestedAggregate();
        uint256[4] memory v = P2.lanes(chainKey);
        uint256[4] memory h = P2.lanes(publicValuesHash);
        for (uint256 i; i < 4; ++i) {
            lanes[i] = v[i];
            lanes[5 + i] = h[i];
        }
        lanes[4] = vmId;
    }

    /// @notice Commitment to an ordered batch, the `publicValuesHash` of its aggregate.
    /// @dev Defined for every positive even length. One aggregate program proves batches of two
    /// and another one batches of four. No other length has a proof.
    function batchHash(Leaf[] memory leaves) internal pure returns (bytes32) {
        uint256 count = leaves.length;
        if (count == 0 || count % 2 != 0) revert InvalidBatchLength();
        uint256[4] memory state;
        for (uint256 i; i < count; i += 2) {
            Leaf memory left = leaves[i];
            Leaf memory right = leaves[i + 1];
            state = compress(
                state,
                count,
                leafHash(left.vmId, left.chainKey, left.publicValuesHash),
                leafHash(right.vmId, right.chainKey, right.publicValuesHash)
            );
        }
        return P2.encode(state);
    }

    /// @notice Chain key of `vkey` behind `programs`, innermost first. Equal to
    /// `ProgramChainRegistry.chainVkey`.
    function leafChainKey(bytes32[] memory programs, bytes32 vkey) internal pure returns (bytes32 v) {
        v = vkey;
        for (uint256 i; i < programs.length; ++i) {
            v = P2.step(programs[i], v);
        }
    }

    /// @dev `merkle::quaternary::leaf` of the eight cubic cells `(A0, A1, A2), (A3, tag, count), left,
    /// right`: a sponge that overwrites twelve lanes per block and adds the first four lanes of the
    /// last block to its output.
    function compress(uint256[4] memory a, uint256 count, uint256[9] memory left, uint256[9] memory right)
        private
        pure
        returns (uint256[4] memory digest)
    {
        uint256[16] memory s;
        s[12] = P2.LEAF;
        for (uint256 i; i < 4; ++i) {
            s[i] = a[i];
        }
        s[4] = LEAF_TAG;
        s[5] = count;
        for (uint256 i; i < 6; ++i) {
            s[6 + i] = left[i];
        }
        P2.permute(s);
        for (uint256 i; i < 3; ++i) {
            s[i] = left[6 + i];
        }
        for (uint256 i; i < 9; ++i) {
            s[3 + i] = right[i];
        }
        P2.permute(s);
        for (uint256 i; i < 3; ++i) {
            digest[i] = addmod(s[i], left[6 + i], P2.P);
        }
        digest[3] = addmod(s[3], right[0], P2.P);
    }
}
