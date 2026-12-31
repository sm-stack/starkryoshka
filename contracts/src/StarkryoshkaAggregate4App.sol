// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.28;

import {AggregatePublic} from "../contracts/src/AggregatePublic.sol";
import {IStarkryoshkaVerifier} from "./IStarkryoshkaVerifier.sol";

/// @notice Base for an application that accepts one aggregate proof for a batch of four statements.
/// @dev The counterpart of `StarkryoshkaAggregateApp` for `Aggregate4`. The aggregate shows that every
/// leaf has a valid proof under *some* programs, and this contract keeps the allowlist of approved ones.
///
/// **The contract cannot check a leaf completely. Derive its programs offline.** Four leaves share the
/// error budget of two. For leanVM, ZisK and leanPCS Rate16 the 16 bits of work per round of a single
/// chain are enough, so one leaf serves pairs and batches of four. gkr-keccak, SP1 and leanPCS Rate4 need
/// `MoreWork`: 18 bits at N25 and 22 bits at N26. That work is part of the inner key, of the first program
/// and of the bridge program. **The last program does not show it.** A gkr-keccak chain with 16 bits ends
/// in the same `AGG_SHRINK_PROGRAM` or `AGG_SHRINK_N26_PROGRAM`, so `_allowLeaf` would accept it, and
/// four such leaves have less than 129 bits.
///
/// **leanPCS is admitted for the wrapper alone:** once the error of its client is included, four leanPCS
/// leaves have less than 129 bits, see `docs/security.md#four-children`.
///
/// Whoever approves a leaf must therefore compute both arguments of `_allowLeaf` from the client key:
/// `programs` with `starkryoshka_rvm::aggregate::leaf_programs4(air, key)` and `vkey` with `key.vk(air)`.
/// `leaf_programs4` refuses every first proof that `Aggregate4::admits` refuses, and compiles the bridge
/// under `AGG_BRIDGE_N22`. A response of a prover, `ProgramChainRegistry.keyOf` and the allowlist of a
/// `StarkryoshkaAggregateApp` are no substitute.
///
/// **Never share an allowlist with batches of two.** Both lists can hold the same leaf, but its approval
/// for a pair shows nothing here, since some leaves that are sound in a pair are too weak for a batch of
/// four. Approve every leaf independently with `leaf_programs4`. `leafAllowed` belongs to this contract
/// alone, and `_verifyAggregate` reverts for every other batch length.
///
/// The check of the last program in `_allowLeaf` is defense in depth. It refuses single chains, whose
/// bridge has the weaker policy `BRIDGE_N22`, and programs of another VM ID.
///
/// The application must also rebuild each `publicValuesHash` from its own state and prevent replays.
/// One batch can hold the same leaf more than once.
abstract contract StarkryoshkaAggregate4App {
    /// @notice Trusted program chain registry.
    IStarkryoshkaVerifier public immutable verifier;
    /// @notice Index within VM ID 4 of the chain for batches of four (`Aggregate4::programs`).
    uint32 public immutable aggregateChainIndex;
    /// @notice Leaves of every accepted batch. The allowlist is meant for this number alone.
    uint256 public constant BATCH_LENGTH = 4;

    /// @notice Whether a batch may hold leaves of this VM ID and canonical chain key.
    mapping(uint8 vmId => mapping(bytes32 chainKey => bool)) public leafAllowed;

    event LeafAllowed(uint8 indexed vmId, bytes32 indexed chainKey);
    event LeafRevoked(uint8 indexed vmId, bytes32 indexed chainKey);

    /// @dev The verifier address has no code.
    error InvalidVerifier();
    /// @dev The verifier rejected the proof without reverting.
    error ProofRejected();
    /// @dev The last program is not known to verify an `AGG_BRIDGE_N22` bridge of this VM ID.
    error BridgeNotQualified();
    /// @dev The VM ID and chain key of a leaf are not on the allowlist.
    error LeafNotAllowed();
    /// @dev The batch does not have `BATCH_LENGTH` leaves.
    error UnsupportedBatchLength();

    constructor(IStarkryoshkaVerifier verifier_, uint32 aggregateChainIndex_) {
        if (address(verifier_).code.length == 0) revert InvalidVerifier();
        verifier = verifier_;
        aggregateChainIndex = aggregateChainIndex_;
    }

    /// @dev Allow leaves of `vkey` behind `programs`, innermost first, and return their chain key.
    /// Only the authority that approves programs may reach this function.
    ///
    /// **`programs` must be the result of `leaf_programs4(air, key)` and `vkey` that of `key.vk(air)`.**
    /// This function cannot tell whether the first proof has the work that a batch of four requires.
    function _allowLeaf(uint8 vmId, bytes32[] memory programs, bytes32 vkey) internal returns (bytes32 chainKey) {
        if (vmId == AggregatePublic.ZKVM_ID) revert AggregatePublic.NestedAggregate();
        if (programs.length < 2 || !_qualifiedShrink(vmId, programs[programs.length - 1])) {
            revert BridgeNotQualified();
        }
        chainKey = AggregatePublic.leafChainKey(programs, vkey);
        leafAllowed[vmId][chainKey] = true;
        emit LeafAllowed(vmId, chainKey);
    }

    /// @dev Stop accepting leaves of this VM ID and key. Reverts unless exactly this canonical key is
    /// allowed, so that a wrong ID or another encoding of the key does not pass for a revocation.
    function _revokeLeaf(uint8 vmId, bytes32 chainKey) internal {
        if (!leafAllowed[vmId][chainKey]) revert LeafNotAllowed();
        leafAllowed[vmId][chainKey] = false;
        emit LeafRevoked(vmId, chainKey);
    }

    /// @dev Whether `program` is a shrink program that verifies only `AGG_BRIDGE_N22` bridges of `vmId`.
    /// This says nothing about the first proof below the bridge. The two known programs cover the N25 and
    /// N26 first proofs of VM ID 3. ZisK, SP1 and any other bridge layout need their own program: override
    /// this function to add the last program of `leaf_programs4` for its VM ID, and keep the programs of
    /// `super`.
    function _qualifiedShrink(uint8 vmId, bytes32 program) internal view virtual returns (bool) {
        return vmId == AggregatePublic.LEAN_VM_ID
            && (program == AggregatePublic.AGG_SHRINK_PROGRAM || program == AggregatePublic.AGG_SHRINK_N26_PROGRAM);
    }

    /// @dev Revert unless the batch has four leaves, each is allowed and `proof` is valid for them in this
    /// order. Allowed keys are canonical, so other encodings of a key are rejected as well.
    function _verifyAggregate(AggregatePublic.Leaf[] memory leaves, bytes calldata proof) internal view {
        if (leaves.length != BATCH_LENGTH) revert UnsupportedBatchLength();
        bytes32 batch = AggregatePublic.batchHash(leaves);
        for (uint256 i; i < leaves.length; ++i) {
            if (!leafAllowed[leaves[i].vmId][leaves[i].chainKey]) revert LeafNotAllowed();
        }
        if (!verifier.verifyFor(
                AggregatePublic.ZKVM_ID, aggregateChainIndex, AggregatePublic.AGGREGATE_VKEY, batch, proof
            )) {
            revert ProofRejected();
        }
    }
}
