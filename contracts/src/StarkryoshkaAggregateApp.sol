// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.28;

import {AggregatePublic} from "../contracts/src/AggregatePublic.sol";
import {IStarkryoshkaVerifier} from "./IStarkryoshkaVerifier.sol";

/// @notice Base for an application that accepts one aggregate proof for a batch of two statements.
/// @dev An aggregate shows that every leaf has a valid proof under *some* programs. Its circuit does
/// not decide which ones are approved, so this contract keeps the allowlist.
///
/// **Leaf keys are not single-chain keys.** The security bound of the aggregate needs a bridge under
/// `AGG_BRIDGE_N22` below every leaf, and neither the circuit nor the registry checks this. A proof
/// with the weaker `BRIDGE_N22` bridge of a single chain also gives a valid leaf, whose key is the one
/// that `ProgramChainRegistry.keyOf` returns. Never fill the allowlist from `keyOf`. `_allowLeaf`
/// takes the programs instead and requires a shrink program that only verifies `AGG_BRIDGE_N22`.
///
/// **Batches of two only.** Never set `aggregateChainIndex` to the chain of an aggregate of four
/// (`Aggregate4::programs`). Four leaves need more work in most first proofs. The last program of a
/// leaf chain does not show that work, so `_allowLeaf` cannot check it and accepts leaves that leave a
/// batch of four below 129 bits. `_verifyAggregate` therefore reverts for every other batch length, and
/// a contract with the wrong index accepts nothing.
///
/// The application must also rebuild each `publicValuesHash` from its own state and prevent replays.
/// One batch can hold the same leaf twice.
abstract contract StarkryoshkaAggregateApp {
    /// @notice Trusted program chain registry.
    IStarkryoshkaVerifier public immutable verifier;
    /// @notice Index within VM ID 4 of the chain for batches of two (`Aggregate::programs`).
    uint32 public immutable aggregateChainIndex;
    /// @notice Leaves of every accepted batch. The allowlist is sound for this number alone.
    uint256 public constant BATCH_LENGTH = 2;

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
    /// The two known programs cover the N25 and N26 first proofs of VM ID 3. ZisK, SP1 and any other
    /// bridge layout need their own program: override this function to add it for its VM ID, and keep
    /// the programs of `super`. Compute it offline with `shrink_key(AGG_SHRINK_N20, bridge)`, where the
    /// policy of `bridge` is `AGG_BRIDGE_N22`.
    function _qualifiedShrink(uint8 vmId, bytes32 program) internal view virtual returns (bool) {
        return vmId == AggregatePublic.LEAN_VM_ID
            && (program == AggregatePublic.AGG_SHRINK_PROGRAM || program == AggregatePublic.AGG_SHRINK_N26_PROGRAM);
    }

    /// @dev Revert unless the batch has two leaves, each is allowed and `proof` is valid for them in this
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
