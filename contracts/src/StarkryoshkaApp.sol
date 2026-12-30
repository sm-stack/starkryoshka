// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.28;

import {IStarkryoshkaVerifier} from "./IStarkryoshkaVerifier.sol";
import {StarkryoshkaPublic} from "./StarkryoshkaPublic.sol";

/// @notice Base for an application pinned to one circuit wrapped with the Keccak-256 public hash.
/// @dev The proof only shows that the circuit accepts the public inputs. The application must build
/// them from its own state where possible, authenticate the rest and prevent replays.
/// Nothing here binds a proof to one deployment. If several instances can share the same pins and
/// state, on one chain or across chains, make `block.chainid` and `address(this)` public inputs.
abstract contract StarkryoshkaApp {
    /// @notice Trusted program chain registry.
    IStarkryoshkaVerifier public immutable verifier;
    /// @notice VM ID of the program chain.
    uint8 public immutable zkvmId;
    /// @notice Index of the program chain within the VM ID.
    uint32 public immutable chainIndex;
    /// @notice Inner program key, `vk` in the fixture metadata. This is not the chain key `v`.
    bytes32 public immutable programVkey;

    /// @dev The verifier address has no code.
    error InvalidVerifier();
    /// @dev The verifier rejected the proof without reverting.
    error ProofRejected();

    constructor(IStarkryoshkaVerifier verifier_, uint8 zkvmId_, uint32 chainIndex_, bytes32 programVkey_) {
        if (address(verifier_).code.length == 0) revert InvalidVerifier();
        verifier = verifier_;
        zkvmId = zkvmId_;
        chainIndex = chainIndex_;
        programVkey = programVkey_;
    }

    /// @dev Revert unless `proof` is valid for the encoded public inputs, see `StarkryoshkaPublic`.
    /// Integer words in `payload` must go through `StarkryoshkaPublic.word64` (little-endian). A raw
    /// `uint64` packs big-endian, unlike the circuit. `bytes32` digests are packed as is.
    function _verifyKeccakPublic(bytes memory payload, bytes calldata proof) internal view {
        _verifyHash(StarkryoshkaPublic.hash(payload), proof);
    }

    /// @dev Revert unless `proof` is valid for the raw public words.
    function _verifyKeccakWords(uint64[] memory words, bytes calldata proof) internal view {
        _verifyHash(StarkryoshkaPublic.hashWords(words), proof);
    }

    function _verifyHash(bytes32 publicValuesHash, bytes calldata proof) private view {
        if (!verifier.verifyFor(zkvmId, chainIndex, programVkey, publicValuesHash, proof)) revert ProofRejected();
    }
}
