// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {IWrapperVerifier} from "./IWrapperVerifier.sol";
import {STAGE_B_CORE_HASH, stageBCoreReady} from "./generated/tarn/StageBCoreHash.sol";

/// @notice Authenticates the fixed program and forwards the statement to the shared Tarn runtime.
/// @dev Only this facade is a public verifier. The raw core reads the mode from the caller. The core
/// calls satellites at fixed CREATE2 addresses, where a static call succeeds without any code. So the
/// constructor also demands the verified bytes at each of them.
contract StageBTarnWrapperVerifier is IWrapperVerifier {
    error InvalidConfiguration();
    error InvalidProof();

    uint8 public immutable innerMode;
    address public immutable core;

    constructor(uint8 mode, address runtime) {
        if (mode > 1 || !stageBCoreReady(runtime)) revert InvalidConfiguration();
        innerMode = mode;
        core = runtime;
    }

    /// @inheritdoc IWrapperVerifier
    function verify(uint8 zkvmId, bytes32 programVkey, bytes32 publicValuesHash, bytes calldata proof)
        external
        view
        override
        returns (bool)
    {
        if (zkvmId != 0) return false;
        if (core.codehash != STAGE_B_CORE_HASH) revert InvalidConfiguration();
        // verify(bytes) over mode, key, output and the proof, zero padded to a word.
        uint256 len = 96 + proof.length;
        bytes memory packet = abi.encodePacked(
            bytes4(keccak256("verify(bytes)")),
            uint256(32),
            len,
            uint256(innerMode),
            programVkey,
            publicValuesHash,
            proof,
            new bytes((32 - len % 32) % 32)
        );
        (bool success, bytes memory result) = core.staticcall(packet);
        if (!success || result.length != 32 || abi.decode(result, (uint256)) != 1) revert InvalidProof();
        return true;
    }
}
