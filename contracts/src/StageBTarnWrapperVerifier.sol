// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {IWrapperVerifier} from "./IWrapperVerifier.sol";
import {WrapperParams as P} from "./generated/WrapperParams.sol";
import {STAGE_B_CORE_HASH} from "./generated/tarn/StageBCoreHash.sol";

/// @notice Authenticates the fixed program and forwards the statement to the shared Tarn runtime.
/// @dev Only this facade is a public verifier. The raw core accepts its program from the caller.
contract StageBTarnWrapperVerifier is IWrapperVerifier {
    error InvalidConfiguration();
    error InvalidProof();

    uint8 public immutable innerMode;
    bytes32 public immutable mapHash;
    address public immutable core;
    address private immutable page0;
    address private immutable page1;
    address private immutable page2;
    address private immutable page3;
    address private immutable page4;
    address private immutable page5;
    address private immutable page6;
    address private immutable page7;
    address private immutable page8;

    constructor(uint8 mode, address runtime, address[] memory pages) {
        if (mode > 1 || pages.length != (mode == 0 ? 7 : 9) || runtime.codehash != STAGE_B_CORE_HASH) {
            revert InvalidConfiguration();
        }
        innerMode = mode;
        core = runtime;
        mapHash = mode == 0 ? P.B_NONZK : P.B_ZK;
        page0 = pages[0];
        page1 = pages[1];
        page2 = pages[2];
        page3 = pages[3];
        page4 = pages[4];
        page5 = pages[5];
        page6 = pages[6];
        page7 = mode == 0 ? address(0) : pages[7];
        page8 = mode == 0 ? address(0) : pages[8];
        authenticate();
    }

    function authenticate() private view {
        address[9] memory pages = [page0, page1, page2, page3, page4, page5, page6, page7, page8];
        bytes32 digest;
        uint256 n = innerMode == 0 ? 7 : 9;
        for (uint256 i; i < n; ++i) {
            digest = keccak256(abi.encodePacked(digest, pages[i].codehash));
        }
        if (digest != mapHash || core.codehash != STAGE_B_CORE_HASH) revert InvalidConfiguration();
    }

    /// @inheritdoc IWrapperVerifier
    function verify(uint8 zkvmId, bytes32 programVkey, bytes32 publicValuesHash, bytes calldata proof)
        external
        view
        override
        returns (bool)
    {
        if (zkvmId != 0) return false;
        authenticate();
        // Concatenate once. Lean skips the two header words of each FrontierData page.
        uint256 len = 96 + proof.length + (innerMode == 0 ? 165056 : 200736);
        bytes memory header = abi.encodePacked(
            bytes4(keccak256("verify(bytes)")), uint256(32), len, uint256(innerMode), programVkey, publicValuesHash
        );
        bytes memory packet = bytes.concat(
            header,
            proof,
            page0.code,
            page1.code,
            page2.code,
            page3.code,
            page4.code,
            page5.code,
            page6.code,
            innerMode == 0 ? bytes("") : page7.code,
            innerMode == 0 ? bytes("") : page8.code,
            new bytes((32 - len % 32) % 32)
        );
        (bool success, bytes memory result) = core.staticcall(packet);
        if (!success || result.length != 32 || abi.decode(result, (uint256)) != 1) revert InvalidProof();
        return true;
    }
}
