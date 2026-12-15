// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {Phase1BFixture, FrontierData} from "./Phase1BHarness.sol";
import {Proth192 as F} from "../src/Proth192.sol";
import {Transcript as T} from "../src/Transcript.sol";
import {MerkleMultiProof as M} from "../src/MerkleMultiProof.sol";

contract Phase1BNegativeTest is Phase1BFixture {
    function testNonCanonicalAndTruncated() external {
        uint256[4] memory bad = [F.P, F.P + 1, 2 ** 191 - 1, 2 ** 192 - 1];
        for (uint256 i; i < bad.length; ++i) {
            VM.expectRevert(F.NonCanonical.selector);
            harness.decode(abi.encode(bad[i]), 8);
        }
        VM.expectRevert(F.ShortField.selector);
        harness.decode(new bytes(23), 0);
        VM.expectRevert(F.ShortField.selector);
        harness.decode(new bytes(24), type(uint256).max);
    }

    function testZeroInverse() external {
        VM.expectRevert(F.ZeroInverse.selector);
        harness.inverse(0);
        uint256[] memory batch = new uint256[](3);
        batch[0] = 2;
        batch[2] = 3;
        VM.expectRevert(F.ZeroInverse.selector);
        harness.batch(batch);
    }

    function testGrindingAndMode() external {
        // The Rust fixture's nonce gives 0x0030..., exactly ten leading zero bits.
        bytes32 state = 0xcf1f1562ab6a7808d4f5b908cd4b0fb89fbd2966ce41b20631cae7bf5dd0d342;
        assert(harness.grind(state, 7, 10, 391) == 0x003069cbfb1aa6b7c1d64038e559464708ebd4e8fdb65aff02998262eba541fe);
        VM.expectRevert(T.InvalidNonce.selector);
        harness.grind(state, 7, 11, 391);
        VM.expectRevert(T.InvalidDifficulty.selector);
        harness.grind(state, 7, 257, 391);
        VM.expectRevert(T.InvalidMode.selector);
        harness.flow(2, 0, 391);
    }

    function testLeafSiblingRootAndTreeId() external {
        (uint64[] memory indices, bytes[] memory leaves, bytes32[] memory path) = opening(false);
        VM.expectRevert(M.DigestMismatch.selector);
        harness.full(7, 12, root ^ bytes32(uint256(1)), indices, leaves, path);
        VM.expectRevert(M.DigestMismatch.selector);
        harness.full(6, 12, root, indices, leaves, path);
        leaves[0][0] ^= 0x01;
        VM.expectRevert(M.DigestMismatch.selector);
        harness.full(7, 12, root, indices, leaves, path);
        leaves[0][0] ^= 0x01;
        path[0] ^= bytes32(uint256(1));
        VM.expectRevert(M.DigestMismatch.selector);
        harness.full(7, 12, root, indices, leaves, path);
    }

    function testExactConsumption() external {
        (uint64[] memory indices, bytes[] memory leaves, bytes32[] memory path) = opening(false);
        bytes32[] memory longer = new bytes32[](path.length + 1);
        bytes32[] memory shorter = new bytes32[](path.length - 1);
        for (uint256 i; i < path.length; ++i) {
            longer[i] = path[i];
            if (i < shorter.length) shorter[i] = path[i];
        }
        VM.expectRevert(M.TrailingSibling.selector);
        harness.full(7, 12, root, indices, leaves, longer);
        VM.expectRevert(M.MissingSibling.selector);
        harness.full(7, 12, root, indices, leaves, shorter);
        VM.expectRevert(M.TrailingSibling.selector);
        harness.shortened(frontier, pinnedHash, indices, leaves, path);
    }

    function testInvalidIndicesAndLengths() external {
        (uint64[] memory indices, bytes[] memory leaves, bytes32[] memory path) = opening(false);
        VM.expectRevert(M.InvalidOpening.selector);
        harness.full(7, 33, root, indices, leaves, path);
        VM.expectRevert(M.InvalidOpening.selector);
        harness.full(7, 12, root, indices, new bytes[](7), path);
        VM.expectRevert(M.InvalidOpening.selector);
        harness.full(7, 12, root, new uint64[](0), new bytes[](0), path);
        indices[0] = 2;
        VM.expectRevert(M.InvalidIndex.selector);
        harness.full(7, 12, root, indices, leaves, path);
        indices[0] = 1;
        VM.expectRevert(M.InvalidIndex.selector);
        harness.full(7, 12, root, indices, leaves, path);
        indices[0] = 0;
        indices[7] = 4096;
        VM.expectRevert(M.InvalidIndex.selector);
        harness.full(7, 12, root, indices, leaves, path);
    }

    function testFrontierPinAndLength() external {
        (uint64[] memory indices, bytes[] memory leaves, bytes32[] memory path) = opening(true);
        bytes32 wrong = pinnedHash ^ bytes32(uint256(1));
        VM.expectRevert(M.InvalidFrontier.selector);
        harness.pin(frontier, wrong, 1, root);
        VM.expectRevert(M.InvalidFrontier.selector);
        harness.shortened(frontier, wrong, indices, leaves, path);
        VM.expectRevert(M.InvalidFrontier.selector);
        harness.pin(frontier, pinnedHash, 0, root);
        address truncated = address(new FrontierData(new bytes(16383)));
        bytes32 truncatedHash = truncated.codehash;
        VM.expectRevert(M.InvalidFrontier.selector);
        harness.pin(truncated, truncatedHash, 1, root);
    }

    function testFrontierMutation() external {
        (uint64[] memory indices, bytes[] memory leaves, bytes32[] memory path) = opening(true);
        bytes memory payload = fixture(".frontier");
        // Entry zero is touched. Check both the code pin and the digest check independently.
        payload[0] ^= 0x01;
        address bad = address(new FrontierData(payload));
        bytes32 badHash = bad.codehash;
        VM.expectRevert(M.InvalidFrontier.selector);
        harness.shortened(bad, pinnedHash, indices, leaves, path);
        VM.expectRevert(M.DigestMismatch.selector);
        harness.shortened(bad, badHash, indices, leaves, path);
        VM.expectRevert(M.DigestMismatch.selector);
        harness.pin(bad, badHash, 1, root);
    }
}
