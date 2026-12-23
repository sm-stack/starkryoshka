// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {Phase1BFixture, FrontierData} from "./Phase1BHarness.sol";
import {Goldilocks3 as F} from "../src/Goldilocks3.sol";
import {Transcript as T} from "../src/Transcript.sol";
import {MerkleMultiProof as M} from "../src/MerkleMultiProof.sol";

contract Phase1BNegativeTest is Phase1BFixture {
    function testNonCanonicalAndTruncated() external {
        uint64[4] memory bad = [uint64(F.P), uint64(F.P + 1), type(uint64).max - 1, type(uint64).max];
        for (uint256 i; i < bad.length; ++i) {
            VM.expectRevert(F.NonCanonical.selector);
            harness.decode(abi.encodePacked(bad[i]), 0);
            VM.expectRevert(F.NonCanonical.selector);
            harness.decode(abi.encode(bad[i]), 24);
            // Each coefficient position independently.
            for (uint256 j; j < 3; ++j) {
                uint256 e = uint256(bad[i]) << (128 - 64 * j);
                VM.expectRevert(F.NonCanonical.selector);
                // casting to 'uint192' is safe because e is one coefficient below 2^64 shifted by at most 128
                // forge-lint: disable-next-line(unsafe-typecast)
                harness.decodeExt(abi.encodePacked(uint192(e)), 0);
                VM.expectRevert(F.NonCanonical.selector);
                harness.absorbExt(0, e);
                (bool ok,) = F.sampleFromDigest(bytes32(e << 64));
                assert(!ok);
            }
            VM.expectRevert(F.NonCanonical.selector);
            harness.absorbBase(0, bad[i]);
        }
        // Words above 192 bits are never packed extension elements.
        VM.expectRevert(F.NonCanonical.selector);
        harness.absorbExt(0, 1 << 192);
        VM.expectRevert(F.NonCanonical.selector);
        harness.inverse(F.P);
        VM.expectRevert(F.ShortField.selector);
        harness.decode(new bytes(7), 0);
        VM.expectRevert(F.ShortField.selector);
        harness.decode(new bytes(8), 1);
        VM.expectRevert(F.ShortField.selector);
        harness.decode(new bytes(8), type(uint256).max);
        VM.expectRevert(F.ShortField.selector);
        harness.decodeExt(new bytes(23), 0);
        VM.expectRevert(F.ShortField.selector);
        harness.decodeExt(new bytes(24), type(uint256).max);
        VM.expectRevert(F.InvalidOrder.selector);
        harness.twoAdicRoot(33);
        VM.expectRevert(F.InvalidOrder.selector);
        harness.cosetShift(64);
    }

    function testNoncanonicalSampleRejected() external pure {
        // The trailing eight digest bytes are ignored; any high coefficient at or above P rejects.
        (bool ok, uint256 v) = F.sampleFromDigest(bytes32(uint256(F.P - 1) << 192 | type(uint64).max));
        assert(ok && v == (F.P - 1) << 128);
        (ok,) = F.sampleFromDigest(bytes32(type(uint256).max));
        assert(!ok);
        (ok,) = F.sampleFromDigest(bytes32(uint256(F.P) << 64));
        assert(!ok);
        // Exactly P in the last coefficient is the smallest rejected value there.
        (ok,) = F.sampleFromDigest(bytes32(uint256(F.P) << 64));
        assert(!ok);
        (ok, v) = F.sampleFromDigest(bytes32(uint256(F.P - 1) << 64));
        assert(ok && v == F.P - 1);
    }

    function testZeroInverse() external {
        VM.expectRevert(F.ZeroInverse.selector);
        harness.inverse(0);
        VM.expectRevert(F.ZeroInverse.selector);
        harness.extInverse(0);
        uint256[] memory batch = new uint256[](3);
        batch[0] = 2;
        batch[2] = 3;
        VM.expectRevert(F.ZeroInverse.selector);
        harness.batch(batch);
    }

    function testGrindingAndMode() external {
        uint256[22] memory v = abi.decode(fixture(".transcript"), (uint256[22]));
        bytes32 state = bytes32(v[10]);
        // forge-lint: disable-next-line(unsafe-typecast)
        uint64 nonce = uint64(v[14]);
        bytes32 ground = bytes32(v[15]);
        uint32 zeros;
        while (uint256(ground) >> (255 - zeros) == 0) {
            ++zeros;
        }
        assert(zeros >= 8);
        assert(harness.grind(state, 7, zeros, nonce) == ground);
        VM.expectRevert(T.InvalidNonce.selector);
        harness.grind(state, 7, zeros + 1, nonce);
        VM.expectRevert(T.InvalidNonce.selector);
        harness.grind(state, 6, zeros, nonce);
        VM.expectRevert(T.InvalidDifficulty.selector);
        harness.grind(state, 7, 257, nonce);
        VM.expectRevert(T.InvalidMode.selector);
        harness.flow(2, 0, nonce);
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
