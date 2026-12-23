// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {Phase1BFixture} from "./Phase1BHarness.sol";
import {Goldilocks3 as F} from "../src/Goldilocks3.sol";
import {Transcript as T} from "../src/Transcript.sol";
import {MerkleMultiProof as M} from "../src/MerkleMultiProof.sol";

contract Phase1BParityTest is Phase1BFixture {
    struct TranscriptVector {
        bytes32 primitive;
        bytes32 publicParams;
        bytes32 publicInit;
        bytes32 privateParams;
        bytes32 privateInit;
        bytes32 message;
        bytes32 field;
        bytes32 commitment;
        uint32 round;
        bytes32 firstDraw;
        bytes32 accepted;
        uint256[3] value;
        uint64 nonce;
        bytes32 ground;
        bytes32 finalState;
        uint64[5] indices;
    }

    function ext(uint256[155] memory w, uint256 at) private pure returns (uint256) {
        return w[at] << 128 | w[at + 1] << 64 | w[at + 2];
    }

    function testRustBaseFieldVectors() external view {
        uint256[155] memory w = abi.decode(fixture(".field"), (uint256[155]));
        uint256[] memory batch = new uint256[](5);
        for (uint256 i; i < 5; ++i) {
            uint256 at = 10 * i;
            uint256 a = w[at];
            uint256 b = w[at + 1];
            assert(F.baseAdd(a, b) == w[at + 2]);
            assert(F.baseSub(a, b) == w[at + 3]);
            assert(F.baseMul(a, b) == w[at + 4]);
            assert(F.baseNeg(a) == w[at + 5]);
            assert(harness.inverse(a) == w[at + 6]);
            assert(harness.modexp(a) == w[at + 6]);
            assert(F.basePow(a, F.P - 2) == w[at + 6]);
            // casting to 'uint64' is safe because a is a canonical base element below 2^64
            // forge-lint: disable-next-line(unsafe-typecast)
            assert(harness.decode(abi.encodePacked(uint64(a)), 0) == a);
            assert(harness.decode(abi.encode(a), 24) == a);
            // forge-lint: disable-next-line(unsafe-typecast)
            uint32 steps = uint32(w[at + 7]);
            assert(F.twoAdicRootOfUnity(steps) == w[at + 8]);
            assert(F.cosetShiftPow2(steps) == w[at + 9]);
            assert(F.basePow(F.COSET_SHIFT, uint256(1) << steps) == w[at + 9]);
            batch[i] = a;
        }
        uint256[] memory inverses = harness.batch(batch);
        for (uint256 i; i < 5; ++i) {
            assert(inverses[i] == w[10 * i + 6]);
        }
        assert(F.baseNeg(0) == 0 && F.baseBatchInv(new uint256[](0)).length == 0);
        assert(F.baseMul(F.twoAdicRootOfUnity(1), F.twoAdicRootOfUnity(1)) == 1);
        assert(F.basePow(F.TWO_ADIC_GENERATOR, 1 << 31) == F.P - 1);
    }

    function testRustExtensionVectors() external view {
        uint256[155] memory w = abi.decode(fixture(".field"), (uint256[155]));
        for (uint256 i; i < 5; ++i) {
            uint256 at = 50 + 21 * i;
            uint256 a = ext(w, at);
            uint256 b = ext(w, at + 3);
            assert(F.add(a, b) == ext(w, at + 6));
            assert(F.sub(a, b) == ext(w, at + 9));
            assert(F.mul(a, b) == ext(w, at + 12));
            assert(F.mul(b, a) == ext(w, at + 12));
            assert(F.neg(a) == ext(w, at + 15));
            assert(harness.extInverse(a) == ext(w, at + 18));
            assert(F.mul(a, ext(w, at + 18)) == F.ONE);
            assert(F.mulAdd(a, b, b, a) == F.double(ext(w, at + 12)));
            assert(F.lerp(a, b, F.ONE) == b && F.lerp(a, b, 0) == a);
            // casting to 'uint192' is safe because a packs three coefficients below 2^64
            // forge-lint: disable-next-line(unsafe-typecast)
            assert(harness.decodeExt(abi.encodePacked(uint192(a)), 0) == a);
            // The base coefficients scale independently.
            assert(F.scale(a, w[at + 3]) == F.mul(a, F.fromBase(w[at + 3])));
            assert(F.mulU(a) == F.mul(a, 1 << 64));
            assert(F.pow(a, 5) == F.mul(F.square(F.square(a)), a));
        }
        // u^3 = u + 1.
        assert(F.mul(F.mul(1 << 64, 1 << 64), 1 << 64) == (1 << 128 | 1 << 64));
    }

    function testFuzzInverse(uint256 value) external view {
        uint256 x = 1 + value % (F.P - 1);
        assert(F.baseMul(x, F.baseInv(x)) == 1);
    }

    function testFuzzExtension(uint64 a0, uint64 a1, uint64 a2, uint64 b0) external view {
        uint256 a = uint256(a0 % F.P) << 128 | uint256(a1 % F.P) << 64 | a2 % F.P;
        uint256 b = uint256(b0 % F.P) << 128 | uint256(a2 % F.P) << 64 | a0 % F.P;
        if (a != 0) assert(F.mul(a, F.inv(a)) == F.ONE);
        assert(F.sub(F.add(a, b), b) == a);
        assert(F.mul(a, F.add(b, F.ONE)) == F.add(F.mul(a, b), a));
    }

    function testRustTranscript() external view {
        TranscriptVector memory v = abi.decode(fixture(".transcript"), (TranscriptVector));
        bytes32 base = bytes32(type(uint256).max / 255);
        bytes32 setup = bytes32(2 * (type(uint256).max / 255));
        bytes memory statement = new bytes(65);
        assert(T.init(0, 0, base, setup, statement) == v.primitive);
        assert(T.paramDigest(base, 0) == v.publicParams && T.paramDigest(base, 1) == v.privateParams);
        assert(T.initWithMode(0, 0, 0, base, setup, statement) == v.publicInit);
        assert(T.initWithMode(0, 0, 1, base, setup, statement) == v.privateInit);
        assert(v.publicInit != v.privateInit);
        assert(T.absorb(v.privateInit, "msg", 0, "phase1b") == v.message);
        assert(T.absorbBase(v.message, "f", 1, F.P - 1) == v.field);
        assert(harness.absorbBase(v.message, F.P - 1) == v.field);
        assert(T.absorbDigest(v.field, "root", 2, setup) == v.commitment);
        assert(T.draw(v.commitment, "field", v.round, 0, 0) == v.firstDraw);
        (bool ok, uint256 value) = F.sampleFromDigest(v.firstDraw);
        uint256 expected = v.value[0] << 128 | v.value[1] << 64 | v.value[2];
        assert(ok && value == expected);
        (bytes32 next, uint256 drawn) = T.challengeField(v.commitment, "field", v.round);
        assert(next == v.accepted && next == v.firstDraw && drawn == expected);
        assert(T.verifyGrinding(next, 7, 8, v.nonce) == v.ground);
        (bytes32 state, uint64[] memory indices) = harness.flow(1, v.round, v.nonce);
        assert(state == v.finalState && indices.length == 5);
        for (uint256 i; i < 5; ++i) {
            assert(indices[i] == v.indices[i]);
        }
    }

    function testZeroWidthAndZeroDifficulty() external pure {
        bytes32 state = T.verifyGrinding(0, 0, 0, 0);
        assert(state != 0);
        (bytes32 next, uint64[] memory indices) = T.challengeIndices(state, "q", 0, 2, 0);
        assert(next != state && indices[0] == 0 && indices[1] == 0);
        (next, indices) = T.challengeIndices(state, "q", 0, 1, 64);
        assert(indices[0] == uint256(next) >> 192);
    }

    function testFullProof() external view {
        (uint64[] memory indices, bytes[] memory leaves, bytes32[] memory path) = opening(false);
        assert(harness.full(7, 12, root, indices, leaves, path));
    }

    function testFrontierRoot() external view {
        assert(frontier.code.length == 16385 && frontier.codehash == pinnedHash);
        assert(harness.pin(frontier, pinnedHash, 1, root));
    }

    function testShortProofCold() external {
        (uint64[] memory indices, bytes[] memory leaves, bytes32[] memory path) = opening(true);
        VM.cool(frontier);
        assert(harness.shortened(frontier, pinnedHash, indices, leaves, path));
    }

    function testSingleton() external pure {
        uint64[] memory indices = new uint64[](1);
        bytes[] memory leaves = new bytes[](1);
        leaves[0] = hex"01";
        assert(M.verifyMultiProof(7, 0, M.hashLeaf(7, 0, leaves[0]), indices, leaves, new bytes32[](0)));
    }
}
