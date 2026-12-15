// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {Phase1BFixture} from "./Phase1BHarness.sol";
import {Proth192 as F} from "../src/Proth192.sol";
import {Transcript as T} from "../src/Transcript.sol";
import {MerkleMultiProof as M} from "../src/MerkleMultiProof.sol";

contract Phase1BParityTest is Phase1BFixture {
    struct FieldVector {
        uint256 a;
        uint256 b;
        uint256 sum;
        uint256 difference;
        uint256 product;
        uint256 negative;
        uint256 inverse;
        uint32 steps;
        uint256 omega;
        uint256 shift;
    }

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
        bytes32 rejected;
        bytes32 accepted;
        uint256 value;
        uint64 nonce;
        bytes32 ground;
        bytes32 finalState;
        uint64[5] indices;
    }

    function testRustFieldVectors() external view {
        FieldVector[5] memory cases = abi.decode(fixture(".field"), (FieldVector[5]));
        uint256[] memory batch = new uint256[](5);
        for (uint256 i; i < 5; ++i) {
            FieldVector memory v = cases[i];
            assert(F.addMod(v.a, v.b) == v.sum);
            assert(F.subMod(v.a, v.b) == v.difference);
            assert(F.mulMod(v.a, v.b) == v.product);
            assert(F.negMod(v.a) == v.negative);
            assert(harness.inverse(v.a) == v.inverse);
            assert(harness.modexp(v.a) == v.inverse);
            assert(harness.decode(abi.encode(v.a), 8) == v.a);
            assert(F.twoAdicRootOfUnity(v.steps) == v.omega);
            assert(F.cosetShiftAfterSquarings(v.steps) == v.shift);
            batch[i] = v.a;
        }
        uint256[] memory inverses = harness.batch(batch);
        for (uint256 i; i < 5; ++i) {
            assert(inverses[i] == cases[i].inverse);
        }
        assert(F.negMod(0) == 0 && F.batchInv(new uint256[](0)).length == 0);
        assert(F.cosetShiftAfterSquarings(type(uint32).max) == cases[4].shift);
    }

    function testFuzzInverse(uint256 value) external view {
        uint256 x = 1 + value % (F.P - 1);
        assert(F.mulMod(x, F.inv(x)) == 1);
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
        assert(T.absorbField(v.message, "f", 1, F.P - 1) == v.field);
        assert(T.absorbDigest(v.field, "root", 2, setup) == v.commitment);
        assert(T.draw(v.commitment, "field", v.round, 0, 0) == v.rejected);
        (bool ok,) = F.sampleFromDigest(v.rejected);
        assert(!ok);
        (bytes32 next, uint256 value) = T.challengeField(v.commitment, "field", v.round);
        assert(next == v.accepted && value == v.value);
        assert(next == T.draw(v.commitment, "field", v.round, 0, 1));
        (ok, value) = F.sampleFromDigest(v.accepted);
        assert(ok && value == v.value);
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
