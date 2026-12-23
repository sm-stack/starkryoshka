// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {GkrFixture, VmGkr} from "./GkrParity.t.sol";
import {GkrVerifier as G} from "../src/GkrVerifier.sol";
import {WhirVerifier as W} from "../src/WhirVerifier.sol";
import {Goldilocks3 as F} from "../src/Goldilocks3.sol";

contract GkrNegativeTest is GkrFixture {
    function rejectLookup(uint8 mode, bytes memory proof) private {
        G.Config memory c = config(mode);
        VmGkr(address(VM)).expectRevert();
        verifier.verifyLogUpGkr(c, proof);
    }

    function testLookupMutations() public {
        for (uint8 i; i < 2; ++i) {
            bytes memory proof = fixture(i, "lookup");
            uint256[4] memory positions = [uint256(23), 47, 71, 167 + (i == 0 ? 0 : 24)];
            for (uint256 j; j < positions.length; ++j) {
                proof[positions[j]] ^= 0x01;
                rejectLookup(i, proof);
                proof[positions[j]] ^= 0x01;
            }
            rejectLookup(1 - i, proof);
            rejectLookup(i, bytes.concat(proof, hex"00"));
            for (uint256 j = 24; j < 48; ++j) {
                proof[j] = 0;
            }
            rejectLookup(i, proof);
        }
    }

    function testPrivateLength() public {
        bytes memory proof = fixture(1, "lookup");
        proof[proof.length - 1] ^= 0x01;
        rejectLookup(1, proof);
        proof[proof.length - 1] ^= 0x01;
        assert(proof.length == 12240);
        assembly ("memory-safe") { mstore(proof, sub(mload(proof), 1)) }
        rejectLookup(1, proof);
    }

    function testZeroMutations() public {
        for (uint8 i; i < 2; ++i) {
            G.Config memory c = config(i);
            bytes memory proof = fixture(i, "zero");
            proof[i == 0 ? 23 : 47] ^= 0x01;
            VM.expectRevert(G.Relation.selector);
            verifier.verifyZerocheck(c, 3, terms(), proof);
        }
    }

    function testQuinticMutations() public {
        for (uint8 i; i < 2; ++i) {
            bytes memory proof = fixture(i, "quintic");
            for (uint256 j; j < 6; ++j) {
                uint256 pos = 24 * (j + i) + 23;
                proof[pos] ^= 0x01;
                VM.expectRevert(G.Relation.selector);
                verifier.verifyZerocheck(config(i), 3, quintic(), proof);
                proof[pos] ^= 0x01;
            }
            VM.expectRevert(G.Encoding.selector);
            verifier.verifyZerocheck(config(i), 3, quintic(), bytes.concat(proof, hex"00"));
        }
    }

    function testNonCanonical() public {
        uint256 sum = 2147450880 << 128;
        bytes memory proof = fixture(0, "two");
        // Any single coefficient at or above P rejects, wherever it sits.
        for (uint256 limb; limb < 3; ++limb) {
            bytes memory bad = bytes.concat(proof);
            for (uint256 i = 8 * limb; i < 8 * limb + 8; ++i) {
                bad[i] = 0xff;
            }
            VM.expectRevert(F.NonCanonical.selector);
            verifier.verifySumcheck(config(0), 2, sum, bad);
        }
        // Exactly P in the last terminal coefficient.
        bytes memory edge = bytes.concat(proof);
        uint256 at = edge.length - 8;
        bytes8 modulus = bytes8(uint64(F.P));
        for (uint256 i; i < 8; ++i) {
            edge[at + i] = modulus[i];
        }
        VM.expectRevert(F.NonCanonical.selector);
        verifier.verifySumcheck(config(0), 2, sum, edge);
        VM.expectRevert(F.NonCanonical.selector);
        verifier.verifySumcheck(config(0), 2, 1 << 192, proof);
    }

    function testShapes() public {
        bytes memory proof = fixture(0, "zero");
        G.Term[] memory t = terms();
        VM.expectRevert(G.Shape.selector);
        verifier.verifySumcheck(config(0), 5, 0, fixture(0, "two"));
        VM.expectRevert(G.Shape.selector);
        verifier.verifyZerocheck(config(0), 2, t, proof);
        VM.expectRevert(G.Shape.selector);
        verifier.verifyZerocheck(config(0), 3, new G.Term[](0), proof);
        G.Config memory c = config(0);
        c.n = 21;
        VM.expectRevert(G.Shape.selector);
        verifier.verifyZerocheck(c, 3, t, proof);
        c.n = 16;
        c.mode = 2;
        VM.expectRevert(G.Shape.selector);
        verifier.verifyZerocheck(c, 3, t, proof);
        // A power marker needs a column operand.
        t[0] = G.Term(0, 255, 253, F.ONE);
        VM.expectRevert(G.Shape.selector);
        verifier.verifyZerocheck(config(0), 3, t, proof);
        t[0] = G.Term(0, 0, 1, F.P << 128);
        VM.expectRevert(F.NonCanonical.selector);
        verifier.verifyZerocheck(config(0), 3, t, proof);
        // A seventh power raises the degree to eight, so the longer messages overrun the proof.
        t[0] = G.Term(0, 0, 253, F.ONE);
        VM.expectRevert(F.ShortField.selector);
        verifier.verifyZerocheck(config(0), 3, t, proof);
    }

    function testWrongContextAndMode() public {
        G.Config memory c = config(0);
        c.context = bytes32(uint256(1));
        VM.expectRevert(G.Relation.selector);
        verifier.verifyZerocheck(c, 3, terms(), fixture(0, "zero"));
        VmGkr(address(VM)).expectRevert();
        verifier.verifyZerocheck(config(1), 3, terms(), fixture(0, "zero"));
        VmGkr(address(VM)).expectRevert();
        verifier.verifyZerocheck(config(0), 3, terms(), fixture(1, "zero"));
    }

    function testBatchShape() public {
        G.Reduction[] memory r = new G.Reduction[](1);
        r[0] = verifier.verifyZerocheck(config(1), 3, terms(), fixture(1, "zero"));
        VM.expectRevert(G.Shape.selector);
        verifier.batchReductions(0, r, 0);
        VM.expectRevert(G.Shape.selector);
        verifier.batchReductions(1, r, uint32(1 << 20));
        VM.expectRevert(G.Shape.selector);
        verifier.batchReductions(1, new G.Reduction[](0), 0);
        (, W.LinearClaim memory l) = verifier.batchReductions(1, r, 7);
        assert(l.offset == 7 && l.weights.length == 272);
        // A single reduction keeps unit weight.
        assert(l.value == r[0].maskValue && l.weights[256] == r[0].maskWeights[256] && l.weights[256] != 0);
    }
}
