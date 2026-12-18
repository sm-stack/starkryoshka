// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {GkrFixture, VmGkr} from "./GkrParity.t.sol";
import {GkrVerifier as G} from "../src/GkrVerifier.sol";
import {Proth192 as F} from "../src/Proth192.sol";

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
        bytes memory proof = fixture(0, "two");
        for (uint256 i; i < 24; ++i) {
            proof[i] = 0xff;
        }
        VM.expectRevert(F.NonCanonical.selector);
        verifier.verifySumcheck(config(0), 2, 2147450880, proof);
    }
}
