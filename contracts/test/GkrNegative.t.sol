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
            uint256 start = i == 0 ? 0 : 32;
            uint256[4] memory positions = [start + 23, start + 47, start + 71, start + 144 + (i == 0 ? 0 : 24) + 23];
            for (uint256 j; j < positions.length; ++j) {
                proof[positions[j]] ^= 0x01;
                rejectLookup(i, proof);
                proof[positions[j]] ^= 0x01;
            }
            rejectLookup(1 - i, proof);
            rejectLookup(i, bytes.concat(proof, hex"00"));
            for (uint256 j = start + 24; j < start + 48; ++j) {
                proof[j] = 0;
            }
            rejectLookup(i, proof);
        }
    }

    function testMaskOpeningRequired() public {
        bytes memory proof = fixture(1, "lookup");
        proof[proof.length - 1] ^= 0x01;
        rejectLookup(1, proof);
        // Remove the entire mask PCS while retaining the full masked PIOP.
        assembly ("memory-safe") { mstore(proof, 12272) }
        rejectLookup(1, proof);
    }

    function testZeroMutations() public {
        for (uint8 i; i < 2; ++i) {
            G.Config memory c = config(i);
            bytes memory proof = fixture(i, "zero");
            proof[i == 0 ? 23 : 79] ^= 0x01;
            VM.expectRevert(G.Relation.selector);
            verifier.verifyZerocheck(c, 3, terms(), proof);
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
