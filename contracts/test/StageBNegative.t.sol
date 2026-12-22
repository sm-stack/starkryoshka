// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {IWrapperVerifier} from "../src/IWrapperVerifier.sol";
import {StageBFixture} from "./StageBE2E.t.sol";

contract StageBNegativeTest is StageBFixture {
    function reject(IWrapperVerifier verifier, bytes32 key, bytes32 output, bytes memory proof) private view {
        try verifier.verify(0, key, output, proof) returns (bool) {
            revert("accepted invalid proof");
        } catch (bytes memory reason) {
            // Require a verifier error, excluding out of gas and Solidity panics.
            assert(reason.length == 4);
        }
    }

    function check(uint8 mode) private {
        IWrapperVerifier verifier = load(mode);
        bytes memory proof = proofFor(mode);
        assert(!verifier.verify(1, KEY, OUTPUT, proof));
        reject(verifier, KEY ^ bytes32(uint256(1)), OUTPUT, proof);
        reject(verifier, KEY, OUTPUT ^ bytes32(uint256(1)), proof);
        reject(verifier, KEY, OUTPUT, proofFor(1 - mode));

        // Root, sextic, column terminal, WHIR sumcheck, nonce, terminal and last sibling.
        // The wiring itself is fixed by the map digest, outside the proof.
        // The terminal precedes the nonce, 15 rows of 32 fields and the final multiproof.
        uint256 lastField = proof.length - (mode == 0 ? uint256(274) : 276) * 32 - 15 * 32 * 24 - 8 - 1;
        uint256[7] memory positions = [uint256(31), 55, 2575, 2599, 2576 + 4 * 48 + 56 + 7, lastField, proof.length - 1];
        for (uint256 i; i < positions.length; ++i) {
            proof[positions[i]] ^= 0x01;
            reject(verifier, KEY, OUTPUT, proof);
            proof[positions[i]] ^= 0x01;
        }
        reject(verifier, KEY, OUTPUT, bytes.concat(proof, hex"00"));
        reject(verifier, KEY, OUTPUT, this.truncate(proof));
        bytes memory code = page.code;
        code[code.length - 1] ^= 0x01;
        VM.etch(page, code);
        reject(verifier, KEY, OUTPUT, proof);
    }

    function truncate(bytes calldata proof) external pure returns (bytes memory) {
        return proof[:proof.length - 1];
    }

    function testRejectNonZk() external {
        check(0);
    }

    function testRejectZk() external {
        check(1);
    }
}
