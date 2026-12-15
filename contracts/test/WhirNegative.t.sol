// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {N16WhirVerifier} from "../src/N16WhirVerifier.sol";
import {Proth192 as F} from "../src/Proth192.sol";
import {WhirVerifier as W} from "../src/WhirVerifier.sol";
import {WhirFixture} from "./WhirHarness.sol";

contract WhirNegativeTest is WhirFixture {
    function reject(Vector memory v) private view {
        try harness.check(v.params, v.statement, v.proof) returns (bool) {
            revert("accepted mutation");
        } catch (bytes memory reason) {
            assert(reason.length >= 4);
        }
    }

    function testWireMutations() external {
        Vector memory v = load("fast", false, 0, 2, 9);
        // h(0), h(2), folded root, OOD, PoW, leaf, sibling, final table, final sibling.
        uint256[9] memory offsets = [uint256(23), 47, 151, 199, 207, 231, 976, 9000, v.proof.length - 1];
        for (uint256 j; j < offsets.length; ++j) {
            v.proof[offsets[j]] ^= 0x01;
            reject(v);
            v.proof[offsets[j]] ^= 0x01;
        }
        v.proof = bytes.concat(v.proof, hex"00");
        reject(v);
        bytes memory shortened = v.proof;
        assembly ("memory-safe") { mstore(shortened, sub(mload(shortened), 2)) }
        reject(v);
    }

    function testPinnedScheduleRejectsFast() external {
        Vector memory v = load("fast", false, 0, 2, 9);
        N16WhirVerifier verifier = deployPinned(v);
        try verifier.verify(v.statement.context, v.statement.witnessRoot, v.statement.claims, v.proof) returns (bool) {
            revert("accepted fast schedule");
        } catch (bytes memory reason) {
            assert(reason.length >= 4);
        }
    }

    function testCanonicalAndSchedule() external {
        Vector memory v = load("fast", false, 0, 2, 9);
        v.params.shrink = hex"010001";
        VM.expectRevert(W.InvalidParams.selector);
        harness.check(v.params, v.statement, v.proof);
        v.params.shrink = hex"010101";
        v.proof[0] = 0xff;
        VM.expectRevert(F.NonCanonical.selector);
        harness.check(v.params, v.statement, v.proof);
    }

    function testBindings() external {
        Vector memory v = load("fast", false, 0, 2, 9);
        v.statement.claims[0].value ^= 1;
        reject(v);
        v.statement.claims[0].value ^= 1;
        v.statement.claims[1].setup ^= 1;
        reject(v);
        v.statement.claims[1].setup ^= 1;
        v.statement.codeHash ^= bytes32(uint256(1));
        reject(v);
        v.statement.codeHash = v.statement.frontier.codehash;
        v.params.mode = 1;
        v.params.minDof = 412;
        reject(v);
    }

    function testPrivateBudgetAndMode() external {
        Vector memory v = load("private", false, 1, 2, 9);
        v.params.minDof = 411;
        reject(v);
        v.params.minDof = 284;
        v.params.mode = 0;
        reject(v);
    }
}
