// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {N16WhirVerifier} from "../src/N16WhirVerifier.sol";
import {Goldilocks3 as F} from "../src/Goldilocks3.sol";
import {MerkleMultiProof as M} from "../src/MerkleMultiProof.sol";
import {WrapperParams as P} from "../src/generated/WrapperParams.sol";
import {WhirVerifier as W} from "../src/WhirVerifier.sol";
import {WhirFixture} from "./WhirHarness.sol";

contract WhirNegativeTest is WhirFixture {
    /// @dev Fast layout: five sumcheck rounds (240 B), the folded root, the OOD answer
    /// and the nonce precede the first 8-byte base leaf. Round 1 starts at 5808 and
    /// its 128-entry final table occupies [6000, 9072).
    uint256 private constant LEAF = 304;
    uint256 private constant ROUND1 = 5808;
    uint256 private constant FINAL = 6000;

    function reject(Vector memory v) private view {
        try harness.check(v.params, v.statement, v.proof) returns (bool) {
            revert("accepted mutation");
        } catch (bytes memory reason) {
            assert(reason.length >= 4);
        }
    }

    function testWireMutations() external {
        Vector memory v = load("fast", false, 0, 2, 9);
        // h(0), h(2), folded root, OOD, PoW, leaf, sibling, setup leaf, round-1 message,
        // final table, round-1 PoW, round-1 leaf and final sibling.
        uint256[13] memory offsets = [
            uint256(23),
            47,
            255,
            290,
            303,
            400,
            2000,
            4000,
            ROUND1 + 30,
            FINAL + 1000,
            FINAL + 3079,
            9500,
            v.proof.length - 1
        ];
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
        v.params.shrink = hex"0100";
        VM.expectRevert(W.InvalidParams.selector);
        harness.check(v.params, v.statement, v.proof);
        v.params.shrink = hex"010101";
        VM.expectRevert(W.InvalidParams.selector);
        harness.check(v.params, v.statement, v.proof);
        v.params.shrink = hex"0101";
        for (uint256 i; i < 8; ++i) {
            v.proof[i] = 0xff;
        }
        VM.expectRevert(F.NonCanonical.selector);
        harness.check(v.params, v.statement, v.proof);
    }

    // Each coefficient at or above P in a sumcheck message, a later round message and
    // the final table. Leaves are authenticated before decoding, so a leaf word equal
    // to P fails the Merkle check first.
    function testNonCanonicalWords() external {
        Vector memory v = load("fast", false, 0, 2, 9);
        bytes8 modulus = bytes8(uint64(F.P));
        uint256[6] memory starts = [uint256(0), 8, 16, ROUND1 + 16, FINAL + 8, LEAF];
        for (uint256 j; j < starts.length; ++j) {
            bytes memory proof = bytes.concat(v.proof);
            for (uint256 i; i < 8; ++i) {
                proof[starts[j] + i] = modulus[i];
            }
            VM.expectRevert(j + 1 == starts.length ? M.DigestMismatch.selector : F.NonCanonical.selector);
            harness.check(v.params, v.statement, proof);
        }
        v.statement.claims[0].point[3] = F.P << 128;
        VM.expectRevert(F.NonCanonical.selector);
        harness.check(v.params, v.statement, v.proof);
    }

    function testBindings() external {
        Vector memory v = load("fast", false, 0, 2, 9);
        v.statement.claims[0].value ^= 1;
        reject(v);
        v.statement.claims[0].value ^= 1;
        v.statement.claims[1].setup ^= 1 << 64;
        reject(v);
        v.statement.claims[1].setup ^= 1 << 64;
        v.statement.claims[1].point[15] = F.add(v.statement.claims[1].point[15], 1);
        reject(v);
        v.statement.claims[1].point[15] = F.sub(v.statement.claims[1].point[15], 1);
        v.statement.context = bytes32(uint256(1));
        reject(v);
        v.statement.context = 0;
        v.statement.codeHash ^= bytes32(uint256(1));
        reject(v);
        v.statement.codeHash = v.statement.frontier.codehash;
        v.params.mode = 1;
        v.params.minDof = P.N16_EXPANDED_MIN_BLINDING_DOF;
        reject(v);
    }

    function testPrivateBudgetAndMode() external {
        Vector memory v = load("private", false, 1, 2, 9);
        // The minimum is part of the parameter hash.
        v.params.minDof = P.N16_EXPANDED_MIN_BLINDING_DOF - 1;
        reject(v);
        // Expanded exposure of the fast schedule: 192 + 158 + 171 + 3 * 2^8.
        v.params.minDof = 1288;
        VM.expectRevert(W.InvalidParams.selector);
        harness.check(v.params, v.statement, v.proof);
        v.params.minDof = (uint32(1) << 16) + 1;
        VM.expectRevert(W.InvalidParams.selector);
        harness.check(v.params, v.statement, v.proof);
        v.params.minDof = P.N16_MIN_BLINDING_DOF;
        v.params.mode = 0;
        reject(v);
    }
}
