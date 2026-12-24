// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {IWrapperVerifier} from "../src/IWrapperVerifier.sol";
import {Goldilocks3 as F} from "../src/Goldilocks3.sol";
import {StageBWrapperVerifier} from "../src/StageBWrapperVerifier.sol";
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

    function rejectWith(IWrapperVerifier verifier, bytes memory proof, bytes4 selector) private view {
        try verifier.verify(0, KEY, OUTPUT, proof) returns (bool) {
            revert("accepted invalid proof");
        } catch (bytes memory reason) {
            assert(keccak256(reason) == keccak256(abi.encodeWithSelector(selector)));
        }
    }

    function check(uint8 mode) private {
        IWrapperVerifier verifier = load(mode);
        bytes memory proof = proofFor(mode);
        assert(!verifier.verify(1, KEY, OUTPUT, proof));
        reject(verifier, KEY ^ bytes32(uint256(1)), OUTPUT, proof);
        reject(verifier, KEY, OUTPUT ^ bytes32(uint256(1)), proof);
        reject(verifier, KEY, OUTPUT, proofFor(1 - mode));
        // Public lanes at or above P, in the key and in the output.
        bytes32 lane = bytes32(F.P << 128);
        for (uint256 i; i < 2; ++i) {
            try verifier.verify(0, i == 0 ? KEY | lane : KEY, i == 0 ? OUTPUT : OUTPUT | bytes32(F.P), proof) returns (
                bool
            ) {
                revert("accepted noncanonical statement");
            } catch (bytes memory reason) {
                assert(
                    keccak256(reason)
                        == keccak256(abi.encodeWithSelector(StageBWrapperVerifier.InvalidStatement.selector))
                );
            }
        }
        // Root, publics (first field, a coin, a terminal value, v, a root word), the row
        // answers y0, a zerocheck message, an opening, the BEEP body and its last byte.
        uint256 publics = 24 * (56 + 3 * uint256(mode)) + 64;
        uint256 zero = 32 + publics + 2304;
        uint256 body = zero + 177 * 24;
        uint256[14] memory positions = [
            uint256(31),
            55,
            32 + 24 * 30 + 23,
            32 + publics - 24 * 3 - 64 - 1,
            32 + publics - 64 - 1,
            32 + publics - 1,
            32 + publics + 7,
            zero - 1,
            zero + 24 * 40 + 9,
            zero + 24 * 100 + 23,
            body + 23,
            body + 400,
            body + (proof.length - body) / 2,
            proof.length - 1
        ];
        for (uint256 i; i < positions.length; ++i) {
            proof[positions[i]] ^= 0x01;
            reject(verifier, KEY, OUTPUT, proof);
            proof[positions[i]] ^= 0x01;
        }
        // A coefficient equal to P in the publics, y0, a zerocheck message, an opening and
        // the first BEEP message.
        uint256[5] memory words =
            [uint256(32 + 24 * 5), 32 + publics + 24 * 50, zero + 24 * 7, zero + 24 * 120, body];
        for (uint256 i; i < words.length; ++i) {
            bytes memory mutated = bytes.concat(proof);
            for (uint256 j; j < 8; ++j) {
                mutated[words[i] + j] = bytes8(uint64(F.P))[j];
            }
            rejectWith(verifier, mutated, F.NonCanonical.selector);
        }
        reject(verifier, KEY, OUTPUT, bytes.concat(proof, hex"00"));
        reject(verifier, KEY, OUTPUT, this.truncate(proof));
        reject(verifier, KEY, OUTPUT, this.prefix(proof, zero + 177 * 24));
    }

    function truncate(bytes calldata proof) external pure returns (bytes memory) {
        return proof[:proof.length - 1];
    }

    function prefix(bytes calldata proof, uint256 len) external pure returns (bytes memory) {
        return proof[:len];
    }

    function testRejectNonZk() external {
        check(0);
    }

    function testRejectZk() external {
        check(1);
    }
}
