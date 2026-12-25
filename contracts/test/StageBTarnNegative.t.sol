// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {IWrapperVerifier} from "../src/IWrapperVerifier.sol";
import {Goldilocks3 as F} from "../src/Goldilocks3.sol";
import {StageBTarnWrapperVerifier} from "../src/StageBTarnWrapperVerifier.sol";
import {stageBSatellites} from "../src/generated/tarn/StageBCoreHash.sol";
import {StageBTarnFixture} from "./StageBTarnE2E.t.sol";

contract StageBTarnNegativeTest is StageBTarnFixture {
    function reject(IWrapperVerifier v, bytes32 key, bytes32 output, bytes memory proof, bytes4 expected) private view {
        try v.verify(0, key, output, proof) returns (bool) {
            revert("invalid proof accepted");
        } catch (bytes memory reason) {
            assert(reason.length == 4 && keccak256(reason) == keccak256(abi.encodePacked(expected)));
        }
    }

    function check(uint8 mode) private {
        IWrapperVerifier v = facades[mode];
        bytes memory proof = proofFor(mode);
        bytes4 bad = StageBTarnWrapperVerifier.InvalidProof.selector;
        assert(!v.verify(1, KEY, OUTPUT, proof));
        reject(v, KEY ^ bytes32(uint256(1)), OUTPUT, proof, bad);
        reject(v, KEY, OUTPUT ^ bytes32(uint256(1)), proof, bad);
        reject(v, bytes32(type(uint256).max), OUTPUT, proof, bad);
        reject(v, KEY | bytes32(F.P << 128), OUTPUT, proof, bad);
        reject(v, KEY, OUTPUT | bytes32(F.P), proof, bad);
        reject(v, KEY, OUTPUT, proofFor(1 - mode), bad);

        // Root, publics (first field, a coin, a terminal value, v, a root word), the
        // combined answers y0, a zerocheck message, an opening, the BEEP body and its last byte.
        uint256 publics = 24 * (56 + 3 * uint256(mode)) + 64;
        uint256 zero = 32 + publics + 96;
        uint256 body = zero + 177 * 24;
        uint256[14] memory offsets = [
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
        for (uint256 i; i < offsets.length; ++i) {
            proof[offsets[i]] ^= 0x01;
            reject(v, KEY, OUTPUT, proof, bad);
            proof[offsets[i]] ^= 0x01;
        }
        // A coefficient equal to P in the publics, y0, a zerocheck message, an opening and
        // the first BEEP message.
        uint256[5] memory words = [uint256(32 + 24 * 5), 32 + publics + 24 * 2, zero + 24 * 7, zero + 24 * 120, body];
        for (uint256 i; i < words.length; ++i) {
            bytes memory mutated = bytes.concat(proof);
            for (uint256 j; j < 8; ++j) {
                mutated[words[i] + j] = bytes8(uint64(F.P))[j];
            }
            reject(v, KEY, OUTPUT, mutated, bad);
        }
        reject(v, KEY, OUTPUT, bytes.concat(proof, hex"00"), bad);
        reject(v, KEY, OUTPUT, this.truncate(proof), bad);
        reject(v, KEY, OUTPUT, this.prefix(proof, zero + 177 * 24), bad);
        VM.etch(sharedCore, hex"00");
        reject(v, KEY, OUTPUT, proof, StageBTarnWrapperVerifier.InvalidConfiguration.selector);
    }

    function truncate(bytes calldata proof) external pure returns (bytes memory) {
        return proof[:proof.length - 1];
    }

    function prefix(bytes calldata proof, uint256 len) external pure returns (bytes memory) {
        return proof[:len];
    }

    function badConfiguration(uint8 mode, address runtime) private {
        try new StageBTarnWrapperVerifier(mode, runtime) {
            revert("invalid deployment accepted");
        } catch (bytes memory reason) {
            assert(
                keccak256(reason)
                    == keccak256(abi.encodePacked(StageBTarnWrapperVerifier.InvalidConfiguration.selector))
            );
        }
    }

    function testCoreFraming() external view {
        bytes memory payload = bytes.concat(bytes32(0), KEY, OUTPUT, proofFor(0));
        bytes memory packet = abi.encodeWithSignature("verify(bytes)", payload);
        (bool success, bytes memory result) = sharedCore.staticcall(packet);
        assert(success && abi.decode(result, (bool)));

        // Selector, dynamic offset, length and mode are each checked by Lean.
        uint256[4] memory offsets = [uint256(0), 35, 67, 99];
        for (uint256 i; i < offsets.length; ++i) {
            packet[offsets[i]] ^= 0x02;
            (success,) = sharedCore.staticcall(packet);
            assert(!success);
            packet[offsets[i]] ^= 0x02;
        }
        (success,) = sharedCore.staticcall(bytes.concat(packet, hex"00"));
        assert(!success);
        (success,) = sharedCore.staticcall(this.truncate(packet));
        assert(!success);
    }

    function testDeploymentPins() external {
        badConfiguration(2, sharedCore);
        badConfiguration(0, address(facades[0]));
        badConfiguration(1, address(0));
    }

    /// The core without its satellites: a static call to an empty account succeeds, so the facade
    /// must refuse the deployment. A satellite with other code is refused as well.
    function testMissingSatellites() external {
        bytes memory code = sharedCore.code;
        address[] memory satellites = stageBSatellites();
        assert(satellites.length > 0);
        for (uint256 i; i < satellites.length; ++i) {
            bytes memory original = satellites[i].code;
            VM.etch(satellites[i], hex"");
            badConfiguration(0, sharedCore);
            VM.etch(satellites[i], hex"00");
            badConfiguration(1, sharedCore);
            VM.etch(satellites[i], original);
        }
        // The address of the core itself is free, as only its code counts.
        address moved = address(0xC0DE);
        VM.etch(moved, code);
        assert(new StageBTarnWrapperVerifier(0, moved).verify(0, KEY, OUTPUT, proofFor(0)));
    }

    function testRejectNonZk() external {
        check(0);
    }

    function testRejectZk() external {
        check(1);
    }
}
