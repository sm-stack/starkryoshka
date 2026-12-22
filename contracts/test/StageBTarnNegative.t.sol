// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {IWrapperVerifier} from "../src/IWrapperVerifier.sol";
import {StageBTarnWrapperVerifier} from "../src/StageBTarnWrapperVerifier.sol";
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
        reject(v, KEY, OUTPUT, proofFor(1 - mode), bad);

        // Root, sextic, columns, sumcheck, next root, OOD, both work nonces,
        // both leaf payloads, terminal coefficient and last Merkle sibling.
        uint256 nonce = 2576 + 4 * 48 + 56;
        uint256 last = proof.length - (mode == 0 ? uint256(274) : 276) * 32 - 15 * 32 * 24 - 8;
        uint256[12] memory offsets = [
            uint256(31),
            55,
            2575,
            2599,
            nonce - 25,
            nonce - 1,
            nonce + 7,
            nonce + 31,
            last - 1,
            last + 7,
            last + 31,
            proof.length - 1
        ];
        for (uint256 i; i < offsets.length; ++i) {
            proof[offsets[i]] ^= 0x01;
            reject(v, KEY, OUTPUT, proof, bad);
            proof[offsets[i]] ^= 0x01;
        }
        reject(v, KEY, OUTPUT, bytes.concat(proof, hex"00"), bad);
        reject(v, KEY, OUTPUT, this.truncate(proof), bad);
        bytes memory original = firstPage[mode].code;
        original[original.length - 1] ^= 0x01;
        VM.etch(firstPage[mode], original);
        reject(v, KEY, OUTPUT, proof, StageBTarnWrapperVerifier.InvalidConfiguration.selector);
        original[original.length - 1] ^= 0x01;
        VM.etch(firstPage[mode], original);
        VM.etch(sharedCore, hex"00");
        reject(v, KEY, OUTPUT, proof, StageBTarnWrapperVerifier.InvalidConfiguration.selector);
    }

    function truncate(bytes calldata proof) external pure returns (bytes memory) {
        return proof[:proof.length - 1];
    }

    function badConfiguration(uint8 mode, address runtime, address[] memory pages) private {
        try new StageBTarnWrapperVerifier(mode, runtime, pages) {
            revert("invalid deployment accepted");
        } catch (bytes memory reason) {
            assert(
                keccak256(reason)
                    == keccak256(abi.encodePacked(StageBTarnWrapperVerifier.InvalidConfiguration.selector))
            );
        }
    }

    function testCoreFraming() external {
        address[] memory pages = this.deployPages(VM.readFileBinary("contracts/src/generated/nonzk.bin"));
        bytes memory payload = bytes.concat(bytes32(0), KEY, OUTPUT, proofFor(0));
        for (uint256 i; i < pages.length; ++i) {
            payload = bytes.concat(payload, pages[i].code);
        }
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
        address[] memory pages = this.deployPages(VM.readFileBinary("contracts/src/generated/nonzk.bin"));
        assert(pages.length == 3);
        badConfiguration(0, sharedCore, new address[](2));
        badConfiguration(2, sharedCore, pages);
        badConfiguration(1, sharedCore, pages);
        badConfiguration(0, address(facades[0]), pages);
        (pages[0], pages[1]) = (pages[1], pages[0]);
        badConfiguration(0, sharedCore, pages);
    }

    function testRejectNonZk() external {
        check(0);
    }

    function testRejectZk() external {
        check(1);
    }
}
