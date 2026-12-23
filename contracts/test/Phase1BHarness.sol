// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {FrontierData} from "../src/FrontierData.sol";
import {Goldilocks3 as F} from "../src/Goldilocks3.sol";
import {Transcript as T} from "../src/Transcript.sol";
import {MerkleMultiProof as M} from "../src/MerkleMultiProof.sol";

interface VmPhase1B {
    function readFile(string calldata path) external view returns (string memory);
    function parseJsonBytes(string calldata json, string calldata key) external pure returns (bytes memory);
    function expectRevert(bytes4 selector) external;
    function cool(address target) external;
}

/// @dev External call boundaries for typed revert assertions and isolated gas traces.
contract Phase1BHarness {
    function inverse(uint256 x) external view returns (uint256) {
        return F.baseInv(x);
    }

    function extInverse(uint256 x) external view returns (uint256) {
        return F.inv(x);
    }

    function modexp(uint256 x) external view returns (uint256 result) {
        // Independent 8-byte base, exponent and modulus. The precompile returns 8 bytes.
        uint256 p = F.P;
        assembly ("memory-safe") {
            let ptr := mload(0x40)
            mstore(ptr, 8)
            mstore(add(ptr, 32), 8)
            mstore(add(ptr, 64), 8)
            mstore(add(ptr, 96), shl(192, x))
            mstore(add(ptr, 104), shl(192, sub(p, 2)))
            mstore(add(ptr, 112), shl(192, p))
            if iszero(staticcall(gas(), 5, ptr, 120, 0, 8)) { revert(0, 0) }
            result := shr(192, mload(0))
        }
    }

    function batch(uint256[] memory values) external view returns (uint256[] memory) {
        return F.baseBatchInv(values);
    }

    function decode(bytes calldata data, uint256 offset) external pure returns (uint256) {
        return F.decodeBase(data, offset);
    }

    function decodeExt(bytes calldata data, uint256 offset) external pure returns (uint256) {
        return F.decodeExt(data, offset);
    }

    function absorbExt(bytes32 state, uint256 value) external pure returns (bytes32) {
        return T.absorbField(state, "f", 1, value);
    }

    function absorbBase(bytes32 state, uint256 value) external pure returns (bytes32) {
        return T.absorbBase(state, "f", 1, value);
    }

    function twoAdicRoot(uint32 logN) external pure returns (uint256) {
        return F.twoAdicRootOfUnity(logN);
    }

    function cosetShift(uint32 steps) external pure returns (uint256) {
        return F.cosetShiftPow2(steps);
    }

    function grind(bytes32 state, uint32 round, uint32 bits, uint64 nonce) external pure returns (bytes32) {
        return T.verifyGrinding(state, round, bits, nonce);
    }

    function flow(uint8 mode, uint32 round, uint64 nonce)
        external
        pure
        returns (bytes32 state, uint64[] memory indices)
    {
        bytes32 base = bytes32(type(uint256).max / 255);
        bytes32 setup = bytes32(2 * (type(uint256).max / 255));
        state = T.initWithMode(0, 0, mode, base, setup, new bytes(65));
        state = T.absorb(state, "msg", 0, "phase1b");
        state = T.absorbBase(state, "f", 1, F.P - 1);
        state = T.absorbDigest(state, "root", 2, setup);
        (state,) = T.challengeField(state, "field", round);
        state = T.verifyGrinding(state, 7, 8, nonce);
        return T.challengeIndices(state, "idx", 7, 5, 13);
    }

    function full(
        uint8 treeId,
        uint32 height,
        bytes32 root,
        uint64[] memory indices,
        bytes[] memory payloads,
        bytes32[] memory siblings
    ) external pure returns (bool) {
        return M.verifyMultiProof(treeId, height, root, indices, payloads, siblings);
    }

    function pin(address data, bytes32 codeHash, uint256 offset, bytes32 root) external view returns (bool) {
        return M.verifyFrontierContract(data, codeHash, offset, 7, root);
    }

    function shortened(
        address data,
        bytes32 codeHash,
        uint64[] memory indices,
        bytes[] memory payloads,
        bytes32[] memory siblings
    ) external view returns (bool) {
        return M.verifyMultiProofToFrontier(7, 12, data, codeHash, 1, indices, payloads, siblings);
    }
}

abstract contract Phase1BFixture {
    VmPhase1B internal constant VM = VmPhase1B(address(uint160(uint256(keccak256("hevm cheat code")))));
    Phase1BHarness internal harness;
    address internal frontier;
    bytes32 internal pinnedHash;
    bytes32 internal root;

    function fixture(string memory key) internal view returns (bytes memory) {
        return VM.parseJsonBytes(VM.readFile("contracts/test/fixtures/phase1b.json"), key);
    }

    function setUp() public {
        harness = new Phase1BHarness();
        bytes memory payload = fixture(".frontier");
        assert(payload.length == M.FRONTIER_PAYLOAD_BYTES);
        frontier = address(new FrontierData(payload));
        pinnedHash = keccak256(bytes.concat(hex"00", payload));
        root = abi.decode(fixture(".root"), (bytes32));
    }

    function opening(bool shortened)
        internal
        view
        returns (uint64[] memory indices, bytes[] memory payloads, bytes32[] memory siblings)
    {
        uint64[8] memory selected = [uint64(0), 1, 6, 7, 8, 513, 2049, 4095];
        indices = new uint64[](8);
        payloads = new bytes[](8);
        for (uint256 i; i < 8; ++i) {
            indices[i] = selected[i];
            payloads[i] = abi.encodePacked(selected[i]);
        }
        bytes memory packed = fixture(shortened ? ".short" : ".full");
        uint256 n = shortened ? 14 : 40;
        assert(packed.length == n * 32);
        siblings = new bytes32[](n);
        assembly ("memory-safe") { mcopy(add(siblings, 32), add(packed, 32), mload(packed)) }
    }
}
