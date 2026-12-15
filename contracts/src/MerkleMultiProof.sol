// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {Transcript} from "./Transcript.sol";

/// @notice Ordered openings against a root or authenticated setup data contract.
library MerkleMultiProof {
    uint32 internal constant FRONTIER_DEPTH = 9;
    uint256 internal constant FRONTIER_NODES = 512;
    uint256 internal constant FRONTIER_PAYLOAD_BYTES = 16384;

    error InvalidOpening();
    error InvalidIndex();
    error MissingSibling();
    error TrailingSibling();
    error DigestMismatch();
    error InvalidFrontier();

    struct Queue {
        uint64[] positions;
        bytes32[] hashes;
        uint256 count;
    }

    function hashLeaf(uint8 treeId, uint64 leafIndex, bytes memory payload) internal pure returns (bytes32) {
        if (leafIndex >= 2 ** 32) revert InvalidIndex();
        return keccak256(
            abi.encodePacked(
                hex"04", uint32(3), uint32(1), treeId, uint32(8), leafIndex, Transcript.length32(payload), payload
            )
        );
    }

    function hashNode(uint8 treeId, uint32 parentDepth, bytes32 left, bytes32 right)
        internal
        pure
        returns (bytes32 digest)
    {
        // 90-byte frame. Place length words before the corresponding data.
        assembly ("memory-safe") {
            let ptr := mload(0x40)
            mstore(ptr, shl(184, 0x050000000400000001))
            mstore8(add(ptr, 9), treeId)
            mstore(add(ptr, 10), shl(224, 4))
            mstore(add(ptr, 14), shl(224, parentDepth))
            mstore(add(ptr, 18), shl(224, 32))
            mstore(add(ptr, 22), left)
            mstore(add(ptr, 54), shl(224, 32))
            mstore(add(ptr, 58), right)
            digest := keccak256(ptr, 90)
        }
    }

    function verifyMultiProof(
        uint8 treeId,
        uint32 height,
        bytes32 expectedRoot,
        uint64[] memory indices,
        bytes[] memory payloads,
        bytes32[] memory siblings
    ) internal pure returns (bool) {
        Queue memory q = ascend(treeId, height, 0, indices, payloads, siblings);
        if (q.hashes[0] != expectedRoot) revert DigestMismatch();
        return true;
    }

    /// @dev Keep inputs immutable. Compact parents over consumed children.
    function ascend(
        uint8 treeId,
        uint32 height,
        uint32 stop,
        uint64[] memory indices,
        bytes[] memory payloads,
        bytes32[] memory siblings
    ) private pure returns (Queue memory q) {
        uint256 n = indices.length;
        if (height > 32 || height < stop || n == 0 || n != payloads.length) revert InvalidOpening();
        q = Queue(new uint64[](n), new bytes32[](n), n);
        for (uint256 i; i < n; ++i) {
            uint64 pos = indices[i];
            if (pos >= uint256(1) << height || (i != 0 && indices[i - 1] >= pos)) revert InvalidIndex();
            q.positions[i] = pos;
            q.hashes[i] = hashLeaf(treeId, pos, payloads[i]);
        }
        uint256 cursor;
        while (height > stop) {
            --height;
            uint256 read;
            uint256 written;
            while (read < q.count) {
                uint64 pos = q.positions[read];
                bytes32 child = q.hashes[read++];
                bytes32 other;
                if (read < q.count && q.positions[read] == (pos ^ 1)) {
                    other = q.hashes[read++];
                } else {
                    if (cursor == siblings.length) revert MissingSibling();
                    other = siblings[cursor++];
                }
                q.positions[written] = pos >> 1;
                q.hashes[written++] =
                    (pos & 1) == 0 ? hashNode(treeId, height, child, other) : hashNode(treeId, height, other, child);
            }
            q.count = written;
        }
        if (cursor != siblings.length) revert TrailingSibling();
    }

    function checkCode(address frontierAddr, bytes32 expectedCodeHash, uint256 dataOffset) private view {
        uint256 size = frontierAddr.code.length;
        if (
            size > 24576 || size < FRONTIER_PAYLOAD_BYTES || size - FRONTIER_PAYLOAD_BYTES != dataOffset
                || frontierAddr.codehash != expectedCodeHash
        ) revert InvalidFrontier();
    }

    /// @notice Check the entire frontier once when pinning a setup.
    function verifyFrontierContract(
        address frontierAddr,
        bytes32 expectedCodeHash,
        uint256 dataOffset,
        uint8 treeId,
        bytes32 expectedRoot
    ) internal view returns (bool) {
        checkCode(frontierAddr, expectedCodeHash, dataOffset);
        bytes32[FRONTIER_NODES] memory nodes;
        assembly ("memory-safe") { extcodecopy(frontierAddr, nodes, dataOffset, FRONTIER_PAYLOAD_BYTES) }
        uint32 depth = FRONTIER_DEPTH;
        while (depth != 0) {
            --depth;
            uint256 width = uint256(1) << depth;
            for (uint256 i; i < width; ++i) {
                nodes[i] = hashNode(treeId, depth, nodes[2 * i], nodes[2 * i + 1]);
            }
        }
        if (nodes[0] != expectedRoot) revert DigestMismatch();
        return true;
    }

    /// @notice Use only after pinning the code hash, offset and tree ID against the setup root.
    function verifyMultiProofToFrontier(
        uint8 treeId,
        uint32 height,
        address frontierAddr,
        bytes32 expectedCodeHash,
        uint256 dataOffset,
        uint64[] memory indices,
        bytes[] memory payloads,
        bytes32[] memory siblings
    ) internal view returns (bool) {
        checkCode(frontierAddr, expectedCodeHash, dataOffset);
        Queue memory q = ascend(treeId, height, FRONTIER_DEPTH, indices, payloads, siblings);
        for (uint256 i; i < q.count; ++i) {
            uint256 offset = dataOffset + uint256(q.positions[i]) * 32;
            bytes32 pinned;
            assembly ("memory-safe") {
                extcodecopy(frontierAddr, 0, offset, 32)
                pinned := mload(0)
            }
            if (q.hashes[i] != pinned) revert DigestMismatch();
        }
        return true;
    }
}
