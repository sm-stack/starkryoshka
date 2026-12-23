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
    /// Frames are built in scratch memory above the free memory pointer.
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
        uint64[] memory positions = q.positions;
        bytes32[] memory hashes = q.hashes;
        uint256 floor = stop;
        uint256 status;
        assembly ("memory-safe") {
            let ptr := mload(0x40)
            let limit := shl(height, 1)
            for { let i := 0 } lt(i, n) { i := add(i, 1) } {
                let pos := mload(add(indices, shl(5, add(i, 1))))
                if or(iszero(lt(pos, limit)), and(gt(i, 0), iszero(lt(mload(add(indices, shl(5, i))), pos)))) {
                    status := 1
                    break
                }
                let payload := mload(add(payloads, shl(5, add(i, 1))))
                let len := mload(payload)
                if gt(len, 0xffffffff) {
                    status := 4
                    break
                }
                // 0x04 || u32 3 || u32 1 || treeId || u32 8 || leaf index || u32 len || payload.
                mstore(ptr, shl(184, 0x040000000300000001))
                mstore8(add(ptr, 9), treeId)
                mstore(add(ptr, 10), shl(224, 8))
                mstore(add(ptr, 14), shl(192, pos))
                mstore(add(ptr, 22), shl(224, len))
                for { let k := 0 } lt(k, len) { k := add(k, 32) } {
                    mstore(add(add(ptr, 26), k), mload(add(add(payload, 32), k)))
                }
                mstore(add(positions, shl(5, add(i, 1))), pos)
                mstore(add(hashes, shl(5, add(i, 1))), keccak256(ptr, add(26, len)))
            }
        }
        if (status == 0) status = climb(treeId, height, floor, q, siblings);
        if (status == 1) revert InvalidIndex();
        if (status == 2) revert MissingSibling();
        if (status == 3) revert TrailingSibling();
        if (status == 4) revert Transcript.FrameOverflow();
    }

    // Hash level by level until the floor, compacting parents in place.
    function climb(uint8 treeId, uint256 height, uint256 floor, Queue memory q, bytes32[] memory siblings)
        private
        pure
        returns (uint256 status)
    {
        assembly ("memory-safe") {
            let ptr := mload(0x40)
            let positions := add(mload(q), 32)
            // Hashes are addressed relative to positions to bound stack depth.
            mstore(0x20, sub(add(mload(add(q, 32)), 32), positions))
            let cursor := add(siblings, 32)
            mstore(0x00, add(cursor, shl(5, mload(siblings))))
            let end := add(positions, shl(5, mload(add(q, 64))))
            mstore(ptr, shl(184, 0x050000000400000001))
            mstore8(add(ptr, 9), treeId)
            mstore(add(ptr, 10), shl(224, 4))
            for {} and(iszero(status), gt(height, floor)) {} {
                height := sub(height, 1)
                let w := positions
                for { let r := positions } lt(r, end) {} {
                    let pos := mload(r)
                    let child := mload(add(r, mload(0x20)))
                    r := add(r, 32)
                    let other := 0
                    switch and(lt(r, end), eq(mload(r), xor(pos, 1)))
                    case 1 {
                        other := mload(add(r, mload(0x20)))
                        r := add(r, 32)
                    }
                    default {
                        if eq(cursor, mload(0x00)) {
                            status := 2
                            break
                        }
                        other := mload(cursor)
                        cursor := add(cursor, 32)
                    }
                    // 90-byte frame, length words before the corresponding data.
                    mstore(add(ptr, 14), shl(224, height))
                    mstore(add(ptr, 18), shl(224, 32))
                    switch and(pos, 1)
                    case 0 {
                        mstore(add(ptr, 22), child)
                        mstore(add(ptr, 54), shl(224, 32))
                        mstore(add(ptr, 58), other)
                    }
                    default {
                        mstore(add(ptr, 22), other)
                        mstore(add(ptr, 54), shl(224, 32))
                        mstore(add(ptr, 58), child)
                    }
                    mstore(w, shr(1, pos))
                    mstore(add(w, mload(0x20)), keccak256(ptr, 90))
                    w := add(w, 32)
                }
                end := w
            }
            if and(iszero(status), iszero(eq(cursor, mload(0x00)))) { status := 3 }
            mstore(add(q, 64), shr(5, sub(end, positions)))
        }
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
