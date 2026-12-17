// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {Proth192} from "./Proth192.sol";

/// @notice Ethereum Keccak suite. Every transition returns the next full state.
library Transcript {
    error FrameOverflow();
    error InvalidMode();
    error InvalidWidth();
    error InvalidDifficulty();
    error InvalidNonce();
    error RetryOverflow();

    function length32(bytes memory part) internal pure returns (uint32) {
        if (part.length > type(uint32).max) revert FrameOverflow();
        // forge-lint: disable-next-line(unsafe-typecast)
        return uint32(part.length);
    }

    function paramDigest(bytes32 base, uint8 mode) internal pure returns (bytes32) {
        if (mode > 1) revert InvalidMode();
        return keccak256(
            abi.encodePacked(
                hex"01", uint32(3), uint32(22), "starkryoshka/params/v1", uint32(32), base, uint32(1), mode
            )
        );
    }

    /// @dev Phase 1D wrapper digest. Pin both policies before deriving GKR contexts.
    function paramDigest(bytes32 base, uint8 mode, uint8 setupMode) internal pure returns (bytes32) {
        if (mode > 1 || setupMode > 1) revert InvalidMode();
        return keccak256(
            abi.encodePacked(
                hex"01",
                uint32(4),
                uint32(22),
                "starkryoshka/params/v2",
                uint32(32),
                base,
                uint32(1),
                mode,
                uint32(1),
                setupMode
            )
        );
    }

    /// @dev Original six-part Phase 1A primitive for reference vectors.
    function init(uint8 stageId, uint8 suiteId, bytes32 params, bytes32 setupRoot, bytes memory statement)
        internal
        pure
        returns (bytes32)
    {
        return keccak256(
            abi.encodePacked(
                hex"01",
                uint32(6),
                uint32(15),
                "starkryoshka/v1",
                uint32(1),
                stageId,
                uint32(1),
                suiteId,
                uint32(32),
                params,
                uint32(32),
                setupRoot,
                length32(statement),
                statement
            )
        );
    }

    /// @dev Wrapper entry point. The verifier selects mode and the base parameter digest.
    function initWithMode(
        uint8 stageId,
        uint8 suiteId,
        uint8 mode,
        bytes32 base,
        bytes32 setupRoot,
        bytes memory statement
    ) internal pure returns (bytes32) {
        return initWithParams(stageId, suiteId, mode, paramDigest(base, mode), setupRoot, statement);
    }

    /// @dev Seven-part frame using an already policy-bound digest.
    function initWithParams(
        uint8 stageId,
        uint8 suiteId,
        uint8 mode,
        bytes32 params,
        bytes32 setupRoot,
        bytes memory statement
    ) internal pure returns (bytes32) {
        if (mode > 1) revert InvalidMode();
        return keccak256(
            abi.encodePacked(
                hex"01",
                uint32(7),
                uint32(15),
                "starkryoshka/v1",
                uint32(1),
                stageId,
                uint32(1),
                suiteId,
                uint32(1),
                mode,
                uint32(32),
                params,
                uint32(32),
                setupRoot,
                length32(statement),
                statement
            )
        );
    }

    function absorb(bytes32 state, bytes memory label, uint32 round, bytes memory message)
        internal
        pure
        returns (bytes32)
    {
        return keccak256(
            abi.encodePacked(
                hex"02",
                uint32(4),
                uint32(32),
                state,
                length32(label),
                label,
                uint32(4),
                round,
                length32(message),
                message
            )
        );
    }

    function absorbField(bytes32 state, bytes memory label, uint32 round, uint256 value)
        internal
        pure
        returns (bytes32)
    {
        if (value >= Proth192.P) revert Proth192.NonCanonical();
        // A canonical residue fits in 191 bits.
        // forge-lint: disable-next-line(unsafe-typecast)
        return absorb(state, label, round, abi.encodePacked(uint192(value)));
    }

    function absorbDigest(bytes32 state, bytes memory label, uint32 round, bytes32 digest)
        internal
        pure
        returns (bytes32)
    {
        return absorb(state, label, round, abi.encodePacked(digest));
    }

    function draw(bytes32 state, bytes memory label, uint32 round, uint32 index, uint32 retry)
        internal
        pure
        returns (bytes32)
    {
        return keccak256(
            abi.encodePacked(
                hex"03",
                uint32(5),
                uint32(32),
                state,
                length32(label),
                label,
                uint32(4),
                round,
                uint32(4),
                index,
                uint32(4),
                retry
            )
        );
    }

    function challengeField(bytes32 state, bytes memory label, uint32 round)
        internal
        pure
        returns (bytes32 next, uint256 value)
    {
        for (uint32 retry;; ++retry) {
            next = draw(state, label, round, 0, retry);
            bool ok;
            (ok, value) = Proth192.sampleFromDigest(next);
            if (ok) return (next, value);
            if (retry == type(uint32).max) revert RetryOverflow();
        }
    }

    function challengeIndices(bytes32 state, bytes memory label, uint32 round, uint32 count, uint32 logDomainSize)
        internal
        pure
        returns (bytes32, uint64[] memory indices)
    {
        if (logDomainSize > 64) revert InvalidWidth();
        indices = new uint64[](count);
        for (uint32 i; i < count; ++i) {
            state = draw(state, label, round, i, 0);
            // At most 64 high bits survive the shift.
            // forge-lint: disable-next-line(unsafe-typecast)
            indices[i] = uint64(uint256(state) >> (256 - logDomainSize));
        }
        return (state, indices);
    }

    function verifyGrinding(bytes32 state, uint32 round, uint32 powBits, uint64 nonce)
        internal
        pure
        returns (bytes32 next)
    {
        if (powBits > 256) revert InvalidDifficulty();
        next = keccak256(abi.encodePacked(hex"06", uint32(3), uint32(32), state, uint32(4), round, uint32(8), nonce));
        if (uint256(next) >> (256 - powBits) != 0) revert InvalidNonce();
    }
}
