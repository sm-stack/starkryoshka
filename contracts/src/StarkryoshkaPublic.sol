// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.28;

/// @title Keccak-256 public inputs of a Starkryoshka program
/// @notice Recomputes the `publicValuesHash` of a circuit wrapped with the Keccak-256 public hash
/// (`BlueprintExecution::new_keccak`). The digest is
/// `keccak256(BLUEPRINT_KECCAK_DOMAIN || word_0 || word_1 || ...)`, each public word taking eight
/// little-endian bytes in declaration order.
/// @dev Encoding of the circuit's public inputs in a payload:
///
/// | Circuit input      | Solidity                                                    |
/// |--------------------|-------------------------------------------------------------|
/// | `public_word64()`  | `word64(x)`                                                 |
/// | `public_word96()`  | `word64(uint64(x)), word64(uint64(x >> 64))`, low word first |
/// | `public_digest()`  | the raw `bytes32`                                           |
///
/// A `Digest32` is four little-endian words holding the Keccak output bytes in order, so a
/// `bytes32` digest needs ZERO byte swapping: `abi.encodePacked(digest1, digest2, ...)` is already
/// the payload. Only integers go through `word64`. Never pack a `uint64` directly, since Solidity
/// would write it big-endian.
library StarkryoshkaPublic {
    /// @dev Exactly 32 ASCII bytes, equal to `BLUEPRINT_KECCAK_DOMAIN` in Rust.
    bytes32 internal constant BLUEPRINT_KECCAK_DOMAIN = "starkryoshka/blueprint/keccak/v1";

    /// @notice Public values hash of an encoded payload.
    /// @param payload `abi.encodePacked` of the public inputs in declaration order.
    function hash(bytes memory payload) internal pure returns (bytes32) {
        return keccak256(abi.encodePacked(BLUEPRINT_KECCAK_DOMAIN, payload));
    }

    /// @notice Little-endian encoding of one public word, equal to Rust `u64::to_le_bytes()`.
    function word64(uint64 x) internal pure returns (bytes8) {
        x = ((x & 0x00ff00ff00ff00ff) << 8) | ((x >> 8) & 0x00ff00ff00ff00ff);
        x = ((x & 0x0000ffff0000ffff) << 16) | ((x >> 16) & 0x0000ffff0000ffff);
        return bytes8((x << 32) | (x >> 32));
    }

    /// @notice Public values hash of raw words, equal to Rust `blueprint_keccak_hash(&[u64])`.
    function hashWords(uint64[] memory words) internal pure returns (bytes32) {
        // Each store writes 32 bytes, so leave room for the last one and trim it afterwards.
        bytes memory payload = new bytes(8 * words.length + 24);
        for (uint256 i; i < words.length; ++i) {
            bytes32 word = word64(words[i]);
            assembly ("memory-safe") {
                mstore(add(add(payload, 32), shl(3, i)), word)
            }
        }
        assembly ("memory-safe") {
            mstore(payload, sub(mload(payload), 24))
        }
        return hash(payload);
    }
}
