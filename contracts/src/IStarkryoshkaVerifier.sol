// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.28;

/// @notice Application-facing subset of ProgramChainRegistry. Both calls revert on failure.
interface IStarkryoshkaVerifier {
    /// @notice Verify a raw Stage B proof for the pinned VM, chain, inner key and public hash.
    function verifyFor(uint8 zkvm, uint32 chainIndex, bytes32 vkey, bytes32 publicValuesHash, bytes calldata proof)
        external
        view
        returns (bool);

    /// @notice Resolve a registered program chain key and return its index and canonical inner key.
    /// @dev Check both returned values against application policy.
    function verify(uint8 zkvm, bytes32 programVkey, bytes32 publicValuesHash, bytes calldata proof)
        external
        view
        returns (uint32 chainIndex, bytes32 vkey);
}

/// @notice Low-level Dispatch ABI at the registry's core address.
/// @dev The caller must authenticate the program chain key independently.
interface IStarkryoshkaCore {
    /// @param input abi.encodePacked(uint256(zkvm), programVkey, publicValuesHash, proof).
    /// @return Exactly one word equal to 1 on success.
    function verify(bytes calldata input) external view returns (uint256);
}
