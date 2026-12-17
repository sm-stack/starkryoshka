// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

/// @notice Verifies a wrapper proof against the public statement shared with Rust.
interface IWrapperVerifier {
    /// @dev The mini-circuit returns false for other adapter IDs and reverts on invalid proofs or statements.
    /// @param zkvmId Adapter identifier (0 = ZisK, 1 = SP1, 2 = Airbender).
    /// @param programVkey Verification key identifying the guest program.
    /// @param publicValuesHash Commitment to the program's public values.
    /// @param proof Encoded wrapper proof.
    /// @return True only if the proof verifies for this statement.
    function verify(uint8 zkvmId, bytes32 programVkey, bytes32 publicValuesHash, bytes calldata proof)
        external
        view
        returns (bool);
}
