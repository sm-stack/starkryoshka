// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

/// @notice Deploy the 512 raw setup digests after a one-byte STOP prefix.
/// @dev The PCS constructor checks the exact payload length and reconstructed root.
contract FrontierData {
    constructor(bytes memory payload) {
        bytes memory runtime = bytes.concat(hex"00", payload);
        assembly ("memory-safe") { return(add(runtime, 32), mload(runtime)) }
    }
}
