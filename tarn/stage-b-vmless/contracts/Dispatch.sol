// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {REDUCTION, OPENING} from "./src/generated/Targets.sol";

/// The registry pins both Tarn deployments and this forwarding runtime.
/// The reduction authenticates the original ABI frame including its exact
/// padded length. Only its own 74 return words can occupy the internal suffix.
contract Dispatch {
    fallback() external {
        address first = REDUCTION;
        address last = OPENING;
        bytes32 openingOk = keccak256("starkryoshka/vmless/opening/ok/v1");
        assembly ("memory-safe") {
            let data := mload(0x40)
            let size := calldatasize()
            calldatacopy(data, 0, size)
            if iszero(staticcall(gas(), first, data, size, add(data, size), 2368)) { revert(0, 0) }
            if iszero(eq(returndatasize(), 2368)) { revert(0, 0) }
            if iszero(staticcall(gas(), last, data, add(size, 2368), data, 32)) { revert(0, 0) }
            if iszero(eq(returndatasize(), 32)) { revert(0, 0) }
            if iszero(eq(mload(data), openingOk)) { revert(0, 0) }
            mstore(data, 1)
            return(data, 32)
        }
    }
}
