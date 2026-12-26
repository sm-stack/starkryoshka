// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.20;

interface IStageBRvmCore {
    function verify(bytes calldata) external view returns (uint256);
}
