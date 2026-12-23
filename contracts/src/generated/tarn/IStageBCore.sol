// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.20;

interface IStageBCore {
    function verify(bytes calldata) external view returns (bool);
}
