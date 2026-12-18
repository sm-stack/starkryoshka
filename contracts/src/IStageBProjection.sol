// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

interface IStageBProjection {
    function innerMode() external view returns (uint8);
    function mapHash() external view returns (bytes32);
    function project(
        uint256[] calldata z,
        uint256 a,
        uint256[] calldata coins,
        uint256[] calldata poly,
        bytes32 key,
        bytes32 output
    ) external view returns (uint256);
}
