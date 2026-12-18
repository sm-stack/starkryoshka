// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {WrapperParams as P} from "./generated/WrapperParams.sol";
import {Proth192 as F} from "./Proth192.sol";

/// @notice Fixed tensor contractions for one inner policy. Each page is
/// STOP-prefixed ABI data. No program bytes or weights come from the proof.
contract StageBProjection {
    error InvalidMap();
    uint8 public immutable innerMode;
    bytes32 public immutable mapHash;
    address[] private pages;

    constructor(uint8 mode, address[] memory data) {
        bytes32 root = mode == 0 ? P.B_NONZK : P.B_ZK;
        if (mode > 1 || digest(data) != root) revert InvalidMap();
        innerMode = mode;
        mapHash = root;
        pages = data;
    }

    function digest(address[] memory data) private view returns (bytes32 h) {
        for (uint256 i; i < data.length; ++i) {
            h = keccak256(abi.encodePacked(h, data[i].codehash));
        }
    }

    /// @dev One field multiply-add. Each address fits in 12 bits.
    function step(uint256[4096] memory v, uint256 op) private pure {
        v[(op >> 36) & 4095] = addmod(mulmod(v[op & 4095], v[(op >> 12) & 4095], F.P), v[(op >> 24) & 4095], F.P);
    }

    function evaluate(uint256[4096] memory v) private view returns (uint256) {
        address[] memory data = pages;
        if (digest(data) != mapHash) revert InvalidMap();
        uint256 remaining;
        uint256 result;
        uint256 next = 169;
        for (uint256 i; i < data.length; ++i) {
            uint256[] memory words = abi.decode(data[i].code, (uint256[]));
            uint256 j;
            if (i == 0) {
                remaining = words[0];
                result = words[1];
                j = 2;
            }
            for (; j < words.length && remaining != 0; ++j) {
                v[next++] = words[j];
                --remaining;
            }
            for (; j < words.length; ++j) {
                uint256 word = words[j];
                step(v, word);
                step(v, word >> 48);
                step(v, word >> 96);
                step(v, word >> 144);
                step(v, word >> 192);
            }
        }
        return v[result];
    }

    /// @notice Evaluate the batched linear map on the WHIR terminal tensor.
    function project(
        uint256[] calldata z,
        uint256 a,
        uint256[] calldata coins,
        uint256[] calldata poly,
        bytes32 key,
        bytes32 output
    ) external view returns (uint256) {
        if (z.length != 17 || coins.length != 17 || poly.length != 128) revert InvalidMap();
        uint256[4096] memory v;
        v[1] = 1;
        for (uint256 i; i < 17; ++i) {
            v[2 + i] = z[i];
        }
        for (uint256 i; i < 10; ++i) {
            v[19 + i] = coins[i];
        }
        for (uint256 i; i < 128; ++i) {
            v[29 + i] = poly[i];
        }
        v[157] = 1;
        for (uint256 i = 1; i < 4; ++i) {
            v[157 + i] = mulmod(v[156 + i], a, F.P);
        }
        for (uint256 i; i < 8; ++i) {
            bytes32 x = i < 4 ? key : output;
            uint256 lane = (uint256(x) >> (192 - 64 * (i % 4))) & type(uint64).max;
            if (lane >= 0xffffffff00000001) revert InvalidMap();
            v[161 + i] = lane;
        }
        return evaluate(v);
    }
}
