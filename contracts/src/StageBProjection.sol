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

    // Each bundle operates in order, so a later dot may reuse a
    // register written by the preceding one. All indices are 11 bits.
    function product(uint256[2048] memory v, uint256 op) private pure returns (uint256) {
        return mulmod(v[op & 2047], v[(op >> 11) & 2047], F.P);
    }

    function multiply(uint256[2048] memory v, uint256 op) private pure {
        v[op & 2047] = product(v, op >> 11);
    }

    function dot(uint256[2048] memory v, uint256 op, uint256 n) private pure {
        uint256 dst = op & 2047;
        uint256 acc = v[(op >> 11) & 2047];
        for (uint256 j; j < n; ++j) {
            op >>= 22;
            acc = addmod(acc, product(v, op), F.P);
        }
        v[dst] = acc;
    }

    function execute(uint256[2048] memory v, uint256 word) private pure {
        uint256 kind = word >> 253;
        if (kind == 0) {
            for (uint256 j; j < 7; ++j) {
                multiply(v, word);
                word >>= 33;
            }
        } else if (kind == 1) {
            for (uint256 j; j < 5; ++j) {
                dot(v, word, 1);
                word >>= 44;
            }
            multiply(v, word);
        } else if (kind == 2) {
            dot(v, word, 2);
            dot(v, word >> 66, 2);
            dot(v, word >> 132, 2);
            multiply(v, word >> 198);
        } else if (kind == 3) {
            dot(v, word, 4);
            dot(v, word >> 110, 4);
            multiply(v, word >> 220);
        } else if (kind == 4) {
            dot(v, word, 10);
        } else {
            revert InvalidMap();
        }
    }

    function evaluate(uint256[2048] memory v) private view returns (uint256) {
        address[] memory data = pages;
        if (digest(data) != mapHash) revert InvalidMap();
        uint256 result;
        for (uint256 i; i < data.length; ++i) {
            uint256[] memory words = abi.decode(data[i].code, (uint256[]));
            uint256 j;
            if (i == 0) {
                // The literal pool fits on the first page in both modes.
                uint256 end = 296 + words[0];
                result = words[1];
                j = 2;
                for (uint256 dst = 296; dst < end; dst += 4) {
                    uint256 a = words[j++];
                    uint256 b = words[j++];
                    uint256 c = words[j++];
                    v[dst] = a >> 64;
                    v[dst + 1] = (a & type(uint64).max) << 128 | b >> 128;
                    v[dst + 2] = (b & type(uint128).max) << 64 | c >> 192;
                    v[dst + 3] = c & type(uint192).max;
                }
            }
            for (; j < words.length; ++j) {
                execute(v, words[j]);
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
        if (z.length != 17 || coins.length != 17 || poly.length != 256) revert InvalidMap();
        uint256[2048] memory v;
        v[1] = 1;
        for (uint256 i; i < 17; ++i) {
            v[2 + i] = z[i];
        }
        for (uint256 i; i < 9; ++i) {
            v[19 + i] = coins[i];
        }
        for (uint256 i; i < 256; ++i) {
            v[28 + i] = poly[i];
        }
        v[284] = 1;
        for (uint256 i = 1; i < 4; ++i) {
            v[284 + i] = mulmod(v[283 + i], a, F.P);
        }
        for (uint256 i; i < 8; ++i) {
            bytes32 x = i < 4 ? key : output;
            uint256 lane = (uint256(x) >> (192 - 64 * (i % 4))) & type(uint64).max;
            if (lane >= 0xffffffff00000001) revert InvalidMap();
            v[288 + i] = lane;
        }
        return evaluate(v);
    }
}
