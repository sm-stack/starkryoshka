// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {Poseidon2Keys} from "./Poseidon2Keys.sol";

/// @notice The width-16 Goldilocks Poseidon2 of `crates/transcript` and the RVM program-chain step.
/// @dev Same rounds as `Poseidon2::permute`: the external layer, four full rounds, 22 partial rounds,
/// four full rounds, S-box `x^7`. Lanes are canonical (`< p`) on entry and exit.
library Poseidon2Goldilocks {
    uint256 internal constant P = 0xffffffff00000001;
    /// Capacity of an eight-cell Merkle leaf (`merkle::quaternary::LEAF`, lane 0).
    uint256 internal constant LEAF = 0x4c45414600000001;

    /// @notice Permute the 16 lanes of `s` in place.
    function permute(uint256[16] memory s) internal pure {
        bytes memory keys = Poseidon2Keys.KEYS;
        bytes memory diag = Poseidon2Keys.DIAG;
        assembly ("memory-safe") {
            function sbox(x, k) -> y {
                let p := 0xffffffff00000001
                let a := addmod(x, k, p)
                let b := mulmod(a, a, p)
                y := mulmod(mulmod(mulmod(b, b, p), b, p), a, p)
            }
            // `M4` on each block of four, then add the column sums of the blocks.
            function external(st) {
                let c0 := 0
                let c1 := 0
                let c2 := 0
                let c3 := 0
                for { let i := 0 } lt(i, 4) { i := add(i, 1) } {
                    let q := add(st, mul(i, 128))
                    let a := mload(q)
                    let b := mload(add(q, 32))
                    let c := mload(add(q, 64))
                    let d := mload(add(q, 96))
                    let ab := add(a, b)
                    let cd := add(c, d)
                    let t := add(ab, cd)
                    let o0 := add(add(t, b), ab)
                    let o1 := add(add(t, b), add(c, c))
                    let o2 := add(add(t, d), cd)
                    let o3 := add(add(t, d), add(a, a))
                    mstore(q, o0)
                    mstore(add(q, 32), o1)
                    mstore(add(q, 64), o2)
                    mstore(add(q, 96), o3)
                    c0 := add(c0, o0)
                    c1 := add(c1, o1)
                    c2 := add(c2, o2)
                    c3 := add(c3, o3)
                }
                let p := 0xffffffff00000001
                for { let i := 0 } lt(i, 4) { i := add(i, 1) } {
                    let q := add(st, mul(i, 128))
                    mstore(q, addmod(mload(q), c0, p))
                    mstore(add(q, 32), addmod(mload(add(q, 32)), c1, p))
                    mstore(add(q, 64), addmod(mload(add(q, 64)), c2, p))
                    mstore(add(q, 96), addmod(mload(add(q, 96)), c3, p))
                }
            }
            function full(st, k0) {
                for { let i := 0 } lt(i, 16) { i := add(i, 1) } {
                    let q := add(st, mul(i, 32))
                    mstore(q, sbox(mload(q), shr(192, mload(add(k0, mul(i, 8))))))
                }
                external(st)
            }
            let p := 0xffffffff00000001
            let kp := add(keys, 32)
            let dp := add(diag, 32)
            external(s)
            for { let r := 0 } lt(r, 4) { r := add(r, 1) } { full(s, add(kp, mul(r, 128))) }
            for { let r := 0 } lt(r, 22) { r := add(r, 1) } {
                mstore(s, sbox(mload(s), shr(192, mload(add(kp, add(512, mul(r, 8)))))))
                let sum := 0
                for { let i := 0 } lt(i, 16) { i := add(i, 1) } { sum := add(sum, mload(add(s, mul(i, 32)))) }
                for { let i := 0 } lt(i, 16) { i := add(i, 1) } {
                    let q := add(s, mul(i, 32))
                    mstore(q, addmod(sum, mulmod(shr(192, mload(add(dp, mul(i, 8)))), mload(q), p), p))
                }
            }
            for { let r := 0 } lt(r, 4) { r := add(r, 1) } { full(s, add(kp, add(688, mul(r, 128)))) }
        }
    }

    /// @notice The four big-endian lanes of 32 bytes, each reduced modulo `p` (lane 0 most significant).
    function lanes(bytes32 x) internal pure returns (uint256[4] memory w) {
        for (uint256 i = 0; i < 4; ++i) {
            w[i] = uint64(uint256(x) >> (192 - 64 * i)) % P;
        }
    }

    /// @notice The encoding of four canonical lanes.
    function encode(uint256[4] memory w) internal pure returns (bytes32) {
        return bytes32((w[0] << 192) | (w[1] << 128) | (w[2] << 64) | w[3]);
    }

    /// @notice The canonical form of 32 bytes: the encoding of their lanes.
    function canonical(bytes32 x) internal pure returns (bytes32) {
        return encode(lanes(x));
    }

    /// @notice Whether all four lanes of `x` are below `p`.
    function isCanonical(bytes32 x) internal pure returns (bool) {
        return canonical(x) == x;
    }

    /// @notice `registry::step`: the eight-cell leaf digest of a program digest and a key's lanes.
    function step(bytes32 program, bytes32 vkey) internal pure returns (bytes32) {
        uint256[4] memory a = lanes(program);
        uint256[4] memory b = lanes(vkey);
        uint256[16] memory s;
        s[12] = LEAF;
        s[0] = a[0];
        s[3] = a[1];
        s[6] = a[2];
        s[9] = a[3];
        permute(s);
        for (uint256 i = 0; i < 12; ++i) {
            s[i] = 0;
        }
        s[0] = b[0];
        s[3] = b[1];
        s[6] = b[2];
        s[9] = b[3];
        // The second block's first four lanes are added to the output.
        uint256 last0 = b[0];
        uint256 last3 = b[1];
        permute(s);
        uint256[4] memory d;
        d[0] = addmod(s[0], last0, P);
        d[1] = s[1];
        d[2] = s[2];
        d[3] = addmod(s[3], last3, P);
        return encode(d);
    }
}
