// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

/// @notice Fixed layout of the narrow Stage B trace for both production Stage A policies.
/// @dev Mirrors starkryoshka_circuit_dsl::stage_b::layout::Shape. Permutation p occupies rows
/// 3p..3p+2. Positions are permutation (block) indices unless named rows.
library StageBShape {
    struct Shape {
        uint256 zk;
        uint256 n;
        uint256 q0;
        uint256 q1;
        uint256 work0;
        uint256 work1;
        uint256 levels;
        uint256 nt;
        uint256 np;
        uint256 omega0;
        uint256 omega1;
    }

    function forMode(uint8 mode) internal pure returns (Shape memory s) {
        if (mode == 0) {
            s = Shape(0, 16, 20, 15, 26, 24, 11, 103, 608, 0x10d78dd8915a171d, 0xed41d05b78d6e286);
        } else {
            s = Shape(1, 17, 18, 14, 26, 24, 12, 137, 631, 0xdfa8c93ba46d2666, 0x59049500004a4485);
        }
    }

    function q(Shape memory s, uint256 r) internal pure returns (uint256) {
        return r == 0 ? s.q0 : s.q1;
    }

    function leaf(uint256 r) internal pure returns (uint256) {
        return 3 + r;
    }

    function chainLen(Shape memory s, uint256 r) internal pure returns (uint256) {
        return 3 + r + s.levels;
    }

    function chain(Shape memory s, uint256 r, uint256 j) internal pure returns (uint256) {
        uint256 start = r == 0 ? s.nt : s.nt + s.q0 * chainLen(s, 0);
        return start + j * chainLen(s, r);
    }

    function foldRow(Shape memory s, uint256 r, uint256 j) internal pure returns (uint256) {
        return 3 * s.np + 2 * (r * (s.q0 + 1) + j);
    }

    function message(Shape memory s, uint256 j, uint256 half) internal pure returns (uint256) {
        return 6 + s.zk + 2 * j + half;
    }

    function maskEval(Shape memory s) internal pure returns (uint256) {
        return message(s, 12, 0);
    }

    function terminal(Shape memory s, uint256 half) internal pure returns (uint256) {
        return message(s, 12, 0) + s.zk + half;
    }

    function wire(Shape memory s) internal pure returns (uint256) {
        return terminal(s, 1) + 1;
    }

    function batching(Shape memory s) internal pure returns (uint256) {
        return terminal(s, 1) + 2;
    }

    function fold(Shape memory s, uint256 i) internal pure returns (uint256) {
        if (i < 5) return batching(s) + 1 + i;
        if (i < 9) return shift(s, 0, 0) + shifts(s, 0) + i - 5;
        return shift(s, 1, 0) + shifts(s, 1) + i - 9;
    }

    function root1(Shape memory s) internal pure returns (uint256) {
        return batching(s) + 6;
    }

    function answer(Shape memory s) internal pure returns (uint256) {
        return batching(s) + 7;
    }

    function nonce(Shape memory s, uint256 r) internal pure returns (uint256) {
        return r == 0 ? batching(s) + 8 : finalBlock(s, 0) + finals(s);
    }

    function shifts(Shape memory s, uint256 r) internal pure returns (uint256) {
        return (q(s, r) + 3) / 4;
    }

    function shift(Shape memory s, uint256 r, uint256 b) internal pure returns (uint256) {
        return nonce(s, r) + q(s, r) / 4 + 1 + b;
    }

    function finals(Shape memory s) internal pure returns (uint256) {
        return (uint256(1) << (s.n - 9)) / 4;
    }

    function finalBlock(Shape memory s, uint256 b) internal pure returns (uint256) {
        return fold(s, 8) + 1 + b;
    }

    function put(uint256[3][12] memory t, uint256 i, uint256 start, uint256 step, uint256 count) private pure {
        t[i][0] = start;
        t[i][1] = step;
        t[i][2] = count;
    }

    /// @dev Arithmetic progression (start, step, count) of each selector.
    function selectors(Shape memory s) internal pure returns (uint256[3][12] memory t) {
        uint256 c1 = chain(s, 1, 0);
        uint256 f0 = foldRow(s, 0, 0);
        uint256 f1 = foldRow(s, 1, 0);
        put(t, 0, 0, 3, s.np);
        put(t, 1, 1, 3, s.np);
        put(t, 2, 2, 3, s.np);
        put(t, 3, 2, 3, s.nt - 1);
        put(t, 4, 3 * s.nt + 2, 3, s.np - s.nt - 1);
        put(t, 5, 3 * s.nt + 2, 3, c1 - s.nt);
        put(t, 6, 3 * c1 + 2, 3, s.np - c1);
        put(t, 7, 3 * c1 - 1, 3, s.np - c1);
        put(t, 8, f0, 2, s.q0 + 1);
        put(t, 9, f1, 2, s.q1 + 1);
        put(t, 10, f0 + 1, 2, s.q0 + 1);
        put(t, 11, f1 + 1, 2, s.q1 + 1);
    }
}
