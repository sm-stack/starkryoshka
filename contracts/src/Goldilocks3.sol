// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

/// @notice Canonical Goldilocks arithmetic and its cubic extension Fp[u]/(u^3 - u - 1).
/// @dev An extension element is one packed word c0 << 128 | c1 << 64 | c2 with every
/// coefficient below P. The low 24 bytes are exactly the wire encoding c0 || c1 || c2,
/// so calldata decoding, transcript absorption and equality are single-word operations.
/// A base element x embeds as x << 128. Arithmetic inputs must be canonical.
library Goldilocks3 {
    uint256 internal constant P = 0xffffffff00000001;
    uint256 internal constant ONE = 1 << 128;
    uint256 internal constant HALF = (P + 1) / 2;
    uint32 internal constant TWO_ADICITY = 32;
    /// @dev COSET_SHIFT^((P - 1) >> 32), a primitive root of order 2^32.
    uint256 internal constant TWO_ADIC_GENERATOR = 0x185629dcda58878c;
    uint256 internal constant COSET_SHIFT = 7;

    error NonCanonical();
    error ShortField();
    error ZeroInverse();
    error InvalidOrder();
    error ModexpFailed();

    // ---------------------------------------------------------------- base field

    function baseAdd(uint256 a, uint256 b) internal pure returns (uint256 r) {
        assembly ("memory-safe") { r := addmod(a, b, P) }
    }

    function baseSub(uint256 a, uint256 b) internal pure returns (uint256 r) {
        assembly ("memory-safe") { r := addmod(a, sub(P, b), P) }
    }

    function baseMul(uint256 a, uint256 b) internal pure returns (uint256 r) {
        assembly ("memory-safe") { r := mulmod(a, b, P) }
    }

    function baseNeg(uint256 a) internal pure returns (uint256 r) {
        assembly ("memory-safe") { r := mul(iszero(iszero(a)), sub(P, a)) }
    }

    function basePow(uint256 x, uint256 n) internal pure returns (uint256 r) {
        assembly ("memory-safe") {
            r := 1
            for {} n { n := shr(1, n) } {
                if and(n, 1) { r := mulmod(r, x, P) }
                x := mulmod(x, x, P)
            }
        }
    }

    /// @dev x^(P-2) with 8-byte operands at the modexp precompile.
    function baseInv(uint256 x) internal view returns (uint256 r) {
        if (x == 0) revert ZeroInverse();
        if (x >= P) revert NonCanonical();
        bool ok;
        assembly ("memory-safe") {
            let ptr := mload(0x40)
            mstore(ptr, 8)
            mstore(add(ptr, 32), 8)
            mstore(add(ptr, 64), 8)
            mstore(add(ptr, 96), shl(192, x))
            mstore(add(ptr, 104), shl(192, sub(P, 2)))
            mstore(add(ptr, 112), shl(192, P))
            ok := staticcall(gas(), 5, ptr, 120, 0, 8)
            ok := and(ok, eq(returndatasize(), 8))
            r := shr(192, mload(0))
        }
        if (!ok) revert ModexpFailed();
    }

    /// @dev Return a fresh array, reusing its slots for prefix products.
    function baseBatchInv(uint256[] memory values) internal view returns (uint256[] memory out) {
        uint256 n = values.length;
        out = new uint256[](n);
        if (n == 0) return out;
        uint256 product = values[0];
        assembly ("memory-safe") {
            for { let i := 64 } iszero(gt(i, shl(5, n))) { i := add(i, 32) } {
                mstore(add(out, i), product)
                product := mulmod(product, mload(add(values, i)), P)
            }
        }
        uint256 inverse = baseInv(product);
        assembly ("memory-safe") {
            for { let i := shl(5, n) } gt(i, 32) { i := sub(i, 32) } {
                mstore(add(out, i), mulmod(inverse, mload(add(out, i)), P))
                inverse := mulmod(inverse, mload(add(values, i)), P)
            }
            mstore(add(out, 32), inverse)
        }
    }

    /// @notice Canonical root of order 2^logN.
    function twoAdicRootOfUnity(uint32 logN) internal pure returns (uint256 r) {
        if (logN > TWO_ADICITY) revert InvalidOrder();
        r = TWO_ADIC_GENERATOR;
        assembly ("memory-safe") {
            for { let i := logN } lt(i, 32) { i := add(i, 1) } { r := mulmod(r, r, P) }
        }
    }

    /// @notice COSET_SHIFT^(2^steps) for the supported domain sizes.
    function cosetShiftPow2(uint32 steps) internal pure returns (uint256 r) {
        if (steps > 63) revert InvalidOrder();
        r = COSET_SHIFT;
        assembly ("memory-safe") {
            for { let i } lt(i, steps) { i := add(i, 1) } { r := mulmod(r, r, P) }
        }
    }

    function decodeBase(bytes calldata data, uint256 offset) internal pure returns (uint256 value) {
        if (offset > data.length || data.length - offset < 8) revert ShortField();
        assembly ("memory-safe") { value := shr(192, calldataload(add(data.offset, offset))) }
        if (value >= P) revert NonCanonical();
    }

    // ----------------------------------------------------------- extension field

    function fromBase(uint256 x) internal pure returns (uint256) {
        return x << 128;
    }

    function isCanonical(uint256 e) internal pure returns (bool ok) {
        assembly ("memory-safe") {
            ok := and(
                and(iszero(shr(192, e)), lt(shr(128, e), P)),
                and(lt(shr(192, shl(128, e)), P), lt(shr(192, shl(192, e)), P))
            )
        }
    }

    function checkCanonical(uint256 e) internal pure {
        if (!isCanonical(e)) revert NonCanonical();
    }

    function add(uint256 a, uint256 b) internal pure returns (uint256 r) {
        assembly ("memory-safe") {
            r := or(
                or(
                    shl(128, addmod(shr(128, a), shr(128, b), P)),
                    shl(64, addmod(shr(192, shl(128, a)), shr(192, shl(128, b)), P))
                ),
                addmod(shr(192, shl(192, a)), shr(192, shl(192, b)), P)
            )
        }
    }

    function sub(uint256 a, uint256 b) internal pure returns (uint256 r) {
        assembly ("memory-safe") {
            r := or(
                or(
                    shl(128, addmod(shr(128, a), sub(P, shr(128, b)), P)),
                    shl(64, addmod(shr(192, shl(128, a)), sub(P, shr(192, shl(128, b))), P))
                ),
                addmod(shr(192, shl(192, a)), sub(P, shr(192, shl(192, b))), P)
            )
        }
    }

    function neg(uint256 a) internal pure returns (uint256) {
        return sub(0, a);
    }

    function double(uint256 a) internal pure returns (uint256) {
        return add(a, a);
    }

    /// @dev Schoolbook product. Each t_i is a plain sum of 64x64-bit products, so
    /// folding u^3 = u + 1 and u^4 = u^2 + u needs one reduction per coefficient.
    function mul(uint256 a, uint256 b) internal pure returns (uint256 r) {
        assembly ("memory-safe") {
            let a0 := shr(128, a)
            let a1 := shr(192, shl(128, a))
            let a2 := shr(192, shl(192, a))
            let b0 := shr(128, b)
            let b1 := shr(192, shl(128, b))
            let b2 := shr(192, shl(192, b))
            let t3 := add(mul(a1, b2), mul(a2, b1))
            let t4 := mul(a2, b2)
            r := or(
                or(
                    shl(128, mod(add(mul(a0, b0), t3), P)),
                    shl(64, mod(add(add(mul(a0, b1), mul(a1, b0)), add(t3, t4)), P))
                ),
                mod(add(add(mul(a0, b2), mul(a1, b1)), add(mul(a2, b0), t4)), P)
            )
        }
    }

    function square(uint256 a) internal pure returns (uint256) {
        return mul(a, a);
    }

    /// @dev a * x + b * y with a single reduction per coefficient.
    function mulAdd(uint256 a, uint256 x, uint256 b, uint256 y) internal pure returns (uint256 r) {
        assembly ("memory-safe") {
            let a0 := shr(128, a)
            let a1 := shr(192, shl(128, a))
            let a2 := shr(192, shl(192, a))
            let x0 := shr(128, x)
            let x1 := shr(192, shl(128, x))
            let x2 := shr(192, shl(192, x))
            let b0 := shr(128, b)
            let b1 := shr(192, shl(128, b))
            let b2 := shr(192, shl(192, b))
            let y0 := shr(128, y)
            let y1 := shr(192, shl(128, y))
            let y2 := shr(192, shl(192, y))
            let t3 := add(add(mul(a1, x2), mul(a2, x1)), add(mul(b1, y2), mul(b2, y1)))
            let t4 := add(mul(a2, x2), mul(b2, y2))
            let c0 := add(add(mul(a0, x0), mul(b0, y0)), t3)
            let c1 := add(add(add(mul(a0, x1), mul(a1, x0)), add(mul(b0, y1), mul(b1, y0))), add(t3, t4))
            let c2 :=
                add(
                    add(add(mul(a0, x2), mul(a1, x1)), add(mul(a2, x0), mul(b0, y2))),
                    add(add(mul(b1, y1), mul(b2, y0)), t4)
                )
            r := or(or(shl(128, mod(c0, P)), shl(64, mod(c1, P))), mod(c2, P))
        }
    }

    /// @dev Multiply by a canonical base element.
    function scale(uint256 a, uint256 x) internal pure returns (uint256 r) {
        assembly ("memory-safe") {
            r := or(
                or(shl(128, mulmod(shr(128, a), x, P)), shl(64, mulmod(shr(192, shl(128, a)), x, P))),
                mulmod(shr(192, shl(192, a)), x, P)
            )
        }
    }

    /// @dev Multiply by u, using u^3 = u + 1.
    function mulU(uint256 a) internal pure returns (uint256 r) {
        assembly ("memory-safe") {
            let c := shr(192, shl(192, a))
            r := or(or(shl(128, c), shl(64, addmod(shr(128, a), c, P))), shr(192, shl(128, a)))
        }
    }

    function lerp(uint256 a, uint256 b, uint256 r) internal pure returns (uint256) {
        return add(a, mul(r, sub(b, a)));
    }

    /// @dev x^(2^k) by repeated squaring.
    function pow2k(uint256 x, uint256 k) internal pure returns (uint256) {
        for (uint256 i; i < k; ++i) {
            x = mul(x, x);
        }
        return x;
    }

    function pow(uint256 x, uint256 n) internal pure returns (uint256 r) {
        r = ONE;
        while (n != 0) {
            if (n & 1 != 0) r = mul(r, x);
            x = mul(x, x);
            n >>= 1;
        }
    }

    /// @dev Adjugate of multiplication by a + b u + c u^2 and one base inversion.
    function inv(uint256 e) internal view returns (uint256) {
        uint256 x;
        uint256 y;
        uint256 z;
        uint256 norm;
        assembly ("memory-safe") {
            let a := shr(128, e)
            let b := shr(192, shl(128, e))
            let c := shr(192, shl(192, e))
            let d := addmod(a, c, P)
            let bc := addmod(b, c, P)
            x := addmod(mulmod(d, d, P), sub(P, mulmod(b, bc, P)), P)
            y := addmod(mulmod(c, bc, P), sub(P, mulmod(b, d, P)), P)
            z := addmod(mulmod(b, b, P), sub(P, mulmod(c, d, P)), P)
            norm := addmod(addmod(mulmod(a, x, P), mulmod(c, y, P), P), mulmod(b, z, P), P)
        }
        return scale(x << 128 | y << 64 | z, baseInv(norm));
    }

    /// @dev Reject truncation and any coefficient at or above P.
    function decodeExt(bytes calldata data, uint256 offset) internal pure returns (uint256 value) {
        if (offset > data.length || data.length - offset < 24) revert ShortField();
        assembly ("memory-safe") { value := shr(64, calldataload(add(data.offset, offset))) }
        if (!isCanonical(value)) revert NonCanonical();
    }

    /// @notice Rejection sample the first 24 digest bytes as three canonical coefficients.
    function sampleFromDigest(bytes32 digest) internal pure returns (bool ok, uint256 value) {
        value = uint256(digest) >> 64;
        ok = isCanonical(value);
    }
}
