// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

/// @notice Canonical 24-byte Proth191_3 arithmetic. Arithmetic inputs are residues below P.
library Proth192 {
    uint256 internal constant P = 0x600000000000000000000000000000000000000000000001;
    uint32 internal constant TWO_ADICITY = 189;
    uint256 internal constant TWO_ADIC_GENERATOR = 5;
    uint256 internal constant COSET_SHIFT = 2;

    error NonCanonical();
    error ShortField();
    error ZeroInverse();
    error InvalidOrder();

    function addMod(uint256 a, uint256 b) internal pure returns (uint256 result) {
        assembly ("memory-safe") { result := addmod(a, b, P) }
    }

    function subMod(uint256 a, uint256 b) internal pure returns (uint256 result) {
        assembly ("memory-safe") { result := addmod(a, sub(P, b), P) }
    }

    function mulMod(uint256 a, uint256 b) internal pure returns (uint256 result) {
        assembly ("memory-safe") { result := mulmod(a, b, P) }
    }

    function negMod(uint256 a) internal pure returns (uint256 result) {
        assembly ("memory-safe") { result := mul(iszero(iszero(a)), sub(P, a)) }
    }

    /// @dev A(k) = (x^3)^(2^k - 1). A(189)*x^2 = x^(P-2).
    function inv(uint256 x) internal pure returns (uint256 result) {
        if (x == 0) revert ZeroInverse();
        assembly ("memory-safe") {
            function sq3(v, p) -> r {
                r := mulmod(v, v, p)
                r := mulmod(r, r, p)
                r := mulmod(r, r, p)
            }
            function sq7(v, p) -> r {
                r := sq3(sq3(v, p), p)
                r := mulmod(r, r, p)
            }
            function sq14(v, p) -> r { r := sq7(sq7(v, p), p) }
            function sq28(v, p) -> r { r := sq14(sq14(v, p), p) }
            function sq63(v, p) -> r { r := sq7(sq28(sq28(v, p), p), p) }
            let x2 := mulmod(x, x, P)
            let a1 := mulmod(x2, x, P)
            let a2 := mulmod(mulmod(a1, a1, P), a1, P)
            let a3 := mulmod(mulmod(a2, a2, P), a1, P)
            let a6 := mulmod(sq3(a3, P), a3, P)
            let a7 := mulmod(mulmod(a6, a6, P), a1, P)
            let a14 := mulmod(sq7(a7, P), a7, P)
            let a28 := mulmod(sq14(a14, P), a14, P)
            let a56 := mulmod(sq28(a28, P), a28, P)
            let a63 := mulmod(sq7(a56, P), a7, P)
            let a126 := mulmod(sq63(a63, P), a63, P)
            let a189 := mulmod(sq63(a126, P), a63, P)
            result := mulmod(a189, x2, P)
        }
    }

    /// @dev Return a fresh array, reusing its slots for prefix products.
    function batchInv(uint256[] memory values) internal pure returns (uint256[] memory out) {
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
        uint256 inverse = inv(product);
        assembly ("memory-safe") {
            for { let i := shl(5, n) } gt(i, 32) { i := sub(i, 32) } {
                mstore(add(out, i), mulmod(inverse, mload(add(out, i)), P))
                inverse := mulmod(inverse, mload(add(values, i)), P)
            }
            mstore(add(out, 32), inverse)
        }
    }

    function decodeCanonical24(bytes calldata data, uint256 offset) internal pure returns (uint256 value) {
        if (offset > data.length || data.length - offset < 24) revert ShortField();
        assembly ("memory-safe") { value := shr(64, calldataload(add(data.offset, offset))) }
        if (value >= P) revert NonCanonical();
    }

    function sampleFromDigest(bytes32 digest) internal pure returns (bool ok, uint256 value) {
        assembly ("memory-safe") {
            value := and(shr(64, digest), sub(shl(191, 1), 1))
            ok := lt(value, P)
        }
    }

    function twoAdicRootOfUnity(uint32 logN) internal pure returns (uint256) {
        if (logN > TWO_ADICITY) revert InvalidOrder();
        return squareN(TWO_ADIC_GENERATOR, TWO_ADICITY - logN);
    }

    function cosetShiftAfterSquarings(uint32 steps) internal pure returns (uint256) {
        // The remaining order is three after 188 squarings.
        if (steps >= 188) steps = 188 + (steps - 188) % 2;
        return squareN(COSET_SHIFT, steps);
    }

    function squareN(uint256 x, uint32 steps) private pure returns (uint256) {
        for (uint32 i; i < steps; ++i) {
            x = mulMod(x, x);
        }
        return x;
    }
}
