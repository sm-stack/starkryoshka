// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {Goldilocks3 as F} from "./Goldilocks3.sol";
import {Transcript as T} from "./Transcript.sol";
import {MerkleMultiProof as M} from "./MerkleMultiProof.sol";

/// @notice Keccak WHIR over Goldilocks^3. The caller pins the schedule, statement and setup.
/// @dev Field values are packed extension words, see Goldilocks3. Round-zero witness and
/// setup leaves hold 8-byte base elements, later leaves 24-byte extension elements.
/// When pruning, first pin (codeHash, setupRoot) with M.verifyFrontierContract, offset 1.
library WhirVerifier {
    error InvalidParams();
    error InvalidClaim();
    error InvalidRelation();
    error InvalidLength();

    struct Params {
        uint32 logDegree;
        uint32 logInvRate;
        bytes folds;
        bytes shrink;
        bytes queries;
        bytes grinding;
        bytes oods;
        uint8 batchSize;
        uint8 mode;
        uint8 frontierDepth;
        uint32 minDof;
    }

    struct Claim {
        uint256[] point;
        uint256 value;
        uint256 setup;
    }

    /// @dev Empty weights with zero offset and value denote absence.
    struct LinearClaim {
        uint32 offset;
        uint256[] weights;
        uint256 value;
    }

    struct Statement {
        bytes32 context;
        bytes32 setupRoot;
        bytes32 witnessRoot;
        Claim[] claims;
        LinearClaim linear;
        address frontier;
        bytes32 codeHash;
    }

    struct Term {
        uint256 x;
        uint256 weight;
        uint32 start;
    }

    struct State {
        bytes32 t;
        bytes32 root;
        uint256 alpha;
        uint256 beta;
        uint256 claim;
        uint256 cursor;
        uint32 used;
        uint32 domain;
        uint32 degree;
        uint256[] coins;
        Term[] terms;
        uint256 count;
        uint256[] finalPoly;
    }

    struct Round {
        uint32 index;
        uint32 begin;
        uint32 k;
        uint32 height;
        uint256 width;
        uint64[] draws;
        uint64[] indices;
        uint256[] points;
        uint256[] answers;
        uint256 oodPoint;
        uint256 oodValue;
    }

    uint256 private constant LOW = (1 << 128) - 1;

    function validate(Params memory p) private pure {
        uint256 m = p.folds.length;
        if (
            m < 2 || m > 4 || p.queries.length != m || p.shrink.length != m || p.grinding.length != m
                || p.oods.length != m - 1 || p.logDegree == 0 || p.logDegree > 20 || p.logInvRate == 0
                || p.logInvRate > 12 || p.mode > 1 || p.batchSize < 1 || p.batchSize > 2
                || (p.frontierDepth != 0 && (p.frontierDepth != 9 || p.batchSize != 2))
        ) revert InvalidParams();
        uint32 degree = p.logDegree + p.mode;
        uint32 domain = degree + p.logInvRate;
        if (domain > 32) revert InvalidParams();
        // Base-field exposure of the expanded private witness.
        uint256 exposure = 3 * 64;
        for (uint256 i; i < m; ++i) {
            uint32 k = uint8(p.folds[i]);
            uint32 delta = uint8(p.shrink[i]);
            uint256 q = uint8(p.queries[i]);
            if (
                k == 0 || k > 5 || k > degree || delta < 1 || delta > 2 || delta > k || domain - k > 32
                    || (i == 0 && domain - k < p.frontierDepth) || q == 0 || q > 32 || q > uint256(1) << (domain - k)
                    || uint8(p.grinding[i]) > 63 || (i + 1 < m && p.oods[i] != 0x01)
            ) revert InvalidParams();
            degree -= k;
            domain -= delta;
            exposure += (q << k) * (i == 0 ? 1 : 3) + 3 * (2 * k + (i == 0 ? 0 : 1));
        }
        if (
            degree > 8
                || (p.mode == 1
                    && (p.minDof < exposure + (uint256(3) << degree) || p.minDof > uint256(1) << p.logDegree))
        ) {
            revert InvalidParams();
        }
    }

    function frame(bytes memory data) private pure returns (bytes memory) {
        return abi.encodePacked(T.length32(data), data);
    }

    function base(Params memory p, bytes32 context) private pure returns (bytes32) {
        return keccak256(
            abi.encodePacked(
                hex"01",
                uint32(11),
                uint32(7),
                "whir/v2",
                uint32(32),
                context,
                uint32(4),
                p.logDegree,
                uint32(4),
                p.logInvRate,
                uint32(3),
                p.batchSize,
                uint8(3),
                p.frontierDepth,
                uint32(4),
                p.minDof,
                frame(p.folds),
                frame(p.shrink),
                frame(p.queries),
                frame(p.grinding),
                frame(p.oods)
            )
        );
    }

    function init(Params memory p, Statement memory s, bytes calldata proof, bool direct)
        private
        pure
        returns (State memory st)
    {
        validate(p);
        if (s.claims.length == 0 || s.claims.length > 64 || (p.batchSize == 1 && s.setupRoot != 0)) {
            revert InvalidClaim();
        }
        st.root = s.witnessRoot;
        st.degree = p.logDegree + p.mode;
        st.domain = st.degree + p.logInvRate;
        st.coins = new uint256[](st.degree);
        st.terms = new Term[](33 * (p.folds.length - 1));
        bytes32 t = T.initWithMode(0, 0, p.mode, base(p, s.context), s.setupRoot, abi.encodePacked(st.root));
        uint256[] memory pair = new uint256[](2);
        for (uint32 j; j < s.claims.length; ++j) {
            Claim memory c = s.claims[j];
            if (c.point.length != p.logDegree || (p.batchSize == 1 && c.setup != 0)) revert InvalidClaim();
            t = T.absorbFields(t, "point", j, c.point);
            pair[0] = c.value;
            pair[1] = c.setup;
            t = T.absorbFields(t, "values", j, pair);
        }
        uint256 fixedInner;
        LinearClaim memory l = s.linear;
        if (direct) {
            // The enclosing verifier derives a single linear functional
            // from context, in addition to the unit slot claim.
            t = T.absorbField(t, "direct", 0, l.value);
            st.claim = l.value;
        } else if (l.weights.length != 0) {
            if (l.weights.length + l.offset > uint256(1) << p.logDegree) revert InvalidClaim();
            // At most 64 point claims.
            // forge-lint: disable-next-line(unsafe-typecast)
            uint32 j = uint32(s.claims.length);
            t = T.absorb(t, "offset", j, abi.encodePacked(l.offset));
            t = T.absorbFields(t, "linear", j, l.weights);
            t = T.absorbField(t, "value", j, l.value);
            if (p.batchSize == 2) {
                fixedInner = field(st, proof);
                t = T.absorbField(t, "linear-setup", j, fixedInner);
            }
            st.claim = l.value;
        } else if (l.offset != 0 || l.value != 0) {
            revert InvalidClaim();
        }
        (t, st.alpha) = T.challengeField(t, "alpha", 0);
        (st.t, st.beta) = T.challengeField(t, "beta", 0);
        st.claim = F.add(st.claim, F.mul(st.alpha, fixedInner));
        for (uint256 j = s.claims.length; j > 0;) {
            Claim memory c = s.claims[--j];
            st.claim = F.add(F.mul(st.beta, st.claim), F.add(c.value, F.mul(st.alpha, c.setup)));
        }
    }

    function field(State memory st, bytes calldata proof) private pure returns (uint256 v) {
        v = F.decodeExt(proof, st.cursor);
        st.cursor += 24;
    }

    // Decode count canonical extension elements starting at offset.
    function readFinal(uint256[] memory out, bytes calldata proof, uint256 offset, uint256 count) private pure {
        if (offset > proof.length || (proof.length - offset) / 24 < count) revert F.ShortField();
        bool ok = true;
        assembly ("memory-safe") {
            let p := 0xffffffff00000001
            let src := add(proof.offset, offset)
            let end := add(out, shl(5, count))
            for { let at := add(out, 32) } iszero(gt(at, end)) { at := add(at, 32) } {
                let e := shr(64, calldataload(src))
                ok := and(ok, and(and(lt(shr(128, e), p), lt(shr(192, shl(128, e)), p)), lt(shr(192, shl(192, e)), p)))
                mstore(at, e)
                src := add(src, 24)
            }
        }
        if (!ok) revert F.NonCanonical();
    }

    function sumcheck(State memory st, bytes calldata proof, bool privateMode) private pure {
        uint32 j = st.used++;
        uint256 a = field(st, proof);
        uint256 b = F.sub(st.claim, a);
        uint256 c = field(st, proof);
        st.t = T.absorb(st.t, "sc", j, proof[st.cursor - 48:st.cursor]);
        uint256 r;
        (st.t, r) = T.challengeField(st.t, privateMode && j == 0 ? bytes("rho_zk") : bytes("fold"), j);
        if (privateMode && (r == 0 || r == F.ONE)) revert InvalidRelation();
        st.coins[j] = r;
        uint256 diff = F.sub(F.add(a, c), F.double(b));
        st.claim = F.add(F.lerp(a, b, r), F.scale(F.mul(F.mul(r, F.sub(r, F.ONE)), diff), F.HALF));
    }

    function ood(State memory st, uint32 i, uint32 domain) private pure returns (uint256 x) {
        uint256 shift = F.fromBase(F.cosetShiftPow2(domain));
        for (uint32 retry;; ++retry) {
            bytes32 digest = T.draw(st.t, "ood", i, 0, retry);
            bool ok;
            (ok, x) = F.sampleFromDigest(digest);
            if (ok) {
                uint256 y = F.pow2k(x, st.degree);
                if (y != F.ONE && F.pow2k(y, domain - st.degree) != shift) {
                    st.t = digest;
                    return x;
                }
            }
            if (retry == type(uint32).max) revert T.RetryOverflow();
        }
    }

    function horner(uint256[] memory poly, uint256 x) private pure returns (uint256 v) {
        for (uint256 j = poly.length; j != 0;) {
            v = F.add(F.mul(v, x), poly[--j]);
        }
    }

    // Horner's rule at an embedded base point, four coefficients per reduction.
    // Leading zero coefficients (the omitted direct-mode suffix) are skipped.
    function hornerBase(uint256[] memory poly, uint256 x) private pure returns (uint256 v) {
        assembly ("memory-safe") {
            let p := 0xffffffff00000001
            let c0 := 0
            let c1 := 0
            let c2 := 0
            let end := add(poly, shl(5, mload(poly)))
            for {} and(gt(end, poly), iszero(mload(end))) { end := sub(end, 32) } {}
            for { let r := and(shr(5, sub(end, poly)), 3) } r { r := sub(r, 1) } {
                let e := mload(end)
                c0 := addmod(mulmod(c0, x, p), shr(128, e), p)
                c1 := addmod(mulmod(c1, x, p), shr(192, shl(128, e)), p)
                c2 := addmod(mulmod(c2, x, p), shr(192, shl(192, e)), p)
                end := sub(end, 32)
            }
            let x2 := mulmod(x, x, p)
            let x3 := mulmod(x2, x, p)
            let x4 := mulmod(x2, x2, p)
            // Each step adds five products below 2^128 before one reduction.
            for {} gt(end, poly) { end := sub(end, 128) } {
                let e3 := mload(end)
                let e2 := mload(sub(end, 32))
                let e1 := mload(sub(end, 64))
                let e0 := mload(sub(end, 96))
                c0 := mod(
                    add(
                        add(mul(c0, x4), mul(shr(128, e3), x3)),
                        add(add(mul(shr(128, e2), x2), mul(shr(128, e1), x)), shr(128, e0))
                    ),
                    p
                )
                c1 := mod(
                    add(
                        add(mul(c1, x4), mul(shr(192, shl(128, e3)), x3)),
                        add(
                            add(mul(shr(192, shl(128, e2)), x2), mul(shr(192, shl(128, e1)), x)),
                            shr(192, shl(128, e0))
                        )
                    ),
                    p
                )
                c2 := mod(
                    add(
                        add(mul(c2, x4), mul(shr(192, shl(192, e3)), x3)),
                        add(
                            add(mul(shr(192, shl(192, e2)), x2), mul(shr(192, shl(192, e1)), x)),
                            shr(192, shl(192, e0))
                        )
                    ),
                    p
                )
            }
            v := or(or(shl(128, c0), shl(64, c1)), c2)
        }
    }

    function isBoolean(uint256 x) private pure returns (bool) {
        return x == 0 || x == F.ONE;
    }

    // Evaluate the folded equality tensor on the (at most 256) remaining slots.
    function initial(State memory st, uint256[] memory point, uint8 mode, bool scaled)
        private
        pure
        returns (uint256 v)
    {
        // Boolean high bits select one contiguous block of final coefficients.
        // Avoid expanding the equality tensor over its zero suffix branches.
        uint256 free = st.used - mode;
        uint256 end = point.length;
        uint256 offset;
        while (end > free && isBoolean(point[end - 1])) {
            --end;
            offset = offset * 2 + (point[end] == 0 ? 0 : 1);
        }
        offset <<= end - free;
        uint256[] memory weights = new uint256[](uint256(1) << (end - free));
        weights[0] = F.ONE;
        uint256 len = 1;
        uint256 factor = F.COSET_SHIFT;
        uint256 lift = 1;
        for (uint256 j; j < point.length; ++j) {
            uint256 lo = F.sub(F.ONE, point[j]);
            uint256 hi = scaled ? F.scale(point[j], factor) : point[j];
            if (j >= end) {
                if (scaled && point[j] == F.ONE) lift = F.baseMul(lift, factor);
            } else if (j + mode < st.used) {
                weights[0] = F.mul(weights[0], F.lerp(lo, hi, st.coins[j + mode]));
            } else {
                expand(weights, len, lo, hi);
                len *= 2;
            }
            factor = F.baseMul(factor, factor);
        }
        v = F.scale(dot(weights, st.finalPoly, offset, len), lift);
    }

    // Split each of the first len entries: w[l + len] = w[l] hi, w[l] = w[l] lo.
    function expand(uint256[] memory w, uint256 len, uint256 lo, uint256 hi) private pure {
        assembly ("memory-safe") {
            function efmul(x, y) -> z {
                let p := 0xffffffff00000001
                let x0 := shr(128, x)
                let x1 := shr(192, shl(128, x))
                let x2 := shr(192, shl(192, x))
                let y0 := shr(128, y)
                let y1 := shr(192, shl(128, y))
                let y2 := shr(192, shl(192, y))
                let t3 := add(mul(x1, y2), mul(x2, y1))
                let t4 := mul(x2, y2)
                z := or(
                    or(
                        shl(128, mod(add(mul(x0, y0), t3), p)),
                        shl(64, mod(add(add(mul(x0, y1), mul(x1, y0)), add(t3, t4)), p))
                    ),
                    mod(add(add(mul(x0, y2), mul(x1, y1)), add(mul(x2, y0), t4)), p)
                )
            }

            let gap := shl(5, len)
            let at := add(w, 32)
            for { let end := add(at, gap) } lt(at, end) { at := add(at, 32) } {
                let x := mload(at)
                mstore(add(at, gap), efmul(x, hi))
                mstore(at, efmul(x, lo))
            }
        }
    }

    // Inner product of a[0, len) with b[start, start + len), one reduction per coefficient.
    // Each term adds less than 2^131 per coefficient, far below 2^256 for these lengths.
    function dot(uint256[] memory a, uint256[] memory b, uint256 start, uint256 len) private pure returns (uint256 v) {
        if (len > a.length || start > b.length || b.length - start < len) revert InvalidClaim();
        assembly ("memory-safe") {
            let c0 := 0
            let c1 := 0
            let c2 := 0
            let pb := add(b, shl(5, add(start, 1)))
            let pa := add(a, 32)
            for { let end := add(pa, shl(5, len)) } lt(pa, end) {
                pa := add(pa, 32)
                pb := add(pb, 32)
            } {
                let x := mload(pa)
                let y := mload(pb)
                let x0 := shr(128, x)
                let x1 := shr(192, shl(128, x))
                let x2 := shr(192, shl(192, x))
                let y0 := shr(128, y)
                let y1 := shr(192, shl(128, y))
                let y2 := shr(192, shl(192, y))
                let t3 := add(mul(x1, y2), mul(x2, y1))
                let t4 := mul(x2, y2)
                c0 := add(c0, add(mul(x0, y0), t3))
                c1 := add(c1, add(add(mul(x0, y1), mul(x1, y0)), add(t3, t4)))
                c2 := add(c2, add(add(mul(x0, y2), mul(x1, y1)), add(mul(x2, y0), t4)))
            }
            let p := 0xffffffff00000001
            v := or(or(shl(128, mod(c0, p)), shl(64, mod(c1, p))), mod(c2, p))
        }
    }

    // Fold only the live interval. An odd left edge has an implicit zero
    // sibling, and the first private coin handles the paired projection.
    function linearInner(State memory st, LinearClaim memory l, uint8 mode) private pure returns (uint256 result) {
        uint256 first = l.offset;
        uint256 len = l.weights.length;
        if (len == 0) return 0;
        uint256[] memory w = new uint256[](len);
        uint256[] memory src = l.weights;
        uint256[] memory coins = st.coins;
        uint256 used = st.used;
        if (mode == 1) {
            // Entry i is lifted by 1 - c - c g^(offset + i).
            uint256 c = coins[0];
            uint256 lift = F.sub(F.ONE, c);
            uint256 factor = F.basePow(F.COSET_SHIFT, first);
            assembly ("memory-safe") {
                function efmul(x, y) -> z {
                    let p := 0xffffffff00000001
                    let x0 := shr(128, x)
                    let x1 := shr(192, shl(128, x))
                    let x2 := shr(192, shl(192, x))
                    let y0 := shr(128, y)
                    let y1 := shr(192, shl(128, y))
                    let y2 := shr(192, shl(192, y))
                    let t3 := add(mul(x1, y2), mul(x2, y1))
                    let t4 := mul(x2, y2)
                    z := or(
                        or(
                            shl(128, mod(add(mul(x0, y0), t3), p)),
                            shl(64, mod(add(add(mul(x0, y1), mul(x1, y0)), add(t3, t4)), p))
                        ),
                        mod(add(add(mul(x0, y2), mul(x1, y1)), add(mul(x2, y0), t4)), p)
                    )
                }

                let p := 0xffffffff00000001
                let at := add(w, 32)
                let from := add(src, 32)
                for { let end := add(at, shl(5, len)) } lt(at, end) {
                    at := add(at, 32)
                    from := add(from, 32)
                } {
                    let f :=
                        or(
                            or(
                                shl(128, addmod(shr(128, lift), sub(p, mulmod(shr(128, c), factor, p)), p)),
                                shl(
                                    64,
                                    addmod(
                                        shr(192, shl(128, lift)),
                                        sub(p, mulmod(shr(192, shl(128, c)), factor, p)),
                                        p
                                    )
                                )
                            ),
                            addmod(shr(192, shl(192, lift)), sub(p, mulmod(shr(192, shl(192, c)), factor, p)), p)
                        )
                    mstore(at, efmul(mload(from), f))
                    factor := mulmod(factor, 7, p)
                }
            }
        } else {
            for (uint256 i; i < len; ++i) {
                w[i] = src[i];
            }
        }
        assembly ("memory-safe") {
            function efmul(x, y) -> z {
                let p := 0xffffffff00000001
                let x0 := shr(128, x)
                let x1 := shr(192, shl(128, x))
                let x2 := shr(192, shl(192, x))
                let y0 := shr(128, y)
                let y1 := shr(192, shl(128, y))
                let y2 := shr(192, shl(192, y))
                let t3 := add(mul(x1, y2), mul(x2, y1))
                let t4 := mul(x2, y2)
                z := or(
                    or(
                        shl(128, mod(add(mul(x0, y0), t3), p)),
                        shl(64, mod(add(add(mul(x0, y1), mul(x1, y0)), add(t3, t4)), p))
                    ),
                    mod(add(add(mul(x0, y2), mul(x1, y1)), add(mul(x2, y0), t4)), p)
                )
            }

            // a + r (b - a) with a single reduction per coefficient.
            function eflerp(a, b, r) -> z {
                let p := 0xffffffff00000001
                let d0 := sub(add(shr(128, b), p), shr(128, a))
                let d1 := sub(add(shr(192, shl(128, b)), p), shr(192, shl(128, a)))
                let d2 := sub(add(shr(192, shl(192, b)), p), shr(192, shl(192, a)))
                let r0 := shr(128, r)
                let r1 := shr(192, shl(128, r))
                let r2 := shr(192, shl(192, r))
                let t3 := add(mul(r1, d2), mul(r2, d1))
                let t4 := mul(r2, d2)
                z := or(
                    or(
                        shl(128, mod(add(add(mul(r0, d0), t3), shr(128, a)), p)),
                        shl(64, mod(add(add(add(mul(r0, d1), mul(r1, d0)), add(t3, t4)), shr(192, shl(128, a))), p))
                    ),
                    mod(add(add(add(mul(r0, d2), mul(r1, d1)), add(mul(r2, d0), t4)), shr(192, shl(192, a))), p)
                )
            }
            let data := add(w, 32)
            for { let j := mode } lt(j, used) { j := add(j, 1) } {
                let r := mload(add(coins, shl(5, add(j, 1))))
                let i := 0
                let dst := 0
                if and(first, 1) {
                    mstore(data, efmul(mload(data), r))
                    i := 1
                    dst := 1
                }
                for {} lt(i, len) { i := add(i, 2) } {
                    let b := 0
                    if lt(add(i, 1), len) { b := mload(add(data, shl(5, add(i, 1)))) }
                    mstore(add(data, shl(5, dst)), eflerp(mload(add(data, shl(5, i))), b, r))
                    dst := add(dst, 1)
                }
                first := shr(1, first)
                len := dst
            }
        }
        result = dot(w, st.finalPoly, first, len);
    }

    function evaluate(State memory st, Term memory t) private pure returns (uint256) {
        uint256 x = t.x;
        uint256 w = t.weight;
        if (x & LOW == 0) {
            // Query points stay in the base field under squaring:
            // w *= 1 + c_l (b - 1), b = b^2.
            uint256 b = x >> 128;
            uint256[] memory coins = st.coins;
            uint256 start = t.start;
            uint256 used = st.used;
            assembly ("memory-safe") {
                let p := 0xffffffff00000001
                let w0 := shr(128, w)
                let w1 := shr(192, shl(128, w))
                let w2 := shr(192, shl(192, w))
                for { let l := start } lt(l, used) { l := add(l, 1) } {
                    let c := mload(add(coins, shl(5, add(l, 1))))
                    let k := addmod(b, sub(p, 1), p)
                    let f0 := addmod(1, mulmod(shr(128, c), k, p), p)
                    let f1 := mulmod(shr(192, shl(128, c)), k, p)
                    let f2 := mulmod(shr(192, shl(192, c)), k, p)
                    let t3 := add(mul(w1, f2), mul(w2, f1))
                    let t4 := mul(w2, f2)
                    let n0 := mod(add(mul(w0, f0), t3), p)
                    let n1 := mod(add(add(mul(w0, f1), mul(w1, f0)), add(t3, t4)), p)
                    w2 := mod(add(add(mul(w0, f2), mul(w1, f1)), add(mul(w2, f0), t4)), p)
                    w0 := n0
                    w1 := n1
                    b := mulmod(b, b, p)
                }
                w := or(or(shl(128, w0), shl(64, w1)), w2)
            }
            return F.mul(w, hornerBase(st.finalPoly, b));
        }
        for (uint256 l = t.start; l < st.used; ++l) {
            w = F.mul(w, F.lerp(F.ONE, x, st.coins[l]));
            x = F.square(x);
        }
        return F.mul(w, horner(st.finalPoly, x));
    }

    function terminal(State memory st, Statement memory s, uint8 mode) private pure returns (uint256 total) {
        total = linearInner(st, s.linear, mode);
        for (uint256 j = s.claims.length; j != 0;) {
            uint256[] memory z = s.claims[--j].point;
            uint256 val = initial(st, z, mode, false);
            if (mode != 0) val = F.lerp(val, F.neg(initial(st, z, mode, true)), st.coins[0]);
            total = F.add(F.mul(total, st.beta), val);
        }
        for (uint256 j; j < st.count; ++j) {
            total = F.add(total, evaluate(st, st.terms[j]));
        }
    }

    function unique(uint64[] memory draws) private pure returns (uint64[] memory sorted) {
        sorted = new uint64[](draws.length);
        uint256 n;
        for (uint256 j; j < draws.length; ++j) {
            uint256 l = n;
            uint64 v = draws[j];
            while (l != 0 && sorted[l - 1] > v) --l;
            if (l != 0 && sorted[l - 1] == v) continue;
            for (uint256 h = n; h > l; --h) {
                sorted[h] = sorted[h - 1];
            }
            sorted[l] = v;
            ++n;
        }
        assembly ("memory-safe") { mstore(sorted, n) }
    }

    // Each level consumes two children per distinct parent, minus known children.
    function siblingCount(uint64[] memory indices, uint32 levels) private pure returns (uint256 total) {
        // For a sorted pair the highest differing bit tells us exactly
        // how many distinct ancestor positions the second path adds.
        if (levels == 0) return 0;
        total = levels;
        for (uint256 j = 1; j < indices.length; ++j) {
            uint256 diff = indices[j - 1] ^ indices[j];
            if ((diff >> levels) != 0) {
                total += levels;
            } else {
                // Joined paths replace one sibling of the preceding path.
                --total;
                assembly ("memory-safe") {
                    for {} gt(diff, 1) { diff := shr(1, diff) } { total := add(total, 1) }
                }
            }
        }
    }

    function opening(
        State memory st,
        Round memory rd,
        bytes calldata proof,
        uint8 id,
        bytes32 root,
        uint8 stop,
        Statement memory s,
        uint256 size
    ) private view returns (uint256 offset) {
        offset = st.cursor;
        bytes[] memory leaves = new bytes[](rd.indices.length);
        for (uint256 j; j < leaves.length; ++j) {
            uint256 end = st.cursor + size * rd.width;
            leaves[j] = proof[st.cursor:end];
            st.cursor = end;
        }
        uint256 count = siblingCount(rd.indices, rd.height - stop);
        bytes32[] memory siblings = new bytes32[](count);
        uint256 pos = st.cursor;
        st.cursor += 32 * count;
        if (st.cursor > proof.length) revert InvalidLength();
        assembly ("memory-safe") { calldatacopy(add(siblings, 32), add(proof.offset, pos), mul(count, 32)) }
        if (stop == 0) M.verifyMultiProof(id, rd.height, root, rd.indices, leaves, siblings);
        else M.verifyMultiProofToFrontier(id, rd.height, s.frontier, s.codeHash, 1, rd.indices, leaves, siblings);
    }

    // At each level recover the even and odd parts from P(x), P(-x):
    // buf[l] = a (u + v) + b_l (u - v) with a = (1 - r) / 2 and b_l = r / (2 x step^l).
    function fold(State memory st, Round memory rd, uint256[] memory buf, uint256 x, uint256 step)
        private
        view
        returns (uint256 out)
    {
        uint256 inverse = F.baseInv(x);
        uint256[] memory coins = st.coins;
        uint256 begin = rd.begin;
        uint256 used = st.used;
        assembly ("memory-safe") {
            let p := 0xffffffff00000001
            let h := 0x7fffffff80000001
            let half := shr(1, mload(buf))
            let data := add(buf, 32)
            let scratch := mload(0x40)
            for { let j := begin } lt(j, used) { j := add(j, 1) } {
                let r := mload(add(coins, shl(5, add(j, 1))))
                // a = (1 - r) / 2 coefficient-wise, kept in scratch memory so the optimizer
                // does not recompute it per entry, and b = r / (2 x).
                mstore(0x00, mulmod(addmod(1, sub(p, shr(128, r)), p), h, p))
                mstore(0x20, mulmod(sub(p, shr(192, shl(128, r))), h, p))
                mstore(scratch, mulmod(sub(p, shr(192, shl(192, r))), h, p))
                let hb := mulmod(h, inverse, p)
                let b0 := mulmod(shr(128, r), hb, p)
                let b1 := mulmod(shr(192, shl(128, r)), hb, p)
                let b2 := mulmod(shr(192, shl(192, r)), hb, p)
                let gap := shl(5, half)
                for { let at := data } lt(at, add(data, gap)) { at := add(at, 32) } {
                    let a0 := mload(0x00)
                    let a1 := mload(0x20)
                    let a2 := mload(scratch)
                    let u := mload(at)
                    let v := mload(add(at, gap))
                    // s = u + v and d = u - v + p per coefficient, both below 2^65.
                    let s0 := add(shr(128, u), shr(128, v))
                    let d0 := sub(add(shr(128, u), p), shr(128, v))
                    let s1 := add(shr(192, shl(128, u)), shr(192, shl(128, v)))
                    let d1 := sub(add(shr(192, shl(128, u)), p), shr(192, shl(128, v)))
                    u := shr(192, shl(192, u))
                    v := shr(192, shl(192, v))
                    let s2 := add(u, v)
                    let d2 := sub(add(u, p), v)
                    // a s + b d with products below 2^129.
                    let t3 := add(add(mul(a1, s2), mul(a2, s1)), add(mul(b1, d2), mul(b2, d1)))
                    let t4 := add(mul(a2, s2), mul(b2, d2))
                    u := mod(add(add(mul(a0, s0), mul(b0, d0)), t3), p)
                    v := mod(add(add(add(mul(a0, s1), mul(a1, s0)), add(mul(b0, d1), mul(b1, d0))), add(t3, t4)), p)
                    t3 := mod(
                        add(
                            add(add(mul(a0, s2), mul(a1, s1)), add(mul(a2, s0), mul(b0, d2))),
                            add(add(mul(b1, d1), mul(b2, d0)), t4)
                        ),
                        p
                    )
                    mstore(at, or(or(shl(128, u), shl(64, v)), t3))
                    b0 := mulmod(b0, step, p)
                    b1 := mulmod(b1, step, p)
                    b2 := mulmod(b2, step, p)
                }
                inverse := mulmod(inverse, inverse, p)
                step := mulmod(step, step, p)
                half := shr(1, half)
            }
            out := mload(data)
        }
    }

    function leaf(bytes calldata proof, uint256 at, bool baseLeaves) private pure returns (uint256) {
        return baseLeaves ? F.fromBase(F.decodeBase(proof, at)) : F.decodeExt(proof, at);
    }

    // Decode one opened row of 8-byte base or 24-byte extension elements.
    function copyLeaves(uint256[] memory buf, bytes calldata proof, uint256 start, bool baseLeaves) private pure {
        bool ok = true;
        assembly ("memory-safe") {
            let p := 0xffffffff00000001
            let src := add(proof.offset, start)
            let end := add(buf, shl(5, mload(buf)))
            switch baseLeaves
            case 1 {
                for { let at := add(buf, 32) } iszero(gt(at, end)) { at := add(at, 32) } {
                    let e := shr(192, calldataload(src))
                    ok := and(ok, lt(e, p))
                    mstore(at, shl(128, e))
                    src := add(src, 8)
                }
            }
            default {
                for { let at := add(buf, 32) } iszero(gt(at, end)) { at := add(at, 32) } {
                    let e := shr(64, calldataload(src))
                    ok := and(
                        ok,
                        and(and(lt(shr(128, e), p), lt(shr(192, shl(128, e)), p)), lt(shr(192, shl(192, e)), p))
                    )
                    mstore(at, e)
                    src := add(src, 24)
                }
            }
        }
        if (!ok) revert F.NonCanonical();
    }

    function queries(State memory st, Round memory rd, Params memory p, Statement memory s, bytes calldata proof)
        private
        view
    {
        uint64 nonce = uint64(bytes8(proof[st.cursor:st.cursor + 8]));
        st.cursor += 8;
        st.t = T.verifyGrinding(st.t, rd.index, uint8(p.grinding[rd.index]), nonce);
        (st.t, rd.draws) = T.challengeIndices(st.t, "query", rd.index, uint8(p.queries[rd.index]), rd.height);
        rd.indices = unique(rd.draws);
        bool first = rd.index == 0;
        uint256 size = first ? 8 : 24;
        // Round index is bounded by the validated schedule (at most four rounds).
        // forge-lint: disable-next-line(unsafe-typecast)
        uint256 offset = opening(st, rd, proof, uint8(rd.index), st.root, 0, s, size);
        bool dual = first && p.batchSize == 2;
        uint256 fixedOffset = dual ? opening(st, rd, proof, 128, s.setupRoot, p.frontierDepth, s, 8) : 0;
        uint256 omega = F.twoAdicRootOfUnity(st.domain);
        uint256 step = F.baseInv(F.twoAdicRootOfUnity(rd.k));
        uint256[] memory buf = new uint256[](rd.width);
        rd.points = new uint256[](rd.draws.length);
        rd.answers = new uint256[](rd.draws.length);
        for (uint256 j; j < rd.draws.length; ++j) {
            uint256 pos;
            while (rd.indices[pos] != rd.draws[j]) ++pos;
            if (dual) {
                for (uint256 l; l < rd.width; ++l) {
                    uint256 at = pos * rd.width + l;
                    buf[l] = F.add(
                        leaf(proof, offset + size * at, true),
                        F.scale(st.alpha, F.decodeBase(proof, fixedOffset + 8 * at))
                    );
                }
            } else {
                // The opening already bounds every leaf inside the proof.
                copyLeaves(buf, proof, offset + size * pos * rd.width, first);
            }
            uint256 x = F.baseMul(F.COSET_SHIFT, F.basePow(omega, rd.draws[j]));
            uint256 y = x;
            for (uint256 l; l < rd.k; ++l) {
                y = F.baseMul(y, y);
            }
            rd.points[j] = F.fromBase(y);
            rd.answers[j] = fold(st, rd, buf, x, step);
            if (st.finalPoly.length != 0 && hornerBase(st.finalPoly, y) != rd.answers[j]) {
                revert InvalidRelation();
            }
        }
    }

    function combine(State memory st, Round memory rd) private pure {
        st.t = T.absorbFields(st.t, "shift", rd.index, rd.answers);
        uint256 gamma;
        (st.t, gamma) = T.challengeField(st.t, "gamma", rd.index);
        uint256 w = gamma;
        st.terms[st.count++] = Term(rd.oodPoint, w, st.used);
        st.claim = F.add(st.claim, F.mul(w, rd.oodValue));
        for (uint256 j; j < rd.draws.length; ++j) {
            w = F.mul(w, gamma);
            st.terms[st.count++] = Term(rd.points[j], w, st.used);
            st.claim = F.add(st.claim, F.mul(w, rd.answers[j]));
        }
    }

    /// @notice Verify one compact proof, reverting on any malformed or inconsistent input.
    function verify(Params memory p, Statement memory s, bytes calldata proof) internal view returns (bool) {
        replay(p, s, proof, 0);
        return true;
    }

    /// @dev A nonzero trusted terminal prefix selects direct mode. In this mode the caller MUST check
    /// residual = beta * projection on the returned fold coins and final polynomial before accepting.
    /// Omitted terminal coefficients are canonical zeros, in the transcript and every identity.
    function replay(Params memory p, Statement memory s, bytes calldata proof, uint256 prefix)
        internal
        view
        returns (State memory st, uint256 residual)
    {
        bool direct = prefix != 0;
        st = init(p, s, proof, direct);
        for (uint32 i; i < p.folds.length; ++i) {
            Round memory rd;
            rd.index = i;
            rd.begin = st.used;
            rd.k = uint8(p.folds[i]);
            rd.height = st.domain - rd.k;
            rd.width = uint256(1) << rd.k;
            for (uint32 j; j < rd.k; ++j) {
                sumcheck(st, proof, p.mode == 1);
            }
            st.degree -= rd.k;
            bytes32 next;
            bool last = i + 1 == p.folds.length;
            if (last) {
                uint256 pos = st.cursor;
                st.finalPoly = new uint256[](uint256(1) << st.degree);
                uint256 count = direct ? prefix : st.finalPoly.length;
                if (count > st.finalPoly.length) revert InvalidParams();
                readFinal(st.finalPoly, proof, pos, count);
                st.cursor = pos + 24 * count;
                bytes memory encoded = proof[pos:st.cursor];
                if (direct) encoded = bytes.concat(encoded, new bytes(24 * (st.finalPoly.length - count)));
                st.t = T.absorb(st.t, "closing", i, encoded);
                residual = F.sub(st.claim, terminal(st, s, p.mode));
                if (!direct && residual != 0) revert InvalidRelation();
            } else {
                next = bytes32(proof[st.cursor:st.cursor + 32]);
                st.cursor += 32;
                st.t = T.absorbDigest(st.t, "root", i + 1, next);
                rd.oodPoint = ood(st, i + 1, st.domain - uint8(p.shrink[i]));
                rd.oodValue = field(st, proof);
                st.t = T.absorbField(st.t, "answer", i + 1, rd.oodValue);
            }
            queries(st, rd, p, s, proof);
            if (!last) combine(st, rd);
            st.root = next;
            st.domain -= uint8(p.shrink[i]);
        }
        if (st.cursor != proof.length) revert InvalidLength();
    }
}
