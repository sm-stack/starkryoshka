// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {Proth192 as F} from "./Proth192.sol";
import {Transcript as T} from "./Transcript.sol";
import {MerkleMultiProof as M} from "./MerkleMultiProof.sol";

/// @notice Keccak WHIR. The caller pins the schedule, statement and setup.
/// @dev When pruning, first pin (codeHash, setupRoot) with M.verifyFrontierContract, offset 1.
library WhirVerifier {
    error InvalidParams();
    error InvalidClaim();
    error InvalidRelation();
    error InvalidLength();

    uint256 private constant HALF = (F.P + 1) / 2;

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
        uint256 exposure = 64 + m - 1;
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
            exposure += (q << k) + 2 * k;
        }
        if (
            degree > 8
                || (p.mode == 1
                    && (p.minDof < exposure + (uint256(1) << degree) || p.minDof > uint256(1) << p.logDegree))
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
                "whir/v1",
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

    function pack(uint256[] memory values) private pure returns (bytes memory data) {
        // Reserve a complete last store. Only 24 bytes per element are hashed.
        data = new bytes(24 * values.length + 8);
        for (uint256 j; j < values.length; ++j) {
            uint256 v = values[j];
            if (v >= F.P) revert InvalidClaim();
            assembly ("memory-safe") { mstore(add(add(data, 32), mul(24, j)), shl(64, v)) }
        }
        assembly ("memory-safe") { mstore(data, sub(mload(data), 8)) }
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
            t = T.absorb(t, "point", j, pack(c.point));
            pair[0] = c.value;
            pair[1] = c.setup;
            t = T.absorb(t, "values", j, pack(pair));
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
            t = T.absorb(t, "linear", j, pack(l.weights));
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
        st.claim = F.addMod(st.claim, F.mulMod(st.alpha, fixedInner));
        for (uint256 j = s.claims.length; j > 0;) {
            Claim memory c = s.claims[--j];
            st.claim = F.addMod(F.mulMod(st.beta, st.claim), F.addMod(c.value, F.mulMod(st.alpha, c.setup)));
        }
    }

    function lerp(uint256 a, uint256 b, uint256 r) private pure returns (uint256) {
        return F.addMod(a, F.mulMod(r, F.subMod(b, a)));
    }

    function field(State memory st, bytes calldata proof) private pure returns (uint256 v) {
        v = F.decodeCanonical24(proof, st.cursor);
        st.cursor += 24;
    }

    function sumcheck(State memory st, bytes calldata proof, bool privateMode) private pure {
        uint32 j = st.used++;
        uint256 a = field(st, proof);
        uint256 b = F.subMod(st.claim, a);
        uint256 c = field(st, proof);
        st.t = T.absorb(st.t, "sc", j, proof[st.cursor - 48:st.cursor]);
        uint256 r;
        (st.t, r) = T.challengeField(st.t, privateMode && j == 0 ? bytes("rho_zk") : bytes("fold"), j);
        if (privateMode && (r == 0 || r == 1)) revert InvalidRelation();
        st.coins[j] = r;
        uint256 diff = F.subMod(F.addMod(a, c), F.addMod(b, b));
        st.claim = F.addMod(lerp(a, b, r), F.mulMod(F.mulMod(r, F.subMod(r, 1)), F.mulMod(diff, HALF)));
    }

    function power(uint256 x, uint256 n) private pure returns (uint256 v) {
        v = 1;
        while (n != 0) {
            if (n & 1 != 0) v = F.mulMod(v, x);
            x = F.mulMod(x, x);
            n >>= 1;
        }
    }

    function ood(State memory st, uint32 i, uint32 domain) private pure returns (uint256 x) {
        uint256 shift = F.cosetShiftAfterSquarings(domain);
        for (uint32 retry;; ++retry) {
            bytes32 digest = T.draw(st.t, "ood", i, 0, retry);
            bool ok;
            (ok, x) = F.sampleFromDigest(digest);
            if (ok && power(x, uint256(1) << st.degree) != 1 && power(x, uint256(1) << domain) != shift) {
                st.t = digest;
                return x;
            }
            if (retry == type(uint32).max) revert T.RetryOverflow();
        }
    }

    function horner(uint256[] memory poly, uint256 x) private pure returns (uint256 v) {
        uint256 modulus = F.P;
        assembly ("memory-safe") {
            for { let end := add(poly, shl(5, mload(poly))) } gt(end, poly) { end := sub(end, 32) } {
                v := addmod(mulmod(v, x, modulus), mload(end), modulus)
            }
        }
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
        while (end > free && point[end - 1] <= 1) {
            --end;
            offset = offset * 2 + point[end];
        }
        offset <<= end - free;
        uint256[] memory weights = new uint256[](uint256(1) << (end - free));
        weights[0] = 1;
        uint256 len = 1;
        uint256 factor = 10;
        uint256 scale = 1;
        for (uint256 j; j < point.length; ++j) {
            uint256 lo = F.subMod(1, point[j]);
            uint256 hi = scaled ? F.mulMod(factor, point[j]) : point[j];
            if (j >= end) {
                if (scaled && point[j] == 1) scale = F.mulMod(scale, factor);
            } else if (j + mode < st.used) {
                weights[0] = F.mulMod(weights[0], lerp(lo, hi, st.coins[j + mode]));
            } else {
                for (uint256 l; l < len; ++l) {
                    weights[l + len] = F.mulMod(weights[l], hi);
                    weights[l] = F.mulMod(weights[l], lo);
                }
                len *= 2;
            }
            factor = F.mulMod(factor, factor);
        }
        for (uint256 j; j < len; ++j) {
            v = F.addMod(v, F.mulMod(weights[j], st.finalPoly[offset + j]));
        }
        v = F.mulMod(v, scale);
    }

    // Fold only the live interval. An odd left edge has an implicit zero
    // sibling, and the first private coin handles the paired projection.
    function linearInner(State memory st, LinearClaim memory l, uint8 mode) private pure returns (uint256 result) {
        uint256 first = l.offset;
        uint256 len = l.weights.length;
        if (len == 0) return 0;
        uint256[] memory w = new uint256[](len);
        uint256 factor = power(10, first);
        for (uint256 i; i < len; ++i) {
            w[i] = l.weights[i];
            if (mode == 1) {
                w[i] = F.mulMod(w[i], lerp(1, F.negMod(factor), st.coins[0]));
                factor = F.mulMod(factor, 10);
            }
        }
        for (uint256 j = mode; j < st.used; ++j) {
            uint256 i;
            uint256 dst;
            if (first & 1 != 0) {
                w[dst++] = F.mulMod(w[i++], st.coins[j]);
            }
            for (; i < len; i += 2) {
                w[dst++] = lerp(w[i], i + 1 < len ? w[i + 1] : 0, st.coins[j]);
            }
            first >>= 1;
            len = dst;
        }
        for (uint256 i; i < len; ++i) {
            result = F.addMod(result, F.mulMod(w[i], st.finalPoly[first + i]));
        }
    }

    function terminal(State memory st, Statement memory s, uint8 mode) private pure returns (uint256 total) {
        total = linearInner(st, s.linear, mode);
        for (uint256 j = s.claims.length; j != 0;) {
            uint256[] memory z = s.claims[--j].point;
            uint256 val = initial(st, z, mode, false);
            if (mode != 0) val = lerp(val, F.negMod(initial(st, z, mode, true)), st.coins[0]);
            total = F.addMod(F.mulMod(total, st.beta), val);
        }
        for (uint256 j; j < st.count; ++j) {
            Term memory t = st.terms[j];
            uint256 x = t.x;
            uint256 w = t.weight;
            for (uint256 l = t.start; l < st.used; ++l) {
                w = F.mulMod(w, lerp(1, x, st.coins[l]));
                x = F.mulMod(x, x);
            }
            total = F.addMod(total, F.mulMod(w, horner(st.finalPoly, x)));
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
        Statement memory s
    ) private view returns (uint256 offset) {
        offset = st.cursor;
        bytes[] memory leaves = new bytes[](rd.indices.length);
        for (uint256 j; j < leaves.length; ++j) {
            uint256 end = st.cursor + 24 * rd.width;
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

    // At each level recover the even and odd parts from P(x), P(-x).
    function fold(State memory st, Round memory rd, uint256[] memory buf, uint256 x, uint256 step)
        private
        view
        returns (uint256)
    {
        uint256 inverse = F.inv(x);
        uint256 half = buf.length / 2;
        for (uint256 j = rd.begin; j < st.used; ++j) {
            uint256 r = st.coins[j];
            uint256 a = F.mulMod(F.subMod(1, r), HALF);
            uint256 b = F.mulMod(F.mulMod(r, HALF), inverse);
            for (uint256 l; l < half; ++l) {
                uint256 u = buf[l];
                uint256 v = buf[l + half];
                buf[l] = F.addMod(F.mulMod(a, F.addMod(u, v)), F.mulMod(b, F.subMod(u, v)));
                b = F.mulMod(b, step);
            }
            inverse = F.mulMod(inverse, inverse);
            step = F.mulMod(step, step);
            half >>= 1;
        }
        return buf[0];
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
        // Round index is bounded by the validated schedule (at most four rounds).
        // forge-lint: disable-next-line(unsafe-typecast)
        uint256 offset = opening(st, rd, proof, uint8(rd.index), st.root, 0, s);
        bool dual = rd.index == 0 && p.batchSize == 2;
        uint256 fixedOffset = dual ? opening(st, rd, proof, 128, s.setupRoot, p.frontierDepth, s) : 0;
        uint256 omega = F.twoAdicRootOfUnity(st.domain);
        uint256 step = F.inv(F.twoAdicRootOfUnity(rd.k));
        uint256[] memory buf = new uint256[](rd.width);
        rd.points = new uint256[](rd.draws.length);
        rd.answers = new uint256[](rd.draws.length);
        for (uint256 j; j < rd.draws.length; ++j) {
            uint256 pos;
            while (rd.indices[pos] != rd.draws[j]) ++pos;
            for (uint256 l; l < rd.width; ++l) {
                uint256 at = 24 * (pos * rd.width + l);
                buf[l] = F.decodeCanonical24(proof, offset + at);
                if (dual) buf[l] = F.addMod(buf[l], F.mulMod(st.alpha, F.decodeCanonical24(proof, fixedOffset + at)));
            }
            uint256 x = F.mulMod(2, power(omega, rd.draws[j]));
            rd.points[j] = power(x, rd.width);
            rd.answers[j] = fold(st, rd, buf, x, step);
            if (st.finalPoly.length != 0 && horner(st.finalPoly, rd.points[j]) != rd.answers[j]) {
                revert InvalidRelation();
            }
        }
    }

    function combine(State memory st, Round memory rd) private pure {
        st.t = T.absorb(st.t, "shift", rd.index, pack(rd.answers));
        uint256 gamma;
        (st.t, gamma) = T.challengeField(st.t, "gamma", rd.index);
        uint256 w = gamma;
        st.terms[st.count++] = Term(rd.oodPoint, w, st.used);
        st.claim = F.addMod(st.claim, F.mulMod(w, rd.oodValue));
        for (uint256 j; j < rd.draws.length; ++j) {
            w = F.mulMod(w, gamma);
            st.terms[st.count++] = Term(rd.points[j], w, st.used);
            st.claim = F.addMod(st.claim, F.mulMod(w, rd.answers[j]));
        }
    }

    /// @notice Verify one compact proof, reverting on any malformed or inconsistent input.
    function verify(Params memory p, Statement memory s, bytes calldata proof) internal view returns (bool) {
        replay(p, s, proof, 0);
        return true;
    }

    /// @dev A nonzero trusted terminal prefix selects direct mode. In this mode the caller MUST check residual = beta * projection
    /// on the returned fold coins and final polynomial before accepting.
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
                for (uint256 j; j < count; ++j) {
                    st.finalPoly[j] = field(st, proof);
                }
                // Omitted coefficients are canonical zeros, including in the transcript.
                bytes memory encoded = proof[pos:st.cursor];
                if (direct) encoded = bytes.concat(encoded, new bytes(24 * (st.finalPoly.length - count)));
                st.t = T.absorb(st.t, "final", i, encoded);
                residual = F.subMod(st.claim, terminal(st, s, p.mode));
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
