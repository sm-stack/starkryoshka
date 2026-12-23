// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {Goldilocks3 as F} from "./Goldilocks3.sol";
import {Transcript as T} from "./Transcript.sol";
import {WhirVerifier as W} from "./WhirVerifier.sol";

/// @notice Sumcheck and fractional GKR reductions over Goldilocks^3. The enclosing
/// verifier must pin the configuration, gates and context and authenticate the
/// returned columns and deferred mask claims in the shared WHIR proof.
/// @dev Every field element is a packed extension word, see Goldilocks3.
contract GkrVerifier {
    error Shape();
    error Relation();
    error Encoding();
    error Challenge();
    error Pole();

    uint8 internal constant ONE = 255;
    uint8 internal constant POWER5 = 254;
    uint8 internal constant POWER7 = 253;
    uint8 internal constant POWER3 = 252;

    struct Config {
        uint8 n;
        uint8 mode;
        bytes32 context;
    }

    /// @dev Right operand ONE denotes the constant, POWER3/5/7 raise the left column.
    struct Term {
        uint8 gate;
        uint8 left;
        uint8 right;
        uint256 coefficient;
    }

    /// @dev Private mask weights are expanded over the reserved base-field slots.
    struct Reduction {
        bytes32 context;
        uint256[] maskWeights;
        uint256 maskValue;
        uint256[] point;
        uint256[] values;
        uint256 selector;
        uint256 numerator;
        uint256 denominator;
    }

    struct Mask {
        uint256[] point;
        uint256 degree;
        uint256 sum;
        uint256 value;
    }

    struct Session {
        bytes32 t;
        uint256 pos;
        bool zk;
        Mask[] openings;
        uint256 count;
    }

    function init(Config memory c, uint8 kind, uint8 width) private pure returns (Session memory s) {
        if (c.n == 0 || c.n > 20 || c.mode > 1) revert Shape();
        s.t = T.session(c.mode, c.context, "gkr/v3");
        s.t = T.absorb(s.t, "shape", 0, abi.encodePacked(kind, c.n, width));
        if (c.mode == 1) {
            s.zk = true;
            s.openings = new Mask[](c.n);
        }
    }

    function field(Session memory s, bytes calldata proof) private pure returns (uint256 x) {
        x = F.decodeExt(proof, s.pos);
        s.pos += 24;
    }

    function fields(Session memory s, bytes calldata proof, uint256 count, bytes memory label, uint32 index)
        private
        pure
        returns (uint256[] memory v)
    {
        uint256 start = s.pos;
        v = new uint256[](count);
        for (uint256 j; j < count; ++j) {
            v[j] = field(s, proof);
        }
        s.t = T.absorb(s.t, label, index, proof[start:s.pos]);
    }

    function coin(Session memory s, bytes memory label, uint32 index) private pure returns (uint256 x) {
        (s.t, x) = T.challengeField(s.t, label, index);
    }

    function eq(uint256[] memory a, uint256[] memory b) private pure returns (uint256 value) {
        value = F.ONE;
        for (uint256 i; i < a.length; ++i) {
            value = F.mul(value, F.lerp(F.sub(F.ONE, a[i]), a[i], b[i]));
        }
    }

    // Each message holds the constant and degree 2..d coefficients. The linear
    // coefficient follows from the incoming sum. Removes rho * mask(r) on exit.
    function rounds(Session memory s, bytes calldata proof, uint32 n, uint256 d, uint256 claim)
        private
        pure
        returns (uint256[] memory point, uint256)
    {
        point = new uint256[](n);
        uint256 rho;
        uint256 sum;
        if (s.zk && n != 0) {
            sum = field(s, proof);
            s.t = T.absorbField(s.t, "mask-sum", n, sum);
            rho = coin(s, "rho", n);
            if (rho == 0) revert Challenge();
            claim = F.add(claim, F.mul(rho, sum));
        }
        uint256[] memory high = new uint256[](d);
        for (uint32 j; j < n; ++j) {
            uint256 start = s.pos;
            uint256 c0 = field(s, proof);
            uint256 linear = F.sub(claim, F.double(c0));
            for (uint256 k = 1; k < d; ++k) {
                high[k] = field(s, proof);
                linear = F.sub(linear, high[k]);
            }
            s.t = T.absorb(s.t, "round", j, proof[start:s.pos]);
            uint256 r = coin(s, "coin", j);
            uint256 tail;
            for (uint256 k = d - 1; k != 0; --k) {
                tail = F.mul(F.add(tail, high[k]), r);
            }
            claim = F.add(F.mul(F.add(tail, linear), r), c0);
            point[j] = r;
        }
        if (rho != 0) {
            uint256 value = field(s, proof);
            s.t = T.absorbField(s.t, "mask-eval", n, value);
            s.openings[s.count++] = Mask(point, d, sum, value);
            claim = F.sub(claim, F.mul(rho, value));
        }
        return (point, claim);
    }

    function stride(uint256 d) private pure returns (uint256 s) {
        s = 4;
        while (s < 4 * d) {
            s <<= 1;
        }
    }

    // Coefficient (j, t) of a sumcheck over n variables occupies the three
    // consecutive slots from stride * j + 4 * (t - 1), and the constant term
    // follows the last variable. Each slot holds w, w u and w u^2.
    function place(uint256[] memory out, uint256 slot, uint256 w) private pure {
        out[slot] = w;
        w = F.mulU(w);
        out[slot + 1] = w;
        out[slot + 2] = F.mulU(w);
    }

    // Aggregate both linear functionals of every mask after the last response.
    function batch(Session memory s) private pure returns (uint256[] memory weights, uint256 value) {
        uint256 eta = coin(s, "mask-batch", 0);
        if (eta == 0) revert Challenge();
        uint256 len;
        for (uint256 i; i < s.count; ++i) {
            len += (s.openings[i].point.length + 1) * stride(s.openings[i].degree);
        }
        weights = new uint256[](len);
        uint256 a = F.ONE;
        uint256 base;
        for (uint256 i; i < s.count; ++i) {
            Mask memory m = s.openings[i];
            uint256 n = m.point.length;
            uint256 step = stride(m.degree);
            uint256 b = F.mul(a, eta);
            value = F.add(value, F.mulAdd(a, m.sum, b, m.value));
            uint256 half = F.scale(a, uint256(1) << (n - 1));
            place(weights, base + n * step, F.add(F.double(half), b));
            for (uint256 j; j < n; ++j) {
                uint256 v = b;
                for (uint256 k; k < m.degree; ++k) {
                    v = F.mul(v, m.point[j]);
                    place(weights, base + j * step + 4 * k, F.add(half, v));
                }
            }
            base += (n + 1) * step;
            a = F.mul(b, eta);
        }
    }

    function finish(Session memory s, bytes calldata proof, Reduction memory result) private pure {
        if (s.pos != proof.length) revert Encoding();
        if (s.zk) (result.maskWeights, result.maskValue) = batch(s);
        result.context = s.t;
    }

    /// @notice Combine verified reductions in circuit order. Only pass results
    /// derived by this verifier with the same precommitted witness.
    function batchReductions(uint8 mode, Reduction[] calldata reductions, uint32 offset)
        external
        pure
        returns (bytes32 context, W.LinearClaim memory linear)
    {
        if (reductions.length == 0 || reductions.length > 64 || (mode == 0 && offset != 0)) revert Shape();
        context = T.session(mode, 0, "gkr/batch/v2");
        context = T.absorb(context, "offset", 0, abi.encodePacked(offset));
        uint256 len;
        for (uint32 i; i < reductions.length; ++i) {
            Reduction calldata r = reductions[i];
            if ((r.maskWeights.length != 0) != (mode == 1) || r.maskWeights.length > 1 << 20) revert Shape();
            len += r.maskWeights.length;
            context = T.absorbDigest(context, "reduction", i, r.context);
        }
        if (len + offset > 1 << 20) revert Shape();
        if (mode == 0) return (context, linear);
        uint256 eta;
        (context, eta) = T.challengeField(context, "mask-merge", 0);
        if (eta == 0) revert Challenge();
        linear.offset = offset;
        linear.weights = new uint256[](len);
        uint256 power = F.ONE;
        uint256 dst;
        for (uint256 i; i < reductions.length; ++i) {
            Reduction calldata r = reductions[i];
            for (uint256 j; j < r.maskWeights.length; ++j) {
                linear.weights[dst++] = F.mul(power, r.maskWeights[j]);
            }
            linear.value = F.add(linear.value, F.mul(power, r.maskValue));
            power = F.mul(power, eta);
        }
    }

    /// @notice Reduce a product sum of two, three, four, six or eight factors.
    function verifySumcheck(Config memory c, uint8 d, uint256 claim, bytes calldata proof)
        external
        pure
        returns (Reduction memory result)
    {
        if (d != 2 && d != 3 && d != 4 && d != 6 && d != 8) revert Shape();
        Session memory s = init(c, 1, d);
        s.t = T.absorbField(s.t, "sum", 0, claim);
        uint256 terminal;
        (result.point, terminal) = rounds(s, proof, c.n, d, claim);
        result.values = fields(s, proof, d, "terminal", c.n);
        uint256 product = F.ONE;
        for (uint256 i; i < d; ++i) {
            product = F.mul(product, result.values[i]);
        }
        if (product != terminal) revert Relation();
        finish(s, proof, result);
    }

    function operand(uint256[] memory v, uint8 i) private pure returns (uint256) {
        if (i == ONE) return F.ONE;
        return v[i];
    }

    function gates(Term[] calldata terms, uint256[] memory v, uint256 beta) private pure returns (uint256 total) {
        for (uint256 i; i < terms.length; ++i) {
            Term calldata term = terms[i];
            uint256 x = operand(v, term.left);
            uint256 y;
            uint8 right = term.right;
            if (right == POWER3) {
                y = F.square(x);
            } else if (right == POWER5) {
                y = F.square(F.square(x));
            } else if (right == POWER7) {
                y = F.square(F.mul(F.square(x), x));
            } else {
                y = operand(v, right);
            }
            total = F.add(total, F.mul(F.mul(term.coefficient, F.pow(beta, term.gate)), F.mul(x, y)));
        }
    }

    function degree(Term[] calldata terms, uint8 width) private pure returns (uint256 d) {
        d = 3;
        for (uint256 j; j < terms.length; ++j) {
            Term calldata a = terms[j];
            uint8 right = a.right;
            bool power = right == POWER3 || right == POWER5 || right == POWER7;
            if (
                (a.left == ONE && power) || (a.left != ONE && a.left >= width)
                    || (right != ONE && !power && right >= width)
            ) revert Shape();
            uint256 k = right == POWER7 ? 8 : right == POWER5 ? 6 : right == POWER3 ? 4 : 3;
            if (k > d) d = k;
        }
    }

    /// @notice Reduce batched gates with claimed sum zero to ordered column evaluations.
    function verifyZerocheck(Config memory c, uint8 width, Term[] calldata terms, bytes calldata proof)
        external
        pure
        returns (Reduction memory result)
    {
        if (width == 0 || width > 64 || terms.length == 0) revert Shape();
        uint256 d = degree(terms, width);
        Session memory s = init(c, 2, width);
        for (uint32 j; j < terms.length; ++j) {
            Term calldata a = terms[j];
            F.checkCanonical(a.coefficient);
            // forge-lint: disable-next-line(unsafe-typecast)
            s.t = T.absorb(s.t, "term", j, abi.encodePacked(a.gate, a.left, a.right, uint192(a.coefficient)));
        }
        uint256 beta = coin(s, "gate", 0);
        uint256[] memory r = new uint256[](c.n);
        for (uint32 j; j < c.n; ++j) {
            r[j] = coin(s, "row", j);
        }
        uint256 terminal;
        (result.point, terminal) = rounds(s, proof, c.n, d, 0);
        result.values = fields(s, proof, width, "terminal", c.n);
        if (terminal != F.mul(eq(r, result.point), gates(terms, result.values, beta))) revert Relation();
        finish(s, proof, result);
    }

    function combine(uint256[] memory v, uint256 lambda) private pure returns (uint256) {
        return F.add(F.mulAdd(v[0], v[3], v[2], v[1]), F.mul(lambda, F.mul(v[1], v[3])));
    }

    /// @notice Reduce the lookup to multiplicity, table and query evaluations.
    function verifyLogUpGkr(Config memory c, bytes calldata proof) external pure returns (Reduction memory result) {
        Session memory s = init(c, 3, 3);
        uint256 gamma = coin(s, "gamma", 0);
        uint256[] memory root = fields(s, proof, 2, "root", 0);
        if (root[1] == 0) revert Pole();
        if (root[0] != 0) revert Relation();
        result.numerator = root[0];
        result.denominator = root[1];
        uint256[] memory r = new uint256[](0);
        for (uint32 i; i <= c.n; ++i) {
            uint256 lambda = coin(s, "lambda", i);
            uint256 claim = F.add(result.numerator, F.mul(lambda, result.denominator));
            (uint256[] memory point, uint256 terminal) = rounds(s, proof, i, 3, claim);
            uint256[] memory v = fields(s, proof, 4, "terminal", i);
            if (terminal != F.mul(eq(r, point), combine(v, lambda))) revert Relation();
            uint256 u = coin(s, "branch", i);
            result.numerator = F.lerp(v[0], v[2], u);
            result.denominator = F.lerp(v[1], v[3], u);
            if (i == c.n) {
                if (v[2] != F.neg(F.ONE)) revert Relation();
                result.selector = u;
                result.point = point;
                result.values = new uint256[](3);
                result.values[0] = v[0];
                result.values[1] = F.sub(gamma, v[1]);
                result.values[2] = F.sub(gamma, v[3]);
            } else {
                r = new uint256[](i + 1);
                r[0] = u;
                for (uint256 j; j < i; ++j) {
                    r[j + 1] = point[j];
                }
            }
        }
        finish(s, proof, result);
    }
}
