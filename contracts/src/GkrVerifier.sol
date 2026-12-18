// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {Proth192 as F} from "./Proth192.sol";
import {Transcript as T} from "./Transcript.sol";
import {WhirVerifier as W} from "./WhirVerifier.sol";

/// @notice Sumcheck and fractional GKR reductions. The enclosing verifier
/// must pin the configuration, gates and context and authenticate the
/// returned columns and deferred mask claims in the shared WHIR proof.
contract GkrVerifier {
    error Shape();
    error Relation();
    error Encoding();
    error Challenge();

    struct Config {
        uint8 n;
        uint8 mode;
        bytes32 context;
    }

    struct Term {
        uint8 gate;
        uint8 left;
        uint8 right;
        uint192 coefficient;
    }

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
        Mask[] openings;
        uint256 count;
    }

    function init(Config memory c, uint8 kind, uint8 width) private pure returns (Session memory s) {
        if (c.n == 0 || c.n > 20 || c.mode > 1) revert Shape();
        s.t = T.initWithMode(0, 0, c.mode, c.context, 0, "gkr/v2");
        s.t = T.absorb(s.t, "shape", 0, abi.encodePacked(kind, c.n, width));
        if (c.mode == 1) {
            s.openings = new Mask[](c.n);
        }
    }

    function field(Session memory s, bytes calldata proof) private pure returns (uint256 x) {
        x = F.decodeCanonical24(proof, s.pos);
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

    function lerp(uint256 a, uint256 b, uint256 r) private pure returns (uint256) {
        return F.addMod(a, F.mulMod(r, F.subMod(b, a)));
    }

    function eq(uint256[] memory a, uint256[] memory b) private pure returns (uint256 value) {
        value = 1;
        for (uint256 i; i < a.length; ++i) {
            value = F.mulMod(value, lerp(F.subMod(1, a[i]), a[i], b[i]));
        }
    }

    function interpolate(uint256 claim, uint256[] memory h, uint256 r) private pure returns (uint256 result) {
        uint256 b = F.subMod(claim, h[0]);
        uint256 second = F.subMod(F.addMod(h[1], h[0]), F.addMod(b, b));
        uint256 rr = F.mulMod(r, F.subMod(r, 1));
        result = F.addMod(lerp(h[0], b, r), F.mulMod(rr, F.mulMod((F.P + 1) / 2, second)));
        if (h.length == 6) {
            uint256[7] memory diff = [h[0], b, h[1], h[2], h[3], h[4], h[5]];
            uint256[4] memory inv =
                [(5 * F.P + 1) / 6, (23 * F.P + 1) / 24, (47 * F.P + 1) / 120, (527 * F.P + 1) / 720];
            for (uint256 i = 1; i <= 6; ++i) {
                for (uint256 j; j < 7 - i; ++j) {
                    diff[j] = F.subMod(diff[j + 1], diff[j]);
                }
                if (i >= 3) {
                    rr = F.mulMod(rr, F.subMod(r, i - 1));
                    result = F.addMod(result, F.mulMod(rr, F.mulMod(diff[0], inv[i - 3])));
                }
            }
        }
        if (h.length == 3) {
            uint256 third = F.subMod(F.subMod(F.addMod(h[2], b), F.addMod(h[1], h[1])), second);
            result = F.addMod(result, F.mulMod(F.mulMod(rr, F.subMod(r, 2)), F.mulMod((5 * F.P + 1) / 6, third)));
        }
    }

    // Remove rho * g(r) before the caller checks the terminal relation.
    function rounds(Session memory s, bytes calldata proof, uint32 n, uint8 d, uint256 claim)
        private
        pure
        returns (uint256[] memory point, uint256 terminal)
    {
        point = new uint256[](n);
        uint256 rho;
        uint256 sum;
        if (s.openings.length != 0 && n != 0) {
            sum = field(s, proof);
            s.t = T.absorbField(s.t, "mask-sum", n, sum);
            rho = coin(s, "rho", n);
            if (rho == 0) revert Challenge();
            claim = F.addMod(claim, F.mulMod(rho, sum));
        }
        for (uint32 j; j < n; ++j) {
            uint256[] memory h = fields(s, proof, d, "round", j);
            point[j] = coin(s, "coin", j);
            claim = interpolate(claim, h, point[j]);
        }
        if (rho != 0) {
            uint256 value = field(s, proof);
            s.t = T.absorbField(s.t, "mask-eval", n, value);
            s.openings[s.count++] = Mask(point, d, sum, value);
            claim = F.subMod(claim, F.mulMod(rho, value));
        }
        terminal = claim;
    }

    function batch(Session memory s) private pure returns (uint256[] memory weights, uint256 value) {
        uint256 eta = coin(s, "mask-batch", 0);
        if (eta == 0) revert Challenge();
        uint256 len;
        for (uint256 i; i < s.count; ++i) {
            len += 1 + s.openings[i].degree * s.openings[i].point.length;
        }
        weights = new uint256[](len);
        uint256 a = 1;
        uint256 offset;
        for (uint256 i; i < s.count; ++i) {
            Mask memory m = s.openings[i];
            uint256 b = F.mulMod(a, eta);
            value = F.addMod(value, F.addMod(F.mulMod(a, m.sum), F.mulMod(b, m.value)));
            uint256 half = F.mulMod(a, uint256(1) << (m.point.length - 1));
            weights[offset++] = F.addMod(F.addMod(half, half), b);
            for (uint256 j; j < m.point.length; ++j) {
                uint256 v = b;
                for (uint256 k; k < m.degree; ++k) {
                    v = F.mulMod(v, m.point[j]);
                    weights[offset++] = F.addMod(half, v);
                }
            }
            a = F.mulMod(b, eta);
        }
    }

    function finish(Session memory s, Config memory c, bytes calldata proof, Reduction memory result) private pure {
        if (s.pos != proof.length) revert Encoding();
        if (c.mode == 1) (result.maskWeights, result.maskValue) = batch(s);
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
        context = T.initWithMode(0, 0, mode, 0, 0, "gkr/batch/v1");
        context = T.absorb(context, "offset", 0, abi.encodePacked(offset));
        uint256 len;
        for (uint32 i; i < reductions.length; ++i) {
            Reduction calldata r = reductions[i];
            if ((r.maskWeights.length != 0) != (mode == 1) || r.maskWeights.length > 650) revert Shape();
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
        uint256 power = 1;
        uint256 dst;
        for (uint256 i; i < reductions.length; ++i) {
            Reduction calldata r = reductions[i];
            for (uint256 j; j < r.maskWeights.length; ++j) {
                linear.weights[dst++] = F.mulMod(power, r.maskWeights[j]);
            }
            linear.value = F.addMod(linear.value, F.mulMod(power, r.maskValue));
            power = F.mulMod(power, eta);
        }
    }

    /// @notice Reduce a degree-two, degree-three or degree-six product sum.
    function verifySumcheck(Config memory c, uint8 d, uint256 claim, bytes calldata proof)
        external
        pure
        returns (Reduction memory result)
    {
        if (d != 2 && d != 3 && d != 6) revert Shape();
        Session memory s = init(c, 1, d);
        s.t = T.absorbField(s.t, "sum", 0, claim);
        uint256 terminal;
        (result.point, terminal) = rounds(s, proof, c.n, d, claim);
        result.values = fields(s, proof, d, "terminal", c.n);
        uint256 product = 1;
        for (uint256 i; i < d; ++i) {
            product = F.mulMod(product, result.values[i]);
        }
        if (product != terminal) revert Relation();
        finish(s, c, proof, result);
    }

    function operand(uint256[] memory v, uint8 i) private pure returns (uint256) {
        if (i == 255) return 1;
        if (i >= v.length) revert Shape();
        return v[i];
    }

    function gates(Term[] calldata terms, uint256[] memory v, uint256 beta) private pure returns (uint256 total) {
        for (uint256 i; i < terms.length; ++i) {
            Term calldata term = terms[i];
            uint256 scalar = term.coefficient;
            uint256 power = beta;
            for (uint256 g = term.gate; g != 0; g >>= 1) {
                if (g & 1 != 0) scalar = F.mulMod(scalar, power);
                power = F.mulMod(power, power);
            }
            uint256 x = operand(v, term.left);
            uint256 y;
            if (term.right == 254) {
                if (term.left == 255) revert Shape();
                y = F.mulMod(x, x);
                y = F.mulMod(y, y);
            } else {
                y = operand(v, term.right);
            }
            total = F.addMod(total, F.mulMod(scalar, F.mulMod(x, y)));
        }
    }

    /// @notice Operand 255 denotes one. Right operand 254 raises the left column to power five.
    function verifyZerocheck(Config memory c, uint8 width, Term[] calldata terms, bytes calldata proof)
        external
        pure
        returns (Reduction memory result)
    {
        if (width == 0 || width > 64 || terms.length == 0) revert Shape();
        Session memory s = init(c, 2, width);
        uint8 d = 3;
        for (uint32 j; j < terms.length; ++j) {
            Term calldata a = terms[j];
            if (a.right == 254) d = 6;
            if (a.coefficient >= F.P) revert Shape();
            s.t = T.absorb(s.t, "term", j, abi.encodePacked(a.gate, a.left, a.right, a.coefficient));
        }
        uint256 beta = coin(s, "gate", 0);
        uint256[] memory r = new uint256[](c.n);
        for (uint32 j; j < c.n; ++j) {
            r[j] = coin(s, "row", j);
        }
        uint256 terminal;
        (result.point, terminal) = rounds(s, proof, c.n, d, 0);
        result.values = fields(s, proof, width, "terminal", c.n);
        if (terminal != F.mulMod(eq(r, result.point), gates(terms, result.values, beta))) revert Relation();
        finish(s, c, proof, result);
    }

    function combine(uint256[] memory v, uint256 lambda) private pure returns (uint256) {
        return F.addMod(F.addMod(F.mulMod(v[0], v[3]), F.mulMod(v[2], v[1])), F.mulMod(lambda, F.mulMod(v[1], v[3])));
    }

    /// @notice Reduce the lookup to multiplicity, table and query evaluations.
    function verifyLogUpGkr(Config memory c, bytes calldata proof) external pure returns (Reduction memory result) {
        Session memory s = init(c, 3, 3);
        uint256 gamma = coin(s, "gamma", 0);
        uint256[] memory root = fields(s, proof, 2, "root", 0);
        if (root[0] != 0 || root[1] == 0) revert Relation();
        result.denominator = root[1];
        uint256[] memory r = new uint256[](0);
        for (uint32 i; i <= c.n; ++i) {
            uint256 lambda = coin(s, "lambda", i);
            uint256 claim = F.addMod(result.numerator, F.mulMod(lambda, result.denominator));
            (uint256[] memory point, uint256 terminal) = rounds(s, proof, i, 3, claim);
            uint256[] memory v = fields(s, proof, 4, "terminal", i);
            if (terminal != F.mulMod(eq(r, point), combine(v, lambda))) revert Relation();
            uint256 u = coin(s, "branch", i);
            result.numerator = lerp(v[0], v[2], u);
            result.denominator = lerp(v[1], v[3], u);
            if (i == c.n) {
                if (v[2] != F.P - 1) revert Relation();
                result.selector = u;
                result.point = point;
                result.values = new uint256[](3);
                result.values[0] = v[0];
                result.values[1] = F.subMod(gamma, v[1]);
                result.values[2] = F.subMod(gamma, v[3]);
            } else {
                r = new uint256[](i + 1);
                r[0] = u;
                for (uint256 j; j < i; ++j) {
                    r[j + 1] = point[j];
                }
            }
        }
        finish(s, c, proof, result);
    }
}
