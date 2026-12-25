// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {Transcript as T} from "./Transcript.sol";
import {Goldilocks3 as F} from "./Goldilocks3.sol";
import {MerkleMultiProof as M} from "./MerkleMultiProof.sol";

/// @notice BEEP opening of the 2^17-entry Stage B table, as in crates/beep.
/// @dev Round 0 commits 32 rows on 2^22 public random points, round 1 the folded
/// table as 32 rows on 2^21 points; five sumcheck folds each, then the final
/// polynomial of 128 coefficients in the clear. Point i of round r is the first
/// eight bytes of keccak256("starkryoshka/beep/domain/v1" || r || i) shifted
/// right by one bit: a 63-bit word below P.
/// Each round samples four out-of-domain points, each with five row coins, and
/// reads one combined answer per point: sum_i prod_s b[t][s]^(bit s of i) row_i(z[t]).
/// Each sumcheck message carries one split value per point, the claim on the rows
/// whose low bit is one; the verifier folds the answers along.
/// The caller draws the round-0 samples and absorbs y0 with `deep` right after the
/// root, runs its own challenges, then calls `replay` and checks
/// residual = fold(coins, poly).
contract StageBBeepVerifier {
    error Rejected();
    error InvalidLength();

    uint256 private constant ROWS = 32;
    uint256 private constant FINAL = 128;
    uint256 private constant DEEP = 4;
    uint256 private constant DEEP_BYTES = DEEP * 24;
    // Samples of one round: DEEP points, then 5 row coins per point.
    uint256 private constant SAMPLES = DEEP * 6;
    uint32 private constant LOG0 = 22;
    uint32 private constant LOG1 = 21;
    uint32 private constant Q0 = 14;
    uint32 private constant Q1 = 10;
    uint32 private constant W0 = 21;
    uint32 private constant W1 = 21;
    bytes private constant TAG = "starkryoshka/beep/domain/v1";

    struct Run {
        bytes32 t;
        uint256 at;
        uint256 claim;
        uint256 gamma;
        uint256[] coins;
        uint256[SAMPLES] s1;
        uint256[SAMPLES] s;
        uint256[DEEP] y;
        bytes32 root1;
    }

    /// @notice Draw the round-0 samples and absorb the combined answers y0.
    function deep(bytes32 t, bytes calldata y0) external pure returns (bytes32, uint256[SAMPLES] memory s0) {
        if (y0.length != DEEP_BYTES) revert InvalidLength();
        t = samples(t, s0, "beep/z0", "beep/b0");
        for (uint256 i; i < DEEP; ++i) {
            F.decodeExt(y0, 24 * i);
        }
        t = T.absorb(t, "beep/y0", 0, y0);
        return (t, s0);
    }

    // The points (index t), then the row coins (index 5 t + s).
    function samples(bytes32 t, uint256[SAMPLES] memory out, bytes memory lz, bytes memory lb)
        internal
        pure
        returns (bytes32)
    {
        for (uint32 j; j < DEEP; ++j) {
            (t, out[j]) = T.challengeField(t, lz, j);
        }
        for (uint32 j; j < 5 * DEEP; ++j) {
            (t, out[DEEP + j]) = T.challengeField(t, lb, j);
        }
        return t;
    }

    function point(uint8 round, uint64 index) internal pure returns (uint256) {
        return uint256(keccak256(abi.encodePacked(TAG, round, index))) >> 193;
    }

    function eqTable(uint256[] memory coins, uint256 first) internal pure returns (uint256[] memory t) {
        t = new uint256[](ROWS);
        t[0] = F.ONE;
        uint256 size = 1;
        for (uint256 b; b < 5; ++b) {
            uint256 x = coins[first + b];
            for (uint256 i; i < size; ++i) {
                uint256 e = F.mul(t[i], x);
                t[i + size] = e;
                t[i] = F.sub(t[i], e);
            }
            size <<= 1;
        }
    }

    function eqPowers(uint256[] memory coins, uint256 z) internal pure returns (uint256 acc) {
        acc = F.ONE;
        for (uint256 b; b < 5; ++b) {
            acc = F.mul(acc, F.add(F.ONE, F.mul(coins[5 + b], F.sub(z, F.ONE))));
            z = F.square(z);
        }
    }

    function horner(uint256[] memory poly, uint256 x) internal pure returns (uint256 acc) {
        for (uint256 i = FINAL; i > 0; --i) {
            acc = F.add(F.mul(acc, x), poly[i - 1]);
        }
    }

    // Each message is (c0, c2) and the split values; the answer y[t] splits into
    // e0 = y[t] - b[t][s] e1 and e1 = split[t], then folds to e0 + r (e1 - e0).
    function sumcheck(Run memory run, bytes calldata proof, uint32 first) internal pure {
        uint256[] memory m = new uint256[](3 + DEEP);
        for (uint32 b = first; b < first + 5; ++b) {
            m[0] = F.decodeExt(proof, run.at);
            m[2] = F.decodeExt(proof, run.at + 24);
            m[1] = F.sub(F.sub(run.claim, F.double(m[0])), m[2]);
            for (uint256 t; t < DEEP; ++t) {
                m[3 + t] = F.decodeExt(proof, run.at + 48 + 24 * t);
            }
            run.at += 48 + 24 * DEEP;
            run.t = T.absorbFields(run.t, "beep/sumcheck", b, m);
            uint256 r;
            (run.t, r) = T.challengeField(run.t, "beep/fold", b);
            run.coins[b] = r;
            run.claim = F.add(m[0], F.mul(F.add(m[1], F.mul(m[2], r)), r));
            for (uint256 t; t < DEEP; ++t) {
                uint256 e1 = m[3 + t];
                uint256 e0 = F.sub(run.y[t], F.mul(run.s[DEEP + 5 * t + (b - first)], e1));
                run.y[t] = F.add(e0, F.mul(r, F.sub(e1, e0)));
            }
        }
    }

    function siblingCount(uint32 height, uint64[] memory sorted) internal pure returns (uint256 count) {
        uint64[] memory active = new uint64[](sorted.length);
        for (uint256 i; i < sorted.length; ++i) {
            active[i] = sorted[i];
        }
        uint256 len = sorted.length;
        for (uint256 h; h < height; ++h) {
            uint256 read;
            uint256 written;
            while (read < len) {
                uint64 index = active[read++];
                if (read < len && active[read] == index ^ 1) {
                    ++read;
                } else {
                    ++count;
                }
                uint64 parent = index >> 1;
                if (written == 0 || active[written - 1] != parent) active[written++] = parent;
            }
            len = written;
        }
    }

    // Draw the queries, read one leaf per distinct index and check the multiproof.
    // Returns the drawn indices and, for each, the offset of its leaf in proof.
    function open(Run memory run, bytes calldata proof, uint8 round, bytes32 root, uint256 leafBytes)
        internal
        pure
        returns (uint64[] memory drawn, uint256[] memory at)
    {
        uint32 log = round == 0 ? LOG0 : LOG1;
        (run.t, drawn) = T.challengeIndices(run.t, "beep/query", round, round == 0 ? Q0 : Q1, log);
        uint64[] memory sorted = new uint64[](drawn.length);
        uint256 n;
        for (uint256 i; i < drawn.length; ++i) {
            uint64 x = drawn[i];
            uint256 j = n;
            bool seen;
            for (uint256 k; k < n; ++k) {
                if (sorted[k] == x) seen = true;
            }
            if (seen) continue;
            while (j > 0 && sorted[j - 1] > x) {
                sorted[j] = sorted[j - 1];
                --j;
            }
            sorted[j] = x;
            ++n;
        }
        assembly ("memory-safe") { mstore(sorted, n) }
        bytes[] memory payloads = new bytes[](n);
        uint256 base = run.at;
        for (uint256 k; k < n; ++k) {
            payloads[k] = take(run, proof, leafBytes);
        }
        uint256 count = siblingCount(log, sorted);
        bytes32[] memory siblings = new bytes32[](count);
        for (uint256 k; k < count; ++k) {
            siblings[k] = bytes32(take(run, proof, 32));
        }
        M.verifyMultiProof(round, log, root, sorted, payloads, siblings);
        at = new uint256[](drawn.length);
        for (uint256 i; i < drawn.length; ++i) {
            for (uint256 k; k < n; ++k) {
                if (sorted[k] == drawn[i]) at[i] = base + leafBytes * k;
            }
        }
    }

    // The next n bytes of the proof, rejecting truncation with an error.
    function take(Run memory run, bytes calldata proof, uint256 n) internal pure returns (bytes calldata out) {
        if (run.at > proof.length || proof.length - run.at < n) revert InvalidLength();
        out = proof[run.at:run.at + n];
        run.at += n;
    }

    function nonce(Run memory run, bytes calldata proof) internal pure returns (uint64) {
        return uint64(bytes8(take(run, proof, 8)));
    }

    // Round 0 through the round-0 queries. Leaves the batching coin and the
    // round-1 claim in run and returns the drawn points.
    function round0(Run memory run, bytes32 root, bytes calldata proof) internal pure returns (uint256[] memory xs) {
        sumcheck(run, proof, 0);
        uint256[DEEP] memory y0 = run.y;
        run.root1 = bytes32(take(run, proof, 32));
        run.t = T.absorbDigest(run.t, "beep/root1", 0, run.root1);
        run.t = samples(run.t, run.s1, "beep/z1", "beep/b1");
        uint256[DEEP] memory y1;
        for (uint256 i; i < DEEP; ++i) {
            y1[i] = F.decodeExt(proof, run.at + 24 * i);
        }
        run.y = y1;
        run.s = run.s1;
        run.t = T.absorb(run.t, "beep/y1", 0, take(run, proof, DEEP_BYTES));
        run.t = T.verifyGrinding(run.t, 0, W0, nonce(run, proof));
        (uint64[] memory drawn, uint256[] memory at) = open(run, proof, 0, root, ROWS * 8);
        (run.t, run.gamma) = T.challengeField(run.t, "beep/gamma", 0);
        uint256[] memory eq0 = eqTable(run.coins, 0);
        uint256 power = run.gamma;
        for (uint256 t; t < DEEP; ++t) {
            run.claim = F.add(run.claim, F.mul(power, y0[t]));
            power = F.mul(power, run.gamma);
        }
        xs = new uint256[](drawn.length);
        for (uint256 k; k < drawn.length; ++k) {
            uint256 v;
            for (uint256 i; i < ROWS; ++i) {
                v = F.add(v, F.scale(eq0[i], F.decodeBase(proof, at[k] + 8 * i)));
            }
            run.claim = F.add(run.claim, F.mul(power, v));
            power = F.mul(power, run.gamma);
            xs[k] = point(0, drawn[k]);
        }
    }

    /// @notice Verify the opening for the claim `<W, T> = claim` and return the
    /// part of the final claim that the caller's folded weights must match.
    function replay(
        bytes32 t,
        bytes32 root,
        uint256[SAMPLES] calldata s0,
        bytes calldata y0,
        uint256 claim,
        bytes calldata proof
    ) external pure returns (uint256 residual, uint256[] memory coins, uint256[] memory poly) {
        Run memory run;
        run.t = t;
        run.claim = claim;
        run.coins = new uint256[](10);
        run.s = s0;
        for (uint256 i; i < DEEP; ++i) {
            run.y[i] = F.decodeExt(y0, 24 * i);
        }
        uint256[] memory xs = round0(run, root, proof);
        sumcheck(run, proof, 5);
        poly = new uint256[](FINAL);
        for (uint256 i; i < FINAL; ++i) {
            poly[i] = F.decodeExt(proof, run.at + 24 * i);
        }
        run.at += 24 * FINAL;
        run.t = T.absorbFields(run.t, "beep/pf", 0, poly);
        run.t = T.verifyGrinding(run.t, 1, W1, nonce(run, proof));
        (uint64[] memory drawn, uint256[] memory at) = open(run, proof, 1, run.root1, ROWS * 24);
        if (run.at != proof.length) revert InvalidLength();
        checks(run, proof, poly, eqTable(run.coins, 5), drawn, at);
        residual = run.claim;
        coins = run.coins;
        uint256 power = run.gamma;
        for (uint256 k; k < DEEP + xs.length; ++k) {
            uint256 z = k < DEEP ? s0[k] : F.fromBase(xs[k - DEEP]);
            uint256 z32 = F.pow2k(z, 5);
            residual = F.sub(residual, F.mul(F.mul(power, eqPowers(coins, z)), horner(poly, z32)));
            power = F.mul(power, run.gamma);
        }
    }

    function checks(
        Run memory run,
        bytes calldata proof,
        uint256[] memory poly,
        uint256[] memory eq1,
        uint64[] memory drawn,
        uint256[] memory at
    ) internal pure {
        // The round-1 answers, folded through the round-1 messages.
        for (uint256 t; t < DEEP; ++t) {
            if (horner(poly, run.s1[t]) != run.y[t]) revert Rejected();
        }
        for (uint256 k; k < drawn.length; ++k) {
            uint256 v;
            for (uint256 i; i < ROWS; ++i) {
                v = F.add(v, F.mul(eq1[i], F.decodeExt(proof, at[k] + 24 * i)));
            }
            if (horner(poly, F.fromBase(point(1, drawn[k]))) != v) revert Rejected();
        }
    }
}
