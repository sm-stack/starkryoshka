// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {IWrapperVerifier} from "./IWrapperVerifier.sol";
import {Transcript as T} from "./Transcript.sol";
import {Goldilocks3 as F} from "./Goldilocks3.sol";
import {StageBAir} from "./StageBAir.sol";
import {StageBClaims} from "./StageBClaims.sol";
import {StageBBeepVerifier as PCS} from "./StageBBeepVerifier.sol";
import {WrapperParams as P} from "./generated/WrapperParams.sol";

/// @notice Reference verifier of the narrow Stage B AIR proof of a production Stage A proof.
/// @dev Wire format: root, Stage A publics, the BEEP row answers y0, 11 zerocheck messages
/// of 8 coefficients, 89 openings, then the BEEP opening of one batched functional.
contract StageBWrapperVerifier is IWrapperVerifier {
    error InvalidConfiguration();
    error InvalidLength();
    error InvalidStatement();

    uint8 public immutable innerMode;
    StageBAir public immutable air;
    StageBClaims public immutable claims;
    PCS public immutable pcs;
    string private constant VERSION = "starkryoshka/stage-b/air/v2/beep";
    uint256 private constant ROUNDS = 11;
    uint256 private constant OPENINGS = 89;
    uint256 private constant ZERO_BYTES = (ROUNDS * 8 + OPENINGS) * 24;
    uint256 private constant DEEP = 4;
    uint256 private constant DEEP_BYTES = DEEP * 32 * 24;
    /// @dev Power of delta on the slot-zero claim: one past the claims.
    uint256 private constant SLOT_ZERO_POWER = 1768;

    constructor(uint8 mode, StageBAir constraints, StageBClaims functional, PCS beep) {
        if (
            mode > 1 || address(constraints).code.length == 0 || address(functional).code.length == 0
                || address(beep).code.length == 0
        ) revert InvalidConfiguration();
        innerMode = mode;
        air = constraints;
        claims = functional;
        pcs = beep;
    }

    function publicsLength() private view returns (uint256) {
        return 24 * (56 + 3 * uint256(innerMode)) + 64;
    }

    // Bind the policy, statement, both schedules and the root before any coin.
    function context(bytes32 key, bytes32 output, bytes32 root) private view returns (bytes32) {
        bytes memory head =
            abi.encodePacked(hex"01", uint32(9), T.length32(bytes(VERSION)), VERSION, uint32(2), innerMode, uint8(0));
        head = bytes.concat(head, abi.encodePacked(uint32(65), uint8(0), key, output));
        // BEEP: domains 2^22 and 2^21, work 25 and 22, queries 14 and 10.
        bytes memory outer = abi.encodePacked(
            uint32(16), uint32(22), uint32(21), uint32(25), uint32(22), uint32(2), uint8(14), uint8(10)
        );
        bytes memory inner = innerMode == 0 ? P.A_NONZK : P.A_ZK;
        return keccak256(bytes.concat(head, outer, inner, abi.encodePacked(uint32(32), root)));
    }

    // Each public word is one canonical 8-byte base element.
    function canonical(bytes32 word) private pure returns (bool ok) {
        ok = true;
        for (uint256 i; i < 4; ++i) {
            if ((uint256(word) >> (192 - 64 * i)) & type(uint64).max >= F.P) ok = false;
        }
    }

    // Canonical publics, then the native verifier's rejections of degenerate challenges.
    function admissible(bytes calldata raw) private view {
        uint256 fields = 56 + 3 * uint256(innerMode);
        for (uint256 i; i < fields; ++i) {
            F.decodeExt(raw, 24 * i);
        }
        for (uint256 i; i < 8; ++i) {
            if (uint64(bytes8(raw[24 * fields + 8 * i:24 * fields + 8 * i + 8])) >= F.P) revert InvalidStatement();
        }
        uint256 n = 16 + uint256(innerMode);
        // Field order: gate, row[12], [rho], z[12], [eta], wire[2], beta, coins[n], ood.
        uint256 zk = innerMode;
        uint256 ood = F.decodeExt(raw, 24 * (29 + 2 * zk + n));
        uint256 d1 = innerMode == 0 ? 26 : 28;
        uint256 shift = F.basePow(7, uint256(1) << d1) << 128;
        bool bad = F.pow2k(ood, n - 5) == F.ONE || F.pow2k(ood, d1) == shift;
        if (zk == 1) {
            uint256 c0 = F.decodeExt(raw, 24 * 31);
            bad = bad || F.decodeExt(raw, 24 * 13) == 0 || F.decodeExt(raw, 24 * 26) == 0 || c0 == 0 || c0 == F.ONE;
        }
        if (bad) revert InvalidStatement();
    }

    struct Run {
        bytes32 t;
        uint256 alpha;
        uint256 delta;
        uint256 claim;
        uint256 value;
        uint256[] point;
        uint256[] open;
    }

    function reduce(Run memory run, bytes calldata zero) private pure {
        uint256[] memory rho = new uint256[](ROUNDS);
        (run.t, run.alpha) = T.challengeField(run.t, "alpha", 0);
        for (uint32 j; j < ROUNDS; ++j) {
            (run.t, rho[j]) = T.challengeField(run.t, "rho", j);
        }
        uint256[] memory msg_ = new uint256[](8);
        run.point = new uint256[](ROUNDS);
        for (uint32 j; j < ROUNDS; ++j) {
            for (uint256 m; m < 8; ++m) {
                msg_[m] = F.decodeExt(zero, 24 * (8 * j + m));
            }
            run.t = T.absorbFields(run.t, "round", j, msg_);
            uint256 r;
            (run.t, r) = T.challengeField(run.t, "coin", j);
            uint256 power = F.ONE;
            for (uint256 m; m < 8; ++m) {
                power = F.mul(power, r);
                run.claim = F.add(run.claim, F.mul(msg_[m], F.sub(power, rho[j])));
            }
            run.point[j] = r;
        }
        run.open = new uint256[](OPENINGS);
        for (uint256 c; c < OPENINGS; ++c) {
            run.open[c] = F.decodeExt(zero, 24 * (88 + c));
        }
    }

    /// @inheritdoc IWrapperVerifier
    function verify(uint8 zkvmId, bytes32 programVkey, bytes32 publicValuesHash, bytes calldata proof)
        external
        view
        override
        returns (bool)
    {
        if (zkvmId != 0) return false;
        if (!canonical(programVkey) || !canonical(publicValuesHash)) revert InvalidStatement();
        uint256 plen = publicsLength();
        uint256 zeroAt = 32 + plen + DEEP_BYTES;
        if (proof.length <= zeroAt + ZERO_BYTES) revert InvalidLength();
        bytes32 root = bytes32(proof[:32]);
        bytes calldata raw = proof[32:32 + plen];
        admissible(raw);
        Run memory run;
        run.t = T.initWithParams(0, 0, 0, context(programVkey, publicValuesHash, root), 0, "stage-b/air");
        run.t = T.absorb(run.t, "publics", 0, raw);
        uint256[DEEP] memory z0;
        (run.t, z0) = pcs.deep(run.t, proof[32 + plen:zeroAt]);
        reduce(run, proof[zeroAt:zeroAt + ZERO_BYTES]);
        {
            // Openings, point, Stage A coins (zero tail) and root words.
            uint256[] memory data = new uint256[](125);
            for (uint256 c; c < OPENINGS; ++c) {
                data[c] = run.open[c];
            }
            for (uint256 j; j < ROUNDS; ++j) {
                data[89 + j] = run.point[j];
            }
            uint256 at = 24 * (28 + 2 * uint256(innerMode));
            for (uint256 i; i < 16 + uint256(innerMode); ++i) {
                data[100 + i] = F.decodeExt(raw, at + 24 * i);
            }
            for (uint256 i; i < 8; ++i) {
                data[117 + i] = uint64(bytes8(raw[plen - 64 + 8 * i:plen - 56 + 8 * i]));
            }
            if (air.check(innerMode, data, run.alpha) != run.claim) revert InvalidStatement();
        }
        run.t = T.absorbFields(run.t, "stage-b/opening", 0, run.open);
        (run.t, run.delta) = T.challengeField(run.t, "delta", 0);
        uint256 power = F.ONE;
        for (uint256 c; c < OPENINGS; ++c) {
            run.value = F.add(run.value, F.mul(power, run.open[c]));
            power = F.mul(power, run.delta);
        }
        run.value = F.add(run.value, claims.values(innerMode, raw, programVkey, publicValuesHash, power, run.delta));
        uint256 slot = F.pow(run.delta, SLOT_ZERO_POWER);
        run.value = F.add(run.value, F.scale(slot, uint256(programVkey) >> 192));
        (uint256 residual, uint256[] memory coins, uint256[] memory poly) =
            pcs.replay(run.t, root, z0, proof[32 + plen:zeroAt], run.value, proof[zeroAt + ZERO_BYTES:]);
        uint256 projected = claims.project(innerMode, raw, run.point, run.delta, slot, coins, poly);
        if (residual != projected) revert InvalidStatement();
        return true;
    }
}
