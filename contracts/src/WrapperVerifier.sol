// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {IWrapperVerifier} from "./IWrapperVerifier.sol";
import {Goldilocks3 as F} from "./Goldilocks3.sol";
import {Transcript as T} from "./Transcript.sol";
import {GkrVerifier as G} from "./GkrVerifier.sol";
import {N16WhirVerifier} from "./N16WhirVerifier.sol";
import {WhirVerifier as W} from "./WhirVerifier.sol";

/// @dev Shared verifier logic. Only the fixture harness supplies a test digest.
/// The circuit is one native width-12 Goldilocks Poseidon2 permutation (circuit_dsl):
/// eight gate columns pair each S-box input X with its output Y = X^7 over 4096 rows.
abstract contract MiniVerifier is IWrapperVerifier {
    error InvalidConfiguration();
    error InvalidStatement();
    error InvalidProof();
    error InvalidFrontier();

    uint8 public immutable ZKVM_ID;
    uint8 public immutable WRAP_MODE;
    uint8 public immutable SETUP_MODE;
    bytes32 public immutable SETUP_ROOT;
    address public immutable FRONTIER_ADDR;
    bytes32 public immutable FRONTIER_CODEHASH;
    bytes32 public immutable PARAM_DIGEST;
    G public immutable GKR_VERIFIER;
    N16WhirVerifier public immutable WHIR_VERIFIER;
    uint8 private constant ONE = 255;
    uint8 private constant POWER7 = 253;
    string internal constant VERSION =
        "starkryoshka/mini/v4/goldilocks-t12-d7-rf8-rp22/x7/12x8/keccak256/n16-q26.18-w26.24";
    /// @dev Witness layout: the gated half starts at 2^15 and the zerocheck masks
    /// occupy the 512-slot block before it. Wiring touches the first X and Y blocks.
    uint32 private constant GATED = 32768;
    uint32 private constant MASK = GATED - 512;
    uint256 private constant ROUNDS = 30;
    /// @dev Plonky3 width-12 round keys in permutation order, then the internal diagonal.
    bytes internal constant KEYS =
        hex"13dcf33aba214f4630b3b654a1da6d831fc634ada6159b56937459964dc03466edd2ef2ca7949924ede9affde0e22f688515b9d6bac9282d6b5c07b4e9e900d81ec66368838c8a089042367d80d1fbab400283564a3c37994a00be0466bca75e7913beee58e3817ff545e88532237d9022f8cb87360420056f04990e247a2623fe22e87ba37c38cdd20e32c85ffe2815117227674048fe734e9fb7ea98a6b145e0866c232b8af08b00bbc779168849647031c0fb990d7116240a9e87cf35108f2e6363a5a12244b35e1c3787d1b5011c4132660e2a196e8b3a013b648d3d4327f79839f49888ea43fe85658ebafe1439b6889825a14240bd578453605541382b4508cda8f6b63ce99c3ef35848684c910812bde23c87178cfe49638f7f722c148e3f688ce885cbf5b8e110acf746a87db4b2e8973a6dabef9e714c5da3d462ec6438f9033d3d0c1524312f7cf1a2719923f843bb47acbf719183f11a34be9f01839062fbb9d45dbf24b56e7e6c2e43fae1683da61c962a72a95c63971a19bfa74adf842aa75d4316f8fbb871aa4ab4eb68e85b6eb2dd6aeb07a0b06b2d270380d94e0228bd282de48bdd91d3250c5278209c68b88bba778fb5e18cdab77f3877b296a3e808da93fa8370ecbda11a327e3f9075283775dad8b78095bb23c6aa843f36b9fe72ad4e5f69bc96780b10b5533f1d341f2eb7b8814e939e9815838818da366b3ae2a31604bc89db1e7287d5096102f411f9ef565958725c5e7ac1f0ab0df5856c798883e7f7bb62a8da4c961bc68be7c94882a24daf996d5d5cdaedd99717f025e7daf6a56436679e6e7216f48a223d99047af267bb512e35a133ba9afbbf44097671aa03f04058ebf6811e615cca84703fac7ffb9b55c7945de6469f8e05bf09808e934f2ea900de876307d77748fff2b38dfb896b99a676dd3b5d81ac4bb7c627cf7c13adb6ebe5e9e2f5ba2d33378cafa24ae31e5b73807543f8c209208814bfebb10f782e64b6bb5b93ddadd5a48eac90b50fadd4c54c736ea4b1d58dbb86ed817fd86d5ed1a533f34ddd28686aa3e36b7cb9591abd3476689f36047d766678f13875a2a11112625f5b4921fd10a3f8304958f9b40711443b0280d2697eb8b2bde88e3493790b51731b3f11caf9dd737640237acfb8f72878164e744ec4db23cefc261e00e58f422c634021dd28d906a62ddaf32a46ab5f465b5fbfce13201f3f7e6bf30d2e7adb5304e2ecdf4ee4abad48e9f94e82182d3950194ee52e3744d887c5a1341c7cac0083b22302fb26c30c834aaea3c587273bf7d3f798e24961823ec7962deba3e9a2cd94fffffffeffffffff000000000000000100000000000000027fffffff80000001000000000000000300000000000000047fffffff80000000fffffffefffffffefffffffefffffffdbfffffff400000013fffffffc0000000dfffffff20000001";

    constructor(uint8 mode, uint8 setup, G gkr, N16WhirVerifier pcs, bytes32 circuit) {
        if (mode > 1 || setup > 1 || address(gkr).code.length == 0 || pcs.mode() != mode) {
            revert InvalidConfiguration();
        }
        bytes32 root = pcs.setupRoot();
        address frontier = pcs.frontier();
        if (setup == 1) {
            uint256 expected = mode == 0
                ? 0xaef61f2eeb30268063cf1e6f119d0086c090e7d002a48b310ad401d44d2009e0
                : 0xacb3ef833bf53ea5aea51bbf684ee8ecc313b6a37043954afad8457595c18b1b;
            if (uint256(root) != expected) revert InvalidConfiguration();
        }
        if (
            (root == 0) != (setup == 0) || (frontier == address(0)) != (setup == 0)
                || frontier.codehash != pcs.codeHash()
        ) {
            revert InvalidConfiguration();
        }
        ZKVM_ID = 0;
        WRAP_MODE = mode;
        SETUP_MODE = setup;
        SETUP_ROOT = root;
        FRONTIER_ADDR = frontier;
        FRONTIER_CODEHASH = pcs.codeHash();
        PARAM_DIGEST = T.paramDigest(circuit, mode, setup);
        GKR_VERIFIER = gkr;
        WHIR_VERIFIER = pcs;
    }

    /// @notice Zerocheck bytes after the root: 12 rounds of 8 coefficients, the
    /// terminals and, in private mode, the mask sum and evaluation.
    function zeroLength() public view returns (uint256) {
        return 24 * (12 * 8 + 8 + uint256(SETUP_MODE) + 2 * uint256(WRAP_MODE));
    }

    // Identical order to circuit_dsl::terms: X^7 - Y on each column pair.
    function gates() private pure returns (G.Term[] memory t) {
        t = new G.Term[](8);
        for (uint8 i; i < 8; ++i) {
            t[i] = i % 2 == 0 ? G.Term(i / 2, i, POWER7, F.ONE) : G.Term(i / 2, i, ONE, F.neg(F.ONE));
        }
    }

    function decode(bytes32 word) private pure returns (uint256[4] memory lanes) {
        for (uint256 i; i < 4; ++i) {
            lanes[i] = (uint256(word) >> (192 - 64 * i)) & type(uint64).max;
            if (lanes[i] >= F.P) revert InvalidStatement();
        }
    }

    function keyAt(bytes memory keys, uint256 i) private pure returns (uint256 x) {
        assembly ("memory-safe") { x := shr(192, mload(add(add(keys, 32), shl(3, i)))) }
    }

    /// @dev circuit_dsl::key. Zero for inactive lanes and the final layer.
    function key(bytes memory keys, uint256 round, uint256 lane) private pure returns (uint256) {
        if (round < 4) return keyAt(keys, 12 * round + lane);
        if (round < 26) return lane == 0 ? keyAt(keys, 44 + round) : 0;
        if (round < ROUNDS) return keyAt(keys, 70 + 12 * (round - 26) + lane);
        return 0;
    }

    function partialRound(uint256 round) private pure returns (bool) {
        return round >= 4 && round < 26;
    }

    // Row combinations of the external (circ(2M4, M4, M4)) and internal (1 + D) layers.
    function layers(bytes memory keys, uint256[12] memory lanes)
        private
        pure
        returns (uint256[12] memory ext, uint256[12] memory internalLayer)
    {
        bytes16 m4 = hex"02030101010203010101020303010102";
        uint256 sum;
        for (uint256 i; i < 12; ++i) {
            sum = F.add(sum, lanes[i]);
        }
        for (uint256 j; j < 12; ++j) {
            for (uint256 i; i < 12; ++i) {
                uint256 c = uint8(m4[(i % 4) * 4 + j % 4]) << (i / 4 == j / 4 ? 1 : 0);
                ext[j] = F.add(ext[j], F.scale(lanes[i], c));
            }
            internalLayer[j] = F.add(sum, F.scale(lanes[j], keyAt(keys, 118 + j)));
        }
    }

    /// @dev circuit_dsl::wiring. Transition t at lane l has weight a^(t+1) b^l and the
    /// four output equations follow t = 30. Weights are written from index at.
    function wiring(
        uint256[4] memory input,
        uint256[4] memory output,
        uint256 a,
        uint256 b,
        uint256[] memory w,
        uint256 at
    ) private view returns (uint256 constants, uint256 pub) {
        bytes memory keys = KEYS;
        uint256[12] memory lanes;
        lanes[0] = F.ONE;
        for (uint256 l = 1; l < 12; ++l) {
            lanes[l] = F.mul(lanes[l - 1], b);
        }
        (uint256[12] memory ext, uint256[12] memory internalLayer) = layers(keys, lanes);
        for (uint256 j; j < 4; ++j) {
            pub = F.add(pub, F.scale(ext[j], input[j]));
        }
        pub = F.mul(pub, a);
        bool direct = SETUP_MODE == 0;
        uint256 power = a;
        for (uint256 t; t <= ROUNDS; ++t) {
            for (uint256 l; l < 12; ++l) {
                uint256 c = F.mul(power, lanes[l]);
                w[at + 16 * t + l] = F.add(w[at + 16 * t + l], c);
                if (direct) constants = F.add(constants, F.scale(c, key(keys, t, l)));
            }
            power = F.mul(power, a);
            if (t == ROUNDS) break;
            bool inner = partialRound(t);
            for (uint256 l; l < 12; ++l) {
                // Inactive lanes bypass the S-box.
                uint256 slot = at + (inner && l != 0 ? 0 : 512) + 16 * t + l;
                w[slot] = F.sub(w[slot], F.mul(power, inner ? internalLayer[l] : ext[l]));
            }
        }
        for (uint256 l; l < 4; ++l) {
            uint256 c = F.mul(power, lanes[l]);
            w[at + 16 * ROUNDS + l] = F.add(w[at + 16 * ROUNDS + l], c);
            pub = F.add(pub, F.scale(c, output[l]));
        }
    }

    // Column i at row (low, high): nine low row bits, three column bits, three
    // instance bits and the gated half.
    function claims(G.Reduction memory z) private view returns (W.Claim[] memory out) {
        out = new W.Claim[](8);
        for (uint256 i; i < 8; ++i) {
            uint256[] memory point = new uint256[](16);
            for (uint256 j; j < 9; ++j) {
                point[j] = z.point[j];
            }
            for (uint256 j; j < 3; ++j) {
                point[9 + j] = (i >> j) & 1 == 0 ? 0 : F.ONE;
                point[12 + j] = z.point[9 + j];
            }
            point[15] = F.ONE;
            out[i] = W.Claim(point, z.values[i], 0);
        }
        if (SETUP_MODE == 1) out[0].setup = z.values[8];
    }

    function opening(G.Reduction memory z, bytes32 programVkey, bytes32 publicValuesHash, bytes calldata pcs)
        private
        view
        returns (bytes32 context, W.LinearClaim memory linear)
    {
        uint32 skip = WRAP_MODE == 0 ? 512 : 0;
        linear.offset = MASK + skip;
        linear.weights = new uint256[](1536 - skip);
        if (WRAP_MODE == 1) {
            if (z.maskWeights.length > 512) revert InvalidProof();
            for (uint256 i; i < z.maskWeights.length; ++i) {
                linear.weights[i] = z.maskWeights[i];
            }
            linear.value = z.maskValue;
        }
        // The mask functional keeps unit weight. Every wire has a positive power of a.
        context = T.session(WRAP_MODE, z.context, "mini/wiring/v2");
        uint256 a;
        uint256 b;
        (context, a) = T.challengeField(context, "wire", 0);
        (context, b) = T.challengeField(context, "wire", 1);
        (uint256 constants, uint256 pub) =
            wiring(decode(programVkey), decode(publicValuesHash), a, b, linear.weights, 512 - skip);
        // The tree policy takes the fixed inner product from the PCS message.
        if (SETUP_MODE == 1) constants = F.decodeExt(pcs, 0);
        linear.value = F.add(linear.value, F.add(pub, constants));
    }

    /// @inheritdoc IWrapperVerifier
    function verify(uint8 zkvmId, bytes32 programVkey, bytes32 publicValuesHash, bytes calldata proof)
        external
        view
        override
        returns (bool)
    {
        if (zkvmId != ZKVM_ID) return false;
        if (SETUP_MODE == 1 && FRONTIER_ADDR.codehash != FRONTIER_CODEHASH) revert InvalidFrontier();
        uint256 end = 32 + zeroLength();
        if (proof.length <= end) revert InvalidProof();
        bytes32 witness = bytes32(proof[:32]);
        decode(programVkey);
        decode(publicValuesHash);
        bytes32 context = T.initWithParams(
            0, 0, WRAP_MODE, PARAM_DIGEST, SETUP_ROOT, abi.encodePacked(zkvmId, programVkey, publicValuesHash)
        );
        G.Config memory c = G.Config(12, WRAP_MODE, T.absorbDigest(context, "witness", 0, witness));
        G.Reduction memory z = GKR_VERIFIER.verifyZerocheck(c, 8 + SETUP_MODE, gates(), proof[32:end]);
        W.LinearClaim memory linear;
        (context, linear) = opening(z, programVkey, publicValuesHash, proof[end:]);
        return WHIR_VERIFIER.verifyBatch(context, witness, claims(z), linear, proof[end:]);
    }
}

/// @notice Production n16 schedule for the Goldilocks mini-circuit only.
/// @dev Deploy with trusted verifier implementations and the reviewed fixed root.
contract WrapperVerifier is MiniVerifier {
    constructor(uint8 mode, uint8 setup, G gkr, N16WhirVerifier pcs)
        MiniVerifier(mode, setup, gkr, pcs, keccak256(bytes(VERSION)))
    {}
}
