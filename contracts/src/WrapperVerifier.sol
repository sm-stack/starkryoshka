// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {IWrapperVerifier} from "./IWrapperVerifier.sol";
import {Proth192 as F} from "./Proth192.sol";
import {Transcript as T} from "./Transcript.sol";
import {GkrVerifier as G} from "./GkrVerifier.sol";
import {N16WhirVerifier} from "./N16WhirVerifier.sol";
import {WhirVerifier as W} from "./WhirVerifier.sol";

/// @dev Shared verifier logic. Only the fixture harness supplies a test digest.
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
    uint256 private constant GL = 0xffffffff00000001;
    uint8 private constant ONE = 255;
    string internal constant VERSION = "starkryoshka/mini/v3/gl4-rf8-rp22-m4-d1234/12x16/3813/keccak256/n16-26-24-24";

    constructor(uint8 mode, uint8 setup, G gkr, N16WhirVerifier pcs, bytes32 circuit) {
        if (mode > 1 || setup > 1 || address(gkr).code.length == 0 || pcs.mode() != mode) {
            revert InvalidConfiguration();
        }
        bytes32 root = pcs.setupRoot();
        address frontier = pcs.frontier();
        if (setup == 1) {
            uint256 expected = mode == 0
                ? 0x4b5962142243eeb7141a30f2ed24ead2bbc44ec26bc47eae08fa874c38bf93bb
                : 0x15dd67ba45a4dffc64dca57b16302b31910722418404faf7923ede08ad2cc29c;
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

    function term(uint8 g, uint8 a, uint8 b, uint256 c) private pure returns (G.Term memory) {
        // All coefficients below are canonical 191-bit constants.
        // forge-lint: disable-next-line(unsafe-typecast)
        return G.Term(g, a, b, uint192(c));
    }

    // Identical order to circuit_dsl::terms. Blocks 0..15 are the lookup column.
    function gates() private pure returns (G.Term[] memory t) {
        t = new G.Term[](50);
        uint256 n;
        for (uint8 k; k < 2; ++k) {
            uint8 b = 7 * k;
            uint8 v = 18 + k;
            uint8 aux = 22 + 2 * k;
            uint8 check = 15 - k;
            uint8 g = 4 * k;
            t[n++] = term(g, v, ONE, 1);
            for (uint8 j; j < 6; ++j) {
                t[n++] = term(g, b + j, ONE, F.P - (uint256(1) << (12 * j)));
            }
            t[n++] = term(g + 1, b + 6, ONE, 1);
            t[n++] = term(g + 1, b + 5, ONE, F.P - 256);
            t[n++] = term(g + 2, check, ONE, 1);
            t[n++] = term(g + 2, b + 2, ONE, F.P - 1);
            t[n++] = term(g + 2, ONE, ONE, F.P - 256);
            t[n++] = term(g + 2, aux + 1, ONE, 1);
            t[n++] = term(g + 2, aux, ONE, (1 << 28) - 1);
            for (uint8 j; j < 3; ++j) {
                t[n++] = term(g + 2, aux, b + 3 + j, F.P - (uint256(1) << (12 * j)));
            }
            if (k == 0) {
                t[n++] = term(g + 2, 27, check, F.P - 1);
                t[n++] = term(g + 2, 27, b + 2, 1);
                t[n++] = term(g + 2, 27, ONE, 256);
            }
            t[n++] = term(g + 3, aux + 1, v, 1);
            t[n++] = term(g + 3, aux + 1, ONE, F.P - (GL - 1));
        }
        t[n++] = term(8, 16, 17, 1);
        t[n++] = term(8, 26, ONE, F.P - 1);
        t[n++] = term(9, 27, 26, 1);
        t[n++] = term(9, 27, 18, F.P - GL);
        t[n++] = term(9, 27, 19, F.P - 1);
        t[n++] = term(10, 20, ONE, 1);
        t[n++] = term(10, 15, ONE, F.P - 1);
        t[n++] = term(11, 27, 22, 1);
        t[n] = term(12, 27, 23, 1);
    }

    function claim(uint256[] memory r, uint256 bits, uint256 blockId, uint256 value)
        private
        pure
        returns (W.Claim memory)
    {
        uint256[] memory point = new uint256[](16);
        for (uint256 j; j < bits; ++j) {
            point[j] = r[j];
        }
        for (uint256 j = bits; j < 16; ++j) {
            point[j] = (blockId >> (j - bits)) & 1;
        }
        return W.Claim(point, value, 0);
    }

    function direct(G.Reduction memory z, G.Reduction memory l) private pure {
        uint256 table;
        for (uint256 j; j < 12; ++j) {
            table = F.addMod(table, F.mulMod(uint256(1) << j, l.point[j]));
        }
        // Sum equality weights over [0,216) using the binary digits of 216.
        uint256 active;
        for (uint256 j; j < 8; ++j) {
            uint256 x = z.point[j];
            active = (uint256(216) >> j) & 1 == 0
                ? F.mulMod(F.subMod(1, x), active)
                : F.addMod(F.subMod(1, x), F.mulMod(x, active));
        }
        uint256 rc;
        for (uint8 i; i < 54; ++i) {
            uint256 e = 1;
            for (uint256 j; j < 8; ++j) {
                uint256 x = z.point[j];
                e = F.mulMod(e, (i >> j) & 1 == 0 ? F.subMod(1, x) : x);
            }
            uint256 c = uint256(keccak256(abi.encodePacked("starkryoshka/poseidon2/gl4/v1", i)));
            rc = F.addMod(rc, F.mulMod(e, c % GL));
        }
        if (active != z.values[27] || rc != z.values[21] || table != l.values[1]) revert InvalidStatement();
    }

    function points(G.Reduction memory z, G.Reduction memory l) private view returns (W.Claim[] memory claims) {
        claims = new W.Claim[](WRAP_MODE == 0 ? 34 : 41);
        for (uint256 i; i < 27; ++i) {
            claims[i] = claim(z.point, 8, i < 16 ? 32 + i : i, z.values[i]);
        }
        claims[27] = claim(l.point, 12, 3, l.values[0]);
        claims[28] = claim(l.point, 12, 2, l.values[2]);
        if (SETUP_MODE == 0) {
            direct(z, l);
        } else {
            claims[16].setup = z.values[27];
            claims[21].setup = z.values[21];
            claims[27].setup = l.values[1];
        }
    }

    // Aligned zero subcubes in the same order as mini::UNUSED and PREFIX.
    function padding(bytes32 context, W.Claim[] memory claims) private pure returns (bytes32) {
        uint256[] memory r = new uint256[](15);
        for (uint32 i; i < 15; ++i) {
            (context, r[i]) = T.challengeField(context, "padding", i);
        }
        claims[29] = claim(r, 8, 27, 0);
        claims[30] = claim(r, 10, 7, 0);
        claims[31] = claim(r, 14, 1, 0);
        claims[32] = claim(r, 15, 1, 0);
        if (claims.length == 34) {
            claims[33] = claim(r, 12, 0, 0);
        } else {
            claims[33] = claim(r, 11, 0, 0);
            claims[34] = claim(r, 10, 2, 0);
            claims[35] = claim(r, 9, 6, 0);
            claims[36] = claim(r, 7, 28, 0);
            claims[37] = claim(r, 6, 58, 0);
            claims[38] = claim(r, 5, 118, 0);
            claims[39] = claim(r, 2, 952, 0);
            claims[40] = claim(r, 0, 3812, 0);
        }
        return context;
    }

    struct Wiring {
        uint256[] w;
        uint256 base;
        uint256 coin;
        uint256 power;
    }

    function next(Wiring memory s) private pure returns (uint256) {
        s.power = F.mulMod(s.power, s.coin);
        return s.power;
    }

    function copyWire(Wiring memory s, uint256 dst, uint256 src) private pure {
        uint256 c = next(s);
        s.w[dst] = F.addMod(s.w[dst], c);
        s.w[src] = F.subMod(s.w[src], c);
    }

    function sbox(Wiring memory s, uint256 id, uint256 adj) private pure returns (uint256 c) {
        uint256 a = s.base + 4 * id;
        uint256 r = a + 768;
        uint256 x = s.base + 512 + (id % 2) * 256 + 216 + id / 2;
        s.w[r + 3] = F.addMod(s.w[r + 3], adj);
        c = next(s);
        s.w[s.base + 1280 + id] = c;
        s.w[x] = F.subMod(s.w[x], c);
        copyWire(s, a, x);
        copyWire(s, a + 256, x);
        copyWire(s, a + 1, r);
        copyWire(s, a + 257, r);
        copyWire(s, a + 2, r);
        copyWire(s, a + 258, x);
        copyWire(s, a + 3, r + 1);
        copyWire(s, a + 259, r + 2);
    }

    function transpose(uint256[4] memory a, bool partialRound) private pure returns (uint256[4] memory b) {
        if (partialRound) {
            uint256 sum = F.addMod(F.addMod(a[0], a[1]), F.addMod(a[2], a[3]));
            for (uint256 j; j < 4; ++j) {
                b[j] = F.addMod(sum, F.mulMod(j + 1, a[j]));
            }
        } else {
            bytes16 m = hex"05070103040601010103050701010406";
            for (uint256 i; i < 4; ++i) {
                for (uint256 j; j < 4; ++j) {
                    b[j] = F.addMod(b[j], F.mulMod(a[i], uint8(m[i * 4 + j])));
                }
            }
        }
    }

    function lane(bytes32 word, uint256 i) private pure returns (uint256 v) {
        v = (uint256(word) >> (192 - 64 * i)) & type(uint64).max;
        if (v >= GL) revert InvalidStatement();
    }

    // Backpropagate through linear layers. Each copy or boundary equality
    // gets its own power, starting at one above the mask claim's degree.
    function wiring(Wiring memory s, bytes32 input, bytes32 output) private pure returns (uint256 rhs) {
        uint256[4] memory adj;
        for (uint256 i; i < 4; ++i) {
            adj[i] = next(s);
            rhs = F.addMod(rhs, F.mulMod(adj[i], lane(output, i)));
        }
        for (uint256 n = 31; n != 0;) {
            uint256 layer = --n;
            for (uint256 i; i < 4; ++i) {
                s.w[s.base + 1024 + 4 * layer + i] = F.negMod(F.mulMod(adj[i], GL));
            }
            bool partialRound = layer >= 5 && layer <= 26;
            adj = transpose(adj, partialRound);
            if (layer == 0) break;
            uint256 first = partialRound ? layer + 11 : (layer < 5 ? 4 * (layer - 1) : 38 + 4 * (layer - 27));
            for (uint256 i; i < (partialRound ? 1 : 4); ++i) {
                adj[i] = sbox(s, first + i, adj[i]);
            }
        }
        for (uint256 i; i < 4; ++i) {
            rhs = F.subMod(rhs, F.mulMod(adj[i], lane(input, i)));
        }
    }

    function unused(Wiring memory s, uint256 from, uint256 end) private pure {
        for (uint256 i = from; i < end; ++i) {
            s.w[s.base + i] = next(s);
        }
    }

    function combine(G.Reduction[] memory reductions, bytes32 input, bytes32 output)
        private
        view
        returns (bytes32 context, W.LinearClaim memory linear)
    {
        uint256 size = WRAP_MODE == 0 ? 0 : 283;
        W.LinearClaim memory masks;
        (context, masks) = GKR_VERIFIER.batchReductions(WRAP_MODE, reductions, WRAP_MODE == 0 ? 0 : 3813);
        if (masks.weights.length != size) revert InvalidProof();
        context = T.initWithMode(0, 0, WRAP_MODE, context, 0, "mini/wiring/v1");
        uint256 coin;
        (context, coin) = T.challengeField(context, "wire", 0);
        if (coin == 0) revert InvalidProof();
        linear.offset = WRAP_MODE == 0 ? 4096 : 3813;
        linear.weights = new uint256[](size + 1536);
        for (uint256 i; i < size; ++i) {
            linear.weights[i] = masks.weights[i];
        }
        Wiring memory s = Wiring(linear.weights, size, coin, 1);
        linear.value = F.addMod(masks.value, wiring(s, input, output));
        unused(s, 216, 256);
        unused(s, 256 + 216, 512);
        unused(s, 512 + 243, 768);
        unused(s, 768 + 243, 1024);
        unused(s, 1024 + 124, 1024 + 216);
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
        uint256 endZero = WRAP_MODE == 0 ? 1568 : 1616;
        uint256 endLookup = endZero + (WRAP_MODE == 0 ? 6912 : 7488);
        if (proof.length <= endLookup) revert InvalidProof();
        bytes32 witness = bytes32(proof[:32]);
        bytes32 context = T.initWithParams(
            0, 0, WRAP_MODE, PARAM_DIGEST, SETUP_ROOT, abi.encodePacked(zkvmId, programVkey, publicValuesHash)
        );
        G.Config memory c = G.Config(12, WRAP_MODE, T.absorbDigest(context, "witness", 0, witness));
        G.Reduction[] memory r = new G.Reduction[](2);
        r[0] = GKR_VERIFIER.verifyZerocheck(c, 28, gates(), proof[32:endZero]);
        r[1] = GKR_VERIFIER.verifyLogUpGkr(c, proof[endZero:endLookup]);
        W.Claim[] memory claims = points(r[0], r[1]);
        W.LinearClaim memory linear;
        (context, linear) = combine(r, programVkey, publicValuesHash);
        context = padding(context, claims);
        return WHIR_VERIFIER.verifyBatch(context, witness, claims, linear, proof[endLookup:]);
    }
}

/// @notice Production n16 schedule for the Goldilocks mini-circuit only.
/// @dev Deploy with trusted verifier implementations and the reviewed fixed root.
contract WrapperVerifier is MiniVerifier {
    constructor(uint8 mode, uint8 setup, G gkr, N16WhirVerifier pcs)
        MiniVerifier(mode, setup, gkr, pcs, keccak256(bytes(VERSION)))
    {}
}

