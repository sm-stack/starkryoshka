// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {Goldilocks3 as F} from "./Goldilocks3.sol";
import {StageBShape as L} from "./StageBShape.sol";

/// @notice Linear claims on the Stage B table, in the fixed order of
/// starkryoshka_circuit_dsl::stage_b::claims::emit. Claim i has weight w0 d^i.
/// @dev `values` sums the weighted claimed values. `project` evaluates every row term
/// against the BEEP final polynomial: eq over the ten low row bits times the coefficient
/// at row / 1024 + 2 col, plus the zerocheck openings through their shift kernels and the
/// slot-zero claim.
contract StageBClaims {
    /// @dev Width-12 Stage A round keys in permutation order, then the internal diagonal.
    bytes private constant KEYS12 =
        hex"13dcf33aba214f4630b3b654a1da6d831fc634ada6159b56937459964dc03466edd2ef2ca7949924ede9affde0e22f688515b9d6bac9282d6b5c07b4e9e900d81ec66368838c8a089042367d80d1fbab400283564a3c37994a00be0466bca75e7913beee58e3817ff545e88532237d9022f8cb87360420056f04990e247a2623fe22e87ba37c38cdd20e32c85ffe2815117227674048fe734e9fb7ea98a6b145e0866c232b8af08b00bbc779168849647031c0fb990d7116240a9e87cf35108f2e6363a5a12244b35e1c3787d1b5011c4132660e2a196e8b3a013b648d3d4327f79839f49888ea43fe85658ebafe1439b6889825a14240bd578453605541382b4508cda8f6b63ce99c3ef35848684c910812bde23c87178cfe49638f7f722c148e3f688ce885cbf5b8e110acf746a87db4b2e8973a6dabef9e714c5da3d462ec6438f9033d3d0c1524312f7cf1a2719923f843bb47acbf719183f11a34be9f01839062fbb9d45dbf24b56e7e6c2e43fae1683da61c962a72a95c63971a19bfa74adf842aa75d4316f8fbb871aa4ab4eb68e85b6eb2dd6aeb07a0b06b2d270380d94e0228bd282de48bdd91d3250c5278209c68b88bba778fb5e18cdab77f3877b296a3e808da93fa8370ecbda11a327e3f9075283775dad8b78095bb23c6aa843f36b9fe72ad4e5f69bc96780b10b5533f1d341f2eb7b8814e939e9815838818da366b3ae2a31604bc89db1e7287d5096102f411f9ef565958725c5e7ac1f0ab0df5856c798883e7f7bb62a8da4c961bc68be7c94882a24daf996d5d5cdaedd99717f025e7daf6a56436679e6e7216f48a223d99047af267bb512e35a133ba9afbbf44097671aa03f04058ebf6811e615cca84703fac7ffb9b55c7945de6469f8e05bf09808e934f2ea900de876307d77748fff2b38dfb896b99a676dd3b5d81ac4bb7c627cf7c13adb6ebe5e9e2f5ba2d33378cafa24ae31e5b73807543f8c209208814bfebb10f782e64b6bb5b93ddadd5a48eac90b50fadd4c54c736ea4b1d58dbb86ed817fd86d5ed1a533f34ddd28686aa3e36b7cb9591abd3476689f36047d766678f13875a2a11112625f5b4921fd10a3f8304958f9b40711443b0280d2697eb8b2bde88e3493790b51731b3f11caf9dd737640237acfb8f72878164e744ec4db23cefc261e00e58f422c634021dd28d906a62ddaf32a46ab5f465b5fbfce13201f3f7e6bf30d2e7adb5304e2ecdf4ee4abad48e9f94e82182d3950194ee52e3744d887c5a1341c7cac0083b22302fb26c30c834aaea3c587273bf7d3f798e24961823ec7962deba3e9a2cd94fffffffeffffffff000000000000000100000000000000027fffffff80000001000000000000000300000000000000047fffffff80000000fffffffefffffffefffffffefffffffdbfffffff400000013fffffffc0000000dfffffff20000001";
    uint256 private constant LEAF0 = 0x4c45414600000001;
    uint256 private constant G = 7;

    uint256 private constant UNIT = 0;
    uint256 private constant TRIPLE = 1;
    uint256 private constant POWD = 2;
    uint256 private constant POW4 = 3;

    uint256 private constant OUT = 32;
    uint256 private constant REM = 48;
    uint256 private constant A = 49;
    uint256 private constant B = 50;
    uint256 private constant ACC = 51;
    uint256 private constant POW = 52;
    uint256 private constant FA = 53;
    uint256 private constant FB = 58;
    uint256 private constant VALUE = 53;
    uint256 private constant DIGITS = 15;
    uint256 private constant TERM = 54;

    struct Publics {
        uint256 gate;
        uint256[12] row;
        uint256 rho;
        uint256[12] z;
        uint256 eta;
        uint256[2] wire;
        uint256 beta;
        uint256[17] coins;
        uint256 ood;
        uint256[2] gamma;
        uint256[8] values;
        uint256 v;
        uint256[8] roots;
    }

    struct Gen {
        bool fold;
        uint256 w;
        uint256 d;
        uint256 value;
        uint256 total;
        uint256[] eq;
        uint256[] poly;
        // Prefix sums sum_{c<len} base^c poly[hi + 2 (start + c)] at [49 hi + len].
        uint256[] pd;
        uint256[] p4;
    }

    function field(bytes calldata raw, uint256 i) private pure returns (uint256 v) {
        assembly ("memory-safe") { v := shr(64, calldataload(add(raw.offset, mul(24, i)))) }
    }

    /// @dev The caller checked the length and canonical encoding.
    function decode(uint8 mode, bytes calldata raw) internal pure returns (Publics memory p) {
        uint256 k;
        p.gate = field(raw, k++);
        for (uint256 j; j < 12; ++j) {
            p.row[j] = field(raw, k++);
        }
        if (mode == 1) p.rho = field(raw, k++);
        for (uint256 j; j < 12; ++j) {
            p.z[j] = field(raw, k++);
        }
        if (mode == 1) p.eta = field(raw, k++);
        p.wire[0] = field(raw, k++);
        p.wire[1] = field(raw, k++);
        p.beta = field(raw, k++);
        for (uint256 j; j < 16 + mode; ++j) {
            p.coins[j] = field(raw, k++);
        }
        p.ood = field(raw, k++);
        p.gamma[0] = field(raw, k++);
        p.gamma[1] = field(raw, k++);
        for (uint256 j; j < 8; ++j) {
            p.values[j] = field(raw, k++);
        }
        p.v = field(raw, k++);
        uint256 at = 24 * k;
        for (uint256 j; j < 8; ++j) {
            p.roots[j] = uint64(bytes8(raw[at + 8 * j:at + 8 * j + 8]));
        }
    }

    // ------------------------------------------------------------------ sink

    function term(Gen memory g, uint256 row, uint256 kind, uint256 col, uint256 len, uint256 coef) private pure {
        if (!g.fold) return;
        uint256 hi = row >> 10;
        uint256 sum;
        uint256[] memory poly = g.poly;
        if (kind == UNIT) {
            sum = poly[hi + 2 * col];
        } else if (kind == TRIPLE) {
            uint256 at = hi + 2 * col;
            sum = F.add(F.add(poly[at], F.mulU(poly[at + 2])), F.mulU(F.mulU(poly[at + 4])));
        } else if (kind == POWD) {
            sum = g.pd[49 * hi + len];
        } else {
            sum = g.p4[49 * hi + len];
        }
        g.total = F.add(g.total, F.mul(F.mul(F.mul(g.w, coef), g.eq[row & 1023]), sum));
    }

    function close(Gen memory g, uint256 value) private pure {
        if (!g.fold) g.value = F.add(g.value, F.mul(g.w, value));
        g.w = F.mul(g.w, g.d);
    }

    function pin(Gen memory g, uint256 row, uint256 kind, uint256 col, uint256 value) private pure {
        term(g, row, kind, col, 0, F.ONE);
        close(g, value);
    }

    // ------------------------------------------------------------------ claims

    function emit_(Gen memory g, L.Shape memory s, Publics memory p, bytes32 key, bytes32 output) private pure {
        uint256[8] memory words = toWords(key, output);
        uint256[4] memory capacity = s.zk == 0
            ? [uint256(0x58ed696667d2eba6), 0x8347d92ef3c6ab46, 0x6d2837e939e22dd4, 0x789b5f572fe90857]
            : [uint256(0x9f1ea7f530f20849), 0xe7a28c0482c04bc5, 0x4e7c1b267af5d0c3, 0x68556a50c9cd1e80];
        for (uint256 l = 1; l < 8; ++l) {
            pin(g, 0, UNIT, l, words[l] << 128);
        }
        for (uint256 l; l < 4; ++l) {
            pin(g, 0, UNIT, 12 + l, capacity[l] << 128);
        }
        for (uint256 r; r < 2; ++r) {
            uint256 blk = r == 0 ? 1 : L.root1(s);
            for (uint256 l; l < 4; ++l) {
                pin(g, 3 * blk, UNIT, l, p.roots[4 * r + l] << 128);
            }
        }
        draws(g, s, p);
        for (uint256 i; i < 8; ++i) {
            pin(g, 3 * L.terminal(s, i / 4), TRIPLE, 3 * (i % 4), p.values[i]);
        }
        uint256 first = L.chain(s, 0, 0);
        for (uint256 l; l < 4; ++l) {
            pin(g, 3 * first, UNIT, 12 + l, l == 0 ? LEAF0 << 128 : 0);
        }
        pin(g, 3 * first + 2, UNIT, A, 2 << 128);
        pin(g, 3 * first + 2, UNIT, B, s.levels << 128);
        pin(g, 3 * first + 2, UNIT, ACC, G << 128);
        pin(g, 3 * first + 2, UNIT, POW, s.omega0 << 128);
        pin(g, 3 * s.np - 1, UNIT, FA, 0);
        pin(g, 3 * s.np - 1, UNIT, FB, 0);
        zerocheck(g, s, p);
        whirChain(g, s, p, words);
        finalPoly(g, s, p);
        queries(g, s);
    }

    function toWords(bytes32 key, bytes32 output) private pure returns (uint256[8] memory w) {
        for (uint256 i; i < 4; ++i) {
            w[i] = uint64(uint256(key) >> (192 - 64 * i));
            w[4 + i] = uint64(uint256(output) >> (192 - 64 * i));
        }
    }

    function out(Gen memory g, uint256 blk, uint256 t, uint256 v) private pure {
        pin(g, 3 * blk + 2, TRIPLE, OUT + 3 * t, v);
    }

    function draws(Gen memory g, L.Shape memory s, Publics memory p) private pure {
        out(g, 2, 0, p.gate);
        for (uint256 j; j < 12; ++j) {
            out(g, 2 + (j + 1) / 4, (j + 1) % 4, p.row[j]);
        }
        if (s.zk == 1) out(g, 6, 0, p.rho);
        for (uint256 j; j < 12; ++j) {
            out(g, L.message(s, j, 1), 0, p.z[j]);
        }
        if (s.zk == 1) out(g, L.terminal(s, 1), 0, p.eta);
        out(g, L.wire(s), 0, p.wire[0]);
        out(g, L.wire(s), 1, p.wire[1]);
        out(g, L.batching(s), 1, p.beta);
        for (uint256 i; i < s.n; ++i) {
            out(g, L.fold(s, i), 0, p.coins[i]);
        }
        out(g, L.root1(s), 0, p.ood);
        for (uint256 r; r < 2; ++r) {
            out(g, L.shift(s, r, L.shifts(s, r) - 1), 0, p.gamma[r]);
        }
    }

    function input(Gen memory g, uint256 blk, uint256 t, uint256 coef) private pure {
        term(g, 3 * blk, TRIPLE, 3 * t, 0, coef);
    }

    function zerocheck(Gen memory g, L.Shape memory s, Publics memory p) private pure {
        uint256 after_ = F.ONE;
        for (uint256 j = 12; j != 0;) {
            uint256 r = p.z[--j];
            uint256 rk = r;
            for (uint256 m; m < 8; ++m) {
                uint256 coef;
                if (m == 0) {
                    coef = F.sub(F.ONE, F.add(r, r));
                } else {
                    rk = F.mul(rk, r);
                    coef = F.sub(rk, r);
                }
                input(g, L.message(s, j, m / 4), m % 4, F.mul(after_, coef));
            }
            after_ = F.mul(after_, r);
        }
        if (s.zk == 1) {
            input(g, 6, 0, F.mul(after_, p.rho));
            input(g, L.maskEval(s), 0, F.neg(p.rho));
        }
        uint256 value;
        if (!g.fold) {
            uint256 gates;
            uint256 power = F.ONE;
            for (uint256 k; k < 4; ++k) {
                uint256 x = p.values[2 * k];
                uint256 x3 = F.mul(F.mul(x, x), x);
                gates = F.add(gates, F.mul(power, F.sub(F.mul(F.mul(x3, x3), x), p.values[2 * k + 1])));
                power = F.mul(power, p.gate);
            }
            uint256 e = F.ONE;
            for (uint256 j; j < 12; ++j) {
                (uint256 x, uint256 y) = (p.row[j], p.z[j]);
                e = F.mul(e, F.add(F.mul(x, y), F.mul(F.sub(F.ONE, x), F.sub(F.ONE, y))));
            }
            value = F.mul(e, gates);
        }
        close(g, value);
    }

    function whirChain(Gen memory g, L.Shape memory s, Publics memory p, uint256[8] memory words) private pure {
        uint256 mu = F.ONE;
        uint256 tail;
        uint256 h7 = F.scale(F.HALF << 128, 7);
        uint256 h3 = F.scale(F.HALF << 128, 3);
        for (uint256 i = s.n; i != 0;) {
            uint256 c = p.coins[--i];
            uint256 c2 = F.mul(c, c);
            input(g, L.fold(s, i), 0, F.mul(mu, F.add(F.sub(F.ONE, F.mul(c, h7)), F.mul(c2, h3))));
            input(g, L.fold(s, i), 1, F.mul(mu, F.scale(F.sub(c2, c), F.HALF)));
            mu = F.mul(mu, F.sub(F.add(c, c), c2));
            if (i == 9 || i == 5) {
                uint256 r = i == 9 ? 1 : 0;
                uint256 gamma = p.gamma[r];
                uint256 power = gamma;
                if (r == 0) {
                    input(g, L.answer(s), 0, F.mul(mu, power));
                    if (!g.fold) tail = F.add(tail, F.mul(F.mul(power, p.v), oodTerm(s, p)));
                    power = F.mul(power, gamma);
                }
                for (uint256 j; j < L.q(s, r); ++j) {
                    input(g, L.shift(s, r, j / 4), j % 4, F.mul(mu, power));
                    term(g, L.foldRow(s, r, j) + 1, TRIPLE, TERM, 0, F.neg(F.mul(power, p.v)));
                    power = F.mul(power, gamma);
                }
            }
        }
        uint256 b8 = F.pow2k(p.beta, 3);
        if (s.zk == 1) {
            input(g, 6, 0, F.mul(mu, b8));
            input(g, L.maskEval(s), 0, F.mul(F.mul(mu, b8), p.eta));
        }
        uint256 value;
        if (!g.fold) {
            (uint256 linear, uint256 inner) = stageA(s, p, words);
            uint256 known = F.mul(linear, b8);
            uint256 power = F.ONE;
            for (uint256 k; k < 8; ++k) {
                known = F.add(known, F.mul(power, p.values[k]));
                power = F.mul(power, p.beta);
            }
            value = F.sub(F.add(F.mul(p.v, inner), tail), F.mul(mu, known));
        }
        close(g, value);
    }

    function oodTerm(L.Shape memory s, Publics memory p) private pure returns (uint256 w) {
        uint256 x = p.ood;
        w = F.ONE;
        for (uint256 t = 5; t < s.n; ++t) {
            w = F.mul(w, F.add(F.ONE, F.mul(p.coins[t], F.sub(x, F.ONE))));
            x = F.mul(x, x);
        }
    }

    function finalPoly(Gen memory g, L.Shape memory s, Publics memory p) private pure {
        if (g.fold) {
            uint256 k = s.n - 9;
            uint256[] memory e = new uint256[](uint256(1) << k);
            e[0] = F.ONE;
            uint256 size = 1;
            for (uint256 b; b < k; ++b) {
                uint256 x = p.coins[9 + b];
                for (uint256 i; i < size; ++i) {
                    uint256 v = F.mul(e[i], x);
                    e[i + size] = v;
                    e[i] = F.sub(e[i], v);
                }
                size <<= 1;
            }
            for (uint256 i; i < size; ++i) {
                input(g, L.finalBlock(s, i / 4), i % 4, e[i]);
            }
        }
        close(g, p.v);
    }

    function queries(Gen memory g, L.Shape memory s) private pure {
        for (uint256 r; r < 2; ++r) {
            uint256 lanes = r == 0 ? 32 : 48;
            uint256 qr = L.q(s, r);
            uint256 skip = F.pow(g.d, lanes);
            uint256 d12 = F.pow(g.d, 12);
            for (uint256 j; j <= qr; ++j) {
                uint256 fq = L.foldRow(s, r, j);
                uint256 tq = fq + 1;
                if (j == qr) {
                    term(g, 3 * L.nonce(s, r) + 2, UNIT, OUT, 0, F.ONE);
                    term(g, tq, POW4, DIGITS, 32, F.neg(F.ONE));
                    close(g, 0);
                    term(g, tq, POW4, DIGITS, (r == 0 ? s.work0 : s.work1) / 2, F.ONE);
                    close(g, 0);
                    continue;
                }
                uint256 f = L.chain(s, r, j);
                term(g, fq, POWD, 0, lanes, F.ONE);
                uint256 bw = F.ONE;
                for (uint256 b; b < 3 + r; ++b) {
                    uint256 len = lanes - 12 * b;
                    term(g, 3 * (f + b), POWD, 0, len < 12 ? len : 12, F.neg(bw));
                    bw = F.mul(bw, d12);
                }
                g.w = F.mul(g.w, skip);
                input(g, L.shift(s, r, j / 4), j % 4, F.neg(F.ONE));
                term(g, fq, TRIPLE, VALUE, 0, F.ONE);
                close(g, 0);
                term(g, tq, UNIT, 0, 0, F.ONE);
                term(g, 3 * (f + L.chainLen(s, r) - 1) + 2, UNIT, ACC, 0, F.neg(F.ONE));
                close(g, 0);
                uint256 idx = L.nonce(s, r) * 4 + j + 1;
                term(g, 3 * (idx / 4) + 2, UNIT, OUT + 3 * (idx % 4), 0, F.ONE);
                term(g, tq, POW4, DIGITS, 32, F.neg(F.ONE));
                close(g, 0);
                term(g, 3 * f + 2, UNIT, REM, 0, F.ONE);
                term(g, tq, POW4, DIGITS, s.levels, F.neg(F.ONE));
                close(g, 0);
            }
        }
    }

    // ------------------------------------------------------- Stage A closed forms

    function key12(bytes memory keys, uint256 i) private pure returns (uint256 v) {
        assembly ("memory-safe") { v := shr(192, mload(add(add(keys, 32), mul(8, i)))) }
    }

    /// @dev Public wiring value and the WHIR inner coefficient of the final value, using
    /// the tensor structure of the wiring and mask weights over the slot bits.
    function stageA(L.Shape memory s, Publics memory p, uint256[8] memory words)
        private
        pure
        returns (uint256 linear, uint256 inner)
    {
        bytes memory keys = KEYS12;
        (uint256 a, uint256 b) = (p.wire[0], p.wire[1]);
        uint256[12] memory bl;
        bl[0] = F.ONE;
        for (uint256 l = 1; l < 12; ++l) {
            bl[l] = F.mul(bl[l - 1], b);
        }
        // Column sums of the external and internal diffusions against b^i.
        uint256[12] memory ce;
        uint256[12] memory ci;
        {
            uint256 all;
            uint256[4] memory block4;
            for (uint256 i; i < 12; ++i) {
                all = F.add(all, bl[i]);
            }
            uint256[4][3] memory part;
            for (uint256 blk; blk < 3; ++blk) {
                for (uint256 m; m < 4; ++m) {
                    part[blk][m] = bl[4 * blk + m];
                    block4[m] = F.add(block4[m], bl[4 * blk + m]);
                }
            }
            // M4 rows: [2,3,1,1],[1,2,3,1],[1,1,2,3],[3,1,1,2], doubled within a block.
            uint8[16] memory m4 = [2, 3, 1, 1, 1, 2, 3, 1, 1, 1, 2, 3, 3, 1, 1, 2];
            for (uint256 j; j < 12; ++j) {
                uint256 jb = j / 4;
                uint256 v;
                for (uint256 m; m < 4; ++m) {
                    uint256 coef = m4[4 * m + (j % 4)];
                    v = F.add(v, F.scale(F.add(block4[m], part[jb][m]), coef));
                }
                ce[j] = v;
                ci[j] = F.add(all, F.scale(bl[j], key12(keys, 118 + j)));
            }
        }
        {
            uint256 constants;
            uint256 power = a;
            for (uint256 t; t < 30; ++t) {
                uint256 row;
                if (t < 4 || t >= 26) {
                    uint256 at = t < 4 ? 12 * t : 70 + 12 * (t - 26);
                    for (uint256 l; l < 12; ++l) {
                        row = F.add(row, F.scale(bl[l], key12(keys, at + l)));
                    }
                } else {
                    row = key12(keys, 44 + t) << 128;
                }
                constants = F.add(constants, F.mul(power, row));
                power = F.mul(power, a);
            }
            uint256 pub;
            for (uint256 j; j < 4; ++j) {
                pub = F.add(pub, F.scale(ce[j], words[j]));
            }
            pub = F.mul(pub, a);
            // power = a^31; outputs use a^32.
            power = F.mul(power, a);
            for (uint256 l; l < 4; ++l) {
                pub = F.add(pub, F.mul(F.scale(bl[l], words[4 + l]), power));
            }
            linear = F.add(pub, constants);
        }
        uint256 c0 = p.coins[0];
        uint256 off = s.zk;
        uint256 lin = weights(s, p, bl, ce, ci, off, false);
        uint256 pt = points(p, off, false);
        if (s.zk == 1) {
            uint256 one = F.sub(F.ONE, c0);
            lin = F.sub(F.mul(one, lin), F.mul(c0, weights(s, p, bl, ce, ci, off, true)));
            pt = F.sub(F.mul(one, pt), F.mul(c0, points(p, off, true)));
        }
        inner = F.add(F.mul(lin, F.pow2k(p.beta, 3)), pt);
    }

    // Right factor of slot bit j: r_j, or r_j g^(2^j) for the private copy.
    function right(Publics memory p, uint256 off, uint256 j, bool lift) private pure returns (uint256) {
        uint256 r = p.coins[off + j];
        return lift ? F.scale(r, F.basePow(G, uint256(1) << j)) : r;
    }

    function eqBits(Publics memory p, uint256 off, uint256 lo, uint256 bits, uint256 value, bool lift)
        private
        pure
        returns (uint256 e)
    {
        e = F.ONE;
        for (uint256 j; j < bits; ++j) {
            e = F.mul(e, (value >> j) & 1 == 1 ? right(p, off, lo + j, lift) : F.sub(F.ONE, p.coins[off + lo + j]));
        }
    }

    // sum_i beta^i eq(point_i, r) over the eight terminal claims.
    function points(Publics memory p, uint256 off, bool lift) private pure returns (uint256 e) {
        e = right(p, off, 15, lift);
        for (uint256 j; j < 12; ++j) {
            uint256 slot = j < 9 ? j : j + 3;
            uint256 z = p.z[j];
            uint256 r = p.coins[off + slot];
            e = F.mul(e, F.mulAdd(F.sub(F.ONE, r), F.sub(F.ONE, z), right(p, off, slot, lift), z));
        }
        uint256 beta = p.beta;
        for (uint256 b; b < 3; ++b) {
            uint256 r = p.coins[off + 9 + b];
            e = F.mul(e, F.add(F.sub(F.ONE, r), F.mul(right(p, off, 9 + b, lift), beta)));
            beta = F.mul(beta, beta);
        }
    }

    struct Wv {
        uint256[16] lane;
        uint256[32] round;
    }

    // sum_s w_s eq(s, r) over the wiring block at 2^15 and, privately, the mask at 2^15 - 512.
    function weights(
        L.Shape memory s,
        Publics memory p,
        uint256[12] memory bl,
        uint256[12] memory ce,
        uint256[12] memory ci,
        uint256 off,
        bool lift
    ) private pure returns (uint256 total) {
        Wv memory v;
        for (uint256 i; i < 16; ++i) {
            v.lane[i] = eqBits(p, off, 0, 4, i, lift);
        }
        for (uint256 t; t < 32; ++t) {
            v.round[t] = eqBits(p, off, 4, 5, t, lift);
        }
        uint256 lb;
        uint256 lb4;
        uint256 lce;
        uint256 lci;
        for (uint256 l; l < 12; ++l) {
            lb = F.add(lb, F.mul(bl[l], v.lane[l]));
            lce = F.add(lce, F.mul(ce[l], v.lane[l]));
            if (l != 0) lci = F.add(lci, F.mul(ci[l], v.lane[l]));
            if (l == 3) lb4 = lb;
        }
        uint256 lci0 = F.mul(ci[0], v.lane[0]);
        (uint256 a, uint256 in0, uint256 in1) = (p.wire[0], 0, 0);
        uint256 power = a;
        for (uint256 t; t <= 30; ++t) {
            in0 = F.add(in0, F.mul(F.mul(power, v.round[t]), lb));
            power = F.mul(power, a);
            if (t == 30) break;
            uint256 e = F.mul(power, v.round[t]);
            if (t >= 4 && t < 26) {
                in0 = F.sub(in0, F.mul(e, lci));
                in1 = F.sub(in1, F.mul(e, lci0));
            } else {
                in1 = F.sub(in1, F.mul(e, lce));
            }
        }
        // power = a^32, the output boundary at round slot 30.
        in0 = F.add(in0, F.mul(F.mul(power, v.round[30]), lb4));
        uint256 r9 = p.coins[off + 9];
        total = F.add(F.mul(F.sub(F.ONE, r9), in0), F.mul(right(p, off, 9, lift), in1));
        uint256 high = right(p, off, 15, lift);
        for (uint256 j = 10; j < 15; ++j) {
            high = F.mul(high, F.sub(F.ONE, p.coins[off + j]));
        }
        total = F.mul(total, high);
        if (s.zk == 1) total = F.add(total, mask(p, off, lift));
    }

    function mask(Publics memory p, uint256 off, bool lift) private pure returns (uint256 m) {
        uint256 ku = F.add(
            F.add(eqBits(p, off, 0, 2, 0, lift), F.mulU(eqBits(p, off, 0, 2, 1, lift))),
            F.mulU(F.mulU(eqBits(p, off, 0, 2, 2, lift)))
        );
        uint256 half = uint256(1 << 11) << 128;
        uint256 eta = p.eta;
        uint256 sum;
        uint256 st = F.ONE;
        for (uint256 b; b < 3; ++b) {
            st = F.mul(st, F.add(F.sub(F.ONE, p.coins[off + 2 + b]), right(p, off, 2 + b, lift)));
        }
        half = F.mul(half, st);
        for (uint256 j; j < 12; ++j) {
            uint256 x = p.z[j];
            uint256 xs = x;
            uint256 prod = x;
            for (uint256 b; b < 3; ++b) {
                uint256 r = p.coins[off + 2 + b];
                prod = F.mul(prod, F.add(F.sub(F.ONE, r), F.mul(right(p, off, 2 + b, lift), xs)));
                xs = F.mul(xs, xs);
            }
            sum = F.add(sum, F.mul(eqBits(p, off, 5, 4, j, lift), F.add(half, F.mul(eta, prod))));
        }
        uint256 last = F.mul(
            F.mul(eqBits(p, off, 5, 4, 12, lift), eqBits(p, off, 2, 3, 0, lift)), F.add(uint256(1 << 12) << 128, eta)
        );
        sum = F.add(sum, last);
        uint256 high = F.sub(F.ONE, p.coins[off + 15]);
        for (uint256 j = 9; j < 15; ++j) {
            high = F.mul(high, right(p, off, j, lift));
        }
        m = F.mul(F.mul(ku, sum), high);
    }

    // ------------------------------------------------------------------ entry points

    /// @notice Weighted claimed values, starting at weight w0 with ratio d.
    function values(uint8 mode, bytes calldata raw, bytes32 key, bytes32 output, uint256 w0, uint256 d)
        external
        pure
        returns (uint256)
    {
        Gen memory g;
        g.w = w0;
        g.d = d;
        emit_(g, L.forMode(mode), decode(mode, raw), key, output);
        return g.value;
    }

    /// @notice The batched functional on the WHIR terminal: openings through their row
    /// kernels, then every claim term. `coins` are the nine outer fold coins.
    function project(
        uint8 mode,
        bytes calldata raw,
        uint256[] calldata point,
        uint256 delta,
        uint256 slot,
        uint256[] calldata coins,
        uint256[] calldata poly
    ) external pure returns (uint256 total) {
        uint256 power = F.ONE;
        {
            uint256[2][3] memory k = [kernel(point, coins, 0), kernel(point, coins, 1), kernel(point, coins, 3)];
            for (uint256 c; c < 89; ++c) {
                uint256 col = c < 64 ? c : (c < 80 ? c - 64 : (c < 84 ? c - 26 : 48 + c - 84));
                uint256[2] memory kc = k[c < 64 ? 0 : (c < 84 ? 1 : 2)];
                uint256 v;
                for (uint256 h; h < 2; ++h) {
                    v = F.add(v, F.mul(poly[h + 2 * col], kc[h]));
                }
                total = F.add(total, F.mul(power, v));
                power = F.mul(power, delta);
            }
        }
        Gen memory g;
        g.fold = true;
        g.w = power;
        g.d = delta;
        g.poly = poly;
        g.eq = eq10(coins);
        // The slot-zero claim T[0] = words[0].
        total = F.add(total, F.mul(F.mul(slot, g.eq[0]), poly[0]));
        (g.pd, g.p4) = prefixes(poly, delta);
        emit_(g, L.forMode(mode), decode(mode, raw), 0, 0);
        total = F.add(total, g.total);
    }

    function prefixes(uint256[] memory poly, uint256 d)
        private
        pure
        returns (uint256[] memory pd, uint256[] memory p4)
    {
        pd = new uint256[](98);
        p4 = new uint256[](98);
        for (uint256 hi; hi < 2; ++hi) {
            uint256 w = F.ONE;
            uint256 four = 1;
            for (uint256 c; c < 48; ++c) {
                pd[49 * hi + c + 1] = F.add(pd[49 * hi + c], F.mul(w, poly[hi + 2 * c]));
                w = F.mul(w, d);
                if (c < 32) {
                    p4[49 * hi + c + 1] = F.add(p4[49 * hi + c], F.scale(poly[hi + 2 * (DIGITS + c)], four));
                    four = mulmod(four, 4, F.P);
                }
            }
        }
    }

    function eq10(uint256[] calldata coins) private pure returns (uint256[] memory t) {
        t = new uint256[](1024);
        t[0] = F.ONE;
        uint256 size = 1;
        for (uint256 b; b < 10; ++b) {
            uint256 x = coins[b];
            for (uint256 i; i < size; ++i) {
                uint256 e = F.mul(t[i], x);
                t[i + size] = e;
                t[i] = F.sub(t[i], e);
            }
            size <<= 1;
        }
    }

    function bit(uint256 r, uint256 b) private pure returns (uint256) {
        return b == 1 ? r : F.sub(F.ONE, r);
    }

    // sum_y eq(r, y) eq(coins, y + k) over the rows of each high block.
    function kernel(uint256[] calldata r, uint256[] calldata coins, uint256 k)
        private
        pure
        returns (uint256[2] memory out_)
    {
        uint256[2] memory d = [F.ONE, 0];
        for (uint256 b; b < 10; ++b) {
            uint256 kb = (k >> b) & 1;
            uint256[2] memory next;
            for (uint256 carry; carry < 2; ++carry) {
                for (uint256 y; y < 2; ++y) {
                    uint256 sum = y + kb + carry;
                    next[sum >> 1] = F.add(next[sum >> 1], F.mul(F.mul(d[carry], bit(r[b], y)), bit(coins[b], sum & 1)));
                }
            }
            d = next;
        }
        out_[0] = F.mul(bit(r[10], 0), d[0]);
        out_[1] = F.add(F.mul(r[10], d[0]), F.mul(bit(r[10], 0), d[1]));
    }
}
