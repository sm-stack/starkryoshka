// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {Goldilocks3 as F} from "./Goldilocks3.sol";
import {StageBShape as L} from "./StageBShape.sol";

/// @notice Batched row constraints of the narrow Stage B trace and their public selectors.
/// @dev Mirrors starkryoshka_circuit_dsl::stage_b::{air, select}. Constraint i of 252 has
/// weight alpha^(251-i) times its selector. Values are packed Goldilocks^3 words.
contract StageBAir {
    /// @dev Poseidon2 width-16 round keys, then the internal diagonal, 8 bytes each.
    bytes private constant KEYS =
        hex"15ebea3fc73397c3d73cd9fbfe8e275c8c096bfce77f6c264e128f68b53d8fea29b779a36b2763f6fe2adc6fb65acd088d2520e725ad09551c2392b214624d2a37482118206dcc6e2f829bed19be019a2fe298cb6f8159b02bbad982deccdbbfbad568b8cc60a81eb86a814265baad10bec2005513b3acb36bf89b59a07c2a94a25deeb835e230f53c5bad8512b8b12a7230f73c3cb7a4f2a70c87f095c74d0f6b7606b830bb2e806cd467cfc4f24274feed794df42a9b0a8cf7cf6163b7dbd39a6e9dda597175a0aa52295a684faf7b017b811cc3589d8d55bfb699b6181648c2ccaf71501c24211707950327596402dd2fcdcd42a8229f8b9d7d5b27778a21ac9a05525f9cf5122ba125c58627b5e8c74e91250a8147a5a3e64b640d5bb384f53047d18d1f9292baaeddacae3a6374f2d0914a808b3db118af1a3742bfa3b09a621ef50c55bdb8c615f4d1cc5466f3b7fbac19a35cf793d2b1a15ba517e46d4a290c4d7fd26f6f4f0cf1bb1770c4c4548345386cd377f533978d2789fddd42ab78c59deb77e211c485b2a933d2be7fbde3792c00c03c53ab4cefe8f893d247c5c0e752eab7f85fdbf5a76f893bafeaa91f6003e3d984de099539077f311e87097ec52232f9559e53641bdf8991e48c2afe9711d5ed9d7ca7b13d3661b5d1175a0e243fe7af65561076fae8932d5f009b53a83d434934e3ed3fd595a3c0344a28eff4b01103d10060400ca3e2685a451c8636beb3389b84ac1332b60e13eff02adafcc364e20f8779ffc2b14054ea0b3f98e4c0908f0a05cdb230bc4e8a06c41bcaf7705b152a74d9bca249a82a747091e24af19bf82551a62b43ba5cb78858b4898117472e797fb3228bca606cdaa0844461051bca39c9f3411581f6617d68f7fd50646782b5336ca664253c18fb482d2fcdec0886a08f29da00dd799b575e47d966cc3b6e1e93de884e9a17ced59edacf46dc1c31a0455d2e3c121eb387f251f8b0658b1244991e7dbd1daa72167d8275015a25c55b88e8521c24ac7a70b36521d121c40b3f67ac12de797de135b0afa28ead79f6ed6a685174a7a8d26f0beff92a08d35d98743058734b76dd123afa55dcfba429f79c559294d4324c77287a770f53012dc178edd8f7c408f3883b39b533cf8d795fa5160ef9de243a8c0a431d52da6215fe3f54c51a2a2ef6d5289b13892b46ff9d16263c46fcee210289b738c96d25aabdc45c33a5203996d38f2626496e7c98d8ddc669e0a52785903aaecde726c8ae1f47039343ef3a81e9992615ceaf044a54f97e41e834662b66e14ca5fd489533578364b334d02916f2b087268837389a6981034b75bcb20a627458e658296cc2cd6ee2d0f759acc31df481a652e435093e200b72b6e0172eaf474aec43cec577d66dde78365b028a84e6444e19569adc0ee4942b2451fa40d1dae24506623ea5bd6c082854bf2ef7c74369dbbc566f59d62e248c38d02a7b5cb24f4e8f8c09d15edbd96682f188d310cf6f9a25d56818b54cb6cefed606546cd95bc07523da38a67b7df5a3c35b8111cfaaa2cc5d4db34bb09e673ff22a4653f8bd8b278d60739c62e10d20f6925b8815f6c87b91dd4da2bffed623e2f71b6f1aa0f02fa52a94d0d3bb5794711b39fa16d3b94fba9d005c7f15a26e89fad946c9f3cb87db8a67cf49400d2bf56aa2a577fffffffeffffffff000000000000000100000000000000027fffffff80000001000000000000000300000000000000047fffffff80000000fffffffefffffffefffffffefffffffddfffffff20000001efffffff10000001f7ffffff080000011fffffffe00000000ffffffff000000007fffffff8000000fffffffe00000002";
    uint256 private constant NODE = 0x4e4f444500000001;
    uint256 private constant LEAF0 = 0x4c45414600000001;
    uint256 private constant U = 1 << 64;
    uint256 private constant U2 = 1;
    /// @dev Inverse primitive roots of order 2^5 and 2^4.
    uint256 private constant INV32 = 0xfffffffefffc0001;
    uint256 private constant INV16 = 0x1000000000;

    // Columns.
    uint256 private constant F1 = 16;
    uint256 private constant F2 = 32;
    uint256 private constant F3 = 48;
    uint256 private constant PARTIAL = 16;
    uint256 private constant F5 = 38;
    uint256 private constant CARRY = 54;
    uint256 private constant F7 = 16;
    uint256 private constant OUT = 32;
    uint256 private constant REM = 48;
    uint256 private constant A = 49;
    uint256 private constant B = 50;
    uint256 private constant ACC = 51;
    uint256 private constant POW = 52;
    uint256 private constant FA = 53;
    uint256 private constant FB = 58;
    uint256 private constant B0 = 59;
    uint256 private constant B1 = 60;
    uint256 private constant X = 48;
    uint256 private constant VALUE = 53;
    uint256 private constant X4 = 1;
    uint256 private constant X16 = 2;
    uint256 private constant Y = 3;
    uint256 private constant DIGITS = 15;
    uint256 private constant INV = 47;
    uint256 private constant TA = 48;
    uint256 private constant TB = 51;
    uint256 private constant TERM = 54;
    // Openings: 64 current, 20 next (lanes 0..15, carry 54..57), 5 shifted.
    uint256 private constant NEXT = 64;
    uint256 private constant SHIFT = 84;

    struct Acc {
        uint256 alpha;
        uint256 total;
        uint256 group;
        uint256 count;
    }

    function push(Acc memory a, uint256 e) private pure {
        a.group = F.add(F.mul(a.group, a.alpha), e);
        ++a.count;
    }

    function close(Acc memory a, uint256 selector) private pure {
        a.total = F.add(F.mul(a.total, F.pow(a.alpha, a.count)), F.mul(selector, a.group));
        a.group = 0;
        a.count = 0;
    }

    function key(bytes memory keys, uint256 i) private pure returns (uint256 v) {
        assembly ("memory-safe") { v := shr(192, mload(add(add(keys, 32), mul(8, i)))) }
    }

    function base(uint256 x) private pure returns (uint256) {
        return x << 128;
    }

    function sbox(uint256 x) private pure returns (uint256) {
        uint256 x3 = F.mul(F.mul(x, x), x);
        return F.mul(F.mul(x3, x3), x);
    }

    function external_(uint256[16] memory s) private pure {
        for (uint256 i; i < 16; i += 4) {
            (uint256 a, uint256 b, uint256 c, uint256 d) = (s[i], s[i + 1], s[i + 2], s[i + 3]);
            uint256 ab = F.add(a, b);
            uint256 cd = F.add(c, d);
            uint256 sum = F.add(ab, cd);
            s[i] = F.add(F.add(sum, b), ab);
            s[i + 1] = F.add(F.add(sum, b), F.add(c, c));
            s[i + 2] = F.add(F.add(sum, d), cd);
            s[i + 3] = F.add(F.add(sum, d), F.add(a, a));
        }
        for (uint256 j; j < 4; ++j) {
            uint256 sum = F.add(F.add(s[j], s[j + 4]), F.add(s[j + 8], s[j + 12]));
            for (uint256 k = j; k < 16; k += 4) {
                s[k] = F.add(s[k], sum);
            }
        }
    }

    function internal_(bytes memory keys, uint256[16] memory s) private pure {
        uint256 sum;
        for (uint256 i; i < 16; ++i) {
            sum = F.add(sum, s[i]);
        }
        for (uint256 i; i < 16; ++i) {
            s[i] = F.add(sum, F.scale(s[i], key(keys, 150 + i)));
        }
    }

    function fullKey(bytes memory keys, uint256 r, uint256 l) private pure returns (uint256) {
        return key(keys, r < 4 ? 16 * r + l : 86 + 16 * (r - 4) + l);
    }

    /// @dev One full round on the 16 lanes starting at `at` of `v`.
    function full(bytes memory keys, uint256[] memory v, uint256 at, uint256 r)
        private
        pure
        returns (uint256[16] memory s)
    {
        for (uint256 l; l < 16; ++l) {
            s[l] = sbox(F.add(v[at + l], base(fullKey(keys, r, l))));
        }
        external_(s);
    }

    function fullState(bytes memory keys, uint256[16] memory x, uint256 r) private pure returns (uint256[16] memory s) {
        for (uint256 l; l < 16; ++l) {
            s[l] = sbox(F.add(x[l], base(fullKey(keys, r, l))));
        }
        external_(s);
    }

    function triple(uint256[] memory v, uint256 at) private pure returns (uint256) {
        return F.add(F.add(v[at], F.mulU(v[at + 1])), F.mulU(F.mulU(v[at + 2])));
    }

    /// @dev Stage A fold of one leaf (32 base or 16 extension values) with k coins.
    function fold(uint256[] memory leaf, uint256[] memory xs, uint256[] memory coins, uint256 c0, uint256 k)
        private
        pure
        returns (uint256)
    {
        uint256 root = k == 5 ? INV32 : INV16;
        uint256[16] memory tw;
        tw[0] = 1;
        for (uint256 j = 1; j < 16; ++j) {
            tw[j] = mulmod(tw[j - 1], root, F.P);
        }
        uint256 half = leaf.length / 2;
        for (uint256 i; i < k; ++i) {
            uint256 r = coins[c0 + i];
            uint256 left = F.sub(F.ONE, r);
            uint256 right = F.mul(r, xs[i]);
            for (uint256 j; j < half; ++j) {
                uint256 a = leaf[j];
                uint256 b = leaf[j + half];
                uint256 t = j == 0 ? right : F.scale(right, tw[j << i]);
                leaf[j] = F.mulAdd(left, F.add(a, b), t, F.sub(a, b));
            }
            half /= 2;
        }
        return F.scale(leaf[0], F.basePow(F.HALF, k));
    }

    struct In {
        uint256[] open;
        uint256[12] s;
        uint256[] coins;
        uint256[8] roots;
        Consts c;
        uint256 alpha;
    }

    struct Consts {
        uint256 n;
        uint256 omega0;
        uint256 omega1;
        uint256 levels;
    }

    // Sum of eq over the low j coordinates, by residue of the low bits mod m.
    function residues(uint256[] memory r, uint256 m) private pure returns (uint256[3][12] memory t) {
        t[0][0] = F.ONE;
        for (uint256 j; j < 11; ++j) {
            uint256 bit = (uint256(1) << j) % m;
            uint256 one = F.sub(F.ONE, r[j]);
            for (uint256 s; s < m; ++s) {
                t[j + 1][s] = F.mulAdd(one, t[j][s], r[j], t[j][(s + m - bit) % m]);
            }
        }
    }

    // Sum of eq(r, y) over y < x with y = res mod m.
    function prefix(uint256[] memory r, uint256[3][12] memory t, uint256 x, uint256 m, uint256 res)
        private
        pure
        returns (uint256 total)
    {
        if (x >= 2048) return t[11][res];
        uint256 fixed_ = F.ONE;
        for (uint256 j = 11; j != 0;) {
            --j;
            if ((x >> j) & 1 == 1) {
                uint256 high = (x >> (j + 1)) << (j + 1);
                total = F.add(total, F.mul(F.mul(fixed_, F.sub(F.ONE, r[j])), t[j][(res + m - high % m) % m]));
                fixed_ = F.mul(fixed_, r[j]);
            } else {
                fixed_ = F.mul(fixed_, F.sub(F.ONE, r[j]));
            }
        }
    }

    /// @notice Multilinear selectors at a row point, least significant bit first.
    function selectors(L.Shape memory shape, uint256[] memory r) public pure returns (uint256[12] memory s) {
        uint256[3][12] memory t2 = residues(r, 2);
        uint256[3][12] memory t3 = residues(r, 3);
        uint256[3][12] memory ap = L.selectors(shape);
        for (uint256 i; i < 12; ++i) {
            uint256 start = ap[i][0];
            uint256 step = ap[i][1];
            uint256[3][12] memory t = step == 2 ? t2 : t3;
            uint256 res = start % step;
            s[i] = F.sub(prefix(r, t, start + step * ap[i][2], step, res), prefix(r, t, start, step, res));
        }
    }

    function slice(uint256[] calldata data, uint256 start, uint256 len) private pure returns (uint256[] memory v) {
        v = new uint256[](len);
        for (uint256 i; i < len; ++i) {
            v[i] = data[start + i];
        }
    }

    /// @notice Batched constraint value at the zerocheck point for a production policy.
    /// @param data 89 openings, the 11 point coordinates, 17 Stage A coins and 8 root words.
    function check(uint8 mode, uint256[] calldata data, uint256 alpha) external pure returns (uint256) {
        In memory x;
        {
            L.Shape memory shape = L.forMode(mode);
            x.s = selectors(shape, slice(data, 89, 11));
            x.c = Consts(shape.n, shape.omega0, shape.omega1, shape.levels);
        }
        for (uint256 i; i < 8; ++i) {
            x.roots[i] = data[117 + i];
        }
        x.open = slice(data, 0, 89);
        x.coins = slice(data, 100, 17);
        x.alpha = alpha;
        return evaluate(x);
    }

    /// @dev Evaluate the batched constraints: 89 openings (current row, next row, three rows
    /// ahead), the twelve selectors, Stage A coins and both Stage A roots as base elements.
    function evaluate(In memory x) private pure returns (uint256) {
        Acc memory acc = Acc(x.alpha, 0, 0, 0);
        permutation(acc, x.open, x.s);
        chain(acc, x.open, x.s, x.roots);
        transitions(acc, x.open, x.s, x.c);
        queries(acc, x.open, x.s, x.coins, x.c.n);
        return acc.total;
    }

    function permutation(Acc memory acc, uint256[] memory open, uint256[12] memory s) private pure {
        bytes memory keys = KEYS;
        uint256[16] memory st;
        for (uint256 l; l < 16; ++l) {
            st[l] = open[l];
        }
        external_(st);
        // First rows: initial layer and four full rounds.
        for (uint256 r; r < 3; ++r) {
            uint256[16] memory y = fullState(keys, st, r);
            uint256 t = F1 + 16 * r;
            for (uint256 l; l < 16; ++l) {
                push(acc, F.sub(open[t + l], y[l]));
                st[l] = open[t + l];
            }
        }
        {
            uint256[16] memory y = fullState(keys, st, 3);
            for (uint256 l; l < 16; ++l) {
                push(acc, F.sub(open[NEXT + l], y[l]));
            }
        }
        for (uint256 l; l < 4; ++l) {
            push(acc, F.sub(open[NEXT + 16 + l], open[l]));
        }
        close(acc, s[0]);
        // Second rows: partial rounds, fifth and sixth full rounds.
        for (uint256 l; l < 16; ++l) {
            st[l] = open[l];
        }
        for (uint256 j; j < 22; ++j) {
            uint256 p = open[PARTIAL + j];
            push(acc, F.sub(p, sbox(F.add(st[0], base(key(keys, 64 + j))))));
            st[0] = p;
            internal_(keys, st);
        }
        {
            uint256[16] memory y = fullState(keys, st, 4);
            for (uint256 l; l < 16; ++l) {
                push(acc, F.sub(open[F5 + l], y[l]));
            }
            y = full(keys, open, F5, 5);
            for (uint256 l; l < 16; ++l) {
                push(acc, F.sub(open[NEXT + l], y[l]));
            }
        }
        for (uint256 l; l < 4; ++l) {
            push(acc, F.sub(open[NEXT + 16 + l], open[CARRY + l]));
        }
        close(acc, s[1]);
        // Third rows: the last two full rounds.
        {
            uint256[16] memory y = full(keys, open, 0, 6);
            for (uint256 l; l < 16; ++l) {
                push(acc, F.sub(open[F7 + l], y[l]));
            }
            y = full(keys, open, F7, 7);
            for (uint256 l; l < 16; ++l) {
                push(acc, F.sub(open[OUT + l], y[l]));
            }
        }
        close(acc, s[2]);
        for (uint256 l = 12; l < 16; ++l) {
            push(acc, F.sub(open[NEXT + l], open[OUT + l]));
        }
        close(acc, s[3]);
    }

    function chain(Acc memory acc, uint256[] memory open, uint256[12] memory s, uint256[8] memory roots) private pure {
        (uint256 fa, uint256 fb, uint256 b0, uint256 b1) = (open[FA], open[FB], open[B0], open[B1]);
        uint256 fe = F.sub(F.sub(F.ONE, fa), fb);
        push(acc, F.sub(F.mul(fa, fa), fa));
        push(acc, F.sub(F.mul(fb, fb), fb));
        push(acc, F.sub(F.mul(b0, b0), b0));
        push(acc, F.sub(F.mul(b1, b1), b1));
        push(acc, F.mul(fa, fb));
        push(acc, F.mul(F.sub(F.ONE, fa), open[A]));
        push(acc, F.mul(fe, open[B]));
        push(acc, F.mul(fe, open[REM]));
        for (uint256 l = 12; l < 16; ++l) {
            push(acc, F.mul(fa, F.sub(open[NEXT + l], open[OUT + l])));
        }
        uint256[4] memory pick;
        {
            uint256 n0 = F.sub(F.ONE, b0);
            uint256 n1 = F.sub(F.ONE, b1);
            pick[0] = F.mul(n0, n1);
            pick[1] = F.mul(b0, n1);
            pick[2] = F.mul(n0, b1);
            pick[3] = F.mul(b0, b1);
        }
        uint256[4] memory digest;
        for (uint256 l; l < 4; ++l) {
            digest[l] = F.add(open[OUT + l], open[CARRY + l]);
            uint256 child;
            for (uint256 k; k < 4; ++k) {
                child = F.add(child, F.mul(pick[k], open[NEXT + 4 * k + l]));
            }
            if (l == 3) child = F.sub(child, F.scale(pick[3], NODE));
            push(acc, F.mul(fb, F.sub(digest[l], child)));
        }
        close(acc, F.add(s[5], s[6]));
        for (uint256 r; r < 2; ++r) {
            for (uint256 l; l < 4; ++l) {
                push(acc, F.mul(fe, F.sub(digest[l], base(roots[4 * r + l]))));
            }
            close(acc, s[5 + r]);
        }
    }

    function transitions(Acc memory acc, uint256[] memory open, uint256[12] memory s, Consts memory c) private pure {
        (uint256 fa, uint256 fb, uint256 b0, uint256 b1) = (open[FA], open[FB], open[B0], open[B1]);
        uint256 fe = F.sub(F.sub(F.ONE, fa), fb);
        (uint256 sc, uint256 sn) = (s[4], s[7]);
        uint256 rem1 = open[SHIFT];
        uint256 x = open[ACC];
        uint256 pow = open[POW];
        // Absorptions per chain: 2 in round zero, 3 in round one.
        push(acc, F.sub(F.mul(sc, F.sub(F.add(F.sub(open[SHIFT + 1], open[A]), fa), F.scale(fe, 2))), F.mul(sn, fe)));
        push(acc, F.mul(sc, F.sub(F.add(F.sub(open[SHIFT + 2], open[B]), fb), F.scale(fe, c.levels))));
        push(acc, F.mul(F.mul(sc, fb), F.sub(F.sub(F.sub(open[REM], F.scale(rem1, 4)), b0), F.add(b1, b1))));
        push(acc, F.mul(F.mul(sc, fa), F.sub(rem1, open[REM])));
        uint256 pow2 = F.mul(pow, pow);
        uint256 step =
            F.mul(F.mul(x, F.add(F.ONE, F.mul(b0, F.sub(pow, F.ONE)))), F.add(F.ONE, F.mul(b1, F.sub(pow2, F.ONE))));
        push(acc, F.mul(sc, F.sub(F.sub(F.sub(open[SHIFT + 3], F.mul(fa, x)), F.mul(fb, step)), F.scale(fe, 7))));
        push(
            acc,
            F.sub(
                F.mul(
                    sc,
                    F.sub(
                        F.sub(F.sub(open[SHIFT + 4], F.mul(fa, pow)), F.mul(fb, F.mul(pow2, pow2))),
                        F.scale(fe, c.omega0)
                    )
                ),
                F.mul(F.mul(sn, fe), base(F.baseSub(c.omega1, c.omega0)))
            )
        );
        uint256 scfe = F.mul(sc, fe);
        push(acc, F.mul(scfe, F.sub(open[NEXT + 12], base(LEAF0))));
        for (uint256 l = 13; l < 16; ++l) {
            push(acc, F.mul(scfe, open[NEXT + l]));
        }
        close(acc, F.ONE);
    }

    function queries(Acc memory acc, uint256[] memory open, uint256[12] memory s, uint256[] memory coins, uint256 n)
        private
        pure
    {
        uint256[] memory xs = new uint256[](5);
        for (uint256 i; i < 5; ++i) {
            xs[i] = open[X + i];
        }
        for (uint256 i; i < 4; ++i) {
            push(acc, F.sub(xs[i + 1], F.mul(xs[i], xs[i])));
        }
        push(acc, F.sub(F.mul(xs[0], open[NEXT]), F.ONE));
        close(acc, F.add(s[8], s[9]));
        {
            uint256 value = triple(open, VALUE);
            uint256[] memory leaf = new uint256[](32);
            for (uint256 i; i < 32; ++i) {
                leaf[i] = open[i];
            }
            uint256 f0 = fold(leaf, xs, coins, 0, 5);
            leaf = new uint256[](16);
            for (uint256 i; i < 16; ++i) {
                leaf[i] = triple(open, 3 * i);
            }
            uint256 f1 = fold(leaf, xs, coins, 5, 4);
            push(acc, F.add(F.mul(s[8], F.sub(value, f0)), F.mul(s[9], F.sub(value, f1))));
            close(acc, F.ONE);
        }
        // Term rows.
        push(acc, F.sub(open[X4], F.pow2k(open[0], 2)));
        push(acc, F.sub(open[X16], F.pow2k(open[X4], 2)));
        push(acc, F.sub(open[Y], F.mul(open[X16], open[X16])));
        for (uint256 m; m < 11; ++m) {
            push(acc, F.sub(open[Y + m + 1], F.mul(open[Y + m], open[Y + m])));
        }
        for (uint256 i; i < 32; ++i) {
            uint256 d = open[DIGITS + i];
            uint256 d1 = F.sub(d, F.ONE);
            push(acc, F.mul(F.mul(d, d1), F.mul(F.sub(d1, F.ONE), F.sub(d1, base(2)))));
        }
        uint256 top;
        for (uint256 i = 32; i > 16;) {
            --i;
            top = F.add(F.scale(top, 4), open[DIGITS + i]);
        }
        push(acc, F.sub(F.mul(open[INV], F.sub(top, base(0xffffffff))), F.ONE));
        uint256 ta = triple(open, TA);
        uint256 tb = triple(open, TB);
        push(acc, F.sub(triple(open, TERM), F.mul(ta, tb)));
        close(acc, F.add(s[10], s[11]));
        // Partial products of the WHIR term over successive squares.
        uint256 a0 = F.ONE;
        uint256 b0p = F.ONE;
        uint256 a1 = F.ONE;
        uint256 b1p = F.ONE;
        for (uint256 m; m < n - 5; ++m) {
            uint256 f = F.add(F.ONE, F.mul(coins[5 + m], F.sub(open[Y + m], F.ONE)));
            if (m < 6) a0 = F.mul(a0, f);
            else b0p = F.mul(b0p, f);
        }
        for (uint256 m; m < n - 9; ++m) {
            uint256 z = m == 0 ? open[X16] : open[Y + m - 1];
            uint256 f = F.add(F.ONE, F.mul(coins[9 + m], F.sub(z, F.ONE)));
            if (m < 6) a1 = F.mul(a1, f);
            else b1p = F.mul(b1p, f);
        }
        push(acc, F.add(F.mul(s[10], F.sub(ta, a0)), F.mul(s[11], F.sub(ta, a1))));
        push(acc, F.add(F.mul(s[10], F.sub(tb, b0p)), F.mul(s[11], F.sub(tb, b1p))));
        close(acc, F.ONE);
    }
}
