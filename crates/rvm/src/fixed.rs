//! Fixed verifier of the two-tree n20 shrink proof. Arithmetic ports are
//! connected by one permutation of physical occurrences. No addressable
//! memory, instructions, multiplicities or caller-supplied layout.
//!
//! The fixed image is the cycle successors and base constants. Its first
//! 487 permutations authenticate 1,461 four-word records in the same trace
//! as the witness. All remaining links join contiguous blocks by offset.
#![allow(
    clippy::many_single_char_names,
    clippy::similar_names,
    reason = "AIR coordinates"
)]

use crate::{
    air::{self, PUBLIC_WORDS, Row, TRANSCRIPT_TAG},
    layout::{sel, subgroup},
    proof::{self, MAIN_OPENINGS},
};
use starkryoshka_circuit_dsl::stage_b::air::triple;
use starkryoshka_field::{Ef, Fp};
use starkryoshka_transcript::poseidon2::Digest;

#[cfg(feature = "prover")]
mod build;
#[cfg(feature = "prover")]
pub use build::{OneTreePrefix, materialize, prefix};

/// Fixed wiring digest, independent of all shrink keys and public inputs.
pub const IMAGE: Digest = [
    Fp::from_u64(883_173_693_514_241_127),
    Fp::from_u64(11_868_083_485_820_119_036),
    Fp::from_u64(3_335_008_457_774_670_811),
    Fp::from_u64(9_234_291_907_656_758_414),
];
/// Domain separator for absorbing the post-DEEP seed.
pub const COMMIT_TAG: u64 = 0x5643;
/// Core row variables.
pub const LOG: usize = 13;
/// End of the last active row.
pub const USED: usize = 8127;
const HASH: usize = 487;
const TAPE: usize = 1 + HASH;
const CHAIN: usize = TAPE + 200;
const FOLDS: usize = 3 * (CHAIN + 1439);
const DIGITS: usize = FOLDS + 146;
const POWERS: usize = DIGITS + 75;
const FIRST: usize = POWERS + 128;
const QUERY: usize = FIRST + 100;
const INDEX: usize = QUERY + 73;
const EQ: usize = INDEX + 75;
const DOT: usize = EQ + 128;
const SBOX: usize = DOT + 481;
const GATES: usize = SBOX + 38;
const PUBLIC: usize = GATES + 484;
const CONST: usize = PUBLIC + 1;
const STEP: usize = CONST + 16;
const _: () =
    assert!(STEP + 1 == USED && USED - FIRST + 64 == 3 * HASH && 16 * (USED - FIRST) < 32768);

/// Domain of the verifier transcript. The context and image occupy the
/// same fixed number of sponge lanes as the statement of a one-tree proof.
#[must_use]
pub fn statement(words: &[Fp; PUBLIC_WORDS]) -> [Ef; 17] {
    let mut v = [Ef::ZERO; 17];
    v[0] = Ef::from_u64(0x564d_4c45_5353_0001);
    v[1] = Ef::from_base(TRANSCRIPT_TAG);
    v[2] = small(FOLDS);
    v[3] = small(USED);
    v[4..8].copy_from_slice(&air::lift(IMAGE));
    v[8..].copy_from_slice(&words.map(Ef::from_base));
    v
}

fn small(i: usize) -> Ef {
    Ef::from_u64(i as u64)
}

// The first 24 selector positions are the arithmetic block API. Slot
// MEMORY is unused by the arithmetic and denotes all cycle rows here.
const MIRROR_T: usize = 24;
const MIRROR_Q: usize = 25;
const MIRROR_D: usize = 26;
const MIRROR_E: usize = 27;
const I5: usize = 28;
const LAST_FOLD: usize = 29;
const LAST_PAIR: usize = 30;
const ELEVEN: usize = 31;
const TWELVE: usize = 32;
const SHORT: usize = 33;
const SHORT_PAIR: usize = 34;
const COUNT: usize = 35;
type Selectors = [Ef; COUNT];

// Progressions with step 1, 2 or 3. In particular the first fold row
// is odd. No residue calculation depends on witness data.
const fn blocks() -> [(usize, usize, usize); COUNT] {
    let mut b = [(0, 1, 0); COUNT];
    b[0] = (0, 3, FOLDS / 3);
    b[1] = (1, 3, FOLDS / 3);
    b[2] = (2, 3, FOLDS / 3);
    b[sel::HASH] = (2, 3, HASH);
    b[sel::TRANSCRIPT] = (3 * TAPE - 1, 3, 200);
    b[sel::TO_CHAIN] = (3 * CHAIN - 1, 3, 1439);
    b[sel::CHAIN] = (3 * CHAIN + 2, 3, 1439);
    b[sel::HASH_FIRST] = (2, 1, 1);
    b[sel::HASH_LAST] = (3 * TAPE - 1, 1, 1);
    b[sel::BASE] = (FOLDS, 2, 29);
    b[sel::BASE + 1] = (FOLDS + 1, 2, 29);
    b[sel::EXT] = (FOLDS + 58, 2, 44);
    b[sel::EXT + 1] = (FOLDS + 59, 2, 44);
    b[sel::DIGITS] = (DIGITS, 1, 75);
    b[sel::EQUALITY] = (POWERS, 1, 128);
    b[sel::DOT] = (DOT, 1, 481);
    b[sel::SBOX] = (SBOX, 1, 38);
    b[sel::GATE] = (GATES, 1, 484);
    b[sel::MEMORY] = (FIRST, 1, USED - FIRST);
    b[sel::CONSTANT] = (CONST, 1, 16);
    b[sel::FIXED] = (PUBLIC, 1, 1);
    b[sel::FIRST] = (3 * CHAIN - 1, 1, 1);
    b[sel::LAST] = (FOLDS - 1, 1, 1);
    b[MIRROR_T] = (FIRST, 1, 100);
    b[MIRROR_Q] = (QUERY, 1, 73);
    b[MIRROR_D] = (INDEX, 1, 75);
    b[MIRROR_E] = (EQ, 1, 128);
    b[I5] = (STEP, 1, 1);
    b[LAST_FOLD] = (FOLDS + 144, 1, 1);
    b[LAST_PAIR] = (FOLDS + 145, 1, 1);
    b[ELEVEN] = (DIGITS + 30, 1, 24);
    b[TWELVE] = (DIGITS, 1, 30);
    b[SHORT] = (FOLDS + 104, 2, 21);
    b[SHORT_PAIR] = (FOLDS + 105, 2, 21);
    b
}
#[cfg(any(feature = "prover", test))]
fn at_row(i: usize) -> Selectors {
    let mut s = blocks().map(|(a, d, n)| {
        Ef::from_u64(u64::from(
            i >= a && i < a + d * n && (i - a).is_multiple_of(d),
        ))
    });
    s[sel::INDEX] = small(i);
    s
}

// Split the row at bit six. Each half shares a single equality table
// among all endpoints, regardless of the stride. One running prefix per
// residue suffices for each half. The high part contributes 64h mod d.
fn equality_table<const N: usize>(bits: &[Ef]) -> [Ef; N] {
    let mut t = [Ef::ZERO; N];
    t[0] = Ef::ONE;
    for (k, &x) in bits.iter().enumerate() {
        let n = 1 << k;
        for j in 0..n {
            let part = t[j] * x;
            t[n + j] = part;
            t[j] -= part;
        }
    }
    t
}

fn selectors(r: &[Ef; LOG]) -> Selectors {
    let lo = equality_table::<64>(&r[..6]);
    let hi = equality_table::<128>(&r[6..]);
    let mut s = [Ef::ZERO; COUNT];
    for stride in 1..=3 {
        let mut low = [[Ef::ZERO; 3]; 65];
        let mut high = [[Ef::ZERO; 3]; 129];
        for (j, &x) in lo.iter().enumerate() {
            low[j + 1] = low[j];
            low[j + 1][j % stride] += x;
        }
        for (j, &x) in hi.iter().enumerate() {
            high[j + 1] = high[j];
            high[j + 1][(64 * j) % stride] += x;
        }
        let prefix = |x: usize, res: usize| {
            let (h, l) = (x / 64, x % 64);
            let complement = |j: usize| (res + stride - j % stride) % stride;
            let full: Ef = (0..stride)
                .map(|j| high[h][j] * low[64][complement(j)])
                .sum();
            full + hi[h] * low[l][complement(64 * h)]
        };
        for (j, (a, d, n)) in blocks().into_iter().enumerate() {
            if d == stride && n != 0 {
                s[j] = if n == 1 {
                    hi[a / 64] * lo[a % 64]
                } else {
                    prefix(a + d * n, a % d) - prefix(a, a % d)
                };
            }
        }
    }
    s[sel::INDEX] = r.iter().rev().fold(Ef::ZERO, |v, &x| v.double() + x);
    s
}

type Terms = [[Ef; 2]; 24];

/// Every link compares one tagged packet at the same position in two
/// blocks. The key is (kind, position, payload...) in increasing powers
/// of beta. Different packet types have distinct kinds.
struct Links {
    t: Terms,
    beta: Ef,
}
impl Links {
    fn put(&mut self, i: usize, scale: Ef, sign: i32, kind: usize, position: Ef, data: &[Ef]) {
        if scale == Ef::ZERO {
            return;
        }
        let z = small(kind)
            + self.beta
                * (position
                    + self.beta * data.iter().rev().fold(Ef::ZERO, |h, &x| h * self.beta + x));
        if sign > 0 {
            self.t[i][0] += scale;
        } else {
            self.t[i][0] -= scale;
        }
        self.t[i][1] -= scale * z;
    }
}

fn ports(m: &[Ef]) -> [Ef; 16] {
    core::array::from_fn(|i| triple(&m[3 * i..]))
}

fn links(row: &Row<Ef>, s: &Selectors, [beta, gamma]: [Ef; 2]) -> Terms {
    let m = &row.main;
    let n = &row.next;
    let v = ports(m);
    let i = s[sel::INDEX];
    let mut l = Links {
        t: [[Ef::ZERO, gamma]; 24],
        beta,
    };
    let wired = s[sel::MEMORY];
    // Paired reciprocal differences for the source and successor of
    // every slot. Equality of the multisets also range checks successor
    // labels, so the four 16-bit limbs in each image word are unique.
    let beta2 = beta.square();
    for (j, &x) in v.iter().enumerate() {
        let id = (i - small(FIRST)) * small(16) + small(j);
        let pole = gamma - Ef::ONE - beta2 * x;
        let a = pole - beta * id;
        let b = pole - beta * m[48 + j];
        l.t[j] = [wired * (b - a), a * b];
    }
    let packed: [Ef; 4] = core::array::from_fn(|j| {
        m[48 + 4 * j..52 + 4 * j]
            .iter()
            .rev()
            .fold(Ef::ZERO, |a, &x| a * Fp::from_u64(65536) + x)
    });
    l.put(16, wired, 1, 2, i - small(FIRST), &packed);
    for j in 0..4 {
        let k = small(USED - FIRST + j) + (i - small(CONST)) * small(4);
        l.put(17 + j, s[sel::CONSTANT], 1, 2, k, &v[4 * j..4 * j + 4]);
    }
    for j in 0..3 {
        l.put(
            16 + j,
            s[sel::HASH],
            -1,
            2,
            i - small(2) + small(j),
            &n[4 * j..4 * j + 4],
        );
    }
    let perm = (i - small(2)) * Fp::from_u64(0xaaaa_aaaa_0000_0001); // 1/3 modulo Goldilocks
    let tape: [Ef; 8] =
        core::array::from_fn(|j| if j < 4 { triple(&n[3 * j..]) } else { v[8 + j] });
    l.put(16, s[sel::TRANSCRIPT], 1, 3, perm - small(HASH), &tape);
    for j in 0..2 {
        l.put(
            17 + j,
            s[MIRROR_T],
            -1,
            3,
            (i - small(FIRST)).double() + small(j),
            &v[8 * j..8 * j + 8],
        );
    }
    for (flag, mirror, base, other, kind, len) in [
        (sel::DIGITS, MIRROR_D, DIGITS, INDEX, 4, 2),
        (sel::EQUALITY, MIRROR_E, POWERS, EQ, 5, 12),
    ] {
        l.put(16, s[flag], 1, kind, i - small(base), &v[..len]);
        l.put(17, s[mirror], -1, kind, i - small(other), &v[..len]);
    }
    queries(&mut l, row, s, &v, perm);
    l.t
}

// The three query intervals are [0,29), [29,52) and [52,72).
// Base leaves have two chains of fourteen permutations each. Extension
// chains have fifteen then fourteen. The I-5 leaf has two permutations.
fn start(j: Ef, base: Ef, ext: Ef, short: Ef) -> Ef {
    base * j * small(28)
        + (ext - short) * (small(812) + (j - small(29)) * small(15))
        + short * (small(1157) + (j - small(52)) * small(14))
}

#[allow(
    clippy::too_many_lines,
    reason = "one disjoint schedule of signed packets"
)]
fn queries(l: &mut Links, row: &Row<Ef>, s: &Selectors, v: &[Ef; 16], perm: Ef) {
    let m = &row.main;
    let n = &row.next;
    let i = s[sel::INDEX];
    let one = Ef::ONE;
    let zero = Ef::ZERO;
    let [base, ext] = [s[sel::BASE], s[sel::EXT]];
    let [b, e] = [s[sel::BASE + 1], s[sel::EXT + 1]];
    let j = (i - small(FOLDS)) * Fp::HALF;
    let k = j - Ef::from_base(Fp::HALF);
    let p = start(j, base, ext, s[SHORT]);
    let q = start(k, b, e, s[SHORT_PAIR]);
    // Fold inputs: four coins, answer, index, both digests,
    // generator and folded point. A separate scalar mixes base leaves.
    let data = [
        v[1], v[2], v[3], v[4], v[5], v[7], v[8], v[9], v[10], v[11], v[12], v[13],
    ];
    l.put(16, b + e, 1, 6, k, &data);
    l.put(17, s[MIRROR_Q], -1, 6, i - small(QUERY), &v[..12]);
    l.put(18, s[MIRROR_Q], -1, 7, i - small(QUERY), &v[12..13]);
    l.put(20, base + ext, 1, 7, j, &[base * v[12]]);
    l.put(21, s[LAST_FOLD], 1, 8, zero, &v[..8]);
    l.put(17, s[I5], -1, 8, zero, &v[..8]);

    // Exact rate blocks, with canonical zero padding after 16 base lanes.
    for h in 0..4 {
        let first = 18 * (h / 2);
        let a = if h % 2 == 0 {
            [
                v[first / 3],
                v[first / 3 + 1],
                v[first / 3 + 2],
                v[first / 3 + 3],
            ]
        } else {
            [v[first / 3 + 4], m[first + 15], zero, zero]
        };
        let block: [Ef; 4] = core::array::from_fn(|r| base * a[r] + ext * v[4 * h + r]);
        let enabled = if h < 2 {
            base + ext
        } else {
            base + ext - s[LAST_FOLD]
        };
        let pos = p + small(h) + base * small(12 * (h / 2));
        l.put(16 + h, enabled, 1, 9, pos, &block);
    }
    let head = s[sel::TO_CHAIN];
    let own = s[sel::CHAIN];
    let [absorb, node] = [m[60], m[61]];
    let stop = one - absorb - node;
    let next = perm + one - small(CHAIN);
    let next_rate: [Ef; 4] = core::array::from_fn(|h| triple(&n[3 * h..]));
    l.put(16, head * (one - node), -1, 9, next, &next_rate);

    // A chain consumes its own state, produced by a unique start or
    // continuation. The final generator determines the exact path length.
    let state = [m[54], m[55], m[56], m[57]];
    let index = m[55] + node * ((m[55] - m[62] - m[63].double()) * Fp::HALF * Fp::HALF - m[55]);
    l.put(17, own, -1, 10, next - one, &state);
    l.put(
        18,
        head * (absorb + node),
        1,
        10,
        next,
        &[absorb, index, m[58], m[59]],
    );
    let digest = [m[36] + m[16], m[37] + m[17], m[38] + m[18], m[39] + m[19]];
    l.put(
        19,
        own * stop,
        1,
        11,
        next - one,
        &[m[56], m[57], digest[0], digest[1], digest[2], digest[3]],
    );
    for h in 0..2 {
        let on = if h == 0 { b + e } else { b };
        let pos = q + small(14 * h);
        let end = pos + small(13) + e - s[SHORT_PAIR] - small(12) * s[LAST_PAIR];
        let root = 24 + 6 * h;
        l.put(
            17 + 2 * h,
            on,
            1,
            10,
            pos,
            &[one, m[21], Ef::from_base(Fp::COSET_SHIFT), m[36]],
        );
        l.put(
            18 + 2 * h,
            on,
            -1,
            11,
            end,
            &[
                m[19],
                Ef::from_base(subgroup(4)),
                m[root],
                m[root + 1],
                m[root + 2],
                m[root + 3],
            ],
        );
    }
}

/// The terminal equation combines the AIR and one claim on the 32
/// quaternary GKR leaves. Eight absent terms are the fractions zero/one.
fn evaluate(
    row: &Row<Ef>,
    s: &Selectors,
    words: &[Fp; 9],
    coins: [Ef; 2],
    alpha: Ef,
    weights: &air::Batch<Ef>,
) -> Ef {
    let m = &row.main;
    let mut flags = [Ef::ZERO; sel::COUNT];
    flags.copy_from_slice(&s[..sel::COUNT]);
    let mut z = air::block_constraints(row, &flags, alpha, IMAGE);
    let mix = |xs: &[Ef]| xs.iter().rev().fold(Ef::ZERO, |v, &x| v * alpha + x);
    let public: [Ef; 9] =
        core::array::from_fn(|j| triple(&m[12 + 3 * j..]) - Ef::from_base(words[j]));
    z += s[sel::FIXED] * alpha.pow(4) * mix(&public);
    let width = [
        s[sel::DIGITS] * (m[48] - Ef::ONE),
        s[sel::DIGITS] * (m[49] - Ef::ONE),
        s[sel::DIGITS] * m[50] - s[ELEVEN] - s[TWELVE],
        s[sel::DIGITS] * m[51] - s[TWELVE],
        s[sel::DIGITS] * m[52],
        s[sel::DIGITS] * m[53],
    ];
    z += alpha.pow(47) * mix(&width);
    z += alpha.pow(60) * (s[sel::FIRST] + s[sel::LAST]) * mix(&m[60..62]);
    // The leaf weights include the eight fixed zero-over-one fractions.
    let terms = links(row, s, coins);
    let mut leaf = weights.rest;
    for (j, [a, b]) in terms.into_iter().enumerate() {
        leaf += weights.num[j] * a + weights.den[j] * b;
    }
    z + proof::native::leaf_weight(alpha) * leaf
}

/// Evaluate the public reduction at its claimed openings.
#[must_use]
pub fn terminal(words: &[Fp; 9], m: &[Ef; 107]) -> Ef {
    let point = core::array::from_fn(|i| m[9 + i]);
    let openings: [Ef; MAIN_OPENINGS] = core::array::from_fn(|i| m[22 + i]);
    let term = core::array::from_fn(|i| m[2 + i]);
    evaluate(
        &proof::one_tree_row(&openings),
        &selectors(&point),
        words,
        [m[0], m[1]],
        m[8],
        &proof::batch(&term, m[7]),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn degree_eight_on_affine_rows() {
        // Include selectors in the interpolation, exactly as in zerocheck.
        let x = Ef([Fp::from_u64(13), Fp::ONE, Fp::TWO]);
        let weights = proof::batch(&core::array::from_fn(|i| x.pow(i as u64 + 2)), x.pow(11));
        let mut values: [Ef; 10] = core::array::from_fn(|k| {
            let line = |j: usize| x.pow(j as u64 + 1) + small(k) * x.pow(2 * j as u64 + 3);
            let row = proof::one_tree_row(&core::array::from_fn(line));
            let s = core::array::from_fn(|j| line(j + MAIN_OPENINGS));
            evaluate(&row, &s, &[Fp::TWO; 9], [x.pow(7), x.pow(17)], x, &weights)
        });
        for n in (1..10).rev() {
            for j in 0..n {
                values[j] = values[j + 1] - values[j];
            }
            if n == 2 {
                assert_ne!(values[0], Ef::ZERO);
            }
        }
        assert_eq!(values[0], Ef::ZERO);
    }

    #[test]
    fn interpolated_flags() {
        let r = core::array::from_fn(|i| Ef([Fp::from_u64(37 + i as u64), Fp::ONE, Fp::TWO]));
        let mut want = [Ef::ZERO; COUNT];
        for i in 0..1 << LOG {
            let w: Ef = r
                .iter()
                .enumerate()
                .map(|(j, &x)| if (i >> j) & 1 == 0 { Ef::ONE - x } else { x })
                .product();
            for (sum, v) in want.iter_mut().zip(at_row(i)) {
                *sum += w * v;
            }
        }
        assert_eq!(selectors(&r), want);
    }
}
