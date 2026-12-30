//! Fixed verifier of the two-tree n20 shrink proof. Arithmetic ports are
//! connected by one permutation of physical occurrences. No addressable
//! memory, instructions, multiplicities or caller-supplied layout.
//!
//! The fixed image is the cycle successors and base constants. Its first
//! 483 permutations authenticate 1,449 four-word records in the same trace
//! as the witness. All remaining links join contiguous blocks by offset.
#![allow(
    clippy::many_single_char_names,
    clippy::similar_names,
    reason = "AIR coordinates"
)]

use crate::gadgets::{U, U2};
use crate::{
    air::{self, PUBLIC_WORDS, Row, TRANSCRIPT_TAG},
    layout::{sel, subgroup},
    proof::{self, MAIN_OPENINGS},
};
use starkryoshka_field::{Ef, Fp};
use starkryoshka_transcript::poseidon2::Digest;

#[cfg(feature = "prover")]
mod build;
#[cfg(feature = "prover")]
pub use build::{OneTreePrefix, materialize, materialize_proved, prefix};

/// Fixed wiring digest, independent of all shrink keys and public inputs.
pub const IMAGE: Digest = [
    Fp::from_u64(12_373_207_478_520_600_421),
    Fp::from_u64(1_781_777_138_079_407_456),
    Fp::from_u64(1_068_165_175_526_358_873),
    Fp::from_u64(15_279_166_033_530_694_417),
];
/// Domain separator for absorbing the post-DEEP seed.
pub const COMMIT_TAG: u64 = 0x5643;
/// Core row variables.
pub const LOG: usize = 13;
/// End of the last active row.
pub const USED: usize = 8114;
const HASH: usize = 483;
const TAPE: usize = 1 + HASH;
const CHAIN: usize = TAPE + 202;
const FOLDS: usize = 3 * (CHAIN + 1436);
const DIGITS: usize = FOLDS + 152;
const POWERS: usize = DIGITS + 78;
const FIRST: usize = POWERS + 133;
const QUERY: usize = FIRST + 101;
const INDEX: usize = QUERY + 76;
const EQ: usize = INDEX + 78;
const DOT: usize = EQ + 133;
const SBOX: usize = DOT + 494;
const GATES: usize = SBOX + 38;
const PUBLIC: usize = GATES + 447;
const CONST: usize = PUBLIC + 1;
const STEP: usize = CONST + 16;
const _: () = assert!(
    USED <= 1 << LOG
        && STEP + 1 == USED
        && USED - FIRST + 64 == 3 * HASH
        && 16 * (USED - FIRST) < 32768
);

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
const EIGHT: usize = 35;
const NINE: usize = 36;
const COUNT: usize = 37;
type Selectors = [Ef; COUNT];

// Progressions with step 1, 2 or 3. No residue calculation depends on witness data.
const fn blocks() -> [(usize, usize, usize); COUNT] {
    let mut b = [(0, 1, 0); COUNT];
    b[0] = (0, 3, FOLDS / 3);
    b[1] = (1, 3, FOLDS / 3);
    b[2] = (2, 3, FOLDS / 3);
    b[sel::HASH] = (2, 3, HASH);
    b[sel::TRANSCRIPT] = (3 * TAPE - 1, 3, 202);
    b[sel::TO_CHAIN] = (3 * CHAIN - 1, 3, 1436);
    b[sel::CHAIN] = (3 * CHAIN + 2, 3, 1436);
    b[sel::HASH_FIRST] = (2, 1, 1);
    b[sel::HASH_LAST] = (3 * TAPE - 1, 1, 1);
    b[sel::BASE] = (FOLDS, 2, 30);
    b[sel::BASE + 1] = (FOLDS + 1, 2, 30);
    b[sel::EXT] = (FOLDS + 60, 2, 46);
    b[sel::EXT + 1] = (FOLDS + 61, 2, 46);
    b[sel::DIGITS] = (DIGITS, 1, 78);
    b[sel::EQUALITY] = (POWERS, 1, 133);
    b[sel::DOT] = (DOT, 1, 494);
    b[sel::SBOX] = (SBOX, 1, 38);
    b[sel::GATE] = (GATES, 1, 447);
    b[sel::MEMORY] = (FIRST, 1, USED - FIRST);
    b[sel::CONSTANT] = (CONST, 1, 16);
    b[sel::FIXED] = (PUBLIC, 1, 1);
    b[sel::FIRST] = (3 * CHAIN - 1, 1, 1);
    b[sel::LAST] = (FOLDS - 1, 1, 1);
    b[MIRROR_T] = (FIRST, 1, 101);
    b[MIRROR_Q] = (QUERY, 1, 76);
    b[MIRROR_D] = (INDEX, 1, 78);
    b[MIRROR_E] = (EQ, 1, 133);
    b[I5] = (STEP, 1, 1);
    b[LAST_FOLD] = (FOLDS + 150, 1, 1);
    b[LAST_PAIR] = (FOLDS + 151, 1, 1);
    b[ELEVEN] = (DIGITS + 30, 1, 24);
    b[TWELVE] = (DIGITS, 1, 30);
    b[EIGHT] = (POWERS - 1, 1, 1);
    b[NINE] = (POWERS - 2, 1, 1);
    b[SHORT] = (FOLDS + 108, 2, 22);
    b[SHORT_PAIR] = (FOLDS + 109, 2, 22);
    b
}
#[cfg(any(feature = "prover", test))]
/// Fixed selectors at a base row.
#[must_use]
pub fn at_row(i: usize) -> Selectors {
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

/// Field operations used by the fixed packet equations. A prover may
/// record the same expressions symbolically for bulk evaluation.
pub trait Scalar:
    Copy
    + PartialEq
    + From<Ef>
    + core::ops::Add<Output = Self>
    + core::ops::Sub<Output = Self>
    + core::ops::Mul<Output = Self>
    + core::ops::Mul<Fp, Output = Self>
    + core::ops::AddAssign
    + core::ops::SubAssign
{
    /// Double a value.
    #[must_use]
    fn double(self) -> Self {
        self + self
    }
}
impl Scalar for Ef {}

fn triple<V: Scalar>(v: &[V]) -> V {
    v[0] + V::from(U) * v[1] + V::from(U2) * v[2]
}

type Terms<V> = [[V; 2]; 24];

/// Every link compares one tagged packet at the same position in two
/// blocks. The key is (kind, position, payload...) in increasing powers
/// of beta. Different packet types have distinct kinds.
struct Links<V> {
    t: Terms<V>,
    beta: V,
}
impl<V: Scalar> Links<V> {
    fn put(&mut self, i: usize, scale: V, sign: i32, kind: usize, position: V, data: &[V]) {
        if scale == V::from(Ef::ZERO) {
            return;
        }
        let z = V::from(small(kind))
            + self.beta
                * (position
                    + self.beta
                        * data
                            .iter()
                            .rev()
                            .fold(V::from(Ef::ZERO), |h, &x| h * self.beta + x));
        if sign > 0 {
            self.t[i][0] += scale;
        } else {
            self.t[i][0] -= scale;
        }
        self.t[i][1] -= scale * z;
    }
}

fn ports<V: Scalar>(m: &[V]) -> [V; 16] {
    core::array::from_fn(|i| triple(&m[3 * i..]))
}

fn links<V: Scalar>(row: &Row<V>, s: &[V; COUNT], [beta, gamma]: [V; 2]) -> Terms<V> {
    let m = &row.main;
    let n = &row.next;
    let v = ports(m);
    let i = s[sel::INDEX];
    let mut l = Links {
        t: [[V::from(Ef::ZERO), gamma]; 24],
        beta,
    };
    let wired = s[sel::MEMORY];
    // Paired reciprocal differences for the source and successor of
    // every slot. Equality of the multisets also range checks successor
    // labels, so the four 16-bit limbs in each image word are unique.
    let beta2 = beta * beta;
    for (j, &x) in v.iter().enumerate() {
        let id = (i - V::from(small(FIRST))) * V::from(small(16)) + V::from(small(j));
        let pole = gamma - V::from(Ef::ONE) - beta2 * x;
        let a = pole - beta * id;
        let b = pole - beta * m[48 + j];
        l.t[j] = [wired * (b - a), a * b];
    }
    let packed: [V; 4] = core::array::from_fn(|j| {
        m[48 + 4 * j..52 + 4 * j]
            .iter()
            .rev()
            .fold(V::from(Ef::ZERO), |a, &x| a * Fp::from_u64(65536) + x)
    });
    l.put(16, wired, 1, 2, i - V::from(small(FIRST)), &packed);
    for j in 0..4 {
        let k = V::from(small(USED - FIRST + j)) + (i - V::from(small(CONST))) * V::from(small(4));
        l.put(17 + j, s[sel::CONSTANT], 1, 2, k, &v[4 * j..4 * j + 4]);
    }
    for j in 0..3 {
        l.put(
            16 + j,
            s[sel::HASH],
            -1,
            2,
            i - V::from(small(2)) + V::from(small(j)),
            &n[4 * j..4 * j + 4],
        );
    }
    let perm = (i - V::from(small(2))) * Fp::from_u64(0xaaaa_aaaa_0000_0001); // 1/3 modulo Goldilocks
    let tape: [V; 8] = core::array::from_fn(|j| if j < 4 { triple(&n[3 * j..]) } else { v[8 + j] });
    l.put(
        16,
        s[sel::TRANSCRIPT],
        1,
        3,
        perm - V::from(small(HASH)),
        &tape,
    );
    for j in 0..2 {
        l.put(
            17 + j,
            s[MIRROR_T],
            -1,
            3,
            (i - V::from(small(FIRST))).double() + V::from(small(j)),
            &v[8 * j..8 * j + 8],
        );
    }
    for (flag, mirror, base, other, kind, len) in [
        (sel::DIGITS, MIRROR_D, DIGITS, INDEX, 4, 2),
        (sel::EQUALITY, MIRROR_E, POWERS, EQ, 5, 12),
    ] {
        l.put(16, s[flag], 1, kind, i - V::from(small(base)), &v[..len]);
        l.put(
            17,
            s[mirror],
            -1,
            kind,
            i - V::from(small(other)),
            &v[..len],
        );
    }
    queries(&mut l, row, s, &v, perm);
    l.t
}

// Base queries have two chains of thirteen permutations each.
// Extension chains have fifteen then fourteen. The final two-block
// registry leaf has no path.
fn start<V: Scalar>(j: V, base: V, ext: V, short: V) -> V {
    base * j * V::from(small(26))
        + (ext - short) * (V::from(small(780)) + (j - V::from(small(30))) * V::from(small(15)))
        + short * (V::from(small(1140)) + (j - V::from(small(54))) * V::from(small(14)))
}

#[allow(
    clippy::too_many_lines,
    reason = "one disjoint schedule of signed packets"
)]
fn queries<V: Scalar>(l: &mut Links<V>, row: &Row<V>, s: &[V; COUNT], v: &[V; 16], perm: V) {
    let m = &row.main;
    let n = &row.next;
    let i = s[sel::INDEX];
    let one = V::from(Ef::ONE);
    let zero = V::from(Ef::ZERO);
    let [base, ext] = [s[sel::BASE], s[sel::EXT]];
    let [b, e] = [s[sel::BASE + 1], s[sel::EXT + 1]];
    let j = (i - V::from(small(FOLDS))) * Fp::HALF;
    let k = j - V::from(Ef::from_base(Fp::HALF));
    let p = start(j, base, ext, s[SHORT]);
    let q = start(k, b, e, s[SHORT_PAIR]);
    // Fold inputs: four coins, answer, index, both digests,
    // generator and folded point. A separate scalar mixes base leaves.
    let data = [
        v[1], v[2], v[3], v[4], v[5], v[7], v[8], v[9], v[10], v[11], v[12], v[13],
    ];
    l.put(16, b + e, 1, 6, k, &data);
    l.put(17, s[MIRROR_Q], -1, 6, i - V::from(small(QUERY)), &v[..12]);
    l.put(
        18,
        s[MIRROR_Q],
        -1,
        7,
        i - V::from(small(QUERY)),
        &v[12..13],
    );
    l.put(20, base + ext, 1, 7, j, &[base * v[12]]);
    l.put(21, s[LAST_FOLD], 1, 8, zero, &v[..8]);
    l.put(17, s[I5], -1, 8, zero, &v[..8]);

    // Base packets carry five triples, one final lane and a kind flag.
    // Extension and I-5 packets carry four triples per sponge block.
    for h in 0..4 {
        let mut block = [zero; 7];
        for r in 0..4 {
            block[r] = ext * v[4 * h + r];
        }
        let mut pos = p + V::from(small(h));
        let enabled = if h < 2 {
            for r in 0..5 {
                block[r] += base * v[6 * h + r];
            }
            block[5] = base * m[18 * h + 15];
            block[6] = base;
            pos += base * V::from(small(12 * h));
            base + ext
        } else {
            ext - s[LAST_FOLD]
        };
        l.put(16 + h, enabled, 1, 9, pos, &block);
    }
    let head = s[sel::TO_CHAIN];
    let own = s[sel::CHAIN];
    let [absorb, node] = [m[60], m[61]];
    let stop = one - absorb - node;
    let next = perm + one - V::from(small(CHAIN));
    let full = stop * m[59];
    let next_rate = [
        triple(&n[..]),
        triple(&n[3..]),
        triple(&n[6..]),
        triple(&n[9..]),
        full * triple(&n[12..]),
        full * (n[15] - V::from(Ef::from_base(starkryoshka_merkle::quaternary::LEAF16))),
        full,
    ];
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
        let pos = q + V::from(small(13 * h));
        let end = pos + V::from(small(12)) + e.double()
            - s[SHORT_PAIR]
            - V::from(small(12)) * s[LAST_PAIR];
        let root = 24 + 6 * h;
        l.put(
            17 + 2 * h,
            on,
            1,
            10,
            pos,
            &[e, m[21], V::from(Ef::from_base(Fp::COSET_SHIFT)), m[36]],
        );
        l.put(
            18 + 2 * h,
            on,
            -1,
            11,
            end,
            &[
                m[19],
                V::from(Ef::from_base(subgroup(4))),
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
#[must_use]
pub fn evaluate_with<V: Scalar>(
    arithmetic: &mut impl air::Arith<V = V>,
    row: &Row<V>,
    s: &[V; COUNT],
    words: &[Fp; 9],
    coins: [Ef; 2],
    alpha: Ef,
    weights: &air::Batch<Ef>,
) -> V {
    evaluate_bound(arithmetic, row, s, words, coins, alpha, weights, V::from)
}

/// Bind every statement and transcript dependent scalar, including derived
/// powers, in a fixed order so a symbolic prover can reuse the traced plan.
#[allow(clippy::too_many_arguments)]
pub fn evaluate_bound<V: Scalar>(
    arithmetic: &mut impl air::Arith<V = V>,
    row: &Row<V>,
    s: &[V; COUNT],
    words: &[Fp; 9],
    coins: [Ef; 2],
    alpha: Ef,
    weights: &air::Batch<Ef>,
    mut bind: impl FnMut(Ef) -> V,
) -> V {
    let m = &row.main;
    let mut flags = [V::from(Ef::ZERO); sel::COUNT];
    flags.copy_from_slice(&s[..sel::COUNT]);
    let mut z = air::block_constraints(arithmetic, row, &flags, alpha, IMAGE, &mut bind);
    let factor = bind(alpha);
    let mix = |xs: &[V]| {
        xs.iter()
            .rev()
            .fold(V::from(Ef::ZERO), |v, &x| v * factor + x)
    };
    let public: [V; 9] =
        core::array::from_fn(|j| triple(&m[12 + 3 * j..]) - bind(Ef::from_base(words[j])));
    z += s[sel::FIXED] * bind(alpha.pow(4)) * mix(&public);
    let width = [
        s[sel::DIGITS] * (m[48] - V::from(Ef::ONE)) + s[EIGHT],
        s[sel::DIGITS] * (m[49] - V::from(Ef::ONE)) + s[EIGHT] + s[NINE],
        s[sel::DIGITS] * m[50] - s[ELEVEN] - s[TWELVE],
        s[sel::DIGITS] * m[51] - s[TWELVE],
        s[sel::DIGITS] * m[52],
        s[sel::DIGITS] * m[53],
    ];
    z += bind(alpha.pow(47)) * mix(&width);
    z += bind(alpha.pow(60)) * (s[sel::FIRST] + s[sel::LAST]) * mix(&m[60..62]);
    // The leaf weights include the eight fixed zero-over-one fractions.
    let terms = links(row, s, coins.map(&mut bind));
    let mut leaf = bind(weights.rest);
    for (j, [a, b]) in terms.into_iter().enumerate() {
        leaf += bind(weights.num[j]) * a + bind(weights.den[j]) * b;
    }
    z + bind(proof::native::leaf_weight(alpha)) * leaf
}

fn evaluate(
    row: &Row<Ef>,
    s: &Selectors,
    words: &[Fp; 9],
    coins: [Ef; 2],
    alpha: Ef,
    weights: &air::Batch<Ef>,
) -> Ef {
    evaluate_with(&mut air::Native, row, s, words, coins, alpha, weights)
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
