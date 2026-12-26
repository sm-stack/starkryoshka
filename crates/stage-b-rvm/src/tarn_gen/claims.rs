//! Recording of the claims of [`crate::claims`] and of the tail of
//! [`crate::native::replay`] that they read, on the published values.
//!
//! These are copies of the originals over [`Rec`], step for step, so that
//! the generated programs compute the same values; the tests compare them
//! with the verifier on the fixtures. The lanes of the RVM transcript come
//! from [`walk`] itself: it runs on publics whose limbs are distinct tags,
//! and each known lane maps back to the input limb it carries, or to a
//! constant that does not change with the tags.
#![allow(
    clippy::many_single_char_names,
    reason = "protocol notation: publics, coin, generator"
)]
use super::Rec;
use crate::{
    FINAL, N, Publics, Q, ZC, ZC_DEGREE,
    layout::{
        A, ACC, B, CLAIM, CLAIM_IN, CLAIM_OUT, COLS, DIGITS, DOMAIN, FA, FB, LAMBDA, LAYERS,
        LEAF_BLOCKS, LEAF_CAP, LEVELS, NDIGITS, NEXT, NEXT_COINS, NODES, NP, OPENINGS, OUT, POW,
        PRODUCT, REM, RHO, SHIFT, TERM, Tree, VALUE, WIDTH, WORK, XC, XQ, ZEROCHECK, block,
        layer_row, nodes, omega, round,
    },
    script::{Draw, Lane, Positions, RATE, Visit, walk},
};
use starkryoshka_circuit_dsl::stage_b::air::U;
use starkryoshka_field::{Ef, Fp};
use starkryoshka_rvm::{
    Key,
    air::{CHIP_CONSTRAINTS, PUBLIC_WORDS, TRANSCRIPT_TAG},
    gkr::TERM_LOG,
};
use std::collections::HashMap;

/// Columns of the RVM table and those read at the next row.
const RVM_COLS: usize = 64;
const RVM_NEXT: usize = 20;
/// Round-zero row bits of the BEEP table and folded row bits.
const K0: usize = 6;
const COINS: usize = K0 + starkryoshka_beep::FOLD;
const BLOCK: usize = 1 << COINS;

impl Rec {
    fn mul(&mut self, a: u32, b: u32) -> u32 {
        self.product(a, b)
    }
    fn sum(&mut self, terms: &[u32]) -> u32 {
        self.add(terms)
    }
    fn neg(&mut self, a: u32) -> u32 {
        let m = self.constant_ef(-Ef::ONE);
        self.product(m, a)
    }
    fn minus(&mut self, a: u32, b: u32) -> u32 {
        let nb = self.neg(b);
        self.add(&[a, nb])
    }
    fn constant_ef(&mut self, c: Ef) -> u32 {
        use starkryoshka_rvm::air::Arith as _;
        self.constant(c)
    }
    fn pow(&mut self, x: u32, e: u64) -> u32 {
        let mut acc = self.constant_ef(Ef::ONE);
        for bit in (0..64).rev() {
            acc = self.mul(acc, acc);
            if e >> bit & 1 == 1 {
                acc = self.mul(acc, x);
            }
        }
        acc
    }
    fn horner(&mut self, c: &[u32], x: u32) -> u32 {
        let mut v = self.constant_ef(Ef::ZERO);
        for &k in c.iter().rev() {
            let p = self.mul(v, x);
            v = self.sum(&[p, k]);
        }
        v
    }
}

/// The inputs of a claims program, as nodes. `p` holds the publics with
/// field `k` set to `k`, so that `field(p.x)` is the node of field `x`.
pub(crate) struct Values {
    pub fields: Vec<u32>,
    pub roots: [u32; 8],
    pub first: u32,
    pub words: [u32; PUBLIC_WORDS],
    pub index: Publics,
    /// The inputs `x_0 + x_1 delta + x_2 delta^2` of some nodes `x`.
    pub combined: HashMap<u32, u32>,
}

impl Values {
    pub(crate) fn field(&self, x: Ef) -> u32 {
        self.fields[usize::try_from(x.0[0].as_u64()).unwrap_or(0)]
    }
}

/// Publics with field `k` holding `k`.
pub(crate) fn index() -> Publics {
    let mut p = Publics::default();
    let mut k = 0;
    p.visit(|x| {
        *x = Ef::from_u64(k);
        k += 1;
    });
    p
}

/// Add the publics, roots, first word and statement words as inputs.
pub(crate) fn inputs(r: &mut Rec, p: &Publics, words: &[Fp; PUBLIC_WORDS]) -> Values {
    let mut fields = Vec::new();
    let mut copy = *p;
    copy.visit(|x| fields.push(*x));
    let fields = fields
        .iter()
        .enumerate()
        .map(|(k, &x)| r.input(format!("pub {k}"), x))
        .collect();
    let roots = core::array::from_fn(|i| {
        r.input(format!("roots {i}"), Ef::from_base(p.roots[i / 4][i % 4]))
    });
    let first = r.input("first".into(), Ef::from_base(p.first));
    let words = core::array::from_fn(|i| r.input(format!("words {i}"), Ef::from_base(words[i])));
    Values {
        fields,
        roots,
        first,
        words,
        index: index(),
        combined: HashMap::new(),
    }
}

/// The replay values the claims read (see [`crate::native::Replay`]).
pub(crate) struct Replay {
    pub value: u32,
    pub sum: u32,
    pub leaf: u32,
    pub zc: [[u32; ZC_DEGREE]; ZC],
    pub air: u32,
    pub sc: [[u32; 2]; N],
    pub ood: u32,
    pub answers: [[u32; Q[0]]; 2],
    pub terms0: [u32; Q[0]],
    pub terms1: [u32; Q[1]],
    pub terminal: u32,
}

fn fold(r: &mut Rec, x: u32) -> [u32; 3] {
    let one = r.constant_ef(Ef::ONE);
    let half = r.constant_ef(Ef::HALF);
    let xm = r.minus(x, one);
    let t = r.mul(x, xm);
    let q = r.mul(t, half);
    let two = r.constant_ef(Ef::from_u64(2));
    let three = r.constant_ef(Ef::from_u64(3));
    let q2 = r.mul(q, two);
    let a = r.minus(x, q2);
    let x2 = r.mul(x, two);
    let q3 = r.mul(q, three);
    let nx2 = r.neg(x2);
    let b = r.sum(&[one, nx2, q3]);
    [a, b, q]
}

fn term(r: &mut Rec, coins: &[u32], point: u32) -> u32 {
    let mut x = point;
    let mut w = r.constant_ef(Ef::ONE);
    let one = w;
    for &v in coins {
        // interpolate(1, x, v) = 1 + v (x - 1)
        let xm = r.minus(x, one);
        let t = r.mul(v, xm);
        let f = r.sum(&[one, t]);
        w = r.mul(w, f);
        x = r.mul(x, x);
    }
    w
}

fn functional(r: &mut Rec, point: &[u32], eta: u32, coins: &[u32]) -> u32 {
    let one = r.constant_ef(Ef::ONE);
    let (rows, cols) = coins.split_at(point.len());
    let (mut equal, mut carry) = (one, one);
    let mut shifted = r.constant_ef(Ef::ZERO);
    for (&y, &x) in point.iter().zip(rows) {
        let ny = r.minus(one, y);
        let nx = r.minus(one, x);
        let a = r.mul(ny, nx);
        let b = r.mul(y, x);
        let same = r.sum(&[a, b]);
        let s1 = r.mul(shifted, same);
        let c1 = r.mul(carry, ny);
        let c2 = r.mul(c1, x);
        shifted = r.sum(&[s1, c2]);
        let ynx = r.mul(y, nx);
        carry = r.mul(carry, ynx);
        equal = r.mul(equal, same);
    }
    // `sum_i eq(cols, i) eta^i` over the column bits is a product; the read
    // columns below `RVM_NEXT = 16 + 4` are two sub-cubes.
    assert_eq!((RVM_COLS, RVM_NEXT, cols.len()), (64, 20, 6));
    let mut e = eta;
    let mut factors = Vec::new();
    let mut bits = Vec::new();
    for &c in cols {
        let nc = r.minus(one, c);
        let t = r.mul(c, e);
        factors.push(r.sum(&[nc, t]));
        bits.push((nc, t));
        e = r.mul(e, e);
    }
    let low2 = r.mul(factors[0], factors[1]);
    let mid = r.mul(factors[2], factors[3]);
    let high = r.mul(factors[4], factors[5]);
    let low4 = r.mul(low2, mid);
    let h = r.mul(low4, high);
    let first = r.mul(equal, h);
    let zeros = r.mul(bits[2].0, bits[3].0);
    let a = r.mul(bits[4].0, mid);
    let b = r.mul(bits[4].1, zeros);
    let ab = r.sum(&[a, b]);
    let hn = r.mul(low2, ab);
    let hn = r.mul(hn, bits[5].0);
    let s = r.mul(shifted, e);
    let second = r.mul(s, hn);
    r.sum(&[first, second])
}

/// The tail of [`crate::native::replay`], with the public sum and the
/// constraint polynomial given.
pub(crate) fn replay(r: &mut Rec, v: &Values, sum: u32, air: u32, value: Option<u32>) -> Replay {
    let p = &v.index;
    let f = |x: Ef| v.field(x);
    let key = Key::CORE_SHRINK;
    let mut statement = [0; 8 + PUBLIC_WORDS];
    let lift = |x: [Fp; 4]| x.map(Ef::from_base);
    let consts: Vec<Ef> = lift(key.description().unwrap_or([Fp::ZERO; 4]))
        .into_iter()
        .chain(lift(key.program))
        .collect();
    for (i, c) in consts.into_iter().enumerate() {
        statement[i] = r.constant_ef(c);
    }
    statement[8..].copy_from_slice(&v.words);
    let one = r.constant_ef(Ef::ONE);
    let mut zc = [[0; ZC_DEGREE]; ZC];
    for (row, &x) in zc.iter_mut().zip(&p.point) {
        let mut power = one;
        for c in row {
            power = r.mul(power, f(x));
            *c = power;
        }
    }
    let mut suffix = [one; N + 1];
    for i in (0..N).rev() {
        let a = fold(r, f(p.coins[i]))[0];
        suffix[i] = r.mul(suffix[i + 1], a);
    }
    let mut sc = [[0; 2]; N];
    for (i, c) in sc.iter_mut().enumerate() {
        let [_, b, e] = fold(r, f(p.coins[i]));
        *c = [r.mul(b, suffix[i + 1]), r.mul(e, suffix[i + 1])];
    }
    // The value of the main openings, unless it is an input.
    let value = value.unwrap_or_else(|| {
        let main: Vec<u32> = p.main.iter().map(|&x| f(x)).collect();
        r.horner(&main, f(p.eta))
    });
    let vb = r.mul(value, f(p.beta));
    let start = r.sum(&[vb, v.first]);
    let zero_node = r.constant_ef(Ef::ZERO);
    let mut answers = [[zero_node; Q[0]]; 2];
    let mut power = f(p.gamma0);
    let ood = r.mul(power, suffix[5]);
    let coins: Vec<u32> = p.coins.iter().map(|&x| f(x)).collect();
    let tw = term(r, &coins[5..], f(p.ood));
    let ood_term = r.mul(power, tw);
    let mut terms0 = [0; Q[0]];
    for (t, a) in terms0.iter_mut().zip(&mut answers[0]) {
        power = r.mul(power, f(p.gamma0));
        *a = r.mul(power, suffix[5]);
        *t = r.mul(power, f(p.v));
    }
    let mut power = one;
    let mut terms1 = [0; Q[1]];
    for (t, a) in terms1.iter_mut().zip(&mut answers[1]) {
        power = r.mul(power, f(p.gamma1));
        *a = r.mul(power, suffix[10]);
        *t = r.mul(power, f(p.v));
    }
    let mut zero = one;
    for &c in &coins {
        let nc = r.minus(one, c);
        zero = r.mul(zero, nc);
    }
    let point: Vec<u32> = p.point.iter().map(|&x| f(x)).collect();
    let projection = functional(r, &point, f(p.eta), &coins);
    let bp = r.mul(f(p.beta), projection);
    let inner = r.sum(&[zero, bp, ood_term]);
    let vi = r.mul(f(p.v), inner);
    let ss = r.mul(suffix[0], start);
    let terminal = r.minus(ss, vi);
    let leaf = r.pow(f(p.alpha), CHIP_CONSTRAINTS as u64);
    Replay {
        value,
        sum,
        leaf,
        zc,
        air,
        sc,
        ood,
        answers,
        terms0,
        terms1,
        terminal,
    }
}

/// The two values whose being one rejects the out-of-domain point
/// (`admissible` in [`crate::native`]): `ood^(2^(N-5)) - 1` and
/// `ood^(2^DOMAIN[1]) - g^(2^DOMAIN[1])`, which must not be zero.
pub(crate) fn admissible(r: &mut Rec, v: &Values) -> [u32; 2] {
    let ood = v.field(v.index.ood);
    let one = r.constant_ef(Ef::ONE);
    let shift = r.constant_ef(Ef::BASE_GENERATOR.pow(1 << DOMAIN[1]));
    let mut x = ood;
    let mut out = [0; 2];
    for k in 1..=DOMAIN[1] as usize {
        x = r.mul(x, x);
        if k == N - 5 {
            out[0] = r.minus(x, one);
        }
    }
    out[1] = r.minus(x, shift);
    out
}

/// A claim pattern with a recorded ratio.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Pat {
    Unit(usize),
    Triple(usize),
    Powers { start: usize, len: usize, base: u32 },
}

pub(crate) trait RSink {
    /// The row term `coef` of the open claim.
    fn term(&mut self, r: &mut Rec, row: usize, pattern: Pat, coef: u32);
    /// The row terms `coef rows[i].1` at `rows[i].0`, which numbers as one.
    fn rows(&mut self, r: &mut Rec, rows: &[(usize, u32)], pattern: Pat, coef: u32);
    /// Close the claim of weight `w = delta^e`, of value
    /// `sum_i delta^i values[i].1` over the offsets `i = values[i].0`.
    fn close(&mut self, r: &mut Rec, w: u32, e: u64, values: &[(u64, u32)]);
}

/// The claimed values with the exponents of their weights.
pub(crate) struct Sum(pub Vec<(u64, u32)>);
impl RSink for Sum {
    fn term(&mut self, _: &mut Rec, _: usize, _: Pat, _: u32) {}
    fn rows(&mut self, _: &mut Rec, _: &[(usize, u32)], _: Pat, _: u32) {}
    fn close(&mut self, _: &mut Rec, _: u32, e: u64, values: &[(u64, u32)]) {
        self.0.extend(values.iter().map(|&(i, v)| (e + i, v)));
    }
}
impl Sum {
    /// `sum_e d^e v_e` by Horner's rule over the gaps between exponents.
    fn total(mut self, r: &mut Rec, d: u32) -> u32 {
        self.0.retain(|&(_, v)| r.constant_of(v) != Some(Ef::ZERO));
        self.0.sort_by_key(|&(e, _)| core::cmp::Reverse(e));
        let mut acc = r.constant_ef(Ef::ZERO);
        let mut at = 0;
        for (e, v) in self.0 {
            let gap = if at == 0 { 0 } else { at - e };
            let g = r.pow(d, gap);
            let p = r.mul(acc, g);
            acc = r.sum(&[p, v]);
            at = e;
        }
        let g = r.pow(d, at);
        r.mul(acc, g)
    }
}

/// High half, pattern, `hi` index and whether the terms are negated.
type Key4 = (usize, Pat, usize, bool);

/// The row terms against the final polynomial (`Folded` in the verifier),
/// with `eq(row) = lo[row % 64] hi[(row / 64) % 32]` on the low eleven bits
/// of the row. A claim sums its `coef lo` for each high half, pattern,
/// `hi` index and sign, then adds these sums times its weight to the running
/// sums, so that only the latter stay live and a sign costs nothing; the
/// pattern sums and the `hi` table are made at the end.
pub(crate) struct Folded {
    pub lo: Vec<u32>,
    coins: Vec<u32>,
    pub poly: Vec<u32>,
    pub terms: Vec<u32>,
    sums: Vec<(Key4, u32)>,
    open: Vec<(Key4, u32)>,
    one: u32,
}

fn eq_fill(r: &mut Rec, coins: &[u32]) -> Vec<u32> {
    let one = r.constant_ef(Ef::ONE);
    let zero = r.constant_ef(Ef::ZERO);
    let mut out = vec![zero; 1 << coins.len()];
    out[0] = one;
    let mut size = 1;
    for &x in coins {
        let omx = r.minus(one, x);
        for i in 0..size {
            out[i + size] = r.mul(out[i], x);
            out[i] = r.mul(out[i], omx);
        }
        size *= 2;
    }
    out
}

fn bit(r: &mut Rec, x: u32, b: usize) -> u32 {
    if b == 1 {
        x
    } else {
        let one = r.constant_ef(Ef::ONE);
        r.minus(one, x)
    }
}

/// `sum_y eq(point, y) eq(coins, y + k)` over the rows of each high block.
fn kernel_at(r: &mut Rec, point: &[u32], coins: &[u32], k: usize) -> [u32; 2] {
    let one = r.constant_ef(Ef::ONE);
    let zero = r.constant_ef(Ef::ZERO);
    let mut d = [one, zero];
    for b in 0..COINS {
        // The products `v p(y) q(s)` by carry in and out, with the factors
        // of each pair of carries summed first.
        let kb = k >> b & 1;
        let mut next = [vec![], vec![]];
        for (carry, &v) in d.iter().enumerate() {
            let mut out = [vec![], vec![]];
            for y in 0..2 {
                let s = y + kb + carry;
                let p = bit(r, point[b], y);
                let q = bit(r, coins[b], s & 1);
                out[s >> 1].push(r.mul(p, q));
            }
            for (next, out) in next.iter_mut().zip(&out) {
                let f = r.sum(out);
                next.push(r.mul(v, f));
            }
        }
        d = [r.sum(&next[0]), r.sum(&next[1])];
    }
    let h0 = bit(r, point[COINS], 0);
    let h1 = bit(r, point[COINS], 1);
    let a = r.mul(h0, d[0]);
    let b1 = r.mul(h1, d[0]);
    let b2 = r.mul(h0, d[1]);
    [a, r.sum(&[b1, b2])]
}

impl Folded {
    /// The sink, with the opening rows if `openings`: `sum_c delta^c` times
    /// the kernel of each opening against the final polynomial.
    pub(crate) fn new(
        r: &mut Rec,
        coins: &[u32],
        poly: &[u32],
        point: &[u32],
        delta: u32,
        openings: bool,
    ) -> Self {
        let lo = eq_fill(r, &coins[..K0]);
        let one = r.constant_ef(Ef::ONE);
        let mut terms = Vec::new();
        if openings {
            // `sum_c delta^c (poly[2c] k_0 + poly[2c+1] k_1)` over each run
            // of openings at one offset, by Horner's rule.
            let k = [0, 1, 3].map(|k| kernel_at(r, point, coins, k));
            let runs: [(Vec<usize>, [u32; 2]); 3] = [
                ((0..COLS).collect(), k[0]),
                (NEXT.to_vec(), k[1]),
                (SHIFT.to_vec(), k[2]),
            ];
            let mut start = 0;
            for (cols, kernel) in runs {
                let weight = r.pow(delta, start);
                start += cols.len() as u64;
                for (half, &k) in kernel.iter().enumerate() {
                    let values: Vec<u32> = cols.iter().map(|&c| poly[half + 2 * c]).collect();
                    let v = r.horner(&values, delta);
                    let v = r.mul(v, k);
                    terms.push(r.mul(v, weight));
                }
            }
        }
        Self {
            lo,
            coins: coins.to_vec(),
            poly: poly.to_vec(),
            terms,
            sums: Vec::new(),
            open: Vec::new(),
            one,
        }
    }

    /// The pattern sum of the high half `hi`.
    fn pattern(&self, r: &mut Rec, hi: usize, pattern: Pat) -> u32 {
        let mut parts = Vec::new();
        let u = r.constant_ef(U);
        let u2 = r.constant_ef(U * U);
        let mut each = |r: &mut Rec, col: usize, w: u32| {
            let t = r.mul(w, self.poly[hi + 2 * col]);
            parts.push(t);
        };
        match pattern {
            Pat::Unit(c) => each(r, c, self.one),
            Pat::Triple(c) => {
                each(r, c, self.one);
                each(r, c + 1, u);
                each(r, c + 2, u2);
            }
            Pat::Powers { start, len, base } => {
                let mut w = self.one;
                for c in start..start + len {
                    each(r, c, w);
                    w = r.mul(w, base);
                }
            }
        }
        r.sum(&parts)
    }

    /// The total: the opening terms and, for each pattern, its sum times
    /// the running sums weighted by the `hi` table.
    pub(crate) fn total(mut self, r: &mut Rec) -> u32 {
        let hi = eq_fill(r, &self.coins[K0..]);
        let sums = core::mem::take(&mut self.sums);
        let mut keys: Vec<(usize, Pat)> = Vec::new();
        for &((h, pat, ..), _) in &sums {
            if !keys.contains(&(h, pat)) {
                keys.push((h, pat));
            }
        }
        for (h, pat) in keys {
            let [plus, minus] = [false, true].map(|sign| {
                let mut inner = r.constant_ef(Ef::ZERO);
                for &((h2, pat2, j, sign2), acc) in &sums {
                    if (h2, pat2, sign2) == (h, pat, sign) {
                        let t = r.mul(hi[j], acc);
                        inner = r.sum(&[inner, t]);
                    }
                }
                inner
            });
            let inner = r.minus(plus, minus);
            let s = self.pattern(r, h, pat);
            self.terms.push(r.mul(s, inner));
        }
        r.sum(&self.terms)
    }
}

fn accumulate(r: &mut Rec, sums: &mut Vec<(Key4, u32)>, key: Key4, t: u32) {
    match sums.iter_mut().find(|(k, _)| *k == key) {
        Some((_, acc)) => *acc = r.sum(&[*acc, t]),
        None => sums.push((key, t)),
    }
}

impl RSink for Folded {
    fn term(&mut self, r: &mut Rec, row: usize, pattern: Pat, coef: u32) {
        let i = row % BLOCK;
        let (coef, sign) = match r.negated(coef) {
            Some(c) => (c, true),
            None if r.constant_of(coef) == Some(-Ef::ONE) => (self.one, true),
            None => (coef, false),
        };
        let t = r.mul(coef, self.lo[i % 64]);
        accumulate(
            r,
            &mut self.open,
            (row / BLOCK, pattern, (i / 64) % 32, sign),
            t,
        );
    }
    fn rows(&mut self, r: &mut Rec, rows: &[(usize, u32)], pattern: Pat, coef: u32) {
        let mut sums = Vec::new();
        for &(row, c) in rows {
            let i = row % BLOCK;
            let t = r.mul(c, self.lo[i % 64]);
            accumulate(
                r,
                &mut sums,
                (row / BLOCK, pattern, (i / 64) % 32, false),
                t,
            );
        }
        for (key, t) in sums {
            let t = r.mul(coef, t);
            accumulate(r, &mut self.open, key, t);
        }
    }
    fn close(&mut self, r: &mut Rec, w: u32, _: u64, _: &[(u64, u32)]) {
        for (key, t) in core::mem::take(&mut self.open) {
            let t = r.mul(w, t);
            accumulate(r, &mut self.sums, key, t);
        }
    }
}

/// The walk of the claims: the weight `w = delta^e` of the current claim,
/// and the row terms (numbered in order) that go to the sink. At the first
/// term of the window the weight is computed afresh, so that the chain
/// before it is not needed.
struct Gen<'a, S> {
    r: &'a mut Rec,
    sink: &'a mut S,
    w: u32,
    d: u32,
    e: u64,
    index: usize,
    window: core::ops::Range<usize>,
}

impl<S: RSink> Gen<'_, S> {
    /// Whether the next term is in the window.
    fn enter(&mut self) -> bool {
        let i = self.index;
        self.index += 1;
        if i == self.window.start {
            self.w = self.r.pow(self.d, self.e);
        }
        self.window.contains(&i)
    }
    fn term(&mut self, row: usize, pattern: Pat, coef: u32) {
        if self.enter() {
            self.sink.term(self.r, row, pattern, coef);
        }
    }
    fn rows(&mut self, rows: &[(usize, u32)], pattern: Pat, coef: u32) {
        if self.enter() {
            self.sink.rows(self.r, rows, pattern, coef);
        }
    }
    /// Advance the weight by `delta^k` to the next claim.
    fn advance(&mut self, k: u64) {
        self.e += k;
        let dk = self.r.pow(self.d, k);
        self.w = self.r.mul(self.w, dk);
    }
    fn close(&mut self, value: u32) {
        self.sink.close(self.r, self.w, self.e, &[(0, value)]);
        self.advance(1);
    }
    fn one(&mut self) -> u32 {
        self.r.constant_ef(Ef::ONE)
    }
    /// Claim `len` lanes with the values `values` at their offsets.
    fn lanes(&mut self, row: usize, start: usize, len: usize, values: &[(u64, u32)]) {
        let d = self.d;
        let one = self.one();
        self.term(
            row,
            Pat::Powers {
                start,
                len,
                base: d,
            },
            one,
        );
        self.sink.close(self.r, self.w, self.e, values);
        self.advance(len as u64);
    }
    fn constants(&mut self, row: usize, start: usize, values: &[Fp]) {
        let v: Vec<(u64, u32)> = (0..)
            .zip(values)
            .map(|(i, &x)| (i, self.r.constant_ef(Ef::from_base(x))))
            .collect();
        self.lanes(row, start, values.len(), &v);
    }
    fn copy(&mut self, len: usize, a: (usize, usize), b: (usize, usize)) {
        let base = self.d;
        let one = self.one();
        let minus = self.r.constant_ef(-Ef::ONE);
        for ((row, start), sign) in [(a, one), (b, minus)] {
            self.term(row, Pat::Powers { start, len, base }, sign);
        }
        self.skip(len);
    }
    fn skip(&mut self, len: usize) {
        self.sink.close(self.r, self.w, self.e, &[]);
        self.advance(len as u64);
    }
}

/// An event of the transcript walk with its lanes as tags.
enum Event {
    Block(usize, [Fp; RATE], [bool; RATE]),
    Draw(usize, usize, [Fp; 3]),
}

struct Events(Vec<Event>);
impl Visit for Events {
    fn block(&mut self, b: usize, lanes: &[Lane; RATE]) {
        let mut v = [Fp::ZERO; RATE];
        let mut known = [false; RATE];
        for (l, lane) in lanes.iter().enumerate() {
            if let Lane::Known(x) = lane {
                v[l] = *x;
                known[l] = true;
            }
        }
        self.0.push(Event::Block(b, v, known));
    }
    fn draw(&mut self, b: usize, t: usize, d: Draw) {
        if let Draw::Public(x) = d {
            self.0.push(Event::Draw(b, t, x.0));
        }
    }
}

/// The source of a known lane: limb `l` of input node `n`, or a constant.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Source {
    Limb(u32, u8),
    Const(Fp),
}

/// Walk the transcript with tagged values, twice, and return the source of
/// every known lane of every event.
fn lanes(r: &mut Rec, v: &Values, value: u32) -> Vec<(Event, Vec<Source>)> {
    let run = |seed: u64| -> (Vec<Event>, HashMap<u64, Source>) {
        let mut tags = HashMap::new();
        let mut next = seed;
        let mut tag = |src: Source, tags: &mut HashMap<u64, Source>| -> Fp {
            next = next
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            let t = (next >> 1) % 0xffff_ffff_0000_0001;
            tags.insert(t, src);
            Fp::from_u64(t)
        };
        let mut p = Publics::default();
        let mut k = 0;
        p.visit(|x| {
            let node = v.fields[k];
            *x = Ef([0u8, 1, 2].map(|l| tag(Source::Limb(node, l), &mut tags)));
            k += 1;
        });
        for i in 0..8 {
            p.roots[i / 4][i % 4] = tag(Source::Limb(v.roots[i], 0), &mut tags);
        }
        p.first = tag(Source::Limb(v.first, 0), &mut tags);
        let key = Key::CORE_SHRINK;
        let mut statement = [Ef::ZERO; 8 + PUBLIC_WORDS];
        let lift = |x: [Fp; 4]| x.map(Ef::from_base);
        statement[..4].copy_from_slice(&lift(key.description().unwrap_or([Fp::ZERO; 4])));
        statement[4..8].copy_from_slice(&lift(key.program));
        for i in 0..PUBLIC_WORDS {
            statement[8 + i] = Ef::from_base(tag(Source::Limb(v.words[i], 0), &mut tags));
        }
        let value_ef = Ef([0u8, 1, 2].map(|l| tag(Source::Limb(value, l), &mut tags)));
        let mut e = Events(Vec::new());
        walk(&statement, value_ef, &p, &mut e);
        (e.0, tags)
    };
    let (a, ta) = run(1);
    let (b, tb) = run(2);
    let source =
        |x: Fp, tags: &HashMap<u64, Source>| *tags.get(&x.as_u64()).unwrap_or(&Source::Const(x));
    let mut out = Vec::new();
    assert_eq!(a.len(), b.len());
    for (ea, eb) in a.into_iter().zip(b) {
        let srcs: Vec<Source> = match (&ea, &eb) {
            (Event::Block(_, va, ka), Event::Block(_, vb, kb)) => {
                assert_eq!(ka, kb);
                va.iter()
                    .zip(vb)
                    .map(|(&x, &y)| {
                        let (sx, sy) = (source(x, &ta), source(y, &tb));
                        assert_eq!(
                            sx, sy,
                            "a lane depends on the tags other than through one input"
                        );
                        sx
                    })
                    .collect()
            }
            (Event::Draw(_, _, va), Event::Draw(_, _, vb)) => va
                .iter()
                .zip(vb)
                .map(|(&x, &y)| {
                    let (sx, sy) = (source(x, &ta), source(y, &tb));
                    assert_eq!(sx, sy);
                    sx
                })
                .collect(),
            _ => unreachable!("the walks differ"),
        };
        out.push((ea, srcs));
    }
    let _ = r;
    out
}

fn node_of(r: &mut Rec, v: &Values, s: Source) -> u32 {
    match s {
        // Base inputs carry their value in limb 0.
        Source::Limb(n, 0) if v.roots.contains(&n) || v.first == n || v.words.contains(&n) => n,
        Source::Limb(n, l) => r.limb(n, l),
        Source::Const(x) => r.constant_ef(Ef::from_base(x)),
    }
}

/// The values of consecutive lanes with their offsets: the three limbs of
/// one value are taken together, as `x_0 + x_1 delta + x_2 delta^2`, where
/// that combination is an input.
fn lane_values(r: &mut Rec, v: &Values, srcs: &[Source]) -> Vec<(u64, u32)> {
    let mut out = Vec::new();
    let mut l = 0;
    while l < srcs.len() {
        if let Source::Limb(n, 0) = srcs[l]
            && srcs[l..].starts_with(&[0, 1, 2].map(|q| Source::Limb(n, q)))
            && let Some(&c) = v.combined.get(&n)
        {
            out.push((l as u64, c));
            l += 3;
        } else {
            out.push((l as u64, node_of(r, v, srcs[l])));
            l += 1;
        }
    }
    out
}

const fn coin(layer: usize, j: usize) -> (usize, usize) {
    (3 * round(layer, j) + 2, OUT)
}

const fn after(layer: usize, t: usize) -> (usize, usize) {
    (3 * (nodes(layer) + 1) + 2, OUT + 3 * t)
}

fn lookup<S: RSink>(g: &mut Gen<'_, S>, v: &Values, sum: u32) {
    for layer in 0..=LAYERS {
        let row = layer_row(layer);
        for half in 0..2 {
            let rate = 3 * (nodes(layer) + half);
            g.copy(12, (row, NODES + 12 * half), (rate, 0));
        }
        g.copy(9, (row, NEXT_COINS), after(layer, 0));
        if layer == 0 {
            g.constants(row, CLAIM_IN, &[Fp::ZERO; 3]);
            let srcs = [0, 1, 2].map(|l| Source::Limb(sum, l));
            let values = lane_values(g.r, v, &srcs);
            g.lanes(row, LAMBDA, 3, &values);
        } else {
            g.copy(3, (row, CLAIM_IN), (3 * nodes(layer) - 1, CLAIM));
            g.copy(3, (row, LAMBDA), after(layer - 1, 2));
        }
        if layer < LAYERS {
            let (next, _) = after(layer, 0);
            g.copy(3, (row, CLAIM_OUT), (next, CLAIM));
        }
        for j in 0..2 * layer {
            let from = if j < 2 {
                after(layer - 1, j)
            } else {
                coin(layer - 1, j - 2)
            };
            g.copy(3, (3 * round(layer, j) - 1, RHO), from);
        }
    }
    for j in 0..ZC {
        for half in 0..2 {
            let row = 3 * (ZEROCHECK + 2 * j + half) - 1;
            g.copy(3, (row, RHO), coin(LAYERS, TERM_LOG - 2 + j));
        }
    }
}

fn eq_weights(r: &mut Rec, point: &[u32], i: usize) -> u32 {
    let mut acc = r.constant_ef(Ef::ONE);
    for (b, &x) in point.iter().enumerate() {
        let f = bit(r, x, i >> b & 1);
        acc = r.mul(acc, f);
    }
    acc
}

/// [`crate::claims::emit`] on the recorded values.
#[expect(clippy::too_many_lines, reason = "one fixed claim order")]
/// The claims from the weight `delta^e0` on, with the row terms numbered
/// in `window`; returns the number of row terms.
pub(crate) fn emit<S: RSink>(
    r: &mut Rec,
    v: &Values,
    replay: &Replay,
    e0: u64,
    d: u32,
    sink: &mut S,
    window: core::ops::Range<usize>,
) -> usize {
    let pos = Positions::new();
    let events = lanes(r, v, replay.value);
    let p = &v.index;
    let f = |x: Ef| v.field(x);
    let w = r.pow(d, e0);
    let mut g = Gen {
        r,
        sink,
        w,
        d,
        e: e0,
        index: 0,
        window,
    };
    for (event, srcs) in events {
        match event {
            Event::Block(b, _, known) => {
                let mut l = 0;
                while l < RATE {
                    if !known[l] {
                        l += 1;
                        continue;
                    }
                    let start = l;
                    while l < RATE && known[l] {
                        l += 1;
                    }
                    let values = lane_values(g.r, v, &srcs[start..l]);
                    g.lanes(3 * b, start, l - start, &values);
                }
            }
            Event::Draw(b, t, _) => {
                let values = lane_values(g.r, v, &srcs);
                g.lanes(3 * b + 2, OUT + 3 * t, 3, &values);
            }
        }
    }
    g.constants(0, 12, &[TRANSCRIPT_TAG, Fp::ZERO, Fp::ZERO, Fp::ZERO]);
    let first = Tree::Zero.chain(0);
    g.constants(3 * first, 12, &LEAF_CAP);
    let start = [
        (A, Fp::from_u64(LEAF_BLOCKS[0] as u64 - 1)),
        (B, Fp::from_u64(LEVELS[0] as u64)),
        (ACC, Fp::PRIMITIVE_ROOT),
        (POW, omega(0)),
    ];
    for (c, x) in start {
        g.constants(3 * first + 2, c, &[x]);
    }
    for c in [FA, FB] {
        g.constants(3 * NP - 1, c, &[Fp::ZERO]);
    }
    let point: Vec<u32> = p.coins[10..N].iter().map(|&x| f(x)).collect();
    // eq(point, i) for i < FINAL: the low two bits of `i` select the
    // pattern, the others the row.
    let bits = FINAL.trailing_zeros() as usize;
    let table = eq_fill(g.r, &point[2..bits]);
    let high = eq_weights(g.r, &point[bits..], 0);
    let low: Vec<u32> = eq_fill(g.r, &point[..2])
        .into_iter()
        .map(|x| g.r.mul(x, high))
        .collect();
    let rows: Vec<(usize, u32)> = (0..).map(|q| 3 * (pos.closing + q)).zip(table).collect();
    for (t, &e) in low.iter().enumerate() {
        g.rows(&rows, Pat::Triple(3 * t), e);
    }
    g.close(f(p.v));
    lookup(&mut g, v, replay.sum);
    g.term(layer_row(LAYERS), Pat::Triple(CLAIM_OUT), replay.leaf);
    let minus = g.r.constant_ef(-Ef::ONE);
    let one = g.r.constant_ef(Ef::ONE);
    for blk in 0..2 * ZC {
        let row = 3 * (ZEROCHECK + blk) - 1;
        g.term(row, Pat::Triple(PRODUCT), minus);
    }
    let private = |(b, t): (usize, usize)| (3 * b, Pat::Triple(3 * t));
    for (at, coefs) in pos.zc.iter().zip(&replay.zc) {
        for (&at, &c) in at.iter().zip(coefs) {
            let (row, pattern) = private(at);
            g.term(row, pattern, c);
        }
    }
    g.close(replay.air);
    for (rr, coefs) in [&replay.terms0[..], &replay.terms1[..]]
        .into_iter()
        .enumerate()
    {
        for (j, &c) in coefs.iter().enumerate() {
            g.term(block(rr, j) + 2, Pat::Triple(TERM), c);
        }
    }
    for (at, coefs) in pos.sc.iter().zip(&replay.sc) {
        for (&at, &c) in at.iter().zip(coefs) {
            let (row, pattern) = private(at);
            let nc = g.r.neg(c);
            g.term(row, pattern, nc);
        }
    }
    let (row, pattern) = private(pos.ood);
    let nood = g.r.neg(replay.ood);
    g.term(row, pattern, nood);
    for ((at, coefs), &count) in pos.answers.iter().zip(&replay.answers).zip(&Q) {
        for (&at, &c) in at.iter().zip(coefs).take(count) {
            let (row, pattern) = private(at);
            let nc = g.r.neg(c);
            g.term(row, pattern, nc);
        }
    }
    g.close(replay.terminal);
    let four = g.r.constant_ef(Ef::from_u64(4));
    let zero = g.r.constant_ef(Ef::ZERO);
    let digits = |len: usize| Pat::Powers {
        start: DIGITS,
        len,
        base: four,
    };
    let powers = |start: usize, len: usize| Pat::Powers {
        start,
        len,
        base: d,
    };
    for rr in 0..2 {
        for j in 0..=Q[rr] {
            let fq = block(rr, j);
            let tq = fq + 2;
            if j == Q[rr] {
                let (b, t) = pos.work[rr];
                g.term(3 * b + 2, Pat::Unit(OUT + 3 * t), one);
                g.term(tq, digits(NDIGITS), minus);
                g.close(zero);
                g.term(tq, digits(WORK[rr] / 2), one);
                g.close(zero);
                continue;
            }
            let tree = Tree::ALL[rr];
            let fc = tree.chain(j);
            for h in 0..=rr {
                let (len, first_block) = if rr == 0 {
                    (WIDTH, 0)
                } else {
                    (3 * WIDTH / 2, 4 * h)
                };
                g.term(fq + h, powers(0, len), one);
                let mut weight = one;
                let d12 = g.r.pow(d, 12);
                for bb in 0..len.div_ceil(12) {
                    let lanes = (len - 12 * bb).min(12);
                    let nw = g.r.neg(weight);
                    g.term(3 * (fc + first_block + bb), powers(0, lanes), nw);
                    weight = g.r.mul(weight, d12);
                }
                g.skip(len);
            }
            if rr == 0 {
                g.constants(3 * (fc + LEAF_BLOCKS[0] - 1), 8, &[Fp::ZERO; 4]);
            }
            for h in 0..=rr {
                g.term(fq + h, Pat::Triple(VALUE), one);
            }
            let (row, pattern) = private(pos.answers[rr][j]);
            g.term(row, pattern, minus);
            g.close(zero);
            for h in 0..=rr {
                g.term(fq + h, Pat::Unit(XC), one);
                g.term(tq, Pat::Unit(XQ), minus);
                g.close(zero);
            }
            g.term(tq, Pat::Unit(XQ), one);
            g.term(3 * (fc + tree.len() - 1) + 2, Pat::Unit(ACC), minus);
            g.close(zero);
            let (b, t) = pos.index[rr][j];
            g.term(3 * b + 2, Pat::Unit(OUT + 3 * t), one);
            g.term(tq, digits(NDIGITS), minus);
            g.close(zero);
            g.term(3 * fc + 2, Pat::Unit(REM), one);
            g.term(tq, digits(LEVELS[rr]), minus);
            g.close(zero);
        }
    }
    g.index
}

/// Record the value the BEEP opening must prove: the openings and the
/// claimed values, both weighted by powers of `delta`; and the two
/// admissibility values.
pub(crate) fn record_value(
    p: &Publics,
    words: &[Fp; PUBLIC_WORDS],
    opens: &[Ef],
    delta: Ef,
    sum: Ef,
    air: Ef,
) -> (Rec, [u32; 3]) {
    let mut r = Rec::default();
    let mut v = inputs(&mut r, p, words);
    let d = r.input("delta".into(), delta);
    let s = r.input("rsum".into(), sum);
    let a = r.input("rair".into(), air);
    let o: Vec<u32> = opens
        .iter()
        .enumerate()
        .map(|(i, &x)| r.input(format!("opens {i}"), x))
        .collect();
    // The combinations of the publics and of the public sum, and the value
    // of the main openings, which the loader of the module computes.
    let combine = |x: Ef| {
        let [a, b, c] = x.0.map(Ef::from_base);
        a + delta * (b + delta * c)
    };
    let mut plain = *p;
    let mut values = Vec::new();
    plain.visit(|x| values.push(*x));
    for (k, x) in values.into_iter().enumerate() {
        let c = r.input(format!("combined {k}"), combine(x));
        v.combined.insert(v.fields[k], c);
    }
    let c = r.input("combinedsum".into(), combine(sum));
    v.combined.insert(s, c);
    let value = p
        .main
        .iter()
        .rev()
        .fold(Ef::ZERO, |acc, &x| acc * p.eta + x);
    let node = r.input("value".into(), value);
    let rep = replay(&mut r, &v, s, a, Some(node));
    let c = r.input("combinedvalue".into(), combine(value));
    v.combined.insert(rep.value, c);
    let mut sink = Sum((0..).zip(o.iter().copied()).collect());
    emit(
        &mut r,
        &v,
        &rep,
        OPENINGS as u64,
        d,
        &mut sink,
        0..usize::MAX,
    );
    let value = sink.total(&mut r, d);
    let [a0, a1] = admissible(&mut r, &v);
    (r, [value, a0, a1])
}

/// Record the part of the folded functional of the BEEP opening at its coins
/// and final polynomial from the row terms in `window`, with the opening
/// rows if the window starts at the first term; returns the number of row
/// terms.
#[expect(clippy::too_many_arguments, reason = "one value for each input")]
pub(crate) fn record_kernel(
    p: &Publics,
    words: &[Fp; PUBLIC_WORDS],
    delta: Ef,
    sum: Ef,
    air: Ef,
    coins: &[Ef],
    poly: &[Ef],
    point: &[Ef],
    window: core::ops::Range<usize>,
) -> (Rec, u32, usize) {
    let mut r = Rec::default();
    let v = inputs(&mut r, p, words);
    let d = r.input("delta".into(), delta);
    let s = r.input("rsum".into(), sum);
    let a = r.input("rair".into(), air);
    let c: Vec<u32> = coins
        .iter()
        .enumerate()
        .map(|(i, &x)| r.input(format!("bcoins {i}"), x))
        .collect();
    let f: Vec<u32> = poly
        .iter()
        .enumerate()
        .map(|(i, &x)| r.input(format!("poly {i}"), x))
        .collect();
    let z: Vec<u32> = point
        .iter()
        .enumerate()
        .map(|(i, &x)| r.input(format!("zpoint {i}"), x))
        .collect();
    let rep = replay(&mut r, &v, s, a, None);
    let mut sink = Folded::new(&mut r, &c, &f, &z, d, window.start == 0);
    let claims = emit(&mut r, &v, &rep, OPENINGS as u64, d, &mut sink, window);
    let total = sink.total(&mut r);
    (r, total, claims)
}
