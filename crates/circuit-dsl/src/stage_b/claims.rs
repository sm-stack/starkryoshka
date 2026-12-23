//! Linear claims on the committed table, generated in one fixed order.
//!
//! Claim `i` has weight `w0 * d^i` for the batching coin `d`. A block of
//! `m` copy claims uses consecutive powers through a [`Pattern::Powers`] term.
#![allow(
    clippy::many_single_char_names,
    clippy::needless_range_loop,
    reason = "protocol notation indexes lanes and coordinates"
)]
use super::{
    Publics,
    air::U,
    layout::{
        A, ACC, B, DIGITS, FA, FB, LEAF_CAP, NDIGITS, OUT, POW, REM, Shape, TERM, VALUE, WIDTH, XQ,
    },
    stage_a,
};
use starkryoshka_field::{Ef, Fp};
use starkryoshka_whir::WhirParams;

/// Fixed column weights of one row term.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pattern {
    /// One column.
    Unit(usize),
    /// Three columns in the `u` basis.
    Triple(usize),
    /// `sum_c base^c W[start + c]` for `c < len`.
    Powers {
        /// First column.
        start: usize,
        /// Number of columns.
        len: usize,
        /// Ratio.
        base: Ef,
    },
}
impl Pattern {
    /// Visit each column weight.
    pub fn each(self, mut f: impl FnMut(usize, Ef)) {
        match self {
            Self::Unit(c) => f(c, Ef::ONE),
            Self::Triple(c) => {
                f(c, Ef::ONE);
                f(c + 1, U);
                f(c + 2, U * U);
            }
            Self::Powers { start, len, base } => {
                let mut w = Ef::ONE;
                for c in start..start + len {
                    f(c, w);
                    w *= base;
                }
            }
        }
    }
}

/// Receiver of the batched functional.
pub trait Sink {
    /// Add `coef` times the pattern on `row`.
    fn term(&mut self, row: usize, pattern: Pattern, coef: Ef);
    /// Add a weighted claimed value.
    fn value(&mut self, v: Ef);
    /// Close one claim.
    fn end(&mut self) {}
}

struct Gen<'a, S> {
    sink: &'a mut S,
    w: Ef,
    d: Ef,
}
impl<S: Sink> Gen<'_, S> {
    fn term(&mut self, row: usize, pattern: Pattern, coef: Ef) {
        self.sink.term(row, pattern, self.w * coef);
    }
    fn close(&mut self, value: Ef) {
        self.sink.value(self.w * value);
        self.sink.end();
        self.w *= self.d;
    }
    fn pin(&mut self, row: usize, pattern: Pattern, value: Ef) {
        self.term(row, pattern, Ef::ONE);
        self.close(value);
    }
}

fn out(p: usize, t: usize) -> (usize, Pattern) {
    (3 * p + 2, Pattern::Triple(OUT + 3 * t))
}
fn input(p: usize, t: usize) -> (usize, Pattern) {
    (3 * p, Pattern::Triple(3 * t))
}

/// Stage A statement constants supplied by the trusted policy.
#[derive(Clone, Copy)]
pub struct Statement<'a> {
    /// Stage A schedule.
    pub params: WhirParams<'a>,
    /// Initial transcript capacity.
    pub capacity: [Fp; 4],
    /// Program key and output words.
    pub words: [Fp; 8],
}

/// Emit every claim with weights `w0 d^i`.
#[expect(clippy::too_many_lines, reason = "one fixed claim order")]
pub fn emit(shape: &Shape, st: &Statement, p: &Publics, w0: Ef, d: Ef, sink: &mut impl Sink) {
    let mut g = Gen { sink, w: w0, d };
    let s = shape;
    let one = |x: Fp| Ef::from_base(x);
    // Public block, initial capacity and roots. Lane zero is the WHIR point claim.
    for l in 1..8 {
        g.pin(0, Pattern::Unit(l), one(st.words[l]));
    }
    for l in 0..4 {
        g.pin(0, Pattern::Unit(12 + l), one(st.capacity[l]));
    }
    for (r, block) in [s.root0(), s.root1()].into_iter().enumerate() {
        for l in 0..4 {
            g.pin(3 * block, Pattern::Unit(l), one(p.roots[r][l]));
        }
    }
    // Public challenges.
    let mut draws = [(0, 0, Ef::ZERO); 64];
    let mut k = 0;
    let mut push = |(b, t): (usize, usize), v: Ef| {
        draws[k] = (b, t, v);
        k += 1;
    };
    push(s.gate_draw(0), p.gate);
    for j in 0..12 {
        push(s.gate_draw(1 + j), p.row[j]);
    }
    if s.zk {
        push((s.mask_sum(), 0), p.rho);
    }
    for j in 0..12 {
        push((s.message(j, 1), 0), p.z[j]);
    }
    if s.zk {
        push((s.terminal(1), 0), p.eta);
    }
    push((s.wire(), 0), p.wire[0]);
    push((s.wire(), 1), p.wire[1]);
    push((s.batching(), 1), p.beta);
    for i in 0..s.n {
        push((s.fold(i), 0), p.coins[i]);
    }
    push((s.root1(), 0), p.ood);
    for r in 0..2 {
        push((s.shift(r, s.shifts(r) - 1), 0), p.gamma[r]);
    }
    for &(b, t, v) in &draws[..k] {
        let (row, pattern) = out(b, t);
        g.pin(row, pattern, v);
    }
    for (i, &v) in p.values.iter().enumerate() {
        let (row, pattern) = input(s.terminal(i / 4), i % 4);
        g.pin(row, pattern, v);
    }
    // Boundaries of the chain region.
    let first = s.chain(0, 0);
    for l in 0..4 {
        g.pin(3 * first, Pattern::Unit(12 + l), one(LEAF_CAP[l]));
    }
    let start = [
        (A, Fp::from_u64(s.leaf[0] as u64 - 1)),
        (B, Fp::from_u64(s.levels as u64)),
        (ACC, Fp::PRIMITIVE_ROOT),
        (POW, s.omega(0)),
    ];
    for (c, v) in start {
        g.pin(3 * first + 2, Pattern::Unit(c), one(v));
    }
    for c in [FA, FB] {
        g.pin(3 * s.np - 1, Pattern::Unit(c), Ef::ZERO);
    }
    // Stage A zerocheck rounds against the public terminal.
    let mut after = Ef::ONE;
    for j in (0..12).rev() {
        let r = p.z[j];
        let mut rk = r;
        for m in 0..8 {
            let coef = if m == 0 {
                Ef::ONE - r.double()
            } else {
                rk *= r;
                rk - r
            };
            let (row, pattern) = input(s.message(j, m / 4), m % 4);
            g.term(row, pattern, after * coef);
        }
        after *= r;
    }
    if s.zk {
        let (row, pattern) = input(s.mask_sum(), 0);
        g.term(row, pattern, after * p.rho);
        let (row, pattern) = input(s.mask_eval(), 0);
        g.term(row, pattern, -p.rho);
    }
    g.close(stage_a::zerocheck(p));
    // Stage A WHIR sumcheck chain, mixes and terminal identity.
    let (linear, inner) = stage_a::whir(st.params, s, &st.words, p);
    let mut mu = Ef::ONE;
    let gammas = p.gamma;
    let mut tail = Ef::ZERO;
    for i in (0..s.n).rev() {
        let c = p.coins[i];
        let c2 = c.square();
        let (row, p0) = input(s.fold(i), 0);
        let h0 = Ef::ONE - c * Ef::from_u64(7) * Ef::HALF + c2 * Ef::from_u64(3) * Ef::HALF;
        g.term(row, p0, mu * h0);
        let (row, p2) = input(s.fold(i), 1);
        g.term(row, p2, mu * (c2 - c) * Ef::HALF);
        mu *= c.double() - c2;
        if i == 9 || i == 5 {
            let r = usize::from(i == 9);
            let gamma = gammas[r];
            let mut power = gamma;
            if r == 0 {
                let (row, pattern) = input(s.answer(), 0);
                g.term(row, pattern, mu * power);
                tail += power * p.v * stage_a::term(&p.coins[..s.n], 5, p.ood);
                power *= gamma;
            }
            for j in 0..s.q[r] {
                let (row, pattern) = input(s.shift(r, j / 4), j % 4);
                g.term(row, pattern, mu * power);
                let tq = s.fold_row(r, j) + 1;
                g.term(tq, Pattern::Triple(TERM), -(power * p.v));
                power *= gamma;
            }
        }
    }
    let b8 = p.beta.pow(8);
    if s.zk {
        let (row, pattern) = input(s.mask_sum(), 0);
        g.term(row, pattern, mu * b8);
        let (row, pattern) = input(s.mask_eval(), 0);
        g.term(row, pattern, mu * b8 * p.eta);
    }
    let mut known = linear * b8;
    let mut power = Ef::ONE;
    for &v in &p.values {
        known += power * v;
        power *= p.beta;
    }
    g.close(p.v * inner + tail - mu * known);
    // Final polynomial against its multilinear evaluation.
    let point = &p.coins[9..s.n];
    for i in 0..1 << s.final_log() {
        let e: Ef = point
            .iter()
            .enumerate()
            .map(|(b, &x)| if i >> b & 1 == 1 { x } else { Ef::ONE - x })
            .product();
        let (row, pattern) = input(s.final_block(i / 4), i % 4);
        g.term(row, pattern, e);
    }
    g.close(p.v);
    // Queries: leaf copies, answers, coset points and index lanes.
    let lanes_of = |r: usize| WIDTH[r] * if r == 0 { 1 } else { 3 };
    let digits = |len: usize| Pattern::Powers {
        start: DIGITS,
        len,
        base: Ef::from_u64(4),
    };
    for r in 0..2 {
        let lanes = lanes_of(r);
        let skip = d.pow(lanes as u64);
        for j in 0..=s.q[r] {
            let fq = s.fold_row(r, j);
            let tq = fq + 1;
            if j == s.q[r] {
                g.term(3 * s.nonce(r) + 2, Pattern::Unit(OUT), Ef::ONE);
                g.term(tq, digits(NDIGITS), -Ef::ONE);
                g.close(Ef::ZERO);
                g.pin(tq, digits(s.work[r] / 2), Ef::ZERO);
                continue;
            }
            let f = s.chain(r, j);
            g.term(
                fq,
                Pattern::Powers {
                    start: 0,
                    len: lanes,
                    base: d,
                },
                Ef::ONE,
            );
            let mut block_weight = Ef::ONE;
            for b in 0..s.leaf[r] {
                let len = (lanes - 12 * b).min(12);
                g.term(
                    3 * (f + b),
                    Pattern::Powers {
                        start: 0,
                        len,
                        base: d,
                    },
                    -block_weight,
                );
                block_weight *= d.pow(12);
            }
            g.sink.value(Ef::ZERO);
            g.sink.end();
            g.w *= skip;
            let (row, pattern) = input(s.shift(r, j / 4), j % 4);
            g.term(fq, Pattern::Triple(VALUE), Ef::ONE);
            g.term(row, pattern, -Ef::ONE);
            g.close(Ef::ZERO);
            g.term(tq, Pattern::Unit(XQ), Ef::ONE);
            g.term(
                3 * (f + s.chain_len(r) - 1) + 2,
                Pattern::Unit(ACC),
                -Ef::ONE,
            );
            g.close(Ef::ZERO);
            let (b, t) = s.index(r, j);
            g.term(3 * b + 2, Pattern::Unit(OUT + 3 * t), Ef::ONE);
            g.term(tq, digits(NDIGITS), -Ef::ONE);
            g.close(Ef::ZERO);
            g.term(3 * f + 2, Pattern::Unit(REM), Ef::ONE);
            g.term(tq, digits(s.levels), -Ef::ONE);
            g.close(Ef::ZERO);
        }
    }
}
