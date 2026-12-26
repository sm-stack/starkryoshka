//! Linear claims on the committed table, generated in one fixed order.
//!
//! Claim `i` has weight `w0 * d^e_i` for the batching coin `d`, with
//! distinct exponents. A claim on `m` consecutive lanes uses `m` consecutive
//! powers through a [`Pattern::Powers`] term.
//!
//! Unlike the frozen Stage B, every rate lane of the transcript is claimed:
//! public values, statement words and padding are pinned, and the private
//! prover values are bound by the lookup constraints, the zerocheck claim,
//! the answer copies and the terminal claim. Only the nonces and the final polynomial are otherwise
//! free, and the final polynomial is bound by its multilinear value. The
//! padding of the last round-zero leaf block is claimed as well.
#![allow(
    clippy::many_single_char_names,
    reason = "protocol notation: publics, coin, generator"
)]
use crate::{
    FINAL, N, Publics, Q, ZC,
    layout::{
        A, ACC, B, CLAIM, CLAIM_IN, CLAIM_OUT, DIGITS, FA, FB, LAMBDA, LAYERS, LEAF_BLOCKS,
        LEAF_CAP, LEVELS, NDIGITS, NEXT_COINS, NODES, NP, OUT, POW, PRODUCT, REM, RHO, TERM, Tree,
        VALUE, WIDTH, WORK, XC, XQ, ZEROCHECK, block, layer_row, nodes, omega, round,
    },
    native::Replay,
    script::{Draw, Lane, Positions, RATE, Visit, walk},
};
pub use starkryoshka_circuit_dsl::stage_b::claims::{Pattern, Sink};
use starkryoshka_field::{Ef, Fp};
use starkryoshka_rvm::{air::TRANSCRIPT_TAG, gkr::TERM_LOG};

struct Gen<'a, S> {
    sink: &'a mut S,
    w: Ef,
    d: Ef,
    /// Powers of `d` used so far.
    used: u64,
}

impl<S: Sink> Gen<'_, S> {
    fn term(&mut self, row: usize, pattern: Pattern, coef: Ef) {
        self.sink.term(row, pattern, self.w * coef);
    }
    fn close(&mut self, value: Ef) {
        self.sink.value(self.w * value);
        self.sink.end();
        self.w *= self.d;
        self.used += 1;
    }
    /// Claim `len` consecutive lanes at once, one power of `d` each.
    fn lanes(&mut self, row: usize, start: usize, values: &[Fp]) {
        let d = self.d;
        let len = values.len();
        self.term(
            row,
            Pattern::Powers {
                start,
                len,
                base: d,
            },
            Ef::ONE,
        );
        let value = values
            .iter()
            .rev()
            .fold(Ef::ZERO, |acc, &v| acc * d + Ef::from_base(v));
        self.sink.value(self.w * value);
        self.sink.end();
        self.w *= d.pow(len as u64);
        self.used += len as u64;
    }
    /// Claim that two ranges of `len` lanes are equal.
    fn copy(&mut self, len: usize, a: (usize, usize), b: (usize, usize)) {
        let base = self.d;
        for ((row, start), sign) in [(a, Ef::ONE), (b, -Ef::ONE)] {
            self.term(row, Pattern::Powers { start, len, base }, sign);
        }
        self.skip(len);
    }
    /// Close a copy claim over `len` lanes.
    fn skip(&mut self, len: usize) {
        self.sink.value(Ef::ZERO);
        self.sink.end();
        self.w *= self.d.pow(len as u64);
        self.used += len as u64;
    }
}

struct Transcript<'a, 'b, S>(&'a mut Gen<'b, S>);

impl<S: Sink> Visit for Transcript<'_, '_, S> {
    fn block(&mut self, b: usize, lanes: &[Lane; RATE]) {
        let mut l = 0;
        while l < RATE {
            if !matches!(lanes[l], Lane::Known(_)) {
                l += 1;
                continue;
            }
            let mut values = [Fp::ZERO; RATE];
            let start = l;
            while let Some(Lane::Known(v)) = lanes.get(l) {
                values[l - start] = *v;
                l += 1;
            }
            self.0.lanes(3 * b, start, &values[..l - start]);
        }
    }
    fn draw(&mut self, b: usize, t: usize, d: Draw) {
        if let Draw::Public(x) = d {
            self.0.lanes(3 * b + 2, OUT + 3 * t, &x.0);
        }
    }
}

/// Lane range of the first coin of round `j` of a layer.
const fn coin(layer: usize, j: usize) -> (usize, usize) {
    (3 * round(layer, j) + 2, OUT)
}

/// Lane range of draw `t` after the nodes of a layer.
const fn after(layer: usize, t: usize) -> (usize, usize) {
    (3 * (nodes(layer) + 1) + 2, OUT + 3 * t)
}

/// The copies of the lookup argument: every layer row against the
/// transcript, and the coordinate of every round against the coin of the
/// layer above that defines it.
fn lookup(g: &mut Gen<'_, impl Sink>, sum: Ef) {
    for layer in 0..=LAYERS {
        let row = layer_row(layer);
        for half in 0..2 {
            let rate = 3 * (nodes(layer) + half);
            g.copy(12, (row, NODES + 12 * half), (rate, 0));
        }
        g.copy(9, (row, NEXT_COINS), after(layer, 0));
        if layer == 0 {
            // `N + sum D = 0` for the top nodes.
            g.lanes(row, CLAIM_IN, &[Fp::ZERO; 3]);
            g.lanes(row, LAMBDA, &sum.0);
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
    // The zerocheck runs at the row coordinates of the last point.
    for j in 0..ZC {
        for half in 0..2 {
            let row = 3 * (ZEROCHECK + 2 * j + half) - 1;
            g.copy(3, (row, RHO), coin(LAYERS, TERM_LOG - 2 + j));
        }
    }
}

fn eq_weights(point: &[Ef], i: usize) -> Ef {
    point
        .iter()
        .enumerate()
        .map(|(b, &x)| if i >> b & 1 == 1 { x } else { Ef::ONE - x })
        .product()
}

/// Emit every claim with weights `w0 d^i` and return the number of powers
/// of `d` used.
#[expect(clippy::too_many_lines, reason = "one fixed claim order")]
pub fn emit(
    pos: &Positions,
    replay: &Replay,
    p: &Publics,
    w0: Ef,
    d: Ef,
    sink: &mut impl Sink,
) -> u64 {
    let mut g = Gen {
        sink,
        w: w0,
        d,
        used: 0,
    };
    // Every rate lane and every public draw of the transcript.
    walk(&replay.statement, replay.value, p, &mut Transcript(&mut g));
    g.lanes(0, 12, &[TRANSCRIPT_TAG, Fp::ZERO, Fp::ZERO, Fp::ZERO]);
    // Boundaries of the chain region.
    let first = Tree::Zero.chain(0);
    g.lanes(3 * first, 12, &LEAF_CAP);
    let start = [
        (A, Fp::from_u64(LEAF_BLOCKS[0] as u64 - 1)),
        (B, Fp::from_u64(LEVELS[0] as u64)),
        (ACC, Fp::PRIMITIVE_ROOT),
        (POW, omega(0)),
    ];
    for (c, v) in start {
        g.lanes(3 * first + 2, c, &[v]);
    }
    for c in [FA, FB] {
        g.lanes(3 * NP - 1, c, &[Fp::ZERO]);
    }
    // Final polynomial against its multilinear value.
    let point = &p.coins[10..N];
    for i in 0..FINAL {
        let row = 3 * (pos.closing + i / 4);
        g.term(row, Pattern::Triple(3 * (i % 4)), eq_weights(point, i));
    }
    g.close(p.v);
    lookup(&mut g, replay.sum);
    // The zerocheck chain against the constraint polynomial.
    g.term(layer_row(LAYERS), Pattern::Triple(CLAIM_OUT), replay.leaf);
    for block in 0..2 * ZC {
        let row = 3 * (ZEROCHECK + block) - 1;
        g.term(row, Pattern::Triple(PRODUCT), -Ef::ONE);
    }
    let private = |(b, t): (usize, usize)| (3 * b, Pattern::Triple(3 * t));
    for (at, coefs) in pos.zc.iter().zip(&replay.zc) {
        for (&at, &c) in at.iter().zip(coefs) {
            let (row, pattern) = private(at);
            g.term(row, pattern, c);
        }
    }
    g.close(replay.air);
    // Terminal identity: the query terms of both rounds, less the private
    // values of the WHIR chain.
    for (r, coefs) in [&replay.terms0[..], &replay.terms1[..]]
        .into_iter()
        .enumerate()
    {
        for (j, &c) in coefs.iter().enumerate() {
            g.term(block(r, j) + 2, Pattern::Triple(TERM), c);
        }
    }
    for (at, coefs) in pos.sc.iter().zip(&replay.sc) {
        for (&at, &c) in at.iter().zip(coefs) {
            let (row, pattern) = private(at);
            g.term(row, pattern, -c);
        }
    }
    let (row, pattern) = private(pos.ood);
    g.term(row, pattern, -replay.ood);
    for ((at, coefs), &count) in pos.answers.iter().zip(&replay.answers).zip(&Q) {
        for (&at, &c) in at.iter().zip(coefs).take(count) {
            let (row, pattern) = private(at);
            g.term(row, pattern, -c);
        }
    }
    g.close(replay.terminal);
    // Queries: leaf copies, answers, coset points and index lanes.
    let digits = |len: usize| Pattern::Powers {
        start: DIGITS,
        len,
        base: Ef::from_u64(4),
    };
    let powers = |start: usize, len: usize| Pattern::Powers {
        start,
        len,
        base: d,
    };
    for r in 0..2 {
        for j in 0..=Q[r] {
            let fq = block(r, j);
            let tq = fq + 2;
            if j == Q[r] {
                let (b, t) = pos.work[r];
                g.term(3 * b + 2, Pattern::Unit(OUT + 3 * t), Ef::ONE);
                g.term(tq, digits(NDIGITS), -Ef::ONE);
                g.close(Ef::ZERO);
                g.term(tq, digits(WORK[r] / 2), Ef::ONE);
                g.close(Ef::ZERO);
                continue;
            }
            let tree = Tree::ALL[r];
            let f = tree.chain(j);
            // Each fold row copies twelve-lane blocks of its chain: the whole
            // leaf in round zero, one half of it in round one.
            for h in 0..=r {
                let (len, first_block) = if r == 0 {
                    (WIDTH, 0)
                } else {
                    (3 * WIDTH / 2, 4 * h)
                };
                g.term(fq + h, powers(0, len), Ef::ONE);
                let mut weight = Ef::ONE;
                for b in 0..len.div_ceil(12) {
                    let lanes = (len - 12 * b).min(12);
                    g.term(3 * (f + first_block + b), powers(0, lanes), -weight);
                    weight *= d.pow(12);
                }
                g.skip(len);
            }
            if r == 0 {
                g.lanes(3 * (f + LEAF_BLOCKS[0] - 1), 8, &[Fp::ZERO; 4]);
            }
            for h in 0..=r {
                g.term(fq + h, Pattern::Triple(VALUE), Ef::ONE);
            }
            let (row, pattern) = private(pos.answers[r][j]);
            g.term(row, pattern, -Ef::ONE);
            g.close(Ef::ZERO);
            for h in 0..=r {
                g.term(fq + h, Pattern::Unit(XC), Ef::ONE);
                g.term(tq, Pattern::Unit(XQ), -Ef::ONE);
                g.close(Ef::ZERO);
            }
            g.term(tq, Pattern::Unit(XQ), Ef::ONE);
            g.term(3 * (f + tree.len() - 1) + 2, Pattern::Unit(ACC), -Ef::ONE);
            g.close(Ef::ZERO);
            let (b, t) = pos.index[r][j];
            g.term(3 * b + 2, Pattern::Unit(OUT + 3 * t), Ef::ONE);
            g.term(tq, digits(NDIGITS), -Ef::ONE);
            g.close(Ef::ZERO);
            g.term(3 * f + 2, Pattern::Unit(REM), Ef::ONE);
            g.term(tq, digits(LEVELS[r]), -Ef::ONE);
            g.close(Ef::ZERO);
        }
    }
    g.used
}
