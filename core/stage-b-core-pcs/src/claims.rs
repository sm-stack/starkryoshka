//! Bind machine messages and folded leaves to the exact rows hashed by the AIR.
use crate::{
    Replay, ZC,
    layout::{
        A, CLAIM, CLAIM_IN, CLAIM_OUT, CLOSING, FA, FB, LAMBDA, LAYERS, LEAF_CAP, NEXT_COINS,
        NODES, NP, NT, OUT, PRODUCT, REM, RHO, Tree, ZEROCHECK, layer_row, nodes, round,
    },
};
use starkryoshka_beep::recursive::{Q, Reduction};
use starkryoshka_field::{Ef, Fp};
use starkryoshka_rvm::{air::TRANSCRIPT_TAG, gadgets::U, gkr::TERM_LOG, proof::lanes};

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

/// A dense prover expands every leaf. The verifier can contract the two
/// low leaf bits against four columns once for the entire query vector.
pub(crate) trait Sink {
    fn term(&mut self, row: usize, pattern: Pattern, coef: Ef);
    fn value(&mut self, value: Ef);
    fn leaf_sum(&mut self, tree: Tree, coins: &[Ef], ratio: Ef, weight: Ef) {
        let r = tree.round();
        let mut weights = [Ef::ZERO; 128];
        let n = 1 << coins.len();
        starkryoshka_beep::eq_fill(coins, &mut weights[..n]);
        let mut gamma = weight * ratio.pow(5);
        for j in 0..Q[r] {
            for (i, &w) in weights[..n].iter().enumerate() {
                let (block, pat) = if r == 0 {
                    (i / 12, Pattern::Unit(i % 12))
                } else {
                    (i / 4, Pattern::Triple(3 * (i % 4)))
                };
                self.term(3 * (tree.chain(j) + block), pat, gamma * w);
            }
            gamma *= ratio;
        }
    }
}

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
        self.w *= self.d;
        self.used += 1;
    }
    /// One power per cubic triple in the base table.
    fn triples(&mut self, row: usize, start: usize, values: &[Fp]) {
        let (groups, rest) = values.as_chunks::<3>();
        assert_eq!(rest, []);
        for (i, &x) in groups.iter().enumerate() {
            self.term(row, Pattern::Triple(start + 3 * i), Ef::ONE);
            self.close(Ef(x));
        }
    }
    /// Boundary, index and padding pins use one power per base lane.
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
        self.w *= d.pow(len as u64);
        self.used += len as u64;
    }
    /// Claim that two ranges of `len` lanes are equal.
    fn copy(&mut self, len: usize, a: (usize, usize), b: (usize, usize)) {
        assert!(len.is_multiple_of(3));
        for j in (0..len).step_by(3) {
            self.term(a.0, Pattern::Triple(a.1 + j), Ef::ONE);
            self.term(b.0, Pattern::Triple(b.1 + j), -Ef::ONE);
            self.close(Ef::ZERO);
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
fn lookup(g: &mut Gen<'_, impl Sink>) {
    for layer in 0..=LAYERS {
        let row = layer_row(layer);
        for half in 0..2 {
            let rate = 3 * (nodes(layer) + half);
            g.copy(12, (row, NODES + 12 * half), (rate, 0));
        }
        g.copy(9, (row, NEXT_COINS), after(layer, 0));
        if layer == 0 {
            // The fixed lookup starts with a zero claim and denominator weight.
            g.triples(row, CLAIM_IN, &[Fp::ZERO; 3]);
            g.triples(row, LAMBDA, &[Fp::ZERO; 3]);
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

pub(crate) fn emit(
    replay: &Replay,
    reduction: &Reduction,
    w0: Ef,
    d: Ef,
    group: Ef,
    sink: &mut impl Sink,
) -> (u64, u64) {
    let mut claims = Gen {
        sink,
        w: w0,
        d,
        used: 0,
    };
    let mut start = [Fp::ZERO; 72];
    for (i, x) in replay.statement.iter().enumerate() {
        start[3 * i] = x.0[0];
    }
    start[60..64].copy_from_slice(&lanes(&reduction.seed));
    start[66] = Fp::from_u64(starkryoshka_rvm::fixed::COMMIT_TAG);
    for (i, block) in start.as_chunks::<12>().0.iter().enumerate() {
        claims.triples(3 * i, 0, block);
    }
    let machine = &reduction.machine;
    for (i, coin) in machine[..2].iter().enumerate() {
        claims.triples(17, OUT + 3 * i, &coin.0);
    }
    for j in 0..3 {
        claims.triples(236 + 3 * j, OUT, &machine[4 + j].0);
    }
    for (i, j) in [2, 3, 7, 8].into_iter().enumerate() {
        claims.triples(287, OUT + 3 * i, &machine[j].0);
    }
    for j in 0..13 {
        claims.triples(293 + 6 * j, OUT, &machine[9 + j].0);
    }
    for i in 0..84 {
        claims.triples(366 + 3 * (i / 4), 3 * (i % 4), &machine[22 + i].0);
    }
    claims.triples(428, OUT, &machine[106].0);
    claims.lanes(0, 12, &[TRANSCRIPT_TAG, Fp::ZERO, Fp::ZERO, Fp::ZERO]);
    claims.lanes(3 * NT, 12, &LEAF_CAP);
    claims.lanes(3 * NT + 2, A, &[Fp::from_u64(10), Fp::from_u64(11)]);
    for c in [FA, FB] {
        claims.lanes(3 * NP - 1, c, &[Fp::ZERO]);
    }
    claims.lanes(3 * NT - 1, OUT + 12, &reduction.closing);
    for i in 0..128 {
        claims.term(
            3 * (CLOSING + i / 4),
            Pattern::Triple(3 * (i % 4)),
            eq_weights(&reduction.coins[12..], i),
        );
    }
    claims.close(reduction.v);
    // A fresh group coin multiplies the entire lookup polynomial.
    // Both groups reuse the same delta, starting at exponent zero.
    let mut copies = Gen {
        sink: claims.sink,
        w: group,
        d,
        used: 0,
    };
    lookup(&mut copies);
    let copy_count = copies.used;
    claims.term(layer_row(LAYERS), Pattern::Triple(CLAIM_OUT), replay.leaf);
    for i in 0..26 {
        claims.term(3 * (ZEROCHECK + i) - 1, Pattern::Triple(PRODUCT), -Ef::ONE);
    }
    for j in 0..13 {
        let mut v = Ef::ONE;
        for i in 0..8 {
            v *= machine[9 + j];
            claims.term(
                3 * (ZEROCHECK + 2 * j + i / 4),
                Pattern::Triple(3 * (i % 4)),
                v,
            );
        }
    }
    claims.close(replay.air);
    leaves(&mut claims, reduction);
    (claims.used, copy_count)
}

/// Pin each query index and the last four zero lanes of every 128-word
/// leaf. Batch both rounds directly on the inputs of their sponges.
fn leaves(claims: &mut Gen<'_, impl Sink>, reduction: &Reduction) {
    for tree in Tree::ALL {
        let r = tree.round();
        for j in 0..Q[r] {
            claims.lanes(
                3 * tree.chain(j) + 2,
                REM,
                &[Fp::from_u64(reduction.indices[r][j])],
            );
        }
    }
    for j in 0..Q[0] {
        claims.lanes(3 * (Tree::Zero.chain(j) + 10), 8, &[Fp::ZERO; 4]);
    }
    // A single linear claim per round. The same leaf weights are used
    // for all draws, including repeated indices.
    for tree in Tree::ALL {
        let r = tree.round();
        let coins = if r == 0 {
            &reduction.coins[..7]
        } else {
            &reduction.coins[7..12]
        };
        claims
            .sink
            .leaf_sum(tree, coins, reduction.gamma[r], claims.w);
        claims.close(reduction.sums[r]);
    }
}
