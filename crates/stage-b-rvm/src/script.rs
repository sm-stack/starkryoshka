//! The RVM transcript as a fixed sequence of blocks and draws.
//!
//! The channel is the overwrite duplex of `StageATranscript`: every message
//! starts a fresh block of twelve rate lanes padded with zeros, every
//! permutation output holds four extension challenges, and a draw past them
//! permutes an empty block. The sequence below is the one of
//! [`starkryoshka_rvm::verify`] for [`Key::CORE_SHRINK`]: the statement, the
//! two commitments, the zerocheck and its openings, then a new WHIR session
//! with the direct values, both rounds and the last folds.
//!
//! [`Key::CORE_SHRINK`]: starkryoshka_rvm::Key::CORE_SHRINK
#![allow(
    clippy::many_single_char_names,
    reason = "protocol notation: block, triple, draw"
)]
use crate::{FINAL, N, Publics, Q, ZC, layout::NT};
use starkryoshka_field::{Ef, Fp};
use starkryoshka_rvm::air::PUBLIC_WORDS;

/// Rate lanes of a block.
pub const RATE: usize = 12;
/// Challenges per permutation output.
pub const DRAWS: usize = 4;

/// Content of one rate lane of a transcript block.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Lane {
    /// A value the verifier knows: a public, a statement word or padding.
    Known(Fp),
    /// The proof-of-work nonce of a round.
    Nonce(usize),
    /// Lane `limb` of coefficient `index` of the final polynomial.
    Final {
        /// Coefficient.
        index: usize,
        /// Basis lane.
        limb: usize,
    },
}

/// What a draw must equal.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Draw {
    /// A published challenge.
    Public(Ef),
    /// Query `j` of round `r`: the low bits of the first lane.
    Index(usize, usize),
    /// The work check of round `r`: the first lane.
    Work(usize),
}

/// Receiver of the transcript sequence.
pub trait Visit {
    /// Block `b` absorbs `lanes`.
    fn block(&mut self, b: usize, lanes: &[Lane; RATE]);
    /// Output triple `t` of block `b` is drawn.
    fn draw(&mut self, b: usize, t: usize, d: Draw);
}

struct Walk<'a, V> {
    visit: &'a mut V,
    block: usize,
    cursor: usize,
}

impl<V: Visit> Walk<'_, V> {
    fn message(&mut self, lanes: impl Iterator<Item = Lane>) {
        let mut lanes = lanes.peekable();
        loop {
            let mut rate = [Lane::Known(Fp::ZERO); RATE];
            for x in &mut rate {
                if let Some(l) = lanes.next() {
                    *x = l;
                }
            }
            self.visit.block(self.block, &rate);
            self.block += 1;
            self.cursor = 0;
            if lanes.peek().is_none() {
                return;
            }
        }
    }
    fn fields(&mut self, values: &[Ef]) {
        self.message(values.iter().flat_map(|x| x.0.map(Lane::Known)));
    }
    fn draw(&mut self, d: Draw) {
        if self.cursor == DRAWS {
            self.message(core::iter::empty());
        }
        self.visit.draw(self.block - 1, self.cursor, d);
        self.cursor += 1;
    }
    fn publics(&mut self, values: &[Ef]) {
        for &x in values {
            self.draw(Draw::Public(x));
        }
    }
    fn commit(&mut self, root: &[Fp; 4], first: Fp) {
        let lanes = [
            root[0],
            root[1],
            root[2],
            root[3],
            Fp::ZERO,
            Fp::ZERO,
            first,
        ];
        self.message(lanes.into_iter().map(Lane::Known));
    }
    fn work(&mut self, r: usize) {
        self.message(core::iter::once(Lane::Nonce(r)));
        self.draw(Draw::Work(r));
    }
}

/// Walk the whole transcript. `statement` is the first message and
/// `values` are the two direct values of the WHIR session.
pub fn walk(
    statement: &[Ef; 8 + PUBLIC_WORDS],
    values: (Ef, Ef),
    p: &Publics,
    visit: &mut impl Visit,
) {
    let mut w = Walk {
        visit,
        block: 0,
        cursor: DRAWS,
    };
    w.fields(statement);
    w.commit(&p.roots[0], p.first[0]);
    w.publics(&p.bus);
    w.commit(&p.roots[1], p.first[1]);
    w.publics(&[p.alpha]);
    w.publics(&p.rho);
    for j in 0..ZC {
        w.fields(&p.zc[j]);
        w.publics(&[p.point[j]]);
    }
    w.fields(&p.main);
    w.fields(&p.aux);
    w.publics(&[p.eta]);
    // A new session continues from the capacity with no pending output.
    w.cursor = DRAWS;
    w.fields(&[values.0]);
    w.fields(&[values.1]);
    w.publics(&[p.wa, p.wb]);
    let folds = |w: &mut Walk<'_, _>, range: core::ops::Range<usize>| {
        for i in range {
            w.fields(&p.sc[i]);
            w.publics(&[p.coins[i]]);
        }
    };
    folds(&mut w, 0..5);
    w.message(p.roots[2].into_iter().map(Lane::Known));
    w.publics(&[p.ood]);
    w.fields(&[p.ood_answer]);
    w.work(0);
    for j in 0..Q[0] {
        w.draw(Draw::Index(0, j));
    }
    w.fields(&p.answers0);
    w.publics(&[p.gamma0]);
    folds(&mut w, 5..10);
    w.message((0..3 * FINAL).map(|i| Lane::Final {
        index: i / 3,
        limb: i % 3,
    }));
    w.work(1);
    for j in 0..Q[1] {
        w.draw(Draw::Index(1, j));
    }
    w.fields(&p.answers1);
    w.publics(&[p.gamma1]);
    folds(&mut w, 10..N);
    debug_assert_eq!(w.block, NT);
}

/// Positions in the transcript that the claims need.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Positions {
    /// Number of blocks.
    pub blocks: usize,
    /// Block of the first final coefficient.
    pub closing: usize,
    /// Block and triple of every query draw.
    pub index: [[(usize, usize); Q[0]]; 2],
    /// Block and triple of each work check.
    pub work: [(usize, usize); 2],
}

impl Positions {
    /// Positions of the fixed sequence.
    #[must_use]
    pub fn new() -> Self {
        struct Record(Positions);
        impl Visit for Record {
            fn block(&mut self, b: usize, lanes: &[Lane; RATE]) {
                self.0.blocks = b + 1;
                if lanes[0] == (Lane::Final { index: 0, limb: 0 }) {
                    self.0.closing = b;
                }
            }
            fn draw(&mut self, b: usize, t: usize, d: Draw) {
                match d {
                    Draw::Index(r, j) => self.0.index[r][j] = (b, t),
                    Draw::Work(r) => self.0.work[r] = (b, t),
                    Draw::Public(_) => {}
                }
            }
        }
        let mut r = Record(Self {
            blocks: 0,
            closing: 0,
            index: [[(0, 0); Q[0]]; 2],
            work: [(0, 0); 2],
        });
        walk(
            &[Ef::ZERO; 8 + PUBLIC_WORDS],
            (Ef::ZERO, Ef::ZERO),
            &Publics::default(),
            &mut r,
        );
        r.0
    }
}

impl Default for Positions {
    fn default() -> Self {
        Self::new()
    }
}
