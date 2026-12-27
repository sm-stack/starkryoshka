//! Verifier for the complete B1 statement and outer BEEP opening.
use crate::{
    DEGREE, Error, MAX_BYTES, PRODUCTION, ROUNDS, Replay, Result, air,
    claims::{self, Pattern, Sink},
    layout::{COLS, LEAF_BLOCKS, NEXT, OPENINGS, ROW_LOG, SHIFT, Tree},
    reduce, select, statement,
};
use starkryoshka_adapter_common::PublicInputs;
use starkryoshka_beep::{self as beep, DEEP_BYTES, FINAL, eq_fill, recursive::PUBLIC};
use starkryoshka_field::Ef;
use starkryoshka_transcript::{Hasher, Keccak256Hasher as KH, Transcript};
const ZERO_BYTES: usize = (ROUNDS * DEGREE + OPENINGS) * 24;
const COINS: usize = 10;
const BLOCK: usize = 1 << COINS;

pub(crate) struct Outer;
impl Outer {
    pub(crate) const K0: usize = 5;
    pub(crate) fn batching(mode: crate::Mode, t: &mut Transcript<KH>) -> Result<(Ef, Ef)> {
        let d = t.challenge_field(b"delta", 0)?;
        let group = match mode {
            crate::Mode::B1 => Ef::ZERO,
            crate::Mode::Fixed => t.challenge_field(b"copies", 0)?,
        };
        Ok((d, group))
    }
    pub(crate) fn transcript(
        mode: crate::Mode,
        public: PublicInputs,
        root: &[u8; 32],
        raw: &[u8],
    ) -> Result<Transcript<KH>> {
        let domain: &[u8] = match mode {
            crate::Mode::B1 => b"starkryoshka/b1/outer/v1",
            crate::Mode::Fixed => b"starkryoshka/vmless/outer/v1",
        };
        let mut t = Transcript::init_with_mode(0, 0, 0, *root, [0; 32], domain)?;
        t.absorb(b"publics", 0, &statement(public))?;
        // The fixed-size reduction is hashed as one contiguous calldata slice on L1.
        let mut digest = KH::default();
        digest.update(raw);
        t.absorb_digest(b"opening", 0, &digest.finalize())?;
        Ok(t)
    }

    pub(crate) fn challenges(t: &mut Transcript<KH>) -> Result<(Ef, [Ef; ROUNDS])> {
        let alpha = t.challenge_field(b"alpha", 0)?;
        let mut rho = [Ef::ZERO; ROUNDS];
        for (j, x) in (0u32..).zip(&mut rho) {
            *x = t.challenge_field(b"rho", j)?;
        }
        Ok((alpha, rho))
    }
}

struct Values(Ef);
impl Sink for Values {
    fn term(&mut self, _: usize, _: Pattern, _: Ef) {}
    fn leaf_sum(&mut self, _: Tree, _: &[Ef], _: Ef, _: Ef) {}
    fn value(&mut self, v: Ef) {
        self.0 += v;
    }
}

/// `eq(coins, i)` for `i < 2^10` as two tables.
struct Eq10([Ef; 32], [Ef; 32]);
impl Eq10 {
    fn new(coins: &[Ef; COINS]) -> Self {
        let mut lo = [Ef::ZERO; 32];
        let mut hi = [Ef::ZERO; 32];
        eq_fill(&coins[..Outer::K0], &mut lo);
        eq_fill(&coins[Outer::K0..], &mut hi);
        Self(lo, hi)
    }
    fn at(&self, i: usize) -> Ef {
        self.0[i % 32] * self.1[(i / 32) % 32]
    }
}

// Row terms against the final polynomial: eq over the ten low row bits
// times the final coefficient at `row / 1024 + 2 col`.
struct Folded<'a> {
    eq: Eq10,
    poly: &'a [Ef],
    total: Ef,
}
impl Sink for Folded<'_> {
    fn term(&mut self, row: usize, pattern: Pattern, coef: Ef) {
        let hi = row / BLOCK;
        let mut sum = Ef::ZERO;
        pattern.each(|col, w| sum += w * self.poly[hi + 2 * col]);
        self.total += coef * self.eq.at(row % BLOCK) * sum;
    }
    // A base block consists of three groups of four lanes. A cubic block
    // consists of one group of four triples. For a leaf index 4*q+l the
    // weight factors as eq(coins[2..],q) times eq(coins[..2],l).
    fn leaf_sum(&mut self, tree: Tree, coins: &[Ef], ratio: Ef, weight: Ef) {
        use starkryoshka_beep::recursive::Q;
        let r = tree.round();
        let n = 1 << (coins.len() - 2);
        let mut high = [Ef::ZERO; 32];
        eq_fill(&coins[2..], &mut high[..n]);
        let mut low = [Ef::ZERO; 4];
        eq_fill(&coins[..2], &mut low);
        let groups = if r == 0 { 3 } else { 1 };
        let mut blocks = [[Ef::ZERO; LEAF_BLOCKS[0]]; 2];
        for (h, half) in blocks.iter_mut().enumerate() {
            for k in 0..groups {
                let mut value = Ef::ZERO;
                for (l, &w) in low.iter().enumerate() {
                    let pat = if r == 0 {
                        Pattern::Unit(4 * k + l)
                    } else {
                        Pattern::Triple(3 * l)
                    };
                    let mut col = Ef::ZERO;
                    pat.each(|i, c| col += c * self.poly[2 * i + h]);
                    value += w * col;
                }
                for q in (k..n).step_by(groups) {
                    half[q / groups] += high[q] * value;
                }
            }
        }
        let mut gamma = weight * ratio.pow(5);
        for j in 0..Q[r] {
            let mut value = Ef::ZERO;
            for (k, (lo, hi)) in blocks[0]
                .iter()
                .zip(&blocks[1])
                .take(LEAF_BLOCKS[r])
                .enumerate()
            {
                let row = 3 * (tree.chain(j) + k);
                value += self.eq.at(row % BLOCK) * [*lo, *hi][row / BLOCK];
            }
            self.total += gamma * value;
            gamma *= ratio;
        }
    }
    fn value(&mut self, _: Ef) {}
}

fn bit(r: Ef, b: usize) -> Ef {
    if b == 1 { r } else { Ef::ONE - r }
}

pub(crate) struct Kernel;
impl Kernel {
    fn project(point: &[Ef; ROW_LOG], coins: &[Ef; COINS], poly: &[Ef; FINAL], delta: Ef) -> Ef {
        let k = [0, 1, 3].map(|k| Self::at(point, coins, k));
        let mut total = Ef::ZERO;
        let mut power = Ef::ONE;
        for (col, off) in Self::offsets() {
            let kernel = &k[match off {
                0 => 0,
                1 => 1,
                _ => 2,
            }];
            let v: Ef = (0..2).map(|h| poly[h + 2 * col] * kernel[h]).sum();
            total += power * v;
            power *= delta;
        }
        total
    }

    /// Column and row offset of each opening.
    pub(crate) fn offsets() -> impl Iterator<Item = (usize, usize)> {
        (0..COLS)
            .map(|c| (c, 0))
            .chain(NEXT.iter().map(|&c| (c, 1)))
            .chain(SHIFT.iter().map(|&c| (c, 3)))
    }
    /// `sum_y eq(r, y) eq(coins, y + k)` over the rows of each high block.
    fn at(r: &[Ef; ROW_LOG], coins: &[Ef; COINS], k: usize) -> [Ef; 2] {
        let mut d = [Ef::ONE, Ef::ZERO];
        for b in 0..COINS {
            let kb = k >> b & 1;
            let mut next = [Ef::ZERO; 2];
            for (carry, &v) in d.iter().enumerate() {
                for y in 0..2 {
                    let s = y + kb + carry;
                    next[s >> 1] += v * bit(r[b], y) * bit(coins[b], s & 1);
                }
            }
            d = next;
        }
        let hi = |h: usize| bit(r[COINS], h);
        [hi(0) * d[0], hi(1) * d[0] + hi(0) * d[1]]
    }
}

/// Check the B1 proof against the exact 65-byte statement.
///
/// # Errors
/// Reject malformed bytes, an invalid inner reduction or a failed outer proof.
pub fn verify(public: PublicInputs, bytes: &[u8]) -> Result<()> {
    check(crate::Mode::B1, public, bytes)
}

pub(super) fn check(mode: crate::Mode, public: PublicInputs, bytes: &[u8]) -> Result<()> {
    if bytes.len() >= MAX_BYTES {
        return Err(Error::Encoding);
    }
    let params = &PRODUCTION;
    let (root, tail) = bytes.split_first_chunk::<32>().ok_or(Error::Encoding)?;
    let (raw, tail) = tail.split_at_checked(PUBLIC).ok_or(Error::Encoding)?;
    let (y0, tail) = tail
        .split_first_chunk::<DEEP_BYTES>()
        .ok_or(Error::Encoding)?;
    let (zero, pcs) = tail.split_at_checked(ZERO_BYTES).ok_or(Error::Encoding)?;
    let reduction = reduce(public, raw)?;
    let replay = Replay::new(mode, public, &reduction)?;
    let mut transcript = Outer::transcript(mode, public, root, raw)?;
    let deep = beep::read_deep_rows::<KH, { Outer::K0 }>(&mut transcript, y0)?;
    let (alpha, rho) = Outer::challenges(&mut transcript)?;
    let mut fields = zero
        .as_chunks::<24>()
        .0
        .iter()
        .map(|w| Ef::from_be_bytes(w).ok_or(Error::Encoding));
    let mut claim = Ef::ZERO;
    let mut point = [Ef::ZERO; ROUNDS];
    for (j, (x, &e)) in (0u32..).zip(point.iter_mut().zip(&rho)) {
        let mut msg = [Ef::ZERO; DEGREE];
        for m in &mut msg {
            *m = fields.next().ok_or(Error::Encoding)??;
        }
        transcript.absorb_fields(b"round", j, &msg)?;
        let r = transcript.challenge_field(b"coin", j)?;
        let mut power = Ef::ONE;
        for &c in &msg {
            power *= r;
            claim += c * (power - e);
        }
        *x = r;
    }
    let mut open = [Ef::ZERO; OPENINGS];
    for x in &mut open {
        *x = fields.next().ok_or(Error::Encoding)??;
    }
    let cur: &[Ef; COLS] = open.first_chunk().ok_or(Error::Encoding)?;
    let next: [Ef; NEXT.len()] = core::array::from_fn(|i| open[COLS + i]);
    let shift: [Ef; SHIFT.len()] = core::array::from_fn(|i| open[COLS + NEXT.len() + i]);
    let s = select::evaluate(&point);

    let relation = air::evaluate(cur, &next, &shift, &s, &reduction.roots, alpha);
    if relation != claim {
        return Err(Error::Relation);
    }
    transcript.absorb_fields(b"stage-b-rvm/opening", 0, &open)?;
    let (delta, group) = Outer::batching(mode, &mut transcript)?;
    let mut value = Ef::ZERO;
    let mut power = Ef::ONE;
    for &x in &open {
        value += power * x;
        power *= delta;
    }
    let w0 = power;
    let mut values = Values(Ef::ZERO);
    claims::emit(&replay, &reduction, w0, delta, group, &mut values);
    value += values.0;
    let fold = |coins: &[Ef; COINS], poly: &[Ef; FINAL]| {
        let total = Kernel::project(&point, coins, poly, delta);
        let mut sink = Folded {
            eq: Eq10::new(coins),
            poly,
            total,
        };
        claims::emit(&replay, &reduction, w0, delta, group, &mut sink);
        Ok(sink.total)
    };
    match mode {
        crate::Mode::B1 => beep::verify_rows::<KH, { Outer::K0 }, COINS>(
            params,
            &mut transcript,
            root,
            &deep,
            value,
            pcs,
            fold,
        ),
        crate::Mode::Fixed => beep::verify_folded::<KH, { Outer::K0 }, COINS>(
            params,
            &mut transcript,
            root,
            &deep,
            value,
            pcs,
            fold,
        ),
    }
    .map_err(Error::from)
}
