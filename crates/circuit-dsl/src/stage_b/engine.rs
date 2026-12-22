//! Linear wires, constant folding, cells and the fixed block layout.
//!
//! A permutation occupies a 128-slot full-round tile and a 32-slot partial
//! tile. Three permutations share a block: full tiles at 0, 128 and 256,
//! partial tiles at 384, 416 and 448, with 22 used slots each. Every query
//! owns an aligned group of blocks with an identical internal layout.
#![expect(
    clippy::many_single_char_names,
    reason = "match the algebraic notation of the verifier"
)]
use super::{BLOCK, Counts, Invalid, Result, SIZE, WIDTH};
use core::cell::{Cell, RefCell};
use starkryoshka_field::{Ef, Fp};
use std::collections::{BTreeSet, VecDeque};

pub(super) const ONE_ID: u32 = 0;
pub(super) const ZERO_ID: u32 = 1;
/// S-box cells per width-sixteen permutation.
pub(super) const SBOXES: usize = 150;

#[derive(Clone, Copy)]
pub(super) enum Op {
    Input(u32),
    Zero,
    Linear(u32, u32, Fp),
    /// Alias of a permutation output lane, exported as a virtual cell.
    Virtual(u32, u32),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Mode {
    Dry,
    Trace,
    Project,
}

/// Low-bit-first equality table.
pub(super) fn eq_table(point: &[Ef]) -> Vec<Ef> {
    let mut t = vec![Ef::ONE];
    for &x in point {
        let lo = t.iter().map(|&v| v * (Ef::ONE - x));
        let hi = t.iter().map(|&v| v * x);
        t = lo.chain(hi).collect();
    }
    t
}

pub(super) struct Projection<'a> {
    pub low: Vec<Ef>,
    pub poly: &'a [Ef],
    pub rlo: Vec<Ef>,
    pub rhi: Vec<Ef>,
    pub mix: [Ef; WIDTH],
    pub sum: Cell<Ef>,
}
impl Projection<'_> {
    fn cell(&self, slot: usize) -> Ef {
        self.low[slot % BLOCK] * self.poly.get(slot / BLOCK).copied().unwrap_or_default()
    }
    fn row(&self, i: usize) -> Ef {
        self.rlo[i % BLOCK] * self.rhi[i / BLOCK]
    }
}

/// Block counts of each region, derived from a dry run.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub(super) struct Plan {
    pub control: usize,
    pub transcript: usize,
    pub tperms: usize,
    pub groups: [usize; 2],
    pub perms: [usize; 2],
    pub queries: [usize; 2],
    /// Product octets of the control stream and of one group per round.
    pub octets: [usize; 3],
}
impl Plan {
    pub fn blocks(&self) -> usize {
        self.control
            + self.transcript
            + self.groups[0] * self.queries[0]
            + self.groups[1] * self.queries[1]
    }
    fn group_base(&self, g: usize) -> usize {
        let (round, j) = if g < self.queries[0] {
            (0, g)
        } else {
            (1, g - self.queries[0])
        };
        BLOCK
            * (self.control
                + self.transcript
                + if round == 1 {
                    self.queries[0] * self.groups[0]
                } else {
                    0
                }
                + j * self.groups[round])
    }
}

/// Slots of a run of blocks that hold no S-box, relative to the run.
fn free(blocks: usize, perms: usize) -> Vec<usize> {
    let mut out = Vec::new();
    for b in 0..blocks {
        for k in 0..3 {
            let base = b * BLOCK;
            if 3 * b + k < perms {
                out.extend(base + 384 + 32 * k + 22..base + 384 + 32 * k + 32);
            } else {
                out.extend(base + 128 * k..base + 128 * k + 128);
                out.extend(base + 384 + 32 * k..base + 384 + 32 * k + 32);
            }
        }
        out.extend(b * BLOCK + 480..(b + 1) * BLOCK);
    }
    octets_first(out)
}
/// Whole aligned octets in slot order, then the remaining single slots.
/// An index that is a multiple of eight then starts an aligned octet.
fn octets_first(slots: Vec<usize>) -> Vec<usize> {
    let set: BTreeSet<usize> = slots.iter().copied().collect();
    let whole = |s: usize| (s & !7..(s & !7) + 8).all(|x| set.contains(&x));
    let (mut out, singles): (Vec<usize>, Vec<usize>) = slots.into_iter().partition(|&s| whole(s));
    out.sort_unstable();
    out.extend(singles);
    out
}
fn position(base_block: usize, p: usize) -> (usize, usize) {
    let block = (base_block + p / 3) * BLOCK;
    let k = p % 3;
    (block + 128 * k, block + 384 + 32 * k)
}

#[derive(Default, Clone)]
struct Stream {
    singles: usize,
    octets: usize,
    pool: VecDeque<usize>,
    perms: usize,
}
impl Stream {
    /// Indices used once `octets` product octets are placed first. Single
    /// cells fill their three free slots, earlier or later in the program.
    fn used(&self) -> usize {
        8 * self.octets + self.singles.saturating_sub(3 * self.octets)
    }
}

pub(super) struct Layout {
    plan: Option<Plan>,
    queries: [usize; 2],
    control: Stream,
    groups: Vec<Stream>,
    pub current: Option<usize>,
    transcript: usize,
    perm: Option<(usize, usize, usize)>,
    control_slots: Vec<usize>,
    free: [Vec<usize>; 2],
    pub overflow: bool,
}
impl Layout {
    pub fn new(queries: [usize; 2], plan: Option<Plan>) -> Self {
        let mut control_slots = Vec::new();
        let mut free_lists = [Vec::new(), Vec::new()];
        if let Some(p) = plan {
            control_slots.extend(1..p.control * BLOCK);
            control_slots.extend(
                free(p.transcript, p.tperms)
                    .into_iter()
                    .map(|s| s + p.control * BLOCK),
            );
            control_slots = octets_first(control_slots);
            free_lists = [0, 1].map(|i| free(p.groups[i], p.perms[i]));
        }
        Self {
            plan,
            queries,
            control: Stream::default(),
            groups: vec![Stream::default(); queries[0] + queries[1]],
            current: None,
            transcript: 0,
            perm: None,
            control_slots,
            free: free_lists,
            overflow: false,
        }
    }
    fn stream(&mut self) -> &mut Stream {
        match self.current {
            Some(g) => &mut self.groups[g],
            None => &mut self.control,
        }
    }
    /// Product octets of the current stream, fixed by the dry run.
    fn octets(&self) -> usize {
        self.plan.map_or(0, |p| match self.current {
            None => p.octets[0],
            Some(g) => p.octets[1 + usize::from(g >= self.queries[0])],
        })
    }
    fn fresh(&mut self) -> usize {
        let t = self.octets();
        let s = self.stream();
        let n = s.singles;
        s.singles += 1;
        let index = if n < 3 * t {
            8 * (n / 3) + 5 + n % 3
        } else {
            8 * t + n - 3 * t
        };
        self.slot(index)
    }
    /// Start the next single cells on a multiple of three, which places a
    /// triple at offsets five to seven of a product octet.
    pub fn align3(&mut self) {
        let s = self.stream();
        s.singles = s.singles.next_multiple_of(3);
    }
    /// Five slots at the start of an aligned octet.
    pub fn octet(&mut self) -> [usize; 5] {
        let t = self.octets();
        let s = self.stream();
        let n = s.octets;
        s.octets += 1;
        self.overflow |= self.plan.is_some() && n >= t;
        core::array::from_fn(|i| self.slot(8 * n + i))
    }
    fn slot(&mut self, n: usize) -> usize {
        let Some(plan) = self.plan else {
            return 0;
        };
        let slot = match self.current {
            None => self.control_slots.get(n).copied(),
            Some(g) => {
                let round = usize::from(g >= self.queries[0]);
                self.free[round].get(n).map(|&s| s + plan.group_base(g))
            }
        };
        self.overflow |= slot.is_none_or(|s| s >= SIZE);
        slot.unwrap_or(0).min(SIZE - 1)
    }
    pub fn cell(&mut self) -> usize {
        self.fresh()
    }
    pub fn input(&mut self) -> usize {
        let slot = self.fresh();
        self.stream().pool.push_back(slot);
        slot
    }
    pub fn row(&mut self) -> usize {
        match self.stream().pool.pop_front() {
            Some(i) => i,
            None => self.fresh(),
        }
    }
    pub fn enter(&mut self, round: usize, j: usize) {
        self.current = Some(if round == 0 { j } else { self.queries[0] + j });
    }
    pub fn leave(&mut self) {
        self.current = None;
    }
    pub fn begin_perm(&mut self) -> usize {
        let (base, p, limit) = if let Some(g) = self.current {
            let s = &mut self.groups[g];
            s.perms += 1;
            let round = usize::from(g >= self.queries[0]);
            (
                self.plan.map_or(0, |p| p.group_base(g) / BLOCK),
                s.perms - 1,
                self.plan.map(|p| p.perms[round]),
            )
        } else {
            self.transcript += 1;
            (
                self.plan.map_or(0, |p| p.control),
                self.transcript - 1,
                self.plan.map(|p| p.tperms),
            )
        };
        self.overflow |= limit.is_some_and(|l| p >= l);
        let (f, q) = position(base, p);
        self.perm = Some((f, q, 0));
        f
    }
    pub fn sbox(&mut self) -> usize {
        let Some((f, p, i)) = self.perm else {
            self.overflow = true;
            return 0;
        };
        self.perm = Some((f, p, i + 1));
        let slot = match i {
            0..64 => f + i,
            64..86 => p + i - 64,
            _ => f + i - 22,
        };
        self.overflow |= i >= SBOXES || slot >= SIZE;
        if self.plan.is_none() {
            return 0;
        }
        slot.min(SIZE - 1)
    }
    pub fn end_perm(&mut self) {
        self.overflow |= self.perm.is_none_or(|(_, _, i)| i != SBOXES);
        self.perm = None;
    }
    /// Size the regions after a dry run. Fails if the program cannot fit.
    pub fn plan(&self) -> Result<Plan> {
        let mut p = Plan {
            tperms: self.transcript,
            transcript: self.transcript.div_ceil(3),
            queries: self.queries,
            ..Plan::default()
        };
        let spare = p.transcript * BLOCK - SBOXES * p.tperms;
        p.octets[0] = self.control.octets;
        p.control = (self.control.used() + 1)
            .saturating_sub(spare)
            .div_ceil(BLOCK)
            .max(1);
        for round in 0..2 {
            let groups = if round == 0 {
                &self.groups[..self.queries[0]]
            } else {
                &self.groups[self.queries[0]..]
            };
            let cells = groups.iter().map(Stream::used).max().unwrap_or(0);
            let perms = groups.iter().map(|g| g.perms).max().unwrap_or(0);
            p.octets[1 + round] = groups.iter().map(|g| g.octets).max().unwrap_or(0);
            p.perms[round] = perms;
            p.groups[round] = perms
                .div_ceil(3)
                .max((SBOXES * perms + cells).div_ceil(BLOCK));
        }
        if p.blocks() * BLOCK > SIZE {
            return Err(Invalid);
        }
        Ok(p)
    }
}

pub(super) struct Engine<'a> {
    pub mode: Mode,
    counts: Cell<Counts>,
    pub layout: RefCell<Layout>,
    pub proj: Option<Projection<'a>>,
    pub trace: RefCell<super::trace::Trace>,
    pub public: [Fp; 8],
    pub failed: Cell<bool>,
}

#[derive(Clone, Copy)]
pub(super) struct W<'a> {
    pub e: &'a Engine<'a>,
    pub v: Ef,
    pub k: Option<Fp>,
    pub id: u32,
    /// Upper bound on the cells of the linear form, the same in every mode.
    pub n: u16,
}

impl<'a> Engine<'a> {
    pub fn new(mode: Mode, layout: Layout, proj: Option<Projection<'a>>, public: [Fp; 8]) -> Self {
        let e = Self {
            mode,
            counts: Cell::new(Counts::default()),
            layout: RefCell::new(layout),
            proj,
            trace: RefCell::new(super::trace::Trace::default()),
            public,
            failed: Cell::new(false),
        };
        if mode == Mode::Trace {
            let mut t = e.trace.borrow_mut();
            t.ops.push(Op::Input(0));
            t.ops.push(Op::Zero);
            t.witness.resize(SIZE, Fp::ZERO);
            t.witness[0] = Fp::ONE;
        }
        e
    }
    pub fn counts(&self) -> Counts {
        self.counts.get()
    }
    fn count(&self, f: impl FnOnce(&mut Counts)) {
        let mut n = self.counts.get();
        f(&mut n);
        self.counts.set(n);
    }
    fn op(&self, op: Op) -> u32 {
        if self.mode != Mode::Trace {
            return 0;
        }
        let mut t = self.trace.borrow_mut();
        t.ops.push(op);
        u32::try_from(t.ops.len() - 1).unwrap_or(u32::MAX)
    }
    pub fn fail(&self) {
        self.failed.set(true);
    }
    pub fn one(&'a self) -> W<'a> {
        W {
            e: self,
            v: self.proj.as_ref().map_or(Ef::ONE, |p| p.cell(0)),
            k: Some(Fp::ONE),
            id: ONE_ID,
            n: 1,
        }
    }
    pub fn zero(&'a self) -> W<'a> {
        W {
            e: self,
            v: Ef::ZERO,
            k: Some(Fp::ZERO),
            id: ZERO_ID,
            n: 0,
        }
    }
    pub fn k(&'a self, c: Fp) -> W<'a> {
        if c == Fp::ZERO {
            return self.zero();
        }
        if c == Fp::ONE {
            return self.one();
        }
        W {
            e: self,
            v: self.one().v * c,
            k: Some(c),
            id: self.op(Op::Linear(ZERO_ID, ONE_ID, c)),
            n: 1,
        }
    }
    /// A public word: constant for the projection, never folded.
    pub fn public(&'a self, j: usize) -> W<'a> {
        let c = self.public[j];
        W {
            e: self,
            v: self.one().v * c,
            k: None,
            id: self.op(Op::Linear(ZERO_ID, ONE_ID, c)),
            n: 1,
        }
    }
    fn alloc(&'a self, slot: usize, value: Fp) -> W<'a> {
        let v = match &self.proj {
            Some(p) => p.cell(slot),
            None => Ef::from_base(value),
        };
        let id = self.op(Op::Input(u32::try_from(slot).unwrap_or(u32::MAX)));
        if self.mode == Mode::Trace {
            self.trace.borrow_mut().witness[slot] = value;
        }
        self.count(|c| c.cells += 1);
        W {
            e: self,
            v,
            k: None,
            id,
            n: 1,
        }
    }
    /// Proof data or hint without a row.
    pub fn input(&'a self, value: Fp) -> W<'a> {
        let slot = self.layout.borrow_mut().input();
        self.count(|c| c.inputs += 1);
        self.alloc(slot, value)
    }
    fn row_at(&self, slot: usize, cols: [W; WIDTH]) {
        if let Some(p) = &self.proj {
            let v: Ef = cols.iter().zip(p.mix).map(|(w, m)| w.v * m).sum();
            p.sum.set(p.sum.get() + p.row(slot) * v);
        }
        if self.mode == Mode::Trace {
            self.trace
                .borrow_mut()
                .rows
                .push((u32::try_from(slot).unwrap_or(u32::MAX), cols.map(|x| x.id)));
        }
        self.count(|c| c.rows += 1);
    }
    fn cell_row(&'a self, value: Fp, f: impl FnOnce(W<'a>) -> [W<'a>; WIDTH]) -> W<'a> {
        let slot = self.layout.borrow_mut().cell();
        let y = self.alloc(slot, value);
        self.row_at(slot, f(y));
        y
    }
    /// Assertion row at a free row index.
    pub fn assert(&self, cols: [W; WIDTH]) {
        let slot = self.layout.borrow_mut().row();
        self.row_at(slot, cols);
    }
    pub fn product(&'a self, a: W<'a>, b: W<'a>) -> W<'a> {
        self.count(|c| c.products += 1);
        let z = self.zero();
        self.cell_row(base(a.v) * base(b.v), |y| [z, a, b, y])
    }
    pub fn sbox(&'a self, x: W<'a>, key: Fp) -> W<'a> {
        let x = x + self.k(key);
        let slot = self.layout.borrow_mut().sbox();
        let a = base(x.v);
        let b = a.square();
        let y = self.alloc(slot, b.square() * b * a);
        let z = self.zero();
        self.row_at(slot, [x, z, z, y]);
        self.count(|c| c.sboxes += 1);
        y
    }
    /// Reserve a permutation and record its input lanes for the export.
    pub fn begin_perm(&self, inputs: &[W; 16]) -> usize {
        let f = self.layout.borrow_mut().begin_perm();
        self.count(|c| c.permutations += 1);
        if self.mode == Mode::Trace {
            self.trace
                .borrow_mut()
                .perms
                .push((u32::try_from(f).unwrap_or(u32::MAX), inputs.map(|w| w.id)));
        }
        f
    }
    pub fn end_perm(&'a self, f: usize, s: &mut [W<'a>; 16]) {
        self.layout.borrow_mut().end_perm();
        for w in s.iter_mut() {
            w.n = 1;
        }
        if self.mode != Mode::Trace {
            return;
        }
        for (m, w) in s.iter_mut().enumerate() {
            let slot = u32::try_from(SIZE + f + 112 + m).unwrap_or(u32::MAX);
            w.id = self.op(Op::Virtual(w.id, slot));
        }
    }
    pub fn bit(&'a self, value: bool) -> W<'a> {
        self.count(|c| c.bits += 1);
        let (z, one) = (self.zero(), self.one());
        self.cell_row(Fp::from_u64(value.into()), |b| [z, b, one - b, z])
    }
    pub fn equal(&self, x: W, y: W) {
        let d = x - y;
        if let Some(c) = d.k {
            if c != Fp::ZERO {
                self.fail();
            }
            return;
        }
        let z = d.e.zero();
        self.assert([z, z, z, d]);
    }
    pub fn equal_e(&self, x: E, y: E) {
        for (a, b) in x.0.into_iter().zip(y.0) {
            self.equal(a, b);
        }
    }
    /// Inverse witness, constrained by `x inv = 1`.
    pub fn inverse(&'a self, x: W<'a>) -> W<'a> {
        if let Some(c) = x.k {
            return self.k(c.inv().unwrap_or_else(|| {
                self.fail();
                Fp::ZERO
            }));
        }
        let (z, one) = (self.zero(), self.one());
        let value = base(x.v).inv().unwrap_or_default();
        self.cell_row(value, |i| [z, x, i, one])
    }
    /// Three cells equal to an extension linear form, in one aligned
    /// triple of the control stream.
    pub fn materialize_e(&'a self, x: E<'a>) -> E<'a> {
        self.layout.borrow_mut().align3();
        E(x.0.map(|w| self.materialize(w)))
    }
    /// Whether the current stream is the control stream.
    pub fn in_control(&self) -> bool {
        self.layout.borrow().current.is_none()
    }
    /// A cell equal to a linear form, so later rows read one entry.
    pub fn materialize(&'a self, w: W<'a>) -> W<'a> {
        if w.k.is_some() {
            return w;
        }
        let y = self.input(base(w.v));
        self.equal(y, w);
        y
    }
    pub fn nonzero(&'a self, x: W<'a>) {
        let _ = self.inverse(x);
    }
    /// Little-endian bits with an exact recomposition below `2^n`.
    pub fn bits(&'a self, x: W<'a>, n: usize) -> Vec<W<'a>> {
        let value = base(x.v).as_u64();
        let bits: Vec<_> = (0..n).map(|i| self.bit(value >> i & 1 == 1)).collect();
        let sum = bits
            .iter()
            .rev()
            .fold(self.zero(), |acc, &b| acc * Fp::TWO + b);
        self.equal(sum, x);
        bits
    }
    /// Exclude `2^32 - 1` for a 32-bit window.
    pub fn not_all_ones(&'a self, bits: &[W<'a>]) {
        let word = bits
            .iter()
            .rev()
            .fold(self.zero(), |acc, &b| acc * Fp::TWO + b);
        self.nonzero(word - self.k(Fp::from_u64(0xffff_ffff)));
    }
    /// Canonical 64-bit decomposition, also excluding `p - 1`.
    pub fn canonical(&'a self, x: W<'a>) -> Vec<W<'a>> {
        let bits = self.bits(x, 64);
        self.not_all_ones(&bits[32..]);
        bits
    }
    pub fn enter(&self, round: usize, j: usize) {
        self.layout.borrow_mut().enter(round, j);
    }
    pub fn leave(&self) {
        self.layout.borrow_mut().leave();
    }
}

/// Operands with more cells per coordinate are materialized in control.
const MATERIALIZE: u16 = 12;

pub(super) fn base(v: Ef) -> Fp {
    v.0[0]
}

impl W<'_> {
    pub fn linear(self, rhs: Self, f: Fp) -> Self {
        if f == Fp::ZERO {
            return self;
        }
        if self.k == Some(Fp::ZERO) && f == Fp::ONE {
            return rhs;
        }
        let k = match (self.k, rhs.k) {
            (Some(a), Some(b)) => Some(a + b * f),
            _ => None,
        };
        if let Some(c) = k {
            return self.e.k(c);
        }
        Self {
            e: self.e,
            v: self.v + rhs.v * f,
            k,
            id: self.e.op(Op::Linear(self.id, rhs.id, f)),
            n: self.n.saturating_add(rhs.n),
        }
    }
}
impl core::ops::Add for W<'_> {
    type Output = Self;
    fn add(self, b: Self) -> Self {
        self.linear(b, Fp::ONE)
    }
}
impl core::ops::Sub for W<'_> {
    type Output = Self;
    fn sub(self, b: Self) -> Self {
        self.linear(b, Fp::MINUS_ONE)
    }
}
impl core::ops::Neg for W<'_> {
    type Output = Self;
    fn neg(self) -> Self {
        self.e.zero() - self
    }
}
impl core::ops::Mul<Fp> for W<'_> {
    type Output = Self;
    fn mul(self, f: Fp) -> Self {
        if f == Fp::ONE {
            return self;
        }
        self.e.zero().linear(self, f)
    }
}
impl core::ops::Mul for W<'_> {
    type Output = Self;
    fn mul(self, b: Self) -> Self {
        match (self.k, b.k) {
            (Some(c), _) => b * c,
            (_, Some(c)) => self * c,
            _ => self.e.product(self, b),
        }
    }
}
impl core::ops::AddAssign for W<'_> {
    fn add_assign(&mut self, b: Self) {
        *self = *self + b;
    }
}

/// Extension element as three base wires, `u^3 = u + 1`.
#[derive(Clone, Copy)]
pub(super) struct E<'a>(pub [W<'a>; 3]);
impl<'a> E<'a> {
    pub fn k(e: &'a Engine<'a>, c: Ef) -> Self {
        Self(c.0.map(|x| e.k(x)))
    }
    pub fn zero(e: &'a Engine<'a>) -> Self {
        Self([e.zero(); 3])
    }
    pub fn one(e: &'a Engine<'a>) -> Self {
        Self([e.one(), e.zero(), e.zero()])
    }
    pub fn e(&self) -> &'a Engine<'a> {
        self.0[0].e
    }
    pub fn constant(&self) -> Option<Ef> {
        Some(Ef([self.0[0].k?, self.0[1].k?, self.0[2].k?]))
    }
    fn in_base(&self) -> bool {
        self.0[1].k == Some(Fp::ZERO) && self.0[2].k == Some(Fp::ZERO)
    }
    pub fn scale(self, f: Fp) -> Self {
        Self(self.0.map(|w| w * f))
    }
    pub fn double(self) -> Self {
        self + self
    }
    pub fn mul_k(self, c: Ef) -> Self {
        let e = self.e();
        let mut out = [e.zero(); 3];
        let mut cu = c;
        for x in self.0 {
            for (o, f) in out.iter_mut().zip(cu.0) {
                *o = o.linear(x, f);
            }
            cu *= Ef([Fp::ZERO, Fp::ONE, Fp::ZERO]);
        }
        Self(out)
    }
    pub fn mul_w(self, w: W<'a>) -> Self {
        Self(self.0.map(|x| x * w))
    }
    pub fn square(self) -> Self {
        self * self
    }
    /// Five-point product in quotient form. Cells `c0, c1, c2, t0, t1`
    /// satisfy `a(x) b(x) = c(x) + (x^3 - x - 1)(t0 + t1 x)` at `0, 1, -1,
    /// 2` and on leading coefficients, so `c = a b` in the extension and
    /// every output coordinate is a single cell.
    fn toom(a: [W<'a>; 3], b: [W<'a>; 3]) -> Self {
        let e = a[0].e;
        let ev = |x: [W<'a>; 3]| {
            [
                x[0],
                x[0] + x[1] + x[2],
                x[0] - x[1] + x[2],
                x[0] + x[1] * Fp::TWO + x[2] * Fp::from_u64(4),
                x[2],
            ]
        };
        let (pa, pb) = (ev(a), ev(b));
        let (x, y) = (a.map(|w| base(w.v)), b.map(|w| base(w.v)));
        let p = |k: usize| {
            (0..3)
                .filter_map(|i| k.checked_sub(i).filter(|&j| j < 3).map(|j| x[i] * y[j]))
                .sum::<Fp>()
        };
        let (t0, t1) = (p(3), p(4));
        let values = [p(0) + t0, p(1) + t0 + t1, p(2) + t1, t0, t1];
        let slots = e.layout.borrow_mut().octet();
        let w: [W<'a>; 5] = core::array::from_fn(|i| e.alloc(slots[i], values[i]));
        let [c0, c1, c2, t0, t1] = w;
        let q = [
            c0 - t0,
            c0 + c1 + c2 - t0 - t1,
            c0 - c1 + c2 - t0 + t1,
            c0 + c1 * Fp::TWO + c2 * Fp::from_u64(4) + t0 * Fp::from_u64(5) + t1 * Fp::from_u64(10),
            t1,
        ];
        let z = e.zero();
        for i in 0..5 {
            e.row_at(slots[i], [z, pa[i], pb[i], q[i]]);
            e.count(|c| c.products += 1);
        }
        Self([c0, c1, c2])
    }
}
impl core::ops::Add for E<'_> {
    type Output = Self;
    fn add(self, b: Self) -> Self {
        Self([self.0[0] + b.0[0], self.0[1] + b.0[1], self.0[2] + b.0[2]])
    }
}
impl core::ops::Sub for E<'_> {
    type Output = Self;
    fn sub(self, b: Self) -> Self {
        Self([self.0[0] - b.0[0], self.0[1] - b.0[1], self.0[2] - b.0[2]])
    }
}
impl core::ops::Neg for E<'_> {
    type Output = Self;
    fn neg(self) -> Self {
        Self(self.0.map(|x| -x))
    }
}
impl core::ops::Mul for E<'_> {
    type Output = Self;
    fn mul(self, b: Self) -> Self {
        if let Some(c) = self.constant() {
            return b.mul_k(c);
        }
        if let Some(c) = b.constant() {
            return self.mul_k(c);
        }
        if self.in_base() {
            return b.mul_w(self.0[0]);
        }
        if b.in_base() {
            return self.mul_w(b.0[0]);
        }
        // Control has free single slots: give wide operands their own cells.
        let e = self.e();
        let wide = |x: &Self| x.0.iter().map(|w| w.n).max().unwrap_or(0) > MATERIALIZE;
        let (a, b) = if e.in_control() {
            (
                if wide(&self) {
                    e.materialize_e(self)
                } else {
                    self
                },
                if wide(&b) { e.materialize_e(b) } else { b },
            )
        } else {
            (self, b)
        };
        Self::toom(a.0, b.0)
    }
}
impl core::ops::AddAssign for E<'_> {
    fn add_assign(&mut self, b: Self) {
        *self = *self + b;
    }
}

/// Proof stream. Absent in dry and projection runs, which read zeros.
pub(super) struct Reader<'b> {
    pub bytes: Option<&'b [u8]>,
}
impl Reader<'_> {
    pub fn take<const N: usize>(&mut self) -> Result<[u8; N]> {
        let Some(b) = self.bytes else {
            return Ok([0; N]);
        };
        let (x, tail) = b.split_first_chunk().ok_or(Invalid)?;
        self.bytes = Some(tail);
        Ok(*x)
    }
    pub fn base<'a>(&mut self, e: &'a Engine<'a>) -> Result<W<'a>> {
        Ok(e.input(Fp::from_be_bytes(&self.take()?).ok_or(Invalid)?))
    }
    pub fn ext<'a>(&mut self, e: &'a Engine<'a>) -> Result<E<'a>> {
        let v = Ef::from_be_bytes(&self.take()?).ok_or(Invalid)?;
        if e.in_control() {
            e.layout.borrow_mut().align3();
        }
        Ok(E(v.0.map(|x| e.input(x))))
    }
    pub fn exts<'a, const N: usize>(&mut self, e: &'a Engine<'a>) -> Result<[E<'a>; N]> {
        let mut out = [E::zero(e); N];
        for x in &mut out {
            *x = self.ext(e)?;
        }
        Ok(out)
    }
    pub fn digest<'a>(&mut self, e: &'a Engine<'a>) -> Result<[W<'a>; 4]> {
        let mut out = [e.zero(); 4];
        for w in &mut out {
            *w = self.base(e)?;
        }
        Ok(out)
    }
}
