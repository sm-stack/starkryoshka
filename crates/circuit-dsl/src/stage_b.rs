//! Stage B's fixed arithmetic program. Each row checks X^5 + A B = Y.
//! The four columns are linear maps of a single witness with slot zero
//! fixed to one. The prover applies their transposes to the terminal
//! equality vector. The reference projection evaluates the maps forward.
//! Production verifies their compiled tensor contraction in wrapper-core.
mod channel;
mod inner;
mod pcs;
#[cfg(feature = "prover")]
mod trace;
#[cfg(feature = "prover")]
pub use trace::Trace;

use channel::Channel;
use core::{
    cell::Cell,
    ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign},
};
use starkryoshka_field::Fp;
use starkryoshka_gkr::zerocheck::{Gates, ONE, POWER5, Term};
use starkryoshka_whir::{WhirParams, WrapMode};

type Result<T> = core::result::Result<T, Invalid>;
/// Invalid proof, trace, dimensions or unsupported retry.
#[derive(Debug, Clone, Copy)]
pub struct Invalid;

/// Logarithm of the committed witness and virtual row domains.
pub const LOG: u8 = 17;
/// Size of the single committed table.
pub const SIZE: usize = 1 << LOG;
/// Four terminal column evaluations.
pub const WIDTH: usize = 4;

/// Row polynomial, with the equality weight supplied by Zerocheck.
#[must_use]
pub fn gates() -> Gates<'static> {
    Gates {
        width: 4,
        terms: &[
            Term {
                gate: 0,
                left: 0,
                right: POWER5,
                coefficient: Fp::ONE,
            },
            Term {
                gate: 0,
                left: 1,
                right: 2,
                coefficient: Fp::ONE,
            },
            Term {
                gate: 0,
                left: 3,
                right: ONE,
                coefficient: Fp::MINUS_ONE,
            },
        ],
    }
}

/// Public parameters supplied by the trusted wrapper policy.
#[derive(Clone, Copy)]
pub struct Program {
    /// Inner schedule.
    pub params: WhirParams<'static>,
    /// Inner fixture flag.
    pub fast: bool,
    /// Adapter identifier, program key and output hash.
    pub public: [u8; 65],
}
/// Fixed program dimensions before power-of-two padding.
#[derive(Default, Clone, Copy, Debug, PartialEq, Eq)]
pub struct Counts {
    /// Committed fields including the constant, proof, bits and gate outputs.
    pub cells: usize,
    /// Virtual rows, including assertions.
    pub rows: usize,
    /// Number of Poseidon2 S-box output cells.
    pub fifth: usize,
    /// Products with a fresh output wire.
    pub products: usize,
    /// Boolean witnesses.
    pub bits: usize,
}

// Transcript and leaf permutations occupy fixed prefixes. Each original
// draw gets a 12-tile path, independently of Merkle deduplication. Short
// paths use their spare tile for the last permutation of the leaf sponge.
// Bands align ordinary product rows with their output witness slots.
#[derive(Default, Clone, Copy)]
struct Layout {
    control: usize,
    assertions: usize,
    transcript: usize,
    query_start: usize,
    path_start: usize,
    path_tile: Option<usize>,
    path_lane: usize,
    pending: usize,
    band: Option<(usize, usize)>,
    cubic: usize,
    powers: usize,
    wide_bits: usize,
    nonces: usize,
    query_row: usize,
    query: Option<(usize, usize)>,
    last: usize,
    overflow: bool,
}
impl Layout {
    fn allocate(&mut self, fifth: bool) -> usize {
        let slot = if fifth {
            let i = if let Some(tile) = self.path_tile {
                self.overflow |= self.path_lane >= 121;
                self.path_lane += 1;
                128 * tile + self.path_lane - 1
            } else if self.query.is_some() {
                let p = self.query_start * 128 + self.pending / 121 * 128 + self.pending % 121;
                self.overflow |= p >= self.path_start * 128;
                p
            } else {
                let i = 224 * 128 + self.transcript / 121 * 128 + self.transcript % 121;
                self.overflow |= i >= self.query_start * 128;
                self.transcript += 1;
                i
            };
            if self.query.is_some() && self.path_tile.is_none() {
                self.pending += 1;
            }
            i
        } else if let Some((pos, limit)) = &mut self.band {
            self.overflow |= *pos >= *limit;
            *pos += 1;
            *pos - 1
        } else if let Some((j, c)) = &mut self.query {
            self.overflow |= *j > 32 || *c >= 384;
            *c += 1;
            QUERY_BASE + 512 * *j + *c - 1
        } else {
            self.overflow |= self.control >= 1536;
            self.control += 1;
            self.control - 1
        };
        // Invalid schedules must fail closed, including in the dry run.
        self.overflow |= slot >= SIZE;
        let slot = slot.min(SIZE - 1);
        self.last = slot;
        slot
    }
}
const QUERY_BASE: usize = 11264;
struct Projection<'a> {
    low: &'a [Fp],
    poly: &'a [Fp],
    point: &'a [Fp],
    mix: [Fp; WIDTH],
    sum: Cell<Fp>,
}
struct Engine<'a> {
    counts: Cell<Counts>,
    layout: Cell<Layout>,
    projection: Option<Projection<'a>>,
    #[cfg(feature = "prover")]
    trace: core::cell::RefCell<Trace>,
}
#[derive(Clone, Copy)]
struct W<'a> {
    e: &'a Engine<'a>,
    v: Fp,
    #[cfg(feature = "prover")]
    id: usize,
}
type Pair<'a> = [W<'a>; 2];
fn eq(i: usize, point: &[Fp]) -> Fp {
    point
        .iter()
        .enumerate()
        .map(|(j, &x)| if i >> j & 1 == 0 { Fp::ONE - x } else { x })
        .product()
}
impl<'a> Engine<'a> {
    fn new(projection: Option<Projection<'a>>) -> Self {
        Self {
            counts: Cell::new(Counts::default()),
            layout: Cell::default(),
            projection,
            #[cfg(feature = "prover")]
            trace: core::cell::RefCell::new(Trace::default()),
        }
    }
    fn count_product(&self) {
        self.count(|c| c.products += 1);
    }
    fn count(&self, f: impl FnOnce(&mut Counts)) {
        let mut n = self.counts.get();
        f(&mut n);
        self.counts.set(n);
    }
    fn input(&'a self, value: Fp) -> W<'a> {
        self.allocate(value, false)
    }
    fn query(&self, j: Option<usize>) {
        let mut l = self.layout.get();
        l.path_tile = None;
        l.query_row = 0;
        l.query = j.map(|i| (i, 0));
        self.layout.set(l);
    }
    fn band(&self, start: usize, width: usize) {
        let mut l = self.layout.get();
        l.band = Some((start, start + width));
        self.layout.set(l);
    }
    fn resume(&self) {
        let mut l = self.layout.get();
        l.band = None;
        self.layout.set(l);
    }
    fn allocate(&'a self, value: Fp, fifth: bool) -> W<'a> {
        let mut l = self.layout.get();
        let i = l.allocate(fifth);
        self.layout.set(l);
        self.count(|c| c.cells += 1);
        let v = self.projection.as_ref().map_or(value, |p| {
            p.low[i % p.low.len()] * p.poly.get(i / p.low.len()).copied().unwrap_or_default()
        });
        W {
            e: self,
            v,
            #[cfg(feature = "prover")]
            id: if self.projection.is_none() {
                self.trace.borrow_mut().input(i, v)
            } else {
                0
            },
        }
    }
    fn one(&'a self) -> W<'a> {
        W {
            e: self,
            v: self
                .projection
                .as_ref()
                .map_or(Fp::ONE, |p| p.low[0] * p.poly[0]),
            #[cfg(feature = "prover")]
            id: 0,
        }
    }
    fn zero(&'a self) -> W<'a> {
        W {
            e: self,
            v: Fp::ZERO,
            #[cfg(feature = "prover")]
            id: 1,
        }
    }
    fn k(&'a self, x: Fp) -> W<'a> {
        self.one() * x
    }
    fn row(&self, cols: [W; WIDTH]) {
        let mut l = self.layout.get();
        let i = if let Some((j, _)) = l.query {
            l.overflow |= l.query_row >= 32;
            l.query_row += 1;
            QUERY_BASE + 512 * j + 480 + l.query_row - 1
        } else {
            l.overflow |= l.assertions >= 512;
            l.assertions += 1;
            28160 + l.assertions - 1
        };
        self.layout.set(l);
        self.at(i, cols);
    }
    fn output(&self, cols: [W; WIDTH]) {
        self.at(self.layout.get().last, cols);
    }
    fn at(&self, i: usize, cols: [W; WIDTH]) {
        if let Some(p) = &self.projection {
            let v: Fp = cols.iter().zip(p.mix).map(|(w, m)| w.v * m).sum();
            p.sum.set(p.sum.get() + eq(i, p.point) * v);
        }
        #[cfg(feature = "prover")]
        if self.projection.is_none() {
            self.trace.borrow_mut().rows.push((i, cols.map(|x| x.id)));
        }
        self.count(|c| c.rows += 1);
    }
    fn equal(&self, x: W, y: W) {
        self.row([self.zero(), x, self.one(), y]);
    }
    fn nonzero(&'a self, x: W<'a>) {
        let inv = self.input(if self.projection.is_some() {
            Fp::ZERO
        } else {
            x.v.inv().unwrap_or_default()
        });
        self.row([self.zero(), x, inv, self.one()]);
    }
    fn bits(&'a self, x: W<'a>, n: usize) -> [W<'a>; 191] {
        let mut l = self.layout.get();
        let (offset, width) = if n == 64 {
            l.nonces += 1;
            (6400 + 64 * (l.nonces - 1), 64)
        } else {
            l.wide_bits += 1;
            (4608 + 256 * (l.wide_bits - 1), 256)
        };
        l.overflow |= l.nonces > 2 || l.wide_bits > 7;
        self.layout.set(l);
        self.band(offset, width);
        let limbs = x.v.to_canonical_limbs();
        let mut bits = [self.zero(); 191];
        let mut sum = self.zero();
        for i in (0..n).rev() {
            let b = self.input(Fp::from_u64((limbs[i / 64] >> (i % 64)) & 1));
            self.output([self.zero(), b, self.one() - b, self.zero()]);
            bits[i] = b;
            sum = sum + sum + b;
        }
        self.resume();
        self.count(|c| c.bits += n);
        self.equal(sum, x);
        bits
    }
}
impl W<'_> {
    fn fifth(self) -> Self {
        let z = self.e.zero();
        let y = self.e.allocate(self.v.square().square() * self.v, true);
        self.e.output([self, z, z, y]);
        self.e.count(|c| c.fifth += 1);
        y
    }
    fn linear(self, rhs: Self, f: Fp) -> Self {
        Self {
            v: self.v + rhs.v * f,
            e: self.e,
            #[cfg(feature = "prover")]
            id: if self.e.projection.is_none() {
                self.e.trace.borrow_mut().linear(self.id, rhs.id, f)
            } else {
                0
            },
        }
    }
}
impl Add for W<'_> {
    type Output = Self;
    fn add(self, b: Self) -> Self {
        self.linear(b, Fp::ONE)
    }
}
impl Sub for W<'_> {
    type Output = Self;
    fn sub(self, b: Self) -> Self {
        self.linear(b, Fp::MINUS_ONE)
    }
}
impl Neg for W<'_> {
    type Output = Self;
    fn neg(self) -> Self {
        self.e.zero() - self
    }
}
impl Mul<Fp> for W<'_> {
    type Output = Self;
    fn mul(self, b: Fp) -> Self {
        self.e.zero().linear(self, b)
    }
}
impl Mul for W<'_> {
    type Output = Self;
    fn mul(self, b: Self) -> Self {
        let y = self.e.input(self.v * b.v);
        self.e.output([self.e.zero(), self, b, y]);
        self.e.count_product();
        y
    }
}
impl AddAssign for W<'_> {
    fn add_assign(&mut self, b: Self) {
        *self = *self + b;
    }
}
impl SubAssign for W<'_> {
    fn sub_assign(&mut self, b: Self) {
        *self = *self - b;
    }
}
impl MulAssign for W<'_> {
    fn mul_assign(&mut self, b: Self) {
        *self = *self * b;
    }
}
fn lerp<'a>(x: W<'a>, y: W<'a>, r: W<'a>) -> W<'a> {
    x + r * (y - x)
}

struct Reader<'b> {
    bytes: Option<&'b [u8]>,
}
impl Reader<'_> {
    fn take<const N: usize>(&mut self) -> Result<[u8; N]> {
        let Some(b) = self.bytes else {
            return Ok([0; N]);
        };
        let (x, tail) = b.split_first_chunk().ok_or(Invalid)?;
        self.bytes = Some(tail);
        Ok(*x)
    }
    fn field<'a>(&mut self, e: &'a Engine<'a>) -> Result<W<'a>> {
        Ok(e.input(Fp::from_be_bytes(&self.take()?).ok_or(Invalid)?))
    }
    fn fields<'a, const N: usize>(&mut self, e: &'a Engine<'a>) -> Result<[W<'a>; N]> {
        let mut a = [e.zero(); N];
        for w in &mut a {
            *w = self.field(e)?;
        }
        Ok(a)
    }
}
fn index(i: usize) -> u32 {
    u32::try_from(i).unwrap_or(u32::MAX)
}
impl Program {
    fn run(self, e: &Engine, bytes: Option<&[u8]>) -> Result<Counts> {
        self.params.validate().map_err(|_| Invalid)?;
        if self.params.log_degree != 16
            || self.params.hash_size_bits != 382
            || self.params.folding_factors.len() != 2
            || self.params.domain_shrink != [1, 1]
        {
            return Err(Invalid);
        }
        e.layout.set(Layout {
            path_start: if self.params.wrap_mode == WrapMode::Zk {
                609
            } else {
                536
            },
            query_start: if self.params.wrap_mode == WrapMode::Zk {
                459
            } else {
                407
            },
            ..Layout::default()
        });
        let mut r = Reader { bytes };
        let _unit = e.input(Fp::ONE);
        let root = r.fields(e)?;
        let opening = self.inner(e, &mut r, root)?;
        self.pcs(e, &mut r, root, &opening)?;
        let n = e.counts.get();
        if e.layout.get().overflow
            || n.cells > SIZE
            || n.rows > SIZE
            || r.bytes.is_some_and(|b| !b.is_empty())
        {
            return Err(Invalid);
        }
        Ok(n)
    }
    /// Evaluate the batched wiring on the WHIR terminal tensor.
    /// # Errors
    /// Rejects wrong dimensions or invalid public statements.
    pub fn project(self, point: &[Fp], mix: [Fp; WIDTH], coins: &[Fp], poly: &[Fp]) -> Result<Fp> {
        if point.len() != LOG as usize || coins.len() > 10 || poly.len() != SIZE >> coins.len() {
            return Err(Invalid);
        }
        #[expect(
            clippy::large_stack_arrays,
            reason = "bounded 24 KiB low tensor for allocation-free verification"
        )]
        let mut low = [Fp::ZERO; 1024];
        let low = &mut low[..1 << coins.len()];
        for (i, x) in low.iter_mut().enumerate() {
            *x = eq(i, coins);
        }
        let e = Engine::new(Some(Projection {
            low,
            poly,
            point,
            mix,
            sum: Cell::new(Fp::ZERO),
        }));
        self.run(&e, None)?;
        Ok(e.projection.as_ref().ok_or(Invalid)?.sum.get())
    }
}
