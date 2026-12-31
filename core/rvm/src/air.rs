//! Batched row constraints and the lookup bus.
//!
//! The relation is written once over [`Arith`]. The prover and the verifier
//! run it on field elements, the recursion program on cells of a circuit.
//!
//! Blocks are disjoint, so at every row at most one chip has a nonzero
//! selector. All chips therefore share the same powers of `alpha`. The
//! lookup argument is active on every row and uses higher powers.
//!
//! Every constraint has degree at most [`crate::layout::DEGREE`] in the row
//! variables, counting selectors and the row index.
#![allow(
    clippy::many_single_char_names,
    clippy::needless_range_loop,
    clippy::similar_names,
    reason = "protocol notation indexes lanes and coordinates"
)]

use crate::gadgets::{U, U2, full_key, partial_key, sbox, twiddle};
use starkryoshka_field::{Ef, Fp, poseidon2_keys::DIAG_16};
use starkryoshka_merkle::quaternary::{LEAF, LEAF16, NODE};
use starkryoshka_transcript::poseidon2::Digest;

use crate::layout::{
    ADDRESS_BITS, AUX_END, CHUNK, CHUNKS_PER_PERM, COLS, INV, Layout, NEXT_COLS, PAIRS, PORTS, SUM,
    TERMS, bus, ctl, digits, equality, fold, p2, sbox as seventh, sel, small, subgroup,
};

/// Logarithm of the values in one coset fold.
pub const FOLD_LOG: usize = 4;
/// Upper bound on the constraints of one chip.
pub const CHIP_CONSTRAINTS: usize = 68;
/// Distinct powers of `alpha`: the chips, the pairs, the sum and its start.
pub const CONSTRAINTS: usize = CHIP_CONSTRAINTS + PAIRS + 2;
/// Public words of a statement.
pub const PUBLIC_WORDS: usize = 9;
/// First public cell. The cells before it hold `0, 1, u, u^2`.
pub const PUBLIC_CELL: usize = 4;
/// First capacity lane of the program hash.
pub const HASH_TAG: Fp = Fp::from_u64(0x5256_4d5f_5052_4f47);
/// First capacity lane of the transcript.
pub const TRANSCRIPT_TAG: Fp = Fp::from_u64(0x5256_4d5f_4653_0002);

/// Arithmetic of the extension field, on values or on circuit cells.
pub trait Arith {
    /// A field element.
    type V: Copy;
    /// A constant.
    fn constant(&mut self, c: Ef) -> Self::V;
    /// `a b + d`.
    fn fma(&mut self, a: Self::V, b: Self::V, d: Self::V) -> Self::V;
    /// `d` plus the sum of all products.
    fn dot(&mut self, pairs: &[(Self::V, Self::V)], d: Self::V) -> Self::V;
    /// `(x + k)^7`.
    fn seventh(&mut self, x: Self::V, k: Fp) -> Self::V;
    /// Whether a selector is known to vanish.
    fn absent(&self, _: Self::V) -> bool {
        false
    }
    /// A base constant.
    fn base(&mut self, c: Fp) -> Self::V {
        self.constant(Ef::from_base(c))
    }
    /// Zero.
    fn zero(&mut self) -> Self::V {
        self.constant(Ef::ZERO)
    }
    /// One.
    fn one(&mut self) -> Self::V {
        self.constant(Ef::ONE)
    }
    /// `a b`.
    fn mul(&mut self, a: Self::V, b: Self::V) -> Self::V {
        let zero = self.zero();
        self.fma(a, b, zero)
    }
    /// `a + b`. The circuit retains the original fused gate.
    fn add(&mut self, a: Self::V, b: Self::V) -> Self::V {
        let unit = self.one();
        self.fma(unit, a, b)
    }
    /// `a - b`.
    fn sub(&mut self, a: Self::V, b: Self::V) -> Self::V {
        let minus = self.base(Fp::MINUS_ONE);
        self.fma(minus, b, a)
    }
    /// Sum of up to sixteen values.
    fn sum(&mut self, v: &[Self::V]) -> Self::V {
        let one = self.one();
        let Some((&first, rest)) = v.split_first() else {
            return self.zero();
        };
        let mut pairs = [(one, one); PORTS];
        for (p, &x) in pairs.iter_mut().zip(rest) {
            p.1 = x;
        }
        self.dot(&pairs[..rest.len()], first)
    }
    /// Linear combination with base coefficients.
    fn linear<const N: usize>(&mut self, terms: [(Fp, Self::V); N], d: Self::V) -> Self::V {
        let pairs = terms.map(|(c, v)| (self.base(c), v));
        self.dot(&pairs, d)
    }
}

/// Direct evaluation.
pub struct Native;

impl Arith for Native {
    type V = Ef;
    fn constant(&mut self, c: Ef) -> Ef {
        c
    }
    fn add(&mut self, a: Ef, b: Ef) -> Ef {
        a + b
    }
    fn fma(&mut self, a: Ef, b: Ef, d: Ef) -> Ef {
        a * b + d
    }
    fn dot(&mut self, pairs: &[(Ef, Ef)], d: Ef) -> Ef {
        pairs.iter().fold(d, |v, &(a, b)| v + a * b)
    }
    fn seventh(&mut self, x: Ef, k: Fp) -> Ef {
        sbox(x + k)
    }
    fn absent(&self, v: Ef) -> bool {
        v == Ef::ZERO
    }
}

/// Opened values at one point.
#[derive(Clone, Copy)]
pub struct Row<V> {
    /// Columns fixed before the bus challenges.
    pub main: [V; COLS],
    /// Leading `main` columns of the next row.
    pub next: [V; NEXT_COLS],
    /// Running sum.
    pub sum: [V; 3],
    /// Sums of two lookup terms each.
    pub pairs: [[V; 3]; PAIRS],
    /// Running sum of the next row.
    pub sum_next: [V; 3],
}

impl<V: Copy> Row<V> {
    /// Arrange the columns of both tables.
    #[must_use]
    pub fn new(
        main: impl Fn(usize) -> V,
        next: impl Fn(usize) -> V,
        aux: impl Fn(usize) -> V,
        aux_next: impl Fn(usize) -> V,
    ) -> Self {
        const { assert!(AUX_END <= COLS) };
        Self {
            main: core::array::from_fn(main),
            next: core::array::from_fn(next),
            sum: core::array::from_fn(|i| aux(SUM + i)),
            pairs: core::array::from_fn(|k| core::array::from_fn(|i| aux(INV + 3 * k + i))),
            sum_next: core::array::from_fn(|i| aux_next(SUM + i)),
        }
    }
}

/// Challenges and public values of the constraint polynomial.
#[derive(Clone, Copy, Debug)]
pub struct Relation<V> {
    /// Powers of `alpha`.
    pub alpha: [V; CONSTRAINTS],
    /// Powers of `beta`.
    pub beta: [V; bus::WIDTH],
    /// Pole of the lookup argument.
    pub gamma: V,
    /// Public side of the bus.
    pub public: V,
    /// Program digest.
    pub program: [V; 4],
}

fn powers<A: Arith, const N: usize>(a: &mut A, x: A::V) -> [A::V; N] {
    let mut v = a.one();
    let mut first = true;
    [(); N].map(|()| {
        if !first {
            v = a.mul(v, x);
        }
        first = false;
        v
    })
}

impl<V: Copy> Relation<V> {
    /// Bind the statement. `inverse` computes a reciprocal, which exists
    /// unless a public tuple hits the pole.
    pub fn new<A: Arith<V = V>, M: Air>(
        a: &mut A,
        air: &M,
        program: [V; 4],
        public: &[V; PUBLIC_WORDS],
        [beta, gamma]: [V; 2],
        alpha: V,
        mut inverse: impl FnMut(&mut A, V) -> Option<V>,
    ) -> Option<Self> {
        let beta: [V; bus::WIDTH] = powers(a, beta);
        let public = air.public_sum(a, public, &beta, gamma, &mut inverse)?;
        Some(Self {
            alpha: powers(a, alpha),
            beta,
            gamma,
            public,
            program,
        })
    }
}

/// A reciprocal, which does not exist at a pole.
pub type Inverse<'f, A> = dyn FnMut(&mut A, <A as Arith>::V) -> Option<<A as Arith>::V> + 'f;

/// A relation that the two-tree proof system proves and the recursion
/// program verifies: one `main` table of [`COLS`] columns, of which the
/// leading [`NEXT_COLS`] are also read at the next row, constraints of
/// degree at most [`DEGREE`](crate::layout::DEGREE) batched by the powers of
/// `alpha` below [`CHIP_CONSTRAINTS`], and [`TERMS`] lookup terms per row on
/// a bus that the public words balance.
///
/// Everything is written once over [`Arith`], so the prover, the native
/// verifier and the recursion program evaluate the same relation. The
/// generic machine is [`Layout`]; a dedicated circuit implements this trait
/// and is shrunk by [`crate::recursion::shrink`] onto the same machines.
///
/// Selectors are multilinear in the row bits: [`Air::selectors_at_point`]
/// is the extension of [`Air::selectors_at_row`]. Slots [`sel::FIRST`] and
/// [`sel::LAST`] must hold the indicators of the first and last row, which
/// start and end the running sum of the bus.
pub trait Air: Copy + Sync + PartialEq + core::fmt::Debug + 'static {
    /// Bytes of the relation in the protocol description.
    type Id: AsRef<[u8]>;
    /// Logarithm of the trace height.
    fn row_log(&self) -> usize;
    /// Whether the parameters describe a valid relation.
    fn is_valid(&self) -> bool;
    /// Bytes that identify the relation in the protocol description.
    fn id(&self) -> Self::Id;
    /// A tag appended to the protocol description, so that no two
    /// relations share a description. Mandatory: every relation except the
    /// generic machine ([`Layout`], whose tag is empty) must return a
    /// nonempty tag, and [`crate::Key::description`] refuses a key that
    /// breaks this rule either way.
    fn tag(&self) -> &'static [u8];
    /// Selectors at one row.
    fn selectors_at_row(&self, row: usize) -> [Ef; sel::COUNT];
    /// Selectors at a verifier point.
    fn selectors_at_point<A: Arith>(&self, a: &mut A, point: &[A::V]) -> [A::V; sel::COUNT];
    /// The public side of the bus: minus the sum of the lookup terms of all
    /// rows. `inverse` computes a reciprocal.
    fn public_sum<A: Arith>(
        &self,
        a: &mut A,
        public: &[A::V; PUBLIC_WORDS],
        beta: &[A::V; bus::WIDTH],
        gamma: A::V,
        inverse: &mut Inverse<'_, A>,
    ) -> Option<A::V>;
    /// Lookup terms of one row.
    fn terms<A: Arith>(
        &self,
        a: &mut A,
        row: &Row<A::V>,
        s: &[A::V; sel::COUNT],
        r: &Relation<A::V>,
    ) -> Terms<A::V>;
    /// The batched constraints of one row. `lookups` maps the lookup terms
    /// of the row to their batched constraints; the result adds the chips.
    fn constraints<A: Arith>(
        &self,
        a: &mut A,
        row: &Row<A::V>,
        s: &[A::V; sel::COUNT],
        r: &Relation<A::V>,
        lookups: impl FnOnce(&mut A, &Terms<A::V>) -> A::V,
    ) -> A::V;
}

impl Air for Layout {
    type Id = [u8; 8 * 13];
    fn row_log(&self) -> usize {
        self.row_log
    }
    fn is_valid(&self) -> bool {
        Layout::is_valid(self)
    }
    fn id(&self) -> Self::Id {
        let mut out = [0; 8 * 13];
        for (o, x) in out.as_chunks_mut::<8>().0.iter_mut().zip(self.sizes()) {
            *o = (x as u64).to_be_bytes();
        }
        out
    }
    fn tag(&self) -> &'static [u8] {
        b""
    }
    fn selectors_at_row(&self, row: usize) -> [Ef; sel::COUNT] {
        crate::layout::selectors_at_row(self, row)
    }
    fn selectors_at_point<A: Arith>(&self, a: &mut A, point: &[A::V]) -> [A::V; sel::COUNT] {
        crate::layout::selectors_at_point(a, self, point)
    }
    fn public_sum<A: Arith>(
        &self,
        a: &mut A,
        public: &[A::V; PUBLIC_WORDS],
        beta: &[A::V; bus::WIDTH],
        gamma: A::V,
        inverse: &mut Inverse<'_, A>,
    ) -> Option<A::V> {
        let mut sum = [a.zero(); PUBLIC_WORDS];
        for (i, (s, &x)) in sum.iter_mut().zip(public).enumerate() {
            // The verifier reads the public cells.
            let minus = [Fp::MINUS_ONE, -small(PUBLIC_CELL + i)].map(|c| a.base(c));
            let value = a.mul(beta[2], x);
            let den = a.dot(&[(minus[1], beta[1]), (minus[0], value)], gamma);
            let den = a.fma(minus[0], beta[0], den);
            *s = inverse(a, den)?;
        }
        Some(a.sum(&sum))
    }
    fn terms<A: Arith>(
        &self,
        a: &mut A,
        row: &Row<A::V>,
        s: &[A::V; sel::COUNT],
        r: &Relation<A::V>,
    ) -> Terms<A::V> {
        let g = Groups::new(a, row, s);
        terms_with(a, row, s, &g, r, self)
    }
    fn constraints<A: Arith>(
        &self,
        a: &mut A,
        row: &Row<A::V>,
        s: &[A::V; sel::COUNT],
        r: &Relation<A::V>,
        lookups: impl FnOnce(&mut A, &Terms<A::V>) -> A::V,
    ) -> A::V {
        generic_constraints(a, row, s, r, self, |_| s[sel::HASH_LAST], lookups)
    }
}

/// The constraints of the generic machine. [`sel::HASH_LAST`] marks every row
/// that starts a transcript, and `hash_end` returns the selector of the one
/// that also ends the program hash.
pub(crate) fn generic_constraints<A: Arith>(
    a: &mut A,
    row: &Row<A::V>,
    s: &[A::V; sel::COUNT],
    r: &Relation<A::V>,
    l: &Layout,
    hash_end: impl FnOnce(&mut A) -> A::V,
    lookups: impl FnOnce(&mut A, &Terms<A::V>) -> A::V,
) -> A::V {
    evaluate_with(a, row, s, r, hash_end, |a, g| {
        let t = terms_with(a, row, s, g, r, l);
        lookups(a, &t)
    })
}

/// Numerators and denominators of one row.
pub struct Terms<V> {
    /// Signed multiplicities.
    pub num: [V; TERMS],
    /// Shifted tuples.
    pub den: [V; TERMS],
}

/// Short list of products.
struct Pairs<V, const N: usize> {
    list: [(V, V); N],
    len: usize,
}
impl<V: Copy, const N: usize> Pairs<V, N> {
    fn new(zero: V) -> Self {
        Self {
            list: [(zero, zero); N],
            len: 0,
        }
    }
    fn push(&mut self, a: V, b: V) {
        self.list[self.len] = (a, b);
        self.len += 1;
    }
    fn sum<A: Arith<V = V>>(&self, a: &mut A, d: V) -> V {
        a.dot(&self.list[..self.len], d)
    }
}

/// First term after the ports.
const NEXT_PORT: usize = PORTS;
/// First general term.
const LINK: usize = PORTS + 4;

/// Selector sums that several chips share.
struct Groups<V> {
    /// Rows with one address column for each port.
    wired: V,
    /// Second row of either fold.
    fold: V,
    /// First row of either fold.
    leaf: V,
    /// All rows of the program.
    program: V,
    /// Third permutation rows followed by the start of a chain: `1 - A - N`.
    stop: V,
    /// Permutation number of a third row.
    index: V,
}

impl<V: Copy> Groups<V> {
    fn new<A: Arith<V = V>>(a: &mut A, row: &Row<V>, s: &[V; sel::COUNT]) -> Self {
        let wired = a.sum(&[s[sel::GATE], s[sel::DOT], s[sel::SBOX]]);
        let fold = a.sum(&[s[sel::BASE + 1], s[sel::EXT + 1]]);
        let leaf = a.sum(&[s[sel::BASE], s[sel::EXT]]);
        let program = a.sum(&[wired, fold, leaf, s[sel::DIGITS], s[sel::EQUALITY]]);
        let one = a.one();
        let m = &row.main;
        let minus = Fp::MINUS_ONE;
        let stop = a.linear([(minus, m[p2::ABSORB]), (minus, m[p2::NODE])], one);
        let third = Fp::from_u64(3).inv().unwrap_or(Fp::ZERO);
        let shift = a.base(-Fp::TWO * third);
        let third = a.base(third);
        let index = a.fma(third, s[sel::INDEX], shift);
        Self {
            wired,
            fold,
            leaf,
            program,
            stop,
            index,
        }
    }
}

/// Lookup terms of one row.
fn terms_with<A: Arith>(
    a: &mut A,
    row: &Row<A::V>,
    s: &[A::V; sel::COUNT],
    g: &Groups<A::V>,
    r: &Relation<A::V>,
    l: &Layout,
) -> Terms<A::V> {
    let zero = a.zero();
    let mut t = Terms {
        num: [zero; TERMS],
        den: [r.gamma; TERMS],
    };
    let minus: [A::V; 5] = {
        let c = a.base(Fp::MINUS_ONE);
        core::array::from_fn(|i| a.mul(c, r.beta[i]))
    };

    ports(a, row, s, g, (r, l), &minus, &mut t);
    let reads = a.sum(&[s[sel::TRANSCRIPT], s[sel::TO_CHAIN]]);
    if !a.absent(reads) {
        rate(a, row, s, g, (r, l), reads, &mut t);
    }
    if !a.absent(g.fold) {
        requests(a, row, s, g, r, &mut t);
    }
    if !a.absent(g.program) {
        instructions(a, row, s, g, (r, l), &mut t);
    }
    program_hash(a, row, s, (r, l), &mut t);
    chains(a, row, s, g, r, &mut t);
    t
}

/// Terms of the ports.
#[expect(clippy::too_many_lines, reason = "one list of all users of a port")]
fn ports<A: Arith>(
    a: &mut A,
    row: &Row<A::V>,
    s: &[A::V; sel::COUNT],
    g: &Groups<A::V>,
    (r, l): (&Relation<A::V>, &Layout),
    minus: &[A::V; 5],
    t: &mut Terms<A::V>,
) {
    let m = &row.main;
    let (zero, one) = (a.zero(), a.one());
    let q: [A::V; 4] = core::array::from_fn(|i| m[ctl::POINTER + i]);
    let [equality, base, ext] = [s[sel::EQUALITY], s[sel::BASE], s[sel::EXT]];
    let (digits, memory, tape) = (s[sel::DIGITS], s[sel::MEMORY], s[sel::TRANSCRIPT]);

    // Each block adds its selector times a pointer to the address.
    let lead = a.sum(&[equality, g.leaf]);
    let first = a.mul(lead, q[0]);
    let two_leaves = a.dot(&[(ext, q[0]), (base, q[1])], zero);
    let steps = a.fma(equality, q[0], two_leaves);
    let from_equality: [A::V; 3] = core::array::from_fn(|i| a.mul(equality, q[i + 1]));
    let from_fold: [A::V; 5] = {
        let p = [q[0], q[1], q[2], q[3], m[fold::ROOTS]];
        p.map(|p| a.mul(g.fold, p))
    };
    let second_root = a.mul(s[sel::BASE + 1], m[fold::ROOTS + 1]);
    let batch = a.mul(base, q[2]);
    let from_digits = [q[0], q[1]].map(|p| a.mul(digits, p));
    let cells = {
        let scale = a.base(small(PORTS));
        let shift = a.base(-small(PORTS * l.memory_start()));
        let first = a.fma(scale, s[sel::INDEX], shift);
        a.mul(memory, first)
    };
    let tape_out = {
        let block = tape_block(a, g, l);
        let first = a.base(small(l.tape_out()));
        let address = a.sum(&[block, first]);
        a.mul(tape, address)
    };
    let fixed = a.sub(r.gamma, one);
    for k in 0..PORTS {
        let [step, back] = [small(k), -small(6)].map(|c| a.base(c));
        let mut p = Pairs::<A::V, 14>::new(zero);
        let mut n = Pairs::<A::V, 8>::new(zero);
        p.push(memory, step);
        p.push(one, cells);
        if k < 12 {
            p.push(g.wired, m[ctl::ADDRESS + k]);
            n.push(one, g.wired);
            n.push(one, equality);
        } else {
            let wired = a.sum(&[s[sel::GATE], s[sel::DOT]]);
            p.push(wired, m[ctl::ADDRESS + k]);
            n.push(one, wired);
            let offset = a.base(small(k - p2::OUT_PORT));
            p.push(tape, offset);
            p.push(one, tape_out);
            n.push(one, tape);
        }
        match k {
            0..6 => {
                p.push(lead, step);
                p.push(one, first);
            }
            6..8 => {
                p.push(lead, step);
                p.push(base, back);
                p.push(one, steps);
            }
            8..12 => {
                p.push(g.leaf, step);
                p.push(base, back);
                p.push(one, two_leaves);
                p.push(one, from_equality[(k - 8).min(2)]);
                if k == 11 {
                    p.push(one, equality);
                }
            }
            _ => {
                p.push(ext, step);
                p.push(ext, q[0]);
            }
        }
        if k < 12 {
            n.push(one, g.leaf);
        } else {
            n.push(one, ext);
        }
        if k == fold::BATCH_PORT {
            p.push(one, batch);
            n.push(one, base);
        }
        let both = g.fold;
        match k {
            1..5 => {
                p.push(one, from_fold[0]);
                let offset = a.base(small(k - 1));
                p.push(both, offset);
            }
            fold::OUT_PORT => p.push(one, from_fold[1]),
            fold::INDEX_PORT => p.push(one, from_fold[2]),
            8 => p.push(one, from_fold[4]),
            9 => {
                p.push(one, from_fold[4]);
                p.push(one, both);
            }
            10 => p.push(one, second_root),
            11 => {
                p.push(one, second_root);
                p.push(one, s[sel::BASE + 1]);
            }
            fold::GENERATOR_PORT => p.push(one, from_fold[3]),
            fold::POINT_PORT => {
                p.push(one, from_fold[1]);
                p.push(one, both);
            }
            _ => {}
        }
        match k {
            0 | 6 | 14 | 15 => {}
            10 | 11 => n.push(one, s[sel::BASE + 1]),
            _ => n.push(one, both),
        }
        if k < 2 {
            p.push(one, from_digits[k]);
            n.push(one, digits);
        }
        let address = p.sum(a, zero);
        t.den[k] = a.dot(
            &[
                (minus[1], address),
                (minus[2], m[3 * k]),
                (minus[3], m[3 * k + 1]),
                (minus[4], m[3 * k + 2]),
            ],
            fixed,
        );
        let c = a.base(Fp::MINUS_ONE);
        let count = a.mul(c, m[ctl::ADDRESS + k]);
        n.push(memory, count);
        t.num[k] = n.sum(a, zero);
    }
}

/// First cell of the tape block of a third row, from the start of the tape.
/// Block `i` belongs to third row `hash + i`.
fn tape_block<A: Arith>(a: &mut A, g: &Groups<A::V>, l: &Layout) -> A::V {
    let four = a.base(small(4));
    let shift = a.base(-small(4 * l.hash));
    a.fma(four, g.index, shift)
}

/// Rate of the next permutation, read from memory.
fn rate<A: Arith>(
    a: &mut A,
    row: &Row<A::V>,
    s: &[A::V; sel::COUNT],
    g: &Groups<A::V>,
    (r, l): (&Relation<A::V>, &Layout),
    reads: A::V,
    t: &mut Terms<A::V>,
) {
    let (m, b, one) = (&row.main, &r.beta, a.one());
    let chain = s[sel::TO_CHAIN];
    // A base opening reads two extra cells. Slots 0 and 1 have no
    // ordinary users on a chain transition, including the last tape row.
    // Their ordinary denominator here is gamma - 1 - beta^2 * value.
    // Replace the value with the two remaining triples, removing the
    // capacity tag and enforcing zero padding after the sixteenth lane.
    let fresh = a.mul(chain, g.stop);
    let base = a.mul(fresh, m[p2::NEXT_GENERATOR]);
    let tag = a.base(LEAF16);
    let tail = a.sub(row.next[15], tag);
    let z = a.zero();
    for (k, cell) in [[row.next[12], row.next[13], row.next[14]], [tail, z, z]]
        .into_iter()
        .enumerate()
    {
        let delta: [A::V; 3] = core::array::from_fn(|i| a.sub(m[3 * k + i], cell[i]));
        let offset = a.base(small(4 + k));
        let address = a.sum(&[offset, m[p2::READ]]);
        let neg = a.base(Fp::MINUS_ONE);
        let address = a.mul(neg, address);
        let correction = a.dot(
            &[
                (b[1], address),
                (b[2], delta[0]),
                (b[3], delta[1]),
                (b[4], delta[2]),
            ],
            z,
        );
        t.num[k] = a.sum(&[t.num[k], base]);
        t.den[k] = a.fma(chain, correction, t.den[k]);
    }
    let block = tape_block(a, g, l);
    let first = a.base(small(l.tape_in()));
    let address = a.sum(&[block, first]);
    let tape_in = a.mul(s[sel::TRANSCRIPT], address);
    let c = a.base(Fp::MINUS_ONE);
    let node = a.mul(chain, m[p2::NODE]);
    let count = a.fma(c, node, reads);
    let address = a.fma(chain, m[p2::READ], tape_in);
    for j in 0..4 {
        let v = &row.next[3 * j..3 * j + 3];
        let offset = a.base(small(j));
        let tuple = a.dot(
            &[(b[1], offset), (b[2], v[0]), (b[3], v[1]), (b[4], v[2])],
            one,
        );
        t.num[NEXT_PORT + j] = count;
        let on = a.mul(c, reads);
        let place = a.mul(c, b[1]);
        t.den[NEXT_PORT + j] = a.dot(&[(place, address), (on, tuple)], r.gamma);
    }
}

/// Requests of the second fold row to its chains.
fn requests<A: Arith>(
    a: &mut A,
    row: &Row<A::V>,
    s: &[A::V; sel::COUNT],
    g: &Groups<A::V>,
    r: &Relation<A::V>,
    t: &mut Terms<A::V>,
) {
    let (m, b) = (&row.main, &r.beta);
    let (zero, one) = (a.zero(), a.one());
    let four = a.base(small(4));
    let shift = a.base(Fp::COSET_SHIFT);
    let tag = a.base(small(3));
    let base = s[sel::BASE + 1];
    let sponge = a.sub(one, base);
    let begin = a.dot(
        &[
            (b[2], four),
            (b[3], sponge),
            (b[4], m[3 * fold::INDEX_PORT]),
            (b[5], shift),
            (b[6], m[3 * fold::GENERATOR_PORT]),
        ],
        tag,
    );
    let tag = a.base(small(5));
    let root = subgroup(FOLD_LOG);
    let root = a.base(root);
    let end = a.dot(&[(b[2], m[fold::X]), (b[7], root)], tag);
    let c = a.base(Fp::MINUS_ONE);
    for (i, on, at) in [
        (0, g.fold, [LINK + 1, LINK + 2, LINK + 3]),
        (
            1,
            s[sel::BASE + 1],
            [NEXT_PORT, NEXT_PORT + 1, NEXT_PORT + 2],
        ),
    ] {
        let off = a.mul(c, on);
        let place = a.dot(
            &[(b[1], m[fold::FIRST + i]), (b[2], m[fold::LEAVES + i])],
            zero,
        );
        let begin = a.sum(&[begin, place]);
        let d = &m[3 * (fold::ROOT_PORT + 2 * i)..];
        let end = a.dot(
            &[
                (b[1], m[fold::LAST + i]),
                (b[3], d[0]),
                (b[4], d[1]),
                (b[5], d[2]),
                (b[6], d[3]),
            ],
            end,
        );
        // A stop starts the indicated leaf kind at this address.
        let start = a.sum(&[place, four]);
        let start = a.fma(b[3], base, start);
        for (at, num, tuple) in [(at[0], on, begin), (at[1], off, end), (at[2], off, start)] {
            t.num[at] = a.sum(&[t.num[at], num]);
            t.den[at] = a.fma(off, tuple, t.den[at]);
        }
    }
}

/// Program rows send their packed columns.
fn instructions<A: Arith>(
    a: &mut A,
    row: &Row<A::V>,
    s: &[A::V; sel::COUNT],
    g: &Groups<A::V>,
    (r, l): (&Relation<A::V>, &Layout),
    t: &mut Terms<A::V>,
) {
    let (m, b) = (&row.main, &r.beta);
    let zero = a.zero();
    let word = |a: &mut A, at: usize| {
        let shift = |i: usize| Fp::from_u64(1 << (ADDRESS_BITS * i));
        a.linear(
            [
                (shift(1), m[at + 1]),
                (shift(2), m[at + 2]),
                (shift(3), m[at + 3]),
            ],
            m[at],
        )
    };
    let words = [
        ctl::POINTER,
        ctl::ADDRESS,
        ctl::ADDRESS + 4,
        ctl::ADDRESS + 8,
    ]
    .map(|at| word(a, at));
    let tag = a.base(small(2));
    let position = a.base(-small(l.program_start()));
    let position = a.sum(&[s[sel::INDEX], position]);
    let tuple = a.dot(&[(b[1], position), (b[2], words[0])], tag);
    let second = a.sum(&[g.wired, g.fold, s[sel::DIGITS]]);
    let c = a.base(Fp::MINUS_ONE);
    let off = a.mul(c, g.program);
    let parts = [(b[3], second), (b[4], second), (b[5], g.wired)].map(|(b, on)| a.mul(b, on));
    let rest = a.dot(
        &[
            (parts[0], words[1]),
            (parts[1], words[2]),
            (parts[2], words[3]),
        ],
        zero,
    );
    t.num[LINK] = a.sum(&[t.num[LINK], g.program]);
    t.den[LINK] = a.dot(&[(off, tuple), (c, rest)], t.den[LINK]);
}

/// Program constants are also sent, and the program hash receives both.
fn program_hash<A: Arith>(
    a: &mut A,
    row: &Row<A::V>,
    s: &[A::V; sel::COUNT],
    (r, l): (&Relation<A::V>, &Layout),
    t: &mut Terms<A::V>,
) {
    let (m, b) = (&row.main, &r.beta);
    let two = a.base(small(2));
    let constant = s[sel::CONSTANT];
    if !a.absent(constant) {
        let c = a.base(Fp::MINUS_ONE);
        let off = a.mul(c, constant);
        let four = a.base(small(CHUNK));
        let first = small(l.program_rows()) - small(CHUNK * (l.memory_start() + 1));
        for j in 0..CHUNK {
            let shift = a.base(first + small(j));
            let chunk = a.fma(four, s[sel::INDEX], shift);
            let v = |i: usize| m[3 * (CHUNK * j + i)];
            let tuple = a.dot(
                &[
                    (b[1], chunk),
                    (b[2], v(0)),
                    (b[3], v(1)),
                    (b[4], v(2)),
                    (b[5], v(3)),
                ],
                two,
            );
            t.num[LINK + j] = a.sum(&[t.num[LINK + j], constant]);
            t.den[LINK + j] = a.fma(off, tuple, t.den[LINK + j]);
        }
    }
    let hash = s[sel::HASH];
    if !a.absent(hash) {
        let c = a.base(Fp::MINUS_ONE);
        let off = a.mul(c, hash);
        for j in 0..CHUNKS_PER_PERM {
            // Third row `3p + 2` absorbs chunks `3p` to `3p + 2`.
            let shift = a.base(small(j) - Fp::TWO);
            let chunk = a.sum(&[s[sel::INDEX], shift]);
            let v = |i: usize| row.next[CHUNK * j + i];
            let tuple = a.dot(
                &[
                    (b[1], chunk),
                    (b[2], v(0)),
                    (b[3], v(1)),
                    (b[4], v(2)),
                    (b[5], v(3)),
                ],
                two,
            );
            t.num[LINK + j] = a.sum(&[t.num[LINK + j], off]);
            t.den[LINK + j] = a.fma(off, tuple, t.den[LINK + j]);
        }
    }
}

/// Chains receive their state, pass it on, start and end.
fn chains<A: Arith>(
    a: &mut A,
    row: &Row<A::V>,
    s: &[A::V; sel::COUNT],
    g: &Groups<A::V>,
    r: &Relation<A::V>,
    t: &mut Terms<A::V>,
) {
    let (m, b) = (&row.main, &r.beta);
    let (zero, one) = (a.zero(), a.one());
    let chain = s[sel::TO_CHAIN];
    let own = s[sel::CHAIN];
    if !a.absent(own) {
        let c = a.base(Fp::MINUS_ONE);
        let off = a.mul(c, own);
        let tag = a.base(small(3));
        let state = a.dot(
            &[
                (b[1], g.index),
                (b[2], m[p2::ADDRESS]),
                (b[3], m[p2::IN_LEAF]),
                (b[4], m[p2::INDEX]),
                (b[5], m[p2::POINT]),
                (b[6], m[p2::GENERATOR]),
            ],
            tag,
        );
        t.num[LINK] = a.sum(&[t.num[LINK], off]);
        t.den[LINK] = a.fma(off, state, t.den[LINK]);
        let tag = a.base(small(5));
        let digest: [A::V; 4] =
            core::array::from_fn(|i| a.sum(&[m[p2::OUT + i], m[p2::CARRY + i]]));
        let end = a.dot(
            &[
                (b[1], g.index),
                (b[2], m[p2::POINT]),
                (b[3], digest[0]),
                (b[4], digest[1]),
                (b[5], digest[2]),
                (b[6], digest[3]),
                (b[7], m[p2::GENERATOR]),
            ],
            tag,
        );
        t.num[LINK + 2] = a.fma(own, g.stop, t.num[LINK + 2]);
        t.den[LINK + 2] = a.fma(off, end, t.den[LINK + 2]);
    }
    if !a.absent(chain) {
        let c = a.base(Fp::MINUS_ONE);
        let off = a.mul(c, chain);
        let quarter = Fp::HALF * Fp::HALF;
        // The remaining index loses the two bits of this level.
        let change = a.linear(
            [
                (quarter - Fp::ONE, m[p2::INDEX]),
                (-quarter, m[p2::BITS]),
                (-Fp::HALF, m[p2::BITS + 1]),
            ],
            zero,
        );
        let index = a.fma(m[p2::NODE], change, m[p2::INDEX]);
        let next = a.sum(&[g.index, one]);
        let place = a.dot(&[(b[1], next), (b[2], m[p2::READ])], zero);
        let four = a.base(small(4));
        let tag = a.base(small(3));
        let state = a.dot(
            &[
                (b[2], four),
                (b[3], m[p2::ABSORB]),
                (b[4], index),
                (b[5], m[p2::NEXT_POINT]),
                (b[6], m[p2::NEXT_GENERATOR]),
                (one, place),
            ],
            tag,
        );
        let go = a.sub(one, g.stop);
        t.num[LINK + 1] = a.fma(chain, go, t.num[LINK + 1]);
        t.den[LINK + 1] = a.fma(off, state, t.den[LINK + 1]);
        let start = a.sum(&[place, four]);
        let start = a.fma(b[3], m[p2::NEXT_GENERATOR], start);
        t.num[LINK + 3] = a.fma(chain, g.stop, t.num[LINK + 3]);
        t.den[LINK + 3] = a.fma(off, start, t.den[LINK + 3]);
    }
}

/// Lookup terms of one row.
#[must_use]
pub fn terms<M: Air>(air: &M, row: &Row<Ef>, s: &[Ef; sel::COUNT], r: &Relation<Ef>) -> Terms<Ef> {
    air.terms(&mut Native, row, s, r)
}

/// Recompose three base lanes.
fn triple<A: Arith>(a: &mut A, v: &[A::V]) -> A::V {
    let (u, u2) = (a.constant(U), a.constant(U2));
    a.dot(&[(u, v[1]), (u2, v[2])], v[0])
}

/// Coefficients of one block of the external layer, by output lane.
const BLOCK: [[u64; 4]; 4] = [[2, 3, 1, 1], [1, 2, 3, 1], [1, 1, 2, 3], [3, 1, 1, 2]];

fn external<A: Arith>(a: &mut A, x: &[A::V]) -> [A::V; 16] {
    let zero = a.zero();
    let mut y = [zero; 16];
    for (y, x) in y
        .as_chunks_mut::<4>()
        .0
        .iter_mut()
        .zip(x.as_chunks::<4>().0)
    {
        for (y, c) in y.iter_mut().zip(&BLOCK) {
            let c = c.map(Fp::from_u64);
            *y = a.linear(
                [(c[0], x[0]), (c[1], x[1]), (c[2], x[2]), (c[3], x[3])],
                zero,
            );
        }
    }
    let sums: [A::V; 4] = core::array::from_fn(|j| a.sum(&[y[j], y[j + 4], y[j + 8], y[j + 12]]));
    core::array::from_fn(|i| a.sum(&[y[i], sums[i % 4]]))
}

/// Weights `-w` with `<w, z> = <weights, external(z)>` for powers of `alpha`.
fn external_transposed<A: Arith>(a: &mut A, alpha: &[A::V]) -> [A::V; 16] {
    let zero = a.zero();
    let sums: [A::V; 4] =
        core::array::from_fn(|j| a.sum(&[alpha[j], alpha[j + 4], alpha[j + 8], alpha[j + 12]]));
    let mut apply = |v: &[A::V], i: usize| {
        let c = |j: usize| -Fp::from_u64(BLOCK[j][i]);
        a.linear(
            [(c(0), v[0]), (c(1), v[1]), (c(2), v[2]), (c(3), v[3])],
            zero,
        )
    };
    let own: [A::V; 4] = core::array::from_fn(|i| apply(alpha, i));
    let shared: [A::V; 4] = core::array::from_fn(|i| apply(&sums, i));
    core::array::from_fn(|i| a.fma(alpha[i & !3], own[i % 4], shared[i % 4]))
}

struct Chips<'a, A: Arith> {
    a: &'a mut A,
    alpha: &'a [A::V; CONSTRAINTS],
}

impl<A: Arith> Chips<'_, A> {
    /// Batched constraints of full round `r` from `state` to `out`.
    fn round(&mut self, weights: &[A::V; 16], r: usize, state: &[A::V], out: &[A::V]) -> A::V {
        let zero = self.a.zero();
        let mut p = Pairs::<A::V, 32>::new(zero);
        for i in 0..16 {
            p.push(self.alpha[i], out[i]);
            let z = self.a.seventh(state[i], full_key(r, i));
            p.push(weights[i], z);
        }
        p.sum(self.a, zero)
    }
    /// `sum alpha^(at + i) e[i]`.
    fn batch(&mut self, at: usize, e: &[A::V]) -> A::V {
        let zero = self.a.zero();
        let mut p = Pairs::<A::V, 48>::new(zero);
        for (i, &e) in e.iter().enumerate() {
            p.push(self.alpha[at + i], e);
        }
        p.sum(self.a, zero)
    }

    fn first(&mut self, w: &[A::V; 16], row: &Row<A::V>) -> A::V {
        let m = &row.main;
        let s = external(self.a, &m[p2::S_IN..p2::S_IN + 16]);
        let mut rounds = [self.a.zero(); 4];
        for (r, x) in rounds.iter_mut().enumerate() {
            let at = p2::F1 + 16 * r;
            let state = if r == 0 { &s[..] } else { &m[at - 16..at] };
            let out = if r < 3 {
                &m[at..at + 16]
            } else {
                &row.next[p2::F4..p2::F4 + 16]
            };
            *x = self.round(w, r, state, out);
        }
        let carry = self.carry(row, p2::S_IN);
        let at = |i| self.alpha[i];
        let pairs = [
            (at(16), rounds[1]),
            (at(32), rounds[2]),
            (at(48), rounds[3]),
            (at(64), carry),
        ];
        self.a.dot(&pairs, rounds[0])
    }
    /// The next row repeats four lanes.
    fn carry(&mut self, row: &Row<A::V>, at: usize) -> A::V {
        let e: [A::V; 4] =
            core::array::from_fn(|i| self.a.sub(row.next[p2::CARRY + i], row.main[at + i]));
        self.batch(0, &e)
    }
    fn second(&mut self, w: &[A::V; 16], row: &Row<A::V>) -> A::V {
        const ROUNDS: usize = 22;
        let m = &row.main;
        let y = &m[p2::PARTIAL..p2::PARTIAL + ROUNDS];
        let zero = self.a.zero();
        let mut s: [A::V; 16] = core::array::from_fn(|i| m[p2::F4 + i]);
        let mut batch = Pairs::<A::V, 44>::new(zero);
        let minus = self.a.base(Fp::MINUS_ONE);
        let ones = self.a.one();
        let d0 = self.a.base(DIAG_16[0]);
        // Lanes other than the first are linear in the S-box outputs. They
        // advance by three rounds at a time.
        let mut j = 0;
        while j < ROUNDS {
            let steps = (ROUNDS - j).min(3);
            let mut sums = [zero; 3];
            for t in 0..steps {
                let z = self.a.seventh(s[0], partial_key(j + t));
                let weight = self.a.mul(minus, self.alpha[j + t]);
                batch.push(self.alpha[j + t], y[j + t]);
                batch.push(weight, z);
                let mut p = Pairs::<A::V, 18>::new(zero);
                for i in 1..16 {
                    let c = self.a.base(DIAG_16[i].pow(t as u64));
                    p.push(if t == 0 { ones } else { c }, s[i]);
                }
                for (u, &sum) in sums[..t].iter().enumerate() {
                    let c: Fp = (1..16)
                        .map(|i| DIAG_16[i].pow((t - 1 - u) as u64))
                        .fold(Fp::ZERO, |x, y| x + y);
                    let c = self.a.base(c);
                    p.push(c, sum);
                }
                sums[t] = p.sum(self.a, y[j + t]);
                s[0] = self.a.fma(d0, y[j + t], sums[t]);
            }
            for i in 1..16 {
                let d = |e: usize| DIAG_16[i].pow(e as u64);
                let mut p = Pairs::<A::V, 3>::new(zero);
                let c = self.a.base(d(steps));
                p.push(c, s[i]);
                for u in 0..steps - 1 {
                    let c = self.a.base(d(steps - 1 - u));
                    p.push(c, sums[u]);
                }
                s[i] = p.sum(self.a, sums[steps - 1]);
            }
            j += steps;
        }
        let partial = batch.sum(self.a, zero);
        let fifth = &m[p2::F5..p2::F5 + 16];
        let x = self.round(w, 4, &s, fifth);
        let z = self.round(w, 5, fifth, &row.next[p2::F6..p2::F6 + 16]);
        let carry = self.carry(row, p2::CARRY);
        let at = |i| self.alpha[i];
        self.a
            .dot(&[(at(22), x), (at(38), z), (at(54), carry)], partial)
    }
    #[expect(
        clippy::too_many_lines,
        reason = "third permutation row, including the outgoing chain transition"
    )]
    fn third(
        &mut self,
        w: &[A::V; 16],
        row: &Row<A::V>,
        s: &[A::V; sel::COUNT],
        g: &Groups<A::V>,
        program: &[A::V; 4],
        hash_end: impl FnOnce(&mut A) -> A::V,
    ) -> A::V {
        let m = &row.main;
        let (zero, one) = (self.a.zero(), self.a.one());
        let minus = self.a.base(Fp::MINUS_ONE);
        let seventh = &m[p2::F7..p2::F7 + 16];
        let out = &m[p2::OUT..p2::OUT + 16];
        let x = self.round(w, 6, &m[p2::F6..p2::F6 + 16], seventh);
        let y = self.round(w, 7, seventh, out);

        let digest = self.batch(0, &out[..4]);
        let lanes: [A::V; 4] = core::array::from_fn(|b| self.batch(0, &row.next[4 * b..4 * b + 4]));
        let (absorb, node) = (m[p2::ABSORB], m[p2::NODE]);
        let bits = [m[p2::BITS], m[p2::BITS + 1]];

        // Capacity of the next permutation: carried on, or a domain tag.
        let chain = s[sel::TO_CHAIN];
        let (start, turn) = (s[sel::HASH_FIRST], s[sel::HASH_LAST]);
        let sponge = self.a.sum(&[s[sel::HASH], s[sel::TRANSCRIPT]]);
        let capacity = self.batch(0, &out[12..]);
        let not_node = self.a.sub(one, node);
        let known = self.a.fma(chain, not_node, sponge);
        let starts = self.a.sum(&[start, turn]);
        let kept = self.a.fma(chain, absorb, sponge);
        let kept = self.a.fma(minus, kept, starts);
        // On a chain start the outgoing generator slot holds the
        // authenticated leaf kind. Full-width starts carry four payload
        // lanes here. Their packet checks the tagged input instead.
        let fresh = self.a.mul(chain, g.stop);
        let base = self.a.mul(fresh, m[p2::NEXT_GENERATOR]);
        let known = self.a.sub(known, base);
        let fresh = self.a.sub(fresh, base);
        let capacity = self.a.dot(&[(known, lanes[3]), (kept, capacity)], zero);
        let capacity = self.a.linear(
            [
                (-HASH_TAG, start),
                (-TRANSCRIPT_TAG, turn),
                (-LEAF[0], fresh),
            ],
            capacity,
        );
        // Last block of the program hash.
        let claimed = self.batch(0, program);
        let claimed = self.a.sub(digest, claimed);
        let hash_end = hash_end(self.a);
        let claimed = self.a.mul(hash_end, claimed);

        // A node holds the digest at the position of its two bits.
        let both = self.a.mul(bits[0], bits[1]);
        let only = [self.a.sub(bits[0], both), self.a.sub(bits[1], both)];
        let none = self
            .a
            .linear([(Fp::MINUS_ONE, bits[0]), (Fp::MINUS_ONE, only[1])], one);
        let carried = self.batch(0, &m[p2::CARRY..p2::CARRY + 4]);
        let tag = self.a.base(-NODE);
        let tag = self.a.fma(tag, self.alpha[3], lanes[3]);
        let placed = self.a.dot(
            &[
                (none, lanes[0]),
                (only[0], lanes[1]),
                (only[1], lanes[2]),
                (both, tag),
                (minus, carried),
                (minus, digest),
            ],
            zero,
        );
        let placed = self.a.mul(node, placed);

        // State of the chain.
        let g1 = m[p2::GENERATOR];
        let square = self.a.mul(g1, g1);
        let fourth = self.a.mul(square, square);
        let factor = |a: &mut A, bit, g| {
            let g = a.sub(g, one);
            a.fma(bit, g, one)
        };
        let point = factor(self.a, bits[0], g1);
        let high = factor(self.a, bits[1], square);
        let point = self.a.mul(point, high);
        let point = self.a.mul(point, m[p2::POINT]);
        let generator = self.a.dot(&[(absorb, g1), (node, fourth)], base);
        let not_leaf = self.a.sub(one, m[p2::IN_LEAF]);
        let moved = self.a.sub(m[p2::READ], m[p2::ADDRESS]);
        let flag = |a: &mut A, f| {
            let less = a.sub(f, one);
            a.mul(f, less)
        };
        let flags = [
            flag(self.a, absorb),
            flag(self.a, node),
            self.a.mul(absorb, node),
            flag(self.a, bits[0]),
            flag(self.a, bits[1]),
            self.a.mul(not_node, bits[0]),
            self.a.mul(not_node, bits[1]),
            self.a.mul(absorb, not_leaf),
            self.a.mul(absorb, moved),
            self.a.mul(g.stop, m[p2::INDEX]),
            self.a.sub(m[p2::NEXT_POINT], point),
            self.a.sub(m[p2::NEXT_GENERATOR], generator),
        ];
        let flags = self.batch(40, &flags);
        let at = |i| self.alpha[i];
        let whole = self
            .a
            .dot(&[(at(16), y), (at(36), placed), (one, flags)], x);
        // The first two have selectors of their own.
        self.a.dot(
            &[
                (s[sel::P + 2], whole),
                (at(52), capacity),
                (at(56), claimed),
            ],
            zero,
        )
    }

    /// First and second rows of both kinds of folds.
    fn folds(&mut self, row: &Row<A::V>, s: &[A::V; sel::COUNT], ports: &[A::V; PORTS]) -> A::V {
        let m = &row.main;
        let (zero, one) = (self.a.zero(), self.a.one());
        let minus = self.a.base(Fp::MINUS_ONE);
        let (base, ext) = (s[sel::BASE], s[sel::EXT]);
        // Selected leaf values.
        let batch = self.a.mul(base, ports[fold::BATCH_PORT]);
        let leaf: [A::V; 16] = core::array::from_fn(|i| {
            self.a
                .dot(&[(ext, ports[i]), (base, m[i]), (batch, m[18 + i])], zero)
        });
        let middle: [A::V; 4] = core::array::from_fn(|i| triple(self.a, &m[fold::MID + 3 * i..]));
        let n = &row.next;
        let i = fold::INVERSES;
        let x = [n[i], n[i + 1], n[i + 2], n[fold::INVERSE8]];
        let coins: [A::V; 4] =
            core::array::from_fn(|i| triple(self.a, &n[3 * (fold::COIN_PORT + i)..]));
        let out = triple(self.a, &n[3 * fold::OUT_PORT..]);
        let leaves = self.a.sum(&[base, ext]);
        let (first, last) = coset_fold(self.a, &leaf, Some(&middle), &x, &coins);
        let mut e = [zero; 5];
        for i in 0..4 {
            let off = self.a.mul(minus, leaves);
            e[i] = self.a.fma(off, middle[i], first[i]);
        }
        let sixteenth = self.a.base(Fp::HALF.pow(FOLD_LOG as u64));
        let last = self.a.fma(sixteenth, last, zero);
        let last = self.a.sub(last, out);
        e[4] = self.a.mul(leaves, last);
        let first_row = self.batch(0, &e);
        // Pointers that a row does not use are zero.
        let q = ctl::POINTER;
        let unused = [
            self.a.mul(ext, m[q + 1]),
            self.a.mul(ext, m[q + 2]),
            self.a.mul(leaves, m[q + 3]),
        ];
        let unused = self.batch(5, &unused);

        let square = |a: &mut A, y, x| {
            let negated = a.mul(minus, x);
            a.fma(negated, x, y)
        };
        let [x1, x2, x4, x8] = [m[i], m[i + 1], m[i + 2], m[fold::INVERSE8]];
        let point = &m[3 * fold::POINT_PORT..];
        let x16 = self.a.mul(x8, x8);
        let e = [
            square(self.a, x2, x1),
            square(self.a, x4, x2),
            square(self.a, x8, x4),
            self.a.fma(x1, m[fold::X], minus),
            self.a.fma(x16, point[0], minus),
            point[1],
            point[2],
        ];
        let second = self.batch(0, &e);
        let e = [
            m[fold::ROOTS + 1],
            m[fold::FIRST + 1],
            m[fold::LAST + 1],
            m[fold::LEAVES + 1],
        ];
        let single = self.batch(7, &e);
        let both = self.a.sum(&[s[sel::BASE + 1], s[sel::EXT + 1]]);
        self.a.dot(
            &[(one, unused), (both, second), (s[sel::EXT + 1], single)],
            first_row,
        )
    }

    fn digits(&mut self, row: &Row<A::V>) -> A::V {
        let m = &row.main;
        let zero = self.a.zero();
        let d = &m[digits::DIGITS..digits::DIGITS + 32];
        let mut e = [zero; 47];
        let minus3 = self.a.base(-small(3));
        let two = self.a.base(small(2));
        for (e, &d) in e.iter_mut().zip(d) {
            // `d (d - 1) (d - 2) (d - 3)`
            let less = self.a.sum(&[d, minus3]);
            let w = self.a.mul(d, less);
            let more = self.a.sum(&[w, two]);
            *e = self.a.mul(w, more);
        }
        let mut weigh = |from: usize, to: usize| {
            let mut p = Pairs::<A::V, 16>::new(zero);
            for (i, &d) in d[from..to].iter().enumerate() {
                let c = self.a.base(small(4).pow(i as u64));
                p.push(c, d);
            }
            p.sum(self.a, zero)
        };
        let min = digits::MIN;
        let [index, middle, high] = [(0, min), (min, 16), (16, 32)].map(|(i, j)| weigh(i, j));
        let power = |i: usize| small(4).pow(i as u64);
        e[32] = self.a.linear(
            [
                (Fp::ONE, index),
                (power(min), middle),
                (power(16), high),
                (Fp::MINUS_ONE, m[0]),
            ],
            zero,
        );
        // The high half is not all ones: the value is canonical, and not -1.
        let ones = self.a.base(-Fp::from_u64((1 << 32) - 1));
        let gap = self.a.sum(&[high, ones]);
        let minus = self.a.base(Fp::MINUS_ONE);
        e[33] = self.a.fma(gap, m[digits::INVERSE], minus);
        let mut p = Pairs::<A::V, { digits::FLAGS + 1 }>::new(zero);
        for i in 0..digits::FLAGS {
            let on = m[digits::WIDTH + i];
            let c = self.a.base(power(min + i));
            let v = self.a.mul(c, on);
            p.push(v, d[min + i]);
            let less = self.a.sum(&[on, minus]);
            e[35 + i] = self.a.mul(on, less);
        }
        p.push(minus, m[3]);
        e[34] = p.sum(self.a, index);
        // The output is a base element. Unused program columns are zero.
        let rest = digits::WIDTH + digits::FLAGS;
        let unused = [4, 5, rest, rest + 1, ctl::POINTER + 2, ctl::POINTER + 3];
        for (e, c) in e[41..].iter_mut().zip(unused) {
            *e = m[c];
        }
        self.batch(0, &e)
    }

    fn equality(&mut self, row: &Row<A::V>, ports: &[A::V; PORTS]) -> A::V {
        let m = &row.main;
        let (zero, one) = (self.a.zero(), self.a.one());
        let minus = self.a.base(Fp::MINUS_ONE);
        let at = equality::POINT_PORT;
        let [mut x, mut w] = [ports[at], ports[at + 1]];
        let mut e = [zero; 8];
        for i in 0..4 {
            let (new_x, new_w) = if i < 3 {
                (
                    triple(self.a, &m[equality::POINTS + 3 * i..]),
                    triple(self.a, &m[equality::WEIGHTS + 3 * i..]),
                )
            } else {
                (ports[at + 3], ports[at + 2])
            };
            let square = self.a.mul(x, x);
            for (c, x) in [(ports[2 * i], x), (ports[2 * i + 1], square)] {
                let less = self.a.sum(&[x, minus]);
                let factor = self.a.fma(c, less, one);
                w = self.a.mul(w, factor);
            }
            e[2 * i] = self.a.sub(w, new_w);
            let fourth = self.a.mul(square, square);
            e[2 * i + 1] = self.a.sub(fourth, new_x);
            (x, w) = (new_x, new_w);
        }
        self.batch(0, &e)
    }

    fn sboxes(&mut self, m: &[A::V; COLS], ports: &[A::V; PORTS]) -> A::V {
        let zero = self.a.zero();
        let minus = self.a.base(Fp::MINUS_ONE);
        let mut e = [zero; 8];
        for i in 0..4 {
            let x = self.a.sum(&[ports[i], ports[4 + i]]);
            let cube = triple(self.a, &m[seventh::CUBE + 3 * i..]);
            let less = self.a.mul(minus, x);
            let square = self.a.mul(x, x);
            e[2 * i] = self.a.fma(less, square, cube);
            let square = self.a.mul(cube, cube);
            e[2 * i + 1] = self.a.fma(less, square, ports[8 + i]);
        }
        self.batch(0, &e)
    }
}

/// Two folds of four values, before normalisation.
fn fold4<A: Arith>(a: &mut A, v: [A::V; 4], x: [A::V; 2], r: [A::V; 2], twiddles: [Fp; 3]) -> A::V {
    let zero = a.zero();
    let one = a.one();
    let left = r.map(|r| a.sub(one, r));
    let right = [a.mul(r[0], x[0]), a.mul(r[1], x[1])];
    // Coefficients of each value: `left + sign right twiddle`.
    let mut half = |i: usize, lo, hi| {
        let t = a.base(twiddles[i]);
        let step = a.mul(right[0], t);
        let plus = a.sum(&[left[0], step]);
        let less = a.sub(left[0], step);
        a.dot(&[(plus, lo), (less, hi)], zero)
    };
    let p = half(0, v[0], v[2]);
    let q = half(1, v[1], v[3]);
    let t = a.base(twiddles[2]);
    let step = a.mul(right[1], t);
    let plus = a.sum(&[left[1], step]);
    let less = a.sub(left[1], step);
    a.dot(&[(plus, p), (less, q)], zero)
}

/// Middle values and result of one coset fold, before normalisation by
/// `2^-4`. The second step uses `middle` if it is given.
pub(crate) fn coset_fold<A: Arith>(
    a: &mut A,
    leaf: &[A::V; 16],
    middle: Option<&[A::V; 4]>,
    x: &[A::V; 4],
    coins: &[A::V; 4],
) -> ([A::V; 4], A::V) {
    let w = |j| twiddle(FOLD_LOG, j);
    let first = core::array::from_fn(|g| {
        let v = core::array::from_fn(|j| leaf[g + 4 * j]);
        fold4(
            a,
            v,
            [x[0], x[1]],
            [coins[0], coins[1]],
            [w(g), w(g + 4), w(2 * g)],
        )
    });
    let last = fold4(
        a,
        *middle.unwrap_or(&first),
        [x[2], x[3]],
        [coins[2], coins[3]],
        [Fp::ONE, w(4), Fp::ONE],
    );
    (first, last)
}

/// Pairs of terms and the running sum.
fn lookups<A: Arith>(
    a: &mut A,
    row: &Row<A::V>,
    s: &[A::V; sel::COUNT],
    t: &Terms<A::V>,
    r: &Relation<A::V>,
) -> A::V {
    let zero = a.zero();
    let mut total = Pairs::<A::V, { PAIRS + 2 }>::new(zero);
    let minus = a.base(Fp::MINUS_ONE);
    let mut change = [zero; PAIRS + 3];
    for k in 0..PAIRS {
        let x = triple(a, &row.pairs[k]);
        let (n, d) = (&t.num[2 * k..2 * k + 2], &t.den[2 * k..2 * k + 2]);
        let left = a.mul(minus, d[1]);
        let left = a.mul(left, n[0]);
        let right = a.mul(minus, n[1]);
        let product = a.fma(x, d[1], right);
        let e = a.fma(product, d[0], left);
        total.push(r.alpha[CHIP_CONSTRAINTS + k], e);
        change[k] = x;
    }
    let sum = triple(a, &row.sum);
    change[PAIRS] = sum;
    change[PAIRS + 1] = a.mul(s[sel::LAST], r.public);
    let change = a.sum(&change[..PAIRS + 2]);
    let sum_next = triple(a, &row.sum_next);
    let e = a.sub(sum_next, change);
    total.push(r.alpha[CHIP_CONSTRAINTS + PAIRS], e);
    let e = a.mul(s[sel::FIRST], sum);
    total.push(r.alpha[CHIP_CONSTRAINTS + PAIRS + 1], e);
    total.sum(a, zero)
}

/// The claim that ends the lookup argument of a one-tree machine: all terms
/// of a random row, batched. See [`crate::gkr`].
#[derive(Clone, Copy, Debug)]
pub struct Batch<V> {
    /// Weight of each numerator.
    pub num: [V; TERMS],
    /// Weight of each denominator.
    pub den: [V; TERMS],
    /// Weighted denominators of the empty terms.
    pub rest: V,
}

/// Evaluate the batched constraints of `air`. The result is zero at every
/// row of an accepted trace.
#[must_use]
pub fn evaluate<A: Arith, M: Air>(
    air: &M,
    a: &mut A,
    row: &Row<A::V>,
    s: &[A::V; sel::COUNT],
    r: &Relation<A::V>,
) -> A::V {
    air.constraints(a, row, s, r, |a, t| lookups(a, row, s, t, r))
}

/// Evaluate the batched chip constraints plus `alpha^CHIP_CONSTRAINTS` times
/// the batched lookup terms. The sum over all rows, weighted by equality with
/// the random row, is that power times the claim of the lookup argument. The
/// `aux` part of the row is not read.
#[must_use]
pub fn evaluate_one_tree<A: Arith, M: Air>(
    air: &M,
    a: &mut A,
    row: &Row<A::V>,
    s: &[A::V; sel::COUNT],
    r: &Relation<A::V>,
    batch: &Batch<A::V>,
) -> A::V {
    air.constraints(a, row, s, r, |a, t| {
        let pairs = |w: &[A::V; TERMS], v: &[A::V; TERMS]| -> [(A::V, A::V); TERMS] {
            core::array::from_fn(|i| (w[i], v[i]))
        };
        let den = a.dot(&pairs(&batch.den, &t.den), batch.rest);
        let sum = a.dot(&pairs(&batch.num, &t.num), den);
        a.mul(r.alpha[CHIP_CONSTRAINTS], sum)
    })
}

/// The chips, and first the given evaluation of the lookup argument.
fn evaluate_with<A: Arith>(
    a: &mut A,
    row: &Row<A::V>,
    s: &[A::V; sel::COUNT],
    r: &Relation<A::V>,
    hash_end: impl FnOnce(&mut A) -> A::V,
    lookups: impl FnOnce(&mut A, &Groups<A::V>) -> A::V,
) -> A::V {
    let (zero, m) = (a.zero(), &row.main);
    let g = Groups::new(a, row, s);
    let mut total = Pairs::<A::V, 48>::new(zero);
    let minus = a.base(Fp::MINUS_ONE);
    let one = a.one();

    let e = lookups(a, &g);
    total.push(one, e);
    let active = |a: &A, list: &[usize]| list.iter().any(|&i| !a.absent(s[i]));
    if active(a, &[sel::P, sel::P + 1, sel::P + 2]) {
        let w = external_transposed(a, &r.alpha[..16]);
        let mut c = Chips { a, alpha: &r.alpha };
        if active(c.a, &[sel::P]) {
            total.push(s[sel::P], c.first(&w, row));
        }
        if active(c.a, &[sel::P + 1]) {
            total.push(s[sel::P + 1], c.second(&w, row));
        }
        if active(c.a, &[sel::P + 2]) {
            total.push(one, c.third(&w, row, s, &g, &r.program, hash_end));
        }
    }
    if active(
        a,
        &[
            sel::BASE,
            sel::BASE + 1,
            sel::EXT,
            sel::EXT + 1,
            sel::EQUALITY,
            sel::DOT,
            sel::SBOX,
            sel::GATE,
            sel::FIXED,
            sel::CONSTANT,
        ],
    ) {
        let ports: [A::V; PORTS] = core::array::from_fn(|k| triple(a, &m[3 * k..]));
        let mut c = Chips { a, alpha: &r.alpha };
        if active(c.a, &[sel::BASE, sel::BASE + 1, sel::EXT, sel::EXT + 1]) {
            total.push(one, c.folds(row, s, &ports));
        }
        if active(c.a, &[sel::EQUALITY]) {
            total.push(s[sel::EQUALITY], c.equality(row, &ports));
        }
        let a = c.a;
        if active(a, &[sel::DOT]) {
            let half = |a: &mut A, p: &[A::V]| {
                let end = a.mul(minus, p[7]);
                let start = a.sum(&[p[6], end]);
                a.dot(&[(p[0], p[1]), (p[2], p[3]), (p[4], p[5])], start)
            };
            let low = half(a, &ports[..8]);
            let high = half(a, &ports[8..]);
            let e = a.dot(&[(r.alpha[0], low), (r.alpha[1], high)], zero);
            total.push(s[sel::DOT], e);
        }
        if active(a, &[sel::SBOX]) {
            let e = Chips { a, alpha: &r.alpha }.sboxes(m, &ports);
            total.push(s[sel::SBOX], e);
        }
        if active(a, &[sel::GATE]) {
            let mut e = [zero; 4];
            for (e, p) in e.iter_mut().zip(ports.as_chunks::<4>().0) {
                let d = a.sub(p[2], p[3]);
                *e = a.fma(p[0], p[1], d);
            }
            let e = Chips { a, alpha: &r.alpha }.batch(0, &e);
            total.push(s[sel::GATE], e);
        }
        if active(a, &[sel::FIXED]) {
            let mut e = [zero; 4];
            for (e, (&p, c)) in e
                .iter_mut()
                .zip(ports.iter().zip([Ef::ZERO, Ef::ONE, U, U2]))
            {
                let c = a.constant(Ef::ZERO - c);
                *e = a.sum(&[p, c]);
            }
            let e = Chips { a, alpha: &r.alpha }.batch(0, &e);
            total.push(s[sel::FIXED], e);
        }
        if active(a, &[sel::CONSTANT]) {
            // Constants are base elements.
            let mut e = Pairs::<A::V, 32>::new(zero);
            for k in 0..PORTS {
                let high = a.sub(ports[k], m[3 * k]);
                e.push(r.alpha[k], high);
            }
            let e = e.sum(a, zero);
            total.push(s[sel::CONSTANT], e);
        }
    }
    if active(a, &[sel::DIGITS]) {
        let e = Chips { a, alpha: &r.alpha }.digits(row);
        total.push(s[sel::DIGITS], e);
    }
    total.sum(a, zero)
}

/// Digest lanes as values.
#[must_use]
pub fn lift(d: Digest) -> [Ef; 4] {
    d.map(Ef::from_base)
}

/// The three Poseidon2 row constraints without the generic machine's
/// Merkle-chain instructions. The dedicated AIR wires all sixteen lanes.
pub(crate) fn permutation_rows<A: Arith>(
    a: &mut A,
    main: &[A::V],
    flags: [A::V; 3],
    alpha: A::V,
) -> A::V {
    let zero = a.zero();
    if flags.iter().all(|&f| a.absent(f)) {
        return zero;
    }
    let row = Row::new(|i| main[i], |i| main[COLS + i], |_| zero, |_| zero);
    let alpha = powers(a, alpha);
    let w = external_transposed(a, &alpha[..16]);
    let mut c = Chips { a, alpha: &alpha };
    let mut result = zero;
    if !c.a.absent(flags[0]) {
        let first = c.first(&w, &row);
        result = c.a.fma(first, flags[0], result);
    }
    if !c.a.absent(flags[1]) {
        let second = c.second(&w, &row);
        result = c.a.fma(second, flags[1], result);
    }
    if !c.a.absent(flags[2]) {
        let seventh = &main[p2::F7..p2::F7 + 16];
        let x = c.round(&w, 6, &main[p2::F6..p2::F6 + 16], seventh);
        let y = c.round(&w, 7, seventh, &main[p2::OUT..p2::OUT + 16]);
        let third = c.a.fma(alpha[16], y, x);
        result = c.a.fma(third, flags[2], result);
    }
    result
}

/// Shared arithmetic and permutation polynomials without the memory,
/// program or chain lookups. The dedicated circuit supplies its own wiring.
pub(crate) fn block_constraints<A: Arith>(
    a: &mut A,
    row: &Row<A::V>,
    selectors: &[A::V; sel::COUNT],
    alpha: Ef,
    image: Digest,
    bind: impl FnMut(Ef) -> A::V,
) -> A::V {
    let zero = a.zero();
    let relation = Relation {
        alpha: powers(&mut Native, alpha).map(bind),
        beta: [zero; bus::WIDTH],
        gamma: zero,
        public: zero,
        program: image.map(|v| a.base(v)),
    };
    let hash_end = selectors[sel::HASH_LAST];
    evaluate_with(a, row, selectors, &relation, |_| hash_end, |_, _| zero)
}
