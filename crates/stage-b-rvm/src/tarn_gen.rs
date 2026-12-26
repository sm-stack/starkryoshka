//! Generator of the Tarn code of the native RVM replay.
//!
//! [`Rec`] records the arithmetic of
//! [`starkryoshka_rvm::proof::native::evaluate_with`] for
//! [`Key::CORE_SHRINK`] as a graph with constants folded and common terms
//! shared, and evaluates every node on sample inputs as it goes, so the
//! graph is checked against [`Native`] where it is built.
#![allow(
    clippy::many_single_char_names,
    clippy::similar_names,
    clippy::too_many_lines,
    clippy::needless_range_loop,
    clippy::cast_possible_truncation,
    reason = "test-only generator in protocol notation over small index ranges"
)]
use starkryoshka_field::{Ef, Fp};
use starkryoshka_rvm::{
    Key,
    air::{Arith, PUBLIC_WORDS},
    gkr::TERM_LOG,
    proof::{MAIN_OPENINGS, native},
};
use std::{collections::HashMap, fmt::Write as _};

mod claims;
mod stage;

/// A node of the graph. Operands are node indices.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Node {
    /// A constant, as canonical limbs.
    Const([u64; 3]),
    /// Input number `i`.
    Input(u32),
    /// The product of two values that are not constant.
    Mul(u32, u32),
    /// A constant times a value that is not constant.
    Scale(u32, u32),
    /// The sum of values that are not constant, and a constant.
    Sum(Vec<u32>, u32),
    /// `(x + k)^7` for a base constant `k`.
    Seventh(u32, u64),
    /// The reciprocal.
    Inv(u32),
    /// Coefficient `l` of a value, as a base element.
    Limb(u32, u8),
}

/// The recorded graph and the value of every node on the sample inputs.
#[derive(Default)]
pub(crate) struct Rec {
    pub nodes: Vec<Node>,
    pub values: Vec<Ef>,
    index: HashMap<Node, u32>,
    pub names: Vec<String>,
    /// `x x^-1` for every reciprocal: their product is one exactly when no
    /// reciprocal was of zero.
    pub checks: Vec<u32>,
}

fn limbs(x: Ef) -> [u64; 3] {
    x.0.map(Fp::as_u64)
}

impl Rec {
    fn push(&mut self, node: Node, value: Ef) -> u32 {
        if let Some(&i) = self.index.get(&node) {
            return i;
        }
        let i = u32::try_from(self.nodes.len()).unwrap_or(u32::MAX);
        self.index.insert(node.clone(), i);
        self.nodes.push(node);
        self.values.push(value);
        i
    }
    pub(crate) fn input(&mut self, name: String, value: Ef) -> u32 {
        let i = u32::try_from(self.names.len()).unwrap_or(u32::MAX);
        self.names.push(name);
        self.push(Node::Input(i), value)
    }
    pub(crate) fn constant_of(&self, v: u32) -> Option<Ef> {
        match self.nodes[v as usize] {
            Node::Const(_) => Some(self.values[v as usize]),
            _ => None,
        }
    }
    /// `(-y) b = -(y b)`: a negation outside a product folds into a sum.
    pub(super) fn negated(&self, v: u32) -> Option<u32> {
        match self.nodes[v as usize] {
            Node::Scale(c, y) if self.values[c as usize] == -Ef::ONE => Some(y),
            _ => None,
        }
    }
    fn product(&mut self, a: u32, b: u32) -> u32 {
        if self.constant_of(a).is_none() && self.constant_of(b).is_none() {
            let (na, nb) = (self.negated(a), self.negated(b));
            if let Some(y) = na.filter(|_| nb.is_none()) {
                let p = self.product(y, b);
                let m = self.constant(-Ef::ONE);
                return self.product(m, p);
            }
            if let Some(y) = nb.filter(|_| na.is_none()) {
                let p = self.product(a, y);
                let m = self.constant(-Ef::ONE);
                return self.product(m, p);
            }
        }
        let value = self.values[a as usize] * self.values[b as usize];
        match (self.constant_of(a), self.constant_of(b)) {
            (Some(_), Some(_)) => self.constant(value),
            (Some(c), None) | (None, Some(c)) if c == Ef::ZERO => self.constant(Ef::ZERO),
            (Some(c), None) if c == Ef::ONE => b,
            (None, Some(c)) if c == Ef::ONE => a,
            (Some(_), None) => self.push(Node::Scale(a, b), value),
            (None, Some(_)) => self.push(Node::Scale(b, a), value),
            (None, None) => self.push(Node::Mul(a.min(b), a.max(b)), value),
        }
    }
    fn add(&mut self, terms: &[u32]) -> u32 {
        let mut offset = Ef::ZERO;
        let mut list = Vec::new();
        for &t in terms {
            match self.constant_of(t) {
                Some(c) => offset += c,
                None => list.push(t),
            }
        }
        list.sort_unstable();
        let value = list
            .iter()
            .fold(offset, |acc, &t| acc + self.values[t as usize]);
        if list.is_empty() {
            return self.constant(offset);
        }
        if list.len() == 1 && offset == Ef::ZERO {
            return list[0];
        }
        let k = self.constant(offset);
        self.push(Node::Sum(list, k), value)
    }
    /// Coefficient `l` of `x` as a base element.
    pub(crate) fn limb(&mut self, x: u32, l: u8) -> u32 {
        let value = Ef::from_base(self.values[x as usize].0[usize::from(l)]);
        match self.constant_of(x) {
            Some(_) => self.constant(value),
            None => self.push(Node::Limb(x, l), value),
        }
    }
    pub(crate) fn inverse(&mut self, x: u32) -> Option<u32> {
        let value = self.values[x as usize].inv()?;
        if self.constant_of(x).is_some() {
            return Some(self.constant(value));
        }
        let y = self.push(Node::Inv(x), value);
        let e = self.product(x, y);
        self.checks.push(e);
        Some(y)
    }
    /// The product of the checks of the reciprocals, if any.
    pub(crate) fn check(&mut self) -> Option<u32> {
        let checks = self.checks.clone();
        let (&first, rest) = checks.split_first()?;
        Some(rest.iter().fold(first, |acc, &e| self.product(acc, e)))
    }
}

impl Arith for Rec {
    type V = u32;
    fn constant(&mut self, c: Ef) -> u32 {
        self.push(Node::Const(limbs(c)), c)
    }
    fn fma(&mut self, a: u32, b: u32, d: u32) -> u32 {
        let p = self.product(a, b);
        self.add(&[p, d])
    }
    fn dot(&mut self, pairs: &[(u32, u32)], d: u32) -> u32 {
        let mut terms: Vec<u32> = pairs.iter().map(|&(a, b)| self.product(a, b)).collect();
        terms.push(d);
        self.add(&terms)
    }
    fn seventh(&mut self, x: u32, k: Fp) -> u32 {
        let v = self.values[x as usize] + Ef::from_base(k);
        let value = v * v * v * v * v * v * v;
        match self.constant_of(x) {
            Some(_) => self.constant(value),
            None => self.push(Node::Seventh(x, k.as_u64()), value),
        }
    }
    fn absent(&self, v: u32) -> bool {
        self.constant_of(v) == Some(Ef::ZERO)
    }
}

/// Inputs of the replay, in the order of the generated code.
pub(crate) struct Inputs {
    pub public: [Ef; PUBLIC_WORDS],
    pub bus: [Ef; 2],
    pub alpha: Ef,
    pub term: [Ef; TERM_LOG],
    pub lambda: Ef,
    pub point: [Ef; crate::ZC],
    pub main: [Ef; MAIN_OPENINGS],
}

/// Record the replay on `inputs` and return the graph with the nodes of
/// the public sum and of the constraint polynomial.
pub(crate) fn record(inputs: &Inputs) -> Option<(Rec, u32, u32)> {
    let mut r = Rec::default();
    let public = core::array::from_fn(|i| r.input(format!("words {i}"), inputs.public[i]));
    let bus = core::array::from_fn(|i| r.input(format!("bus {i}"), inputs.bus[i]));
    let alpha = r.input("alpha".into(), inputs.alpha);
    let term = core::array::from_fn(|i| r.input(format!("term {i}"), inputs.term[i]));
    let lambda = r.input("lambda".into(), inputs.lambda);
    let point: [u32; crate::ZC] =
        core::array::from_fn(|i| r.input(format!("point {i}"), inputs.point[i]));
    let main = core::array::from_fn(|i| r.input(format!("main {i}"), inputs.main[i]));
    let (sum, air) = native::evaluate_with(
        &mut r,
        &Key::CORE_SHRINK,
        &public,
        bus,
        alpha,
        &term,
        lambda,
        &point,
        &main,
        &mut |a: &mut Rec, x| a.inverse(x),
    )
    .ok()?;
    Some((r, sum, air))
}

/// Record the Stage B constraint polynomial at the zerocheck point.
pub(crate) fn record_air(
    opens: &[Ef; crate::layout::OPENINGS],
    point: &[Ef; crate::layout::ROW_LOG],
    coins: &[Ef; crate::N],
    roots: &[[Ef; 4]; 2],
    alpha: Ef,
) -> (Rec, u32) {
    use crate::layout::{COLS, NEXT};
    let mut r = Rec::default();
    let o: Vec<u32> = (0..opens.len())
        .map(|i| r.input(format!("opens {i}"), opens[i]))
        .collect();
    let point: [u32; crate::layout::ROW_LOG] =
        core::array::from_fn(|i| r.input(format!("point {i}"), point[i]));
    let coins: [u32; crate::N] = core::array::from_fn(|i| r.input(format!("coins {i}"), coins[i]));
    let roots: [[u32; 4]; 2] = core::array::from_fn(|t| {
        core::array::from_fn(|l| r.input(format!("roots {}", 4 * t + l), roots[t][l]))
    });
    let alpha = r.input("alpha".into(), alpha);
    let s = stage::selectors_at(&mut r, &point);
    let cur: [u32; COLS] = core::array::from_fn(|i| o[i]);
    let next: [u32; NEXT.len()] = core::array::from_fn(|i| o[COLS + i]);
    let shift: [u32; 6] = core::array::from_fn(|i| o[COLS + NEXT.len() + i]);
    let v = stage::evaluate(&mut r, &cur, &next, &shift, &s, &coins, &roots, alpha);
    (r, v)
}

/// Operation counts of the graph reachable from `roots`.
pub(crate) fn stats(r: &Rec, roots: &[u32]) -> String {
    let mut live = vec![false; r.nodes.len()];
    let mut stack: Vec<u32> = roots.to_vec();
    while let Some(v) = stack.pop() {
        if core::mem::replace(&mut live[v as usize], true) {
            continue;
        }
        match &r.nodes[v as usize] {
            Node::Mul(a, b) | Node::Scale(a, b) => stack.extend([*a, *b]),
            Node::Sum(list, k) => {
                stack.extend(list.iter().copied());
                stack.push(*k);
            }
            Node::Seventh(x, _) | Node::Inv(x) | Node::Limb(x, _) => stack.push(*x),
            Node::Const(_) | Node::Input(_) => {}
        }
    }
    let (mut mul, mut base, mut ext, mut sum, mut terms, mut seventh, mut inv) =
        (0, 0, 0, 0, 0, 0, 0);
    for (i, n) in r.nodes.iter().enumerate() {
        if !live[i] {
            continue;
        }
        match n {
            Node::Mul(..) => mul += 1,
            Node::Scale(c, _) => {
                let c = r.values[*c as usize];
                if c.0[1] == Fp::ZERO && c.0[2] == Fp::ZERO {
                    base += 1;
                } else {
                    ext += 1;
                }
            }
            Node::Sum(list, _) => {
                sum += 1;
                terms += list.len();
            }
            Node::Seventh(..) => seventh += 1,
            Node::Inv(_) => inv += 1,
            _ => {}
        }
    }
    format!(
        "live {} of {}: mul {mul}, base scale {base}, ext scale {ext}, sums {sum} ({terms} terms), seventh {seventh}, inv {inv}",
        live.iter().filter(|&&x| x).count(),
        r.nodes.len()
    )
}

/// Limbs of a register stay below `LIMIT * p < 2^79`.
const LIMIT: u64 = 1 << 15;
const P: u64 = 0xffff_ffff_0000_0001;

/// The operations of the register machine. All read registers only, so a
/// constant is a register that the loader fills.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum Kind {
    /// `d <- times a b + c`.
    Mad,
    /// `d <- c + p - times a b`, limb by limb.
    Nmad,
    /// `d <- a + b + c`.
    Lin,
    /// `d <- sbox (a + b) + c`.
    Sbox,
    /// `d <- inv a`, zero for zero.
    Inv,
}
const KINDS: [Kind; 5] = [Kind::Mad, Kind::Nmad, Kind::Lin, Kind::Sbox, Kind::Inv];

/// An operation on values, or on registers once they are assigned.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Ins {
    pub kind: Kind,
    pub d: usize,
    pub a: usize,
    pub b: usize,
    pub c: usize,
}

/// A register as three limbs, `c0` first, as in `Field.lean`.
type Limbs = [u128; 3];

fn to_ef(x: Limbs) -> Ef {
    Ef(x.map(|l| Fp::from_u64(u64::try_from(l % u128::from(P)).unwrap_or(0))))
}
fn of_ef(x: Ef) -> Limbs {
    limbs(x).map(u128::from)
}

/// Where a value comes from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Place {
    Const([u64; 3]),
    /// Input number `i` of the graph.
    Input(usize),
    /// The result of an operation.
    Result,
}

/// The values zero and one, which every program has.
const ZERO: usize = 0;
const ONE: usize = 1;

/// A lowered graph: operations in single-assignment form over numbered
/// values, with the expected result of those that finish a node.
struct Lowered {
    ops: Vec<Ins>,
    places: Vec<Place>,
    expect: Vec<Option<Ef>>,
    outputs: Vec<usize>,
}

/// Lower the graph reachable from `outputs`. A product, scaling or S-box
/// read only by a sum is folded into the sum's accumulation. With `mixed`,
/// sums and negated products have their own operations; otherwise every sum
/// is a [`Kind::Mad`] by one, for programs of products.
struct Lower<'a> {
    r: &'a Rec,
    mixed: bool,
    fused: Vec<bool>,
    value: Vec<usize>,
    bound: Vec<u64>,
    constants: HashMap<[u64; 3], usize>,
    out: Lowered,
}

impl Lower<'_> {
    fn constant(&mut self, c: Ef) -> usize {
        let key = limbs(c);
        if let Some(&i) = self.constants.get(&key) {
            return i;
        }
        let i = self.place(Place::Const(key), u64::from(c != Ef::ZERO));
        self.constants.insert(key, i);
        i
    }
    fn place(&mut self, place: Place, bound: u64) -> usize {
        self.out.places.push(place);
        self.bound.push(bound);
        self.out.places.len() - 1
    }
    fn op(&mut self, kind: Kind, a: usize, b: usize, c: usize) -> usize {
        let bound = match kind {
            Kind::Lin => self.bound[a] + self.bound[b] + self.bound[c],
            Kind::Inv => 1,
            _ => 1 + self.bound[c],
        };
        assert!(bound <= LIMIT, "a register above the limit");
        let d = self.place(Place::Result, bound);
        self.out.ops.push(Ins { kind, d, a, b, c });
        self.out.expect.push(None);
        d
    }
    /// The operation of a folded or free-standing term, added to `c`.
    fn term(&mut self, t: usize, c: usize) -> usize {
        let r = self.r;
        match r.nodes[t] {
            Node::Mul(a, b) => {
                self.op(Kind::Mad, self.value[a as usize], self.value[b as usize], c)
            }
            Node::Scale(k, x) => {
                if let Node::Mul(a, b) = self.r.nodes[x as usize]
                    && self.fused[x as usize]
                {
                    return self.op(
                        Kind::Nmad,
                        self.value[a as usize],
                        self.value[b as usize],
                        c,
                    );
                }
                let k = self.constant(self.r.values[k as usize]);
                self.op(Kind::Mad, self.value[x as usize], k, c)
            }
            Node::Seventh(x, k) => {
                let k = self.constant(Ef::from_base(Fp::from_u64(k)));
                self.op(Kind::Sbox, self.value[x as usize], k, c)
            }
            Node::Inv(x) => {
                assert_eq!(c, ZERO);
                self.op(Kind::Inv, self.value[x as usize], ZERO, ZERO)
            }
            ref n => unreachable!("term {n:?}"),
        }
    }
    /// The sum of folded terms and values.
    fn sum(&mut self, folded: &[usize], mut plain: Vec<usize>) -> usize {
        for x in &mut plain {
            if self.bound[*x] > LIMIT / 4 {
                *x = self.op(Kind::Mad, *x, ONE, ZERO);
            }
        }
        plain.reverse();
        let mut acc = None;
        for &t in folded {
            let c = acc.unwrap_or_else(|| plain.pop().unwrap_or(ZERO));
            acc = Some(self.term(t, c));
        }
        let mut acc = acc.unwrap_or_else(|| plain.pop().unwrap_or(ZERO));
        while let Some(x) = plain.pop() {
            acc = if self.mixed {
                if self.bound[acc] > LIMIT / 4 {
                    acc = self.op(Kind::Mad, acc, ONE, ZERO);
                }
                let y = plain.pop().unwrap_or(ZERO);
                self.op(Kind::Lin, x, y, acc)
            } else {
                self.op(Kind::Mad, x, ONE, acc)
            };
        }
        acc
    }
}

/// A small factor for which repeated addition is cheaper than a product.
fn repeats(c: Ef) -> Option<usize> {
    [2, 3].into_iter().find(|&k| c == Ef::from_u64(k as u64))
}

fn lower(r: &Rec, outputs: &[u32], mixed: bool) -> Lowered {
    let n = r.nodes.len();
    let operands = |node: &Node| -> Vec<usize> {
        match node {
            Node::Mul(a, b) | Node::Scale(a, b) => vec![*a as usize, *b as usize],
            Node::Sum(list, k) => list.iter().chain([k]).map(|&x| x as usize).collect(),
            Node::Seventh(x, _) | Node::Inv(x) | Node::Limb(x, _) => vec![*x as usize],
            Node::Const(_) | Node::Input(_) => vec![],
        }
    };
    let mut live = vec![false; n];
    let mut uses = vec![0usize; n];
    let mut user = vec![usize::MAX; n];
    for &o in outputs {
        live[o as usize] = true;
        uses[o as usize] += 2;
    }
    for i in (0..n).rev() {
        if live[i] {
            for o in operands(&r.nodes[i]) {
                live[o] = true;
                uses[o] += 1;
                user[o] = i;
            }
        }
    }
    let into_sum = |i: usize| uses[i] == 1 && matches!(r.nodes[user[i]], Node::Sum(..));
    let mut fused = vec![false; n];
    for i in (0..n).filter(|&i| live[i]) {
        match r.nodes[i] {
            Node::Mul(..) | Node::Seventh(..) => fused[i] = into_sum(i),
            Node::Scale(c, x) => {
                let c = r.values[c as usize];
                fused[i] = into_sum(i) && !(mixed && repeats(c).is_some());
                let x = x as usize;
                // `-(a b)`, with `a b` read only here.
                if mixed && fused[i] && c == -Ef::ONE && matches!(r.nodes[x], Node::Mul(..)) {
                    fused[x] = uses[x] == 1;
                }
            }
            _ => {}
        }
    }
    let mut l = Lower {
        r,
        mixed,
        fused,
        value: vec![usize::MAX; n],
        bound: Vec::new(),
        constants: HashMap::new(),
        out: Lowered {
            ops: Vec::new(),
            places: Vec::new(),
            expect: Vec::new(),
            outputs: Vec::new(),
        },
    };
    assert_eq!((l.constant(Ef::ZERO), l.constant(Ef::ONE)), (ZERO, ONE));
    for i in 0..n {
        if !live[i] || l.fused[i] {
            continue;
        }
        let v = match &r.nodes[i] {
            // Constants are placed when an operation reads them.
            Node::Const(_) => continue,
            Node::Input(k) => l.place(Place::Input(*k as usize), 2),
            Node::Sum(list, k) => {
                let (folded, rest): (Vec<usize>, Vec<usize>) =
                    list.iter().map(|&t| t as usize).partition(|&t| l.fused[t]);
                let mut plain = Vec::new();
                for t in rest {
                    match r.nodes[t] {
                        Node::Scale(c, x) if mixed && uses[t] == 1 => {
                            let k = repeats(r.values[c as usize]).unwrap_or(0);
                            plain.extend(core::iter::repeat_n(l.value[x as usize], k));
                        }
                        _ => plain.push(l.value[t]),
                    }
                }
                let k = r.values[*k as usize];
                if k != Ef::ZERO {
                    plain.push(l.constant(k));
                }
                l.sum(&folded, plain)
            }
            Node::Scale(c, x) if mixed && repeats(r.values[*c as usize]).is_some() => {
                if into_sum(i) {
                    continue;
                }
                let k = repeats(r.values[*c as usize]).unwrap_or(0);
                l.sum(&[], vec![l.value[*x as usize]; k])
            }
            _ => l.term(i, ZERO),
        };
        l.value[i] = v;
        if let Some(e) = l.out.expect.last_mut()
            && l.out.ops.last().is_some_and(|o| o.d == v)
        {
            *e = Some(r.values[i]);
        }
    }
    // The outputs, reduced.
    for &o in outputs {
        let v = l.op(Kind::Mad, l.value[o as usize], ONE, ZERO);
        if let Some(e) = l.out.expect.last_mut() {
            *e = Some(r.values[o as usize]);
        }
        l.out.outputs.push(v);
    }
    l.out
}

/// How far ahead of the first pending operation the scheduler looks: it
/// trades padding against live registers.
const WINDOW: usize = 1500;

/// A word of operations: `None` is padding. The kinds of a word follow
/// from its first: a word that starts with [`Kind::Mad`] has the kinds of
/// the pattern, any other has one kind, and a reciprocal is alone.
type Word = Vec<Option<usize>>;

fn kinds_of(first: Kind, pattern: &[Kind]) -> Vec<Kind> {
    match first {
        Kind::Mad => pattern.to_vec(),
        Kind::Inv => vec![Kind::Inv],
        k => vec![k; pattern.len()],
    }
}

/// Order the operations into words: words of the pattern while they fill,
/// and words of a rarer operation when enough of it, or nothing else, is
/// ready. Programs of products alone keep their order.
fn schedule(ops: &[Ins], pattern: &[Kind]) -> Vec<(Kind, Word)> {
    let maker: HashMap<usize, usize> = ops.iter().enumerate().map(|(i, o)| (o.d, i)).collect();
    let mut waits = vec![0; ops.len()];
    let mut readers = vec![Vec::new(); ops.len()];
    for (i, o) in ops.iter().enumerate() {
        for x in [o.a, o.b, o.c] {
            if let Some(&m) = maker.get(&x) {
                waits[i] += 1;
                readers[m].push(i);
            }
        }
    }
    let mut done = vec![false; ops.len()];
    let mut first = 0;
    let mut left = ops.len();
    let mut words = Vec::new();
    while left > 0 {
        while done[first] {
            first += 1;
        }
        let end = (first + WINDOW).min(ops.len());
        let candidates: Vec<(Kind, Word)> = [Kind::Mad, Kind::Nmad, Kind::Sbox, Kind::Inv]
            .into_iter()
            .map(|head| {
                let mut freed: HashMap<usize, usize> = HashMap::new();
                let mut used: Vec<usize> = Vec::new();
                let word = kinds_of(head, pattern)
                    .into_iter()
                    .map(|kind| {
                        let i = (first..end).find(|&i| {
                            ops[i].kind == kind
                                && !done[i]
                                && !used.contains(&i)
                                && waits[i] == *freed.get(&i).unwrap_or(&0)
                        })?;
                        used.push(i);
                        for &x in &readers[i] {
                            *freed.entry(x).or_default() += 1;
                        }
                        Some(i)
                    })
                    .collect();
                (head, word)
            })
            .collect();
        let filled = |w: &Word| w.iter().flatten().count();
        let full = candidates[1..].iter().find(|(_, w)| filled(w) == w.len());
        let main = &candidates[0];
        let best = if filled(&main.1) == main.1.len() {
            main
        } else if let Some(w) = full {
            w
        } else if 2 * filled(&main.1) >= main.1.len() {
            main
        } else {
            candidates
                .iter()
                .max_by_key(|(_, w)| filled(w) * 8 / w.len())
                .unwrap_or(main)
        };
        for &i in best.1.iter().flatten() {
            done[i] = true;
            left -= 1;
            for &x in &readers[i] {
                waits[x] -= 1;
            }
        }
        words.push(best.clone());
    }
    words
}

/// The operations of one satellite on registers of its own.
pub(crate) struct Segment {
    /// The words of operations, with the expected results.
    pub code: Vec<Vec<(Ins, Option<Ef>)>>,
    /// Constant registers from slot 2: base elements, then the others.
    pub base: Vec<u64>,
    pub ext: Vec<[u64; 3]>,
    /// The first input register, and the graph input of each (or none for
    /// an unread one between two that are read).
    pub first_input: usize,
    pub inputs: Vec<usize>,
    /// The first register read from the spill area, and their number:
    /// `(register, spill index, length)` runs.
    pub reload: Vec<(usize, usize, usize)>,
    /// Results that later segments read, or the outputs:
    /// `(register, spill index)`, consecutive.
    pub keep: Vec<(usize, usize)>,
    pub slots: usize,
}

/// A program of the register machine.
pub(crate) struct Vm {
    pub segments: Vec<Segment>,
    /// The kinds of the operations of a main word.
    pub pattern: Vec<Kind>,
    /// Registers of every segment: 512 or 1024.
    pub size: usize,
    pub spilled: usize,
}

impl Vm {
    pub(crate) fn words(&self) -> usize {
        self.segments.iter().map(|s| s.code.len()).sum()
    }
    const fn bits(&self) -> usize {
        if self.size == 512 { 9 } else { 10 }
    }
    /// Rough gas of the operations, to compare patterns.
    fn cost(&self) -> usize {
        let words = self.segments.iter().flat_map(|s| &s.code);
        words
            .flatten()
            .map(|(i, _)| match i.kind {
                Kind::Mad | Kind::Nmad => 400,
                Kind::Lin => 140,
                Kind::Sbox => 900,
                Kind::Inv => 3_000,
            })
            .sum::<usize>()
            + 100 * self.words()
    }
}

/// Words per segment: each segment is a satellite stage, whose table must
/// leave room for the interpreter under the EIP-170 limit.
const SEGMENT: usize = 640;
/// Words of a kernel program: the two of them share the work evenly.
const PART: usize = 620;
/// How far a cut may move from an even split to a point where fewer
/// registers are live.
const SLACK: usize = 60;

/// Nodes of the graph of a loop body. Above 256, in a program as large as
/// this one, Tarn gives up proving that an index is in range and tests every
/// access (`bounds::finder` of v0.1.0-beta.1), at about 60 gas an operation.
const NODES: usize = 256;

/// About how many nodes the body that runs a word of `pattern` has.
fn nodes(pattern: &[Kind]) -> usize {
    let of = |k: &Kind| if *k == Kind::Lin { 18 } else { 52 };
    15 + pattern.iter().map(of).sum::<usize>()
}

/// Lower, schedule, cut and assign registers, with the cheapest pattern of
/// a word. A program of products alone, unless `mixed`, has a pattern of
/// products.
#[expect(clippy::panic, reason = "a generator that only tests run")]
pub(crate) fn encode(r: &Rec, outputs: &[u32], mixed: bool) -> Vm {
    let l = &lower(r, outputs, mixed);
    (3..=7)
        .flat_map(|per| {
            let sums = if mixed { 1..per } else { 0..1 };
            sums.map(move |sums| -> Vec<Kind> {
                // The sums spread evenly over the word, a product first.
                (0..per)
                    .map(|j| {
                        if (j + 1) * sums / per > j * sums / per {
                            Kind::Lin
                        } else {
                            Kind::Mad
                        }
                    })
                    .collect()
            })
        })
        .filter(|pattern| nodes(pattern) <= NODES)
        .filter_map(|pattern| assign(r, l, &pattern))
        .min_by_key(Vm::cost)
        .unwrap_or_else(|| panic!("too many registers"))
}

/// Schedule for a pattern and assign registers, if there are enough.
fn assign(r: &Rec, l: &Lowered, pattern: &[Kind]) -> Option<Vm> {
    let words = schedule(&l.ops, pattern);
    let n = words.len();
    let count = n.div_ceil(SEGMENT);
    // The last word that reads each value; outputs are read at the end.
    let mut last = vec![0; l.places.len()];
    let mut made = vec![0; l.places.len()];
    for (t, (_, word)) in words.iter().enumerate() {
        for &i in word.iter().flatten() {
            let o = l.ops[i];
            for x in [o.a, o.b, o.c] {
                last[x] = t;
            }
            made[o.d] = t;
        }
    }
    for &o in &l.outputs {
        last[o] = usize::MAX;
    }
    let result = |x: usize| l.places[x] == Place::Result;
    let live_at = |t: usize| {
        (0..l.places.len())
            .filter(|&x| result(x) && made[x] < t && last[x] >= t && last[x] != usize::MAX)
            .count()
    };
    let mut cuts = vec![0];
    for k in 1..count {
        let prev = cuts[k - 1];
        let ideal = k * n / count;
        let lo = ideal.saturating_sub(SLACK).max(prev + 1);
        let hi = (ideal + SLACK).min(prev + SEGMENT).min(n - 1);
        cuts.push(
            (lo..=hi)
                .min_by_key(|&t| (live_at(t), t.abs_diff(ideal)))
                .unwrap_or(ideal),
        );
    }
    cuts.push(n);
    // Spill indices, in the order of the segments that make the values.
    let segment_of = |t: usize| cuts.iter().rposition(|&c| c <= t).unwrap_or(0);
    let mut spill: HashMap<usize, usize> = HashMap::new();
    for i in words.iter().flat_map(|w| w.1.iter().flatten()) {
        let d = l.ops[*i].d;
        if last[d] != usize::MAX && segment_of(last[d]) > segment_of(made[d]) {
            let next = spill.len();
            spill.insert(d, next);
        }
    }
    let segments: Vec<Segment> = (0..count)
        .map(|k| {
            let range = cuts[k]..cuts[k + 1];
            segment(r, l, &words, range, &last, &spill, pattern)
        })
        .collect();
    let slots = segments.iter().map(|s| s.slots).max().unwrap_or(0) + RESERVED;
    let size = if slots <= 512 { 512 } else { 1024 };
    let bits = if size == 512 { 9 } else { 10 };
    (slots <= size && 4 * bits * pattern.len() <= 256).then_some(Vm {
        segments,
        pattern: pattern.to_vec(),
        size,
        spilled: spill.len(),
    })
}

fn split_name(name: &str) -> (&str, usize) {
    let (field, k) = name.split_once(' ').unwrap_or((name, "0"));
    (field, k.parse().unwrap_or(0))
}

/// Assign the registers of one segment: zero, one, the constants, the
/// inputs, the values of earlier segments, those kept for later ones, then
/// the others, reused after their last read.
fn segment(
    r: &Rec,
    l: &Lowered,
    words: &[(Kind, Word)],
    range: core::ops::Range<usize>,
    last: &[usize],
    spill: &HashMap<usize, usize>,
    pattern: &[Kind],
) -> Segment {
    let mut slot: HashMap<usize, usize> = HashMap::from([(ZERO, 0), (ONE, 1)]);
    let mut base = Vec::new();
    let mut ext = Vec::new();
    let mut inputs = Vec::new();
    let mut old = std::collections::BTreeSet::new();
    let mut mine = std::collections::BTreeSet::new();
    let mut seen = std::collections::BTreeSet::new();
    for &i in words[range.clone()]
        .iter()
        .flat_map(|w| w.1.iter().flatten())
    {
        let o = l.ops[i];
        for x in [o.a, o.b, o.c] {
            if x == ZERO || x == ONE || mine.contains(&x) || !seen.insert(x) {
                continue;
            }
            match l.places[x] {
                Place::Const([k, 0, 0]) => base.push((k, x)),
                Place::Const(k) => ext.push((k, x)),
                Place::Input(k) => inputs.push((split_name(&r.names[k]), k, x)),
                Place::Result => {
                    old.insert((spill[&x], x));
                }
            }
        }
        mine.insert(o.d);
    }
    let mut next = 2;
    for (_, x) in &base {
        slot.insert(*x, next);
        next += 1;
    }
    for (_, x) in &ext {
        slot.insert(*x, next);
        next += 1;
    }
    let first_input = next;
    inputs.sort_unstable();
    let mut listed: Vec<usize> = Vec::new();
    let mut previous: Option<(&str, usize)> = None;
    for &((field, k), number, x) in &inputs {
        // Load through short gaps: a loop is smaller than single loads.
        if let Some((f, p)) = previous
            && f == field
            && k - p <= 3
        {
            for q in p + 1..k {
                let name = format!("{field} {q}");
                let at = r.names.iter().position(|n| *n == name);
                listed.push(at.unwrap_or(usize::MAX));
                next += 1;
            }
        }
        previous = Some((field, k));
        slot.insert(x, next);
        listed.push(number);
        next += 1;
    }
    let mut reload: Vec<(usize, usize, usize)> = Vec::new();
    for &(at, x) in &old {
        slot.insert(x, next);
        match reload.last_mut() {
            Some((_, from, len)) if *from + *len == at => *len += 1,
            _ => reload.push((next, at, 1)),
        }
        next += 1;
    }
    let mut keep = Vec::new();
    let kept: Vec<usize> = if range.end == words.len() {
        l.outputs.clone()
    } else {
        let mut v: Vec<usize> = mine
            .iter()
            .copied()
            .filter(|x| spill.contains_key(x) && last[*x] >= range.end)
            .collect();
        v.sort_by_key(|x| spill[x]);
        v
    };
    for (j, &x) in kept.iter().enumerate() {
        slot.insert(x, next);
        keep.push((next, *spill.get(&x).unwrap_or(&j)));
        next += 1;
    }
    // The target of padding.
    let junk = next;
    next += 1;
    let fixed = next;
    let mut free: std::collections::BTreeSet<usize> = std::collections::BTreeSet::new();
    // The last read of a value in its last word.
    let mut reads: HashMap<usize, usize> = HashMap::new();
    let read = words[range.clone()]
        .iter()
        .flat_map(|w| w.1.iter().flatten());
    for (at, &i) in read.enumerate() {
        for x in [l.ops[i].a, l.ops[i].b, l.ops[i].c] {
            reads.insert(x, at);
        }
    }
    let mut at = 0;
    let mut code = Vec::new();
    for t in range {
        let (head, word) = &words[t];
        let mut out = Vec::new();
        for (&i, kind) in word.iter().zip(kinds_of(*head, pattern)) {
            let Some(i) = i else {
                let z = Ins {
                    kind,
                    d: junk,
                    a: 0,
                    b: 0,
                    c: 0,
                };
                out.push((z, None));
                continue;
            };
            let o = l.ops[i];
            let [a, b, c] = [o.a, o.b, o.c].map(|x| slot[&x]);
            for x in [o.a, o.b, o.c] {
                if last[x] == t && reads[&x] == at && slot[&x] >= fixed {
                    free.insert(slot[&x]);
                }
            }
            at += 1;
            let d = *slot.entry(o.d).or_insert_with(|| {
                free.pop_first().unwrap_or_else(|| {
                    next += 1;
                    next - 1
                })
            });
            out.push((Ins { kind, d, a, b, c }, l.expect[i]));
        }
        code.push(out);
    }
    Segment {
        code,
        base: base.into_iter().map(|x| x.0).collect(),
        ext: ext.into_iter().map(|x| x.0).collect(),
        first_input,
        inputs: listed,
        reload,
        keep,
        slots: next,
    }
}

/// Run the program as the generated code does, with fresh registers in each
/// segment, checking the limbs and the result of every node.
pub(crate) fn run(vm: &Vm, r: &Rec) -> core::result::Result<Vec<Ef>, String> {
    const LIMB: u128 = 1 << 80;
    let mut by_number = vec![Ef::ZERO; r.names.len()];
    for (i, node) in r.nodes.iter().enumerate() {
        if let Node::Input(k) = node {
            by_number[*k as usize] = r.values[i];
        }
    }
    let mut spill = vec![[0; 3]; vm.spilled];
    let mut out = Vec::new();
    for (k, s) in vm.segments.iter().enumerate() {
        let mut regs = vec![[0u128; 3]; vm.size];
        regs[1] = of_ef(Ef::ONE);
        for (j, &x) in s.base.iter().enumerate() {
            regs[2 + j] = [x.into(), 0, 0];
        }
        for (j, &x) in s.ext.iter().enumerate() {
            regs[2 + s.base.len() + j] = x.map(u128::from);
        }
        for (j, &x) in s.inputs.iter().enumerate() {
            regs[s.first_input + j] = by_number.get(x).map_or([0; 3], |&v| of_ef(v));
        }
        for &(to, from, len) in &s.reload {
            regs[to..to + len].copy_from_slice(&spill[from..from + len]);
        }
        for (ins, expect) in s.code.iter().flatten() {
            let (a, b, c) = (regs[ins.a], regs[ins.b], regs[ins.c]);
            let add = |x: Limbs, y: Limbs| [x[0] + y[0], x[1] + y[1], x[2] + y[2]];
            let v = match ins.kind {
                Kind::Mad => add(of_ef(to_ef(a) * to_ef(b)), c),
                Kind::Nmad => {
                    let t = of_ef(to_ef(a) * to_ef(b));
                    [0, 1, 2].map(|q| c[q] + u128::from(P) - t[q])
                }
                Kind::Lin => add(add(a, b), c),
                Kind::Sbox => {
                    let y = add(a, b);
                    if y.iter().any(|&x| x >= LIMB) {
                        return Err(format!("sbox operand above 2^80 in {ins:?}"));
                    }
                    let y = to_ef(y);
                    add(of_ef(y * y * y * y * y * y * y), c)
                }
                Kind::Inv => of_ef(to_ef(a).inv().unwrap_or(Ef::ZERO)),
            };
            if v.iter().any(|&x| x >= LIMB) {
                return Err(format!("result above 2^80 in {ins:?}"));
            }
            regs[ins.d] = v;
            if expect.is_some_and(|e| to_ef(v) != e) {
                return Err(format!("{ins:?} wrote a wrong value"));
            }
        }
        if regs[0] != [0; 3] {
            return Err("the zero register changed".into());
        }
        for &(from, to) in &s.keep {
            if k + 1 == vm.segments.len() {
                out.push(to_ef(regs[from]));
            } else {
                spill[to] = regs[from];
            }
        }
    }
    Ok(out)
}

/// A generated module: its name under `StageBRvm`, its doc comment, the
/// verifier state each input is loaded from (input name, index), and the
/// fields of the verifier state its `stage` sets: the flag, then the
/// outputs. With `checked`, the program has one more output, the product
/// of the checks of its reciprocals ([`Rec::check`]), and the flag is
/// whether it is one.
pub(crate) struct Spec {
    pub name: &'static str,
    pub doc: &'static str,
    pub source: fn(&str, &str) -> String,
    /// Statements the loader runs first, for sources that need them.
    pub setup: &'static str,
    pub ok: &'static str,
    pub outputs: &'static [&'static str],
    pub checked: bool,
}

/// The RVM replay reads the statement words and the publics.
pub(crate) const REPLAY: Spec = Spec {
    name: "Rvm",
    doc: "The public side of the bus and the constraint polynomial of the core machine at\n\
          the published challenges and openings (`starkryoshka_rvm::proof::native`), as a\n\
          program of the register machine below. `ok` is cleared when a public tuple hits\n\
          the pole: the product of `x x^-1` over the reciprocals is then not one.",
    source: |field, k| match field {
        "words" => format!("c[C.words {k}]"),
        "bus" => format!("c[C.pub (pBus+{k})]"),
        "alpha" => "c[C.pub pAlpha]".into(),
        "term" => format!("c[C.pub (pTerm+{k})]"),
        "lambda" => "c[C.pub pLambda]".into(),
        "point" => format!("c[C.pub (pPoint+{k})]"),
        "main" => format!("c[C.pub (pMain+{k})]"),
        _ => unreachable!("input {field}"),
    },
    setup: "",
    ok: "C.rok",
    outputs: &["C.rsum", "C.rair"],
    checked: true,
};

/// The Stage B constraint polynomial reads the openings, the zerocheck
/// point, the WHIR coins, the roots and the batching coin.
pub(crate) const AIR: Spec = Spec {
    name: "Air",
    doc: "The batched constraints of the Stage B table at the zerocheck point\n\
          (`crate::air::evaluate` with the selectors of `crate::select`), as a program of\n\
          the register machine below.",
    source: |field, k| match field {
        "opens" => format!("c[C.opens {k}]"),
        "point" => format!("c[C.point {k}]"),
        "coins" => format!("c[C.pub (pCoins+{k})]"),
        "roots" => format!("c[C.roots {k}]"),
        "alpha" => "c[C.alpha]".into(),
        _ => unreachable!("input {field}"),
    },
    setup: "",
    ok: "C.aok",
    outputs: &["C.relation"],
    checked: false,
};

/// The value of the main openings at `eta`, and the powers of `delta` that
/// combine the limbs of a claimed value. They stay in the last registers:
/// Tarn's checker refuses a loop that only writes an array and reads a word
/// computed before it.
const SETUP: &str = "let d := c[C.delta]
    r[511] := d
    r[510] := times d d
    let v ← mainValue c
    r[509] := v";
/// The registers that [`SETUP`] uses.
const RESERVED: usize = 3;

/// The inputs of the claims programs.
fn claims_source(field: &str, k: &str) -> String {
    match field {
        "pub" => format!("c[C.pub {k}]"),
        "roots" => format!("c[C.roots {k}]"),
        "first" => "c[C.first]".into(),
        "words" => format!("c[C.words {k}]"),
        "delta" => "c[C.delta]".into(),
        "rsum" => "c[C.rsum]".into(),
        "combined" => format!("combine c[C.pub {k}] r[511] r[510]"),
        "combinedsum" => "combine c[C.rsum] r[511] r[510]".into(),
        "combinedvalue" => "combine r[509] r[511] r[510]".into(),
        "value" => "r[509]".into(),
        "rair" => "c[C.rair]".into(),
        "opens" => format!("c[C.opens {k}]"),
        "bcoins" => format!("c[C.bcoins {k}]"),
        "poly" => format!("c[C.poly {k}]"),
        "zpoint" => format!("c[C.point {k}]"),
        _ => unreachable!("input {field}"),
    }
}

/// The value the BEEP opening proves, and the admissibility values.
pub(crate) const VALUE: Spec = Spec {
    name: "Value",
    doc: "The value the BEEP opening must prove: the openings and the claims of\n\
          `crate::claims` with their weights, over the tail of the native replay; and the\n\
          two values that are zero exactly when the out-of-domain point is inadmissible.",
    source: claims_source,
    setup: SETUP,
    ok: "C.vok",
    outputs: &["C.value", "C.adm 0", "C.adm 1"],
    checked: false,
};

/// The folded functional against the final polynomial of the BEEP opening.
pub(crate) const KERNEL: Spec = Spec {
    name: "Kernel",
    doc: "The functional of the BEEP opening at its coins against its final polynomial\n\
          (the `fold` closure of the verifier): the openings' kernels and the row terms of\n\
          `crate::claims`.",
    source: claims_source,
    setup: "",
    ok: "C.kok",
    outputs: &["C.total"],
    checked: false,
};

fn hex_word(x: &[u8]) -> String {
    let s = x.iter().fold(String::new(), |mut s, b| {
        let _ = write!(s, "{b:02x}");
        s
    });
    let t = s.trim_start_matches('0');
    format!("0x{}", if t.is_empty() { "0" } else { t })
}

/// A table literal, eight words per line.
fn table(name: &str, words: &[Vec<u8>]) -> String {
    let rows: Vec<String> = words
        .chunks(8)
        .map(|row| {
            format!(
                "  {}",
                row.iter()
                    .map(|w| hex_word(w))
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        })
        .collect();
    format!(
        "table! {name} : Array Nat := #[\n{}\n]\n\n",
        rows.join(",\n")
    )
}

/// The words of a code table: instructions of four register numbers of
/// `bits` bits, `d` first, from the low end of each word; with the kind of
/// the first instruction.
fn code_words(vm: &Vm, code: &[Vec<(Ins, Option<Ef>)>]) -> Vec<(Kind, Vec<u8>)> {
    code.iter()
        .map(|word| {
            let fields: Vec<usize> = word
                .iter()
                .flat_map(|(i, _)| [i.d, i.a, i.b, i.c])
                .collect();
            (word[0].0.kind, packed(&fields, vm.bits()))
        })
        .collect()
}

/// Runs of words in groups: how many words of each of `kinds`, in this
/// order, come next.
fn groups(words: &[(Kind, Vec<u8>)], kinds: &[Kind]) -> Vec<Vec<usize>> {
    let mut out: Vec<Vec<usize>> = Vec::new();
    let mut at = kinds.len();
    for (kind, _) in words {
        let k = kinds.iter().position(|x| x == kind).unwrap_or(0);
        if k < at || out.last().is_some_and(|g| g[k] == 255) || out.is_empty() {
            out.push(vec![0; kinds.len()]);
        }
        at = k;
        if let Some(g) = out.last_mut() {
            g[k] += 1;
        }
    }
    out
}

/// The word with `values` packed at `width` bits from the low end.
fn packed(values: &[usize], width: usize) -> Vec<u8> {
    let mut w = [0u8; 32];
    for (j, x) in values.iter().enumerate() {
        for bit in (0..width.min(64)).filter(|&bit| (x >> bit) & 1 == 1) {
            let pos = width * j + bit;
            w[31 - pos / 8] |= 1 << (pos % 8);
        }
    }
    assert_eq!(unpacked(&w, width, values.len()), values);
    w.to_vec()
}

/// The first `n` fields of `width` bits of a word, which must fit.
fn unpacked(w: &[u8; 32], width: usize, n: usize) -> Vec<usize> {
    assert!(width * n <= 256);
    (0..n)
        .map(|j| {
            (0..width).fold(0u128, |x, bit| {
                let pos = width * j + bit;
                x | u128::from(w[31 - pos / 8] >> (pos % 8) & 1) << bit
            })
        })
        .map(|x| usize::try_from(x).unwrap_or(usize::MAX))
        .collect()
}

/// The statement of one instruction of a word, its fields `shift` bits up.
fn statement(kind: Kind, bits: usize, shift: usize) -> String {
    let m = (1usize << bits) - 1;
    let field = |q: usize| match shift + q * bits {
        0 => format!("(w &&& {m})"),
        s => format!("((w >>> {s}) &&& {m})"),
    };
    let [d, a, b, c] = [0, 1, 2, 3].map(field);
    match kind {
        Kind::Mad => format!("r[{d}] := times r[{a}] r[{b}] + r[{c}]"),
        Kind::Nmad => format!("r[{d}] := less r[{c}] (times r[{a}] r[{b}])"),
        Kind::Lin => format!("r[{d}] := r[{a}] + r[{b}] + r[{c}]"),
        Kind::Sbox => format!("r[{d}] := sbox (r[{a}] + r[{b}]) + r[{c}]"),
        Kind::Inv => format!("r[{d}] := inv r[{a}]"),
    }
}

/// The statements that run the word `w`: a main word unrolled, the rarer
/// and longer operations by a loop.
fn word(kind: Kind, vm: &Vm, indent: &str) -> String {
    let (bits, per) = (vm.bits(), vm.pattern.len());
    match kind {
        Kind::Mad | Kind::Lin => (0..per).fold(String::new(), |mut s, j| {
            let _ = writeln!(
                s,
                "{indent}{}",
                statement(vm.pattern[j], bits, 4 * bits * j)
            );
            s
        }),
        Kind::Nmad | Kind::Sbox => format!(
            "{indent}let mut w := w\n{indent}for _ in [0:{per}] do\n{indent}  {}\n{indent}  w := w >>> {}\n",
            statement(kind, bits, 0),
            4 * bits
        ),
        Kind::Inv => format!("{indent}{}\n", statement(kind, bits, 0)),
    }
}

/// Words of one `table!`: Lean needs about 3.5 GB for 400 and more than
/// 4.5 GB for 600.
const TABLE: usize = 370;

/// Word `at` of a table of `n` words. Reduced indices keep every read in
/// range, as the checker requires.
fn fetch(name: &str, at: &str, n: usize) -> String {
    if n <= TABLE {
        return format!("{name}[{at} % {n}]!");
    }
    let high = n - TABLE;
    assert!(high <= TABLE, "a table of more than two parts");
    format!(
        "Tarn.choose (Tarn.wlt {at} {TABLE}) {name}a[{at} % {TABLE}]! {name}b[({at} - {TABLE}) % {high}]!"
    )
}

/// The table of the words of a kind in segment `k`, and its cursor.
fn code_name(kind: Kind, k: usize) -> String {
    let name = match kind {
        Kind::Mad | Kind::Lin => "code",
        Kind::Nmad => "nmad",
        Kind::Sbox => "sboxes",
        Kind::Inv => "invs",
    };
    format!("{name}{k}")
}
const fn position(kind: Kind) -> &'static str {
    match kind {
        Kind::Mad | Kind::Lin => "pos",
        Kind::Nmad => "posN",
        Kind::Sbox => "posS",
        Kind::Inv => "posI",
    }
}

/// The Lean module: for each segment its tables and one frame, which loads
/// a register array of its own and runs the program on it, and the
/// satellite stage, which stores what later segments read, or the flag and
/// the outputs, into the verifier state.
pub(crate) fn module(spec: &Spec, r: &Rec, vm: &Vm) -> String {
    let mut s = String::new();
    let _ = write!(
        s,
        "import Front\nopen Tarn.Surface\nopen scoped Tarn.Surface.WordOps\n\
         set_option maxRecDepth 32000\n\n\
         /-\nGenerated by `crates/stage-b-rvm/src/tarn_gen.rs`. Do not edit: rerun the test\n\
         `the_generated_code_is_current` with `STAGE_B_RVM_GENERATE=1`.\n\n{}\n\n\
         An instruction is four register numbers `d a b c` of {} bits, {} to a word of a\n\
         `code` table from the low end. Register 0 is zero and register 1 is one; the\n\
         loader fills the constants (`base` packs base elements four to a word, `ext`\n\
         holds registers), the inputs and the values of earlier segments. Most\n\
         instructions are `r[d] := r[a] r[b] + r[c]`; the others of a word are sums, at\n\
         fixed places. Where a program has more operations, they have words of their\n\
         own in tables of their own, and `runs` packs the lengths of the runs of each kind of\n\
         word, a byte each. The register array has a power of two of\n\
         slots, so that a masked index needs no bounds check. The program runs in {}\n\
         segment(s), each a satellite stage; a register read by a later segment passes\n\
         through `C.spill`.\n-/\n\
         namespace StageBRvm.{}\n\n\
         buffer! R [ zero : 1, one : 1, reg : {} ]\n\n",
        spec.doc,
        vm.bits(),
        vm.pattern.len(),
        vm.segments.len(),
        spec.name,
        vm.size - 2,
    );
    if vm
        .segments
        .iter()
        .any(|g| g.code.iter().any(|w| w[0].0.kind == Kind::Sbox))
    {
        s.push_str("def sbox (x : Nat) : Nat := times (square (times (square x) x)) x\n\n");
    }
    for (k, seg) in vm.segments.iter().enumerate() {
        segment_source(&mut s, spec, r, vm, k, seg);
    }
    let _ = writeln!(
        s,
        "-- Every segment in order.\ndef run (input : Array Nat) : Pure (Array Nat) := tarn_do\n  unchecked do\n    let mut c := input"
    );
    for k in 0..vm.segments.len() {
        let _ = writeln!(s, "    c ← stage{k} c");
    }
    let _ = writeln!(s, "    return c\n\nend StageBRvm.{}", spec.name);
    s
}

fn segment_source(s: &mut String, spec: &Spec, r: &Rec, vm: &Vm, k: usize, seg: &Segment) {
    let words = code_words(vm, &seg.code);
    let kinds: Vec<Kind> = KINDS
        .into_iter()
        .filter(|k| words.iter().any(|w| w.0 == *k))
        .collect();
    let groups = groups(&words, &kinds);
    // One table for each kind of word, as Tarn's size budget counts a table
    // once for every place that reads it.
    let lengths: Vec<usize> = kinds
        .iter()
        .map(|kind| {
            let of: Vec<Vec<u8>> = words
                .iter()
                .filter(|w| w.0 == *kind)
                .map(|w| w.1.clone())
                .collect();
            let name = code_name(*kind, k);
            if of.len() <= TABLE {
                s.push_str(&table(&name, &of));
            } else {
                let (low, high) = of.split_at(TABLE);
                s.push_str(&table(&format!("{name}a"), low));
                s.push_str(&table(&format!("{name}b"), high));
            }
            of.len()
        })
        .collect();
    let base: Vec<Vec<u8>> = seg
        .base
        .chunks(4)
        .map(|c| {
            let c: Vec<usize> = c.iter().map(|&x| usize::try_from(x).unwrap_or(0)).collect();
            packed(&c, 64)
        })
        .collect();
    let ext: Vec<Vec<u8>> = seg
        .ext
        .iter()
        .map(|&[a, b, c]| {
            let x = [c, b, a].map(|x| usize::try_from(x).unwrap_or(0));
            packed(&x, 80)
        })
        .collect();
    let mut body = Vec::new();
    if !spec.setup.is_empty() {
        assert!(vm.size == 512 && seg.slots <= vm.size - RESERVED);
        body.push(spec.setup.to_string());
    }
    if !base.is_empty() {
        s.push_str(&table(&format!("base{k}"), &base));
        body.push(format!(
            "for j in [0:{}] do\n      r[2 + j] := ofBase ((base{k}[(j >>> 2) % {}]! >>> ((j &&& 3) * 64)) &&& lane)",
            seg.base.len(),
            base.len()
        ));
    }
    if !ext.is_empty() {
        s.push_str(&table(&format!("ext{k}"), &ext));
        body.push(format!(
            "for j in [0:{n}] do\n      r[{} + j] := ext{k}[j % {n}]!",
            2 + seg.base.len(),
            n = ext.len()
        ));
    }
    let fields: Vec<(&str, usize)> = seg
        .inputs
        .iter()
        .map(|&x| r.names.get(x).map_or(("", 0), |n| split_name(n)))
        .collect();
    let mut j = 0;
    while j < fields.len() {
        let (field, first) = fields[j];
        let mut len = 1;
        while fields.get(j + len) == Some(&(field, first + len)) {
            len += 1;
        }
        let to = seg.first_input + j;
        if len == 1 {
            body.push(format!(
                "r[{to}] := {}",
                (spec.source)(field, &first.to_string())
            ));
        } else {
            let index = if first == 0 {
                "j".into()
            } else {
                format!("({first}+j)")
            };
            body.push(format!(
                "for j in [0:{len}] do\n      r[{to} + j] := {}",
                (spec.source)(field, &index)
            ));
        }
        j += len;
    }
    for &(to, from, len) in &seg.reload {
        body.push(format!(
            "for j in [0:{len}] do\n      r[{to} + j] := c[C.spill ({from} + j)]"
        ));
    }
    if kinds == [Kind::Mad] {
        body.push(format!(
            "for i in [0:{n}] do\n      let w := {}\n{}",
            fetch(&code_name(Kind::Mad, k), "i", lengths[0]),
            word(Kind::Mad, vm, "      ").trim_end(),
            n = lengths[0]
        ));
    } else {
        let width = 8 * kinds.len();
        let per = 256 / width;
        let runs: Vec<Vec<u8>> = groups.chunks(per).map(|c| packed(&c.concat(), 8)).collect();
        s.push_str(&table(&format!("runs{k}"), &runs));
        let mut t = format!(
            "{}for g in [0:{}] do\n      let h := runs{k}[(g / {per}) % {}]! >>> ((g % {per}) * {width})\n",
            kinds.iter().fold(String::new(), |t, &kind| t + &format!(
                "let mut {} := 0\n    ",
                position(kind)
            )),
            groups.len(),
            runs.len()
        );
        for (q, &kind) in kinds.iter().enumerate() {
            let count = if q == 0 {
                "h &&& 255".to_string()
            } else {
                format!("(h >>> {}) &&& 255", 8 * q)
            };
            let _ = write!(
                t,
                "      for _ in [0:{count}] do\n        let w := {}\n        {at} := {at} + 1\n{}",
                fetch(&code_name(kind, k), position(kind), lengths[q]),
                word(kind, vm, "        "),
                at = position(kind)
            );
        }
        body.push(t.trim_end().to_string());
    }
    let _ = writeln!(
        s,
        "@[internal] def exec{k} (c : Array Nat) : Pure (Array Nat) := tarn_do\n  unchecked do\n    let mut r := R.zeros\n    r[1] := one"
    );
    for st in &body {
        let _ = writeln!(s, "    {st}");
    }
    let _ = writeln!(s, "    return r\n");
    let _ = writeln!(
        s,
        "@[internal] def stage{k} (c : Array Nat) : Tarn.Surface.Pure (Array Nat) := fun cd => kernel_do\n\
         \x20 let r ← exec{k} c cd\n  let mut c := c"
    );
    if k + 1 < vm.segments.len() {
        for &(from, to) in &seg.keep {
            let _ = writeln!(s, "  c[C.spill {to}] := r[{from}]!");
        }
    } else {
        let regs: Vec<usize> = seg.keep.iter().map(|x| x.0).collect();
        if spec.checked {
            let _ = writeln!(
                s,
                "  c[{}] := Tarn.weq r[{}]! one",
                spec.ok,
                regs[spec.outputs.len()]
            );
        } else {
            let _ = writeln!(s, "  c[{}] := 1", spec.ok);
        }
        for (field, from) in spec.outputs.iter().zip(&regs) {
            let _ = writeln!(s, "  c[{field}] := r[{from}]!");
        }
    }
    let _ = writeln!(s, "  return c\n");
}

#[cfg(test)]
mod tests {
    use super::{
        AIR, Inputs, REPLAY, Rec, Spec, Vm, encode, module, record, record_air, run, stats,
    };
    use crate::{PRODUCTION, Publics, layout::OPENINGS, native, verifier::Probe};
    use starkryoshka_adapter_common::{PublicInputs, ZkVmId};
    use starkryoshka_field::Ef;
    use starkryoshka_rvm::{Key, proof::public_words};
    use std::collections::HashMap;

    type Result<T = ()> = core::result::Result<T, Box<dyn std::error::Error>>;

    fn fixture(name: &str) -> Result<Vec<u8>> {
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures");
        Ok(std::fs::read(dir.join(name))?)
    }

    #[derive(Default)]
    struct Capture(HashMap<&'static str, Vec<Ef>>);
    impl Probe for Capture {
        fn fields(&mut self, name: &'static str, values: &[Ef]) {
            self.0.insert(name, values.to_vec());
        }
    }

    /// Run the program in the register form, write or check
    /// `tarn/stage-b-rvm/src/<name>.lean`.
    fn generate(spec: &Spec, r: &Rec, vm: &Vm, outputs: &[Ef]) -> Result {
        assert_eq!(run(vm, r)?, outputs, "outputs");
        let mut kinds = std::collections::BTreeMap::new();
        for (ins, _) in vm.segments.iter().flat_map(|s| s.code.iter().flatten()) {
            let k: &mut (usize, usize) = kinds.entry(ins.kind).or_default();
            k.0 += 1;
            k.1 += usize::from([ins.a, ins.b, ins.c] == [0; 3]);
        }
        println!(
            "{}: {} words of {:?}, operations and padding {kinds:?}",
            spec.name,
            vm.words(),
            vm.pattern
        );
        for s in &vm.segments {
            println!(
                "{}: segment of {} words: {} constants, {} inputs, {} reloaded, {} kept, {} slots",
                spec.name,
                s.code.len(),
                s.base.len() + s.ext.len(),
                s.inputs.len(),
                s.reload.iter().map(|x| x.2).sum::<usize>(),
                s.keep.len(),
                s.slots
            );
        }
        let lean = module(spec, r, vm);
        let root =
            std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tarn/stage-b-rvm/src");
        let path = root.join(format!("{}.lean", spec.name));
        if std::env::var_os("STAGE_B_RVM_GENERATE").is_some() {
            std::fs::write(&path, &lean)?;
        }
        assert_eq!(
            std::fs::read_to_string(&path)?,
            lean,
            "rerun with STAGE_B_RVM_GENERATE=1"
        );
        Ok(())
    }

    /// The generated modules are current, and the programs they hold agree
    /// with the verifier on the production fixture.
    #[test]
    fn the_generated_code_is_current() -> Result {
        let proof = fixture("production.bin")?;
        let st = fixture("production.statement")?;
        let public = PublicInputs {
            zkvm_id: ZkVmId::LeanVm,
            program_vkey: st[1..33].try_into()?,
            public_values_hash: st[33..].try_into()?,
        };
        let p = Publics::decode(&proof[32..32 + Publics::LEN])?;
        let words = public_words(public);
        let inputs = Inputs {
            public: words.map(Ef::from_base),
            bus: p.bus,
            alpha: p.alpha,
            term: p.term,
            lambda: p.lambda,
            point: p.point,
            main: p.main,
        };
        let (mut r, sum, air) = record(&inputs).ok_or("record")?;
        let replay = native::replay(&Key::CORE_SHRINK, &words, &p)?;
        assert_eq!(r.values[sum as usize], replay.sum);
        assert_eq!(r.values[air as usize], replay.air);
        println!("replay: {}", stats(&r, &[sum, air]));
        let check = r.check().ok_or("the replay takes no reciprocal")?;
        let vm = encode(&r, &[sum, air, check], true);
        generate(&REPLAY, &r, &vm, &[replay.sum, replay.air, Ef::ONE])?;
        let replay_segments = vm.segments.len();

        let mut capture = Capture::default();
        crate::verifier::verify_probed(&PRODUCTION, public, &proof, &mut capture)?;
        let at = 32 + Publics::LEN + 96 + 12 * 8 * 24;
        let opens: [Ef; OPENINGS] = core::array::from_fn(|i| {
            Ef::from_be_bytes(
                &proof[at + 24 * i..at + 24 * i + 24]
                    .try_into()
                    .unwrap_or([0; 24]),
            )
            .unwrap_or(Ef::ZERO)
        });
        let point: [Ef; 12] = capture.0["point"].clone().try_into().map_err(|_| "point")?;
        let alpha = capture.0["alpha"][0];
        let roots = p.roots.map(|t| t.map(Ef::from_base));
        let (r, v) = record_air(&opens, &point, &p.coins, &roots, alpha);
        assert_eq!(r.values[v as usize], capture.0["relation"][0]);
        assert_eq!(r.values[v as usize], capture.0["claim"][0]);
        println!("air: {}", stats(&r, &[v]));
        let vm = encode(&r, &[v], true);
        generate(&AIR, &r, &vm, &[r.values[v as usize]])?;
        let air_segments = vm.segments.len();

        let delta = capture.0["delta"][0];
        let (r, outs) =
            super::claims::record_value(&p, &words, &opens, delta, replay.sum, replay.air);
        let expected = capture.0["openings.value"][0] + capture.0["claims.value"][0];
        assert_eq!(r.values[outs[0] as usize], expected, "value");
        assert!(r.values[outs[1] as usize] != Ef::ZERO && r.values[outs[2] as usize] != Ef::ZERO);
        println!("value: {}", stats(&r, &outs));
        let vm = encode(&r, &outs, false);
        let values: Vec<Ef> = outs.iter().map(|&o| r.values[o as usize]).collect();
        generate(&super::VALUE, &r, &vm, &values)?;
        let value_segments = vm.segments.len();

        let coins = &capture.0["kernel.coins"];
        let poly = &capture.0["kernel.poly"];
        let kernel = |window: core::ops::Range<usize>| {
            super::claims::record_kernel(
                &p, &words, delta, replay.sum, replay.air, coins, poly, &point, window,
            )
        };
        let (r, total, terms) = kernel(0..usize::MAX);
        let expected = capture.0["kernel.total"][0];
        assert_eq!(r.values[total as usize], expected, "kernel");
        println!(
            "kernel: {}; {} coins, {} coefficients",
            stats(&r, &[total]),
            coins.len(),
            poly.len()
        );
        // Windows of row terms whose programs fit in one segment each.
        let fits = |lo: usize, hi: usize| {
            let (r, t, _) = kernel(lo..hi);
            encode(&r, &[t], false).words() <= super::PART
        };
        let mut windows = Vec::new();
        let mut lo = 0;
        while lo < terms {
            let (mut good, mut bad) = (lo + 1, terms + 1);
            assert!(fits(lo, good), "term {lo} alone does not fit");
            while bad - good > 1 {
                let mid = usize::midpoint(good, bad);
                if fits(lo, mid) {
                    good = mid;
                } else {
                    bad = mid;
                }
            }
            windows.push(lo..good);
            lo = good;
        }
        let mut sum = Ef::ZERO;
        let mut kernel_specs = Vec::new();
        for (m, window) in windows.iter().enumerate() {
            let (r, t, _) = kernel(window.clone());
            sum += r.values[t as usize];
            let vm = encode(&r, &[t], false);
            println!("kernel part {m}: terms {window:?}: {}", stats(&r, &[t]));
            let name: &'static str = Box::leak(format!("Kernel{m}").into_boxed_str());
            let field: &'static str = Box::leak(format!("C.ktotal {m}").into_boxed_str());
            let outputs: &'static [&'static str] = Box::leak(vec![field].into_boxed_slice());
            let spec: &'static Spec = Box::leak(Box::new(Spec {
                name,
                outputs,
                ..super::KERNEL
            }));
            generate(spec, &r, &vm, &[r.values[t as usize]])?;
            kernel_specs.push((spec, vm.segments.len()));
        }
        assert_eq!(sum, expected, "kernel by parts");

        let mut names = Vec::new();
        for (spec, count) in [
            (&REPLAY, replay_segments),
            (&AIR, air_segments),
            (&super::VALUE, value_segments),
        ]
        .into_iter()
        .chain(kernel_specs)
        {
            for k in 0..count {
                for f in ["exec", "stage"] {
                    names.push(format!("  \"StageBRvm.{}.{f}{k}\",\n", spec.name));
                }
            }
        }
        frames(&names.concat())
    }

    /// Write or check the generated frames in `tarn/stage-b-rvm/Tarn.toml`.
    fn frames(list: &str) -> Result {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tarn/stage-b-rvm/Tarn.toml");
        let toml = std::fs::read_to_string(&path)?;
        let begin = "  # Generated by crates/stage-b-rvm/src/tarn_gen.rs: begin\n";
        let end = "  # Generated: end\n";
        let (head, rest) = toml.split_once(begin).ok_or("no begin marker")?;
        let (_, tail) = rest.split_once(end).ok_or("no end marker")?;
        let fresh = format!("{head}{begin}{list}{end}{tail}");
        if std::env::var_os("STAGE_B_RVM_GENERATE").is_some() {
            std::fs::write(&path, &fresh)?;
        }
        assert_eq!(
            std::fs::read_to_string(&path)?,
            fresh,
            "rerun with STAGE_B_RVM_GENERATE=1"
        );
        Ok(())
    }
}

#[cfg(test)]
mod count {
    use crate::{
        Publics,
        claims::{self, Pattern, Sink},
        native::Replay,
        script::Positions,
    };
    use starkryoshka_field::Ef;
    #[derive(Default)]
    struct Count {
        terms: usize,
        lanes: usize,
        values: usize,
        claims: usize,
        distinct: std::collections::BTreeSet<(usize, String)>,
        rows: std::collections::BTreeSet<usize>,
        dlanes: usize,
        groups: std::collections::BTreeSet<(usize, String, usize)>,
        coefs: std::collections::BTreeMap<String, usize>,
    }
    impl Sink for Count {
        fn term(&mut self, row: usize, pattern: Pattern, coef: Ef) {
            self.terms += 1;
            let kind = if coef == Ef::ONE {
                "one"
            } else if coef == -Ef::ONE {
                "minus"
            } else {
                "other"
            };
            *self.coefs.entry(kind.into()).or_default() += 1;
            self.rows.insert(row % 2048);
            let (key, n) = match pattern {
                Pattern::Unit(c) => (format!("u{c}"), 1),
                Pattern::Triple(c) => (format!("t{c}"), 3),
                Pattern::Powers { start, len, base } => {
                    (format!("p{start}/{len}/{}", base == Ef::from_u64(4)), len)
                }
            };
            self.lanes += n;
            self.groups
                .insert((row / 2048, key.clone(), (row % 2048) / 64));
            if self.distinct.insert((row / 2048, key)) {
                self.dlanes += n;
            }
        }
        fn value(&mut self, _: Ef) {
            self.values += 1;
        }
        fn end(&mut self) {
            self.claims += 1;
        }
    }
    #[test]
    fn count_claims() {
        let replay = Replay {
            statement: [Ef::ONE; 17],
            value: Ef::ONE,
            sum: Ef::ONE,
            leaf: Ef::ONE,
            zc: [[Ef::ONE; crate::ZC_DEGREE]; crate::ZC],
            air: Ef::ONE,
            sc: [[Ef::ONE; 2]; crate::N],
            ood: Ef::ONE,
            answers: [[Ef::ONE; crate::Q[0]]; 2],
            terms0: [Ef::ONE; crate::Q[0]],
            terms1: [Ef::ONE; crate::Q[1]],
            terminal: Ef::ONE,
        };
        let mut c = Count::default();
        let used = claims::emit(
            &Positions::new(),
            &replay,
            &Publics::default(),
            Ef::ONE,
            Ef::from_u64(3),
            &mut c,
        );
        println!(
            "claims {} used {used} terms {} lanes {} values {} distinct (hi, pattern) {} ({} lanes) distinct rows {} groups (hi, pattern, j) {} coefs {:?}",
            c.claims,
            c.terms,
            c.lanes,
            c.values,
            c.distinct.len(),
            c.dlanes,
            c.rows.len(),
            c.groups.len(),
            c.coefs
        );
    }
}
