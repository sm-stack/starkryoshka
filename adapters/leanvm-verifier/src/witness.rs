//! Host witness for leanVM. During one verification the field types
//! carry an expression id besides the numeric limbs. Equal input slots
//! remain distinct even for zero, one, or repeated authentication paths.
//! Only literals and identical operations on identical ids are shared.
use crate::{AggregateClaims, AggregateProof, E, K, VerifierError, opening, require, sponge::OuterDigest};
use starkryoshka_field::Fp;
use std::{
    boxed::Box,
    cell::RefCell,
    collections::{BTreeMap, HashMap},
    vec,
    vec::Vec,
};
pub mod lift;
use lift::{ADDENDS, PRODUCTS};

pub type Word = [u64; 3];
type Id = usize;
pub const ANNOUNCED: [u64; 8] = [18, 69915, 54276, 20476, 47896, 1444, 3662, 4];

// Only this module may inspect a tagged value or change its origin.
#[derive(Clone, Copy)]
pub(crate) struct Access(());
const ACCESS: Access = Access(());

#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Origin(usize);
impl Origin {
    pub const LITERAL: Self = Self(0);
    pub fn assert_literal(self) {
        assert_eq!(self.0, 0, "unrecorded access to tagged field element");
    }
}

pub(crate) trait Tracked: Copy {
    const WIDTH: usize;
    fn word(self, access: Access) -> Word;
    fn origin(self) -> Origin;
    fn tag(self, id: Origin, access: Access) -> Self;
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Input {
    Scalar,
    Challenge,
    Leaf,
    Query,
    Public,
    Deferred,
    Claim,
    Inverse,
}
#[derive(Clone, Copy)]
enum Expr {
    Source(Input),
    Constant,
    Sum(Id, Id),
    Product(Id, Id),
}
#[derive(Clone, Copy)]
struct ExprNode {
    expr: Expr,
    word: Word,
    width: usize,
}
#[derive(Default)]
struct Graph {
    distribute: bool,
    nodes: Vec<ExprNode>,
    constants: HashMap<Word, Id>,
    intern: HashMap<(bool, Id, Id), Id>,
    checks: Vec<(Id, Id)>,
    native_check_count: usize,
    sponge: Vec<[Fp; 16]>,
    digests: Vec<OuterDigest>,
    messages: Vec<Message>,
    tags: Vec<(usize, u64, u64)>,
    draws: Vec<(usize, usize)>,
    skipped: bool,
    queries: Vec<(Id, usize, usize)>,
    keccak: Vec<[u64; 25]>,
    paths: Vec<Path>,
}
pub struct Path {
    pub position: u64,
    pub zeros: usize,
    pub words: Vec<u64>,
    pub siblings: Vec<OuterDigest>,
}

std::thread_local! {static RECORDER:RefCell<Option<Graph>>=const {RefCell::new(None)};}
fn record<T>(fallback: T, f: impl FnOnce(&mut Graph) -> T) -> T {
    RECORDER.with_borrow_mut(|active| active.as_mut().map_or(fallback, f))
}

impl Graph {
    fn push(&mut self, expr: Expr, word: Word, width: usize) -> Id {
        self.nodes.push(ExprNode { expr, word, width });
        self.nodes.len() - 1
    }
    fn id(&mut self, v: impl Tracked) -> Id {
        if v.origin().0 != 0 {
            return v.origin().0 - 1;
        }
        let word = v.word(ACCESS);
        if let Some(&id) = self.constants.get(&word) {
            return id;
        }
        let id = self.push(Expr::Constant, word, if word[1..] == [0; 2] { 1 } else { 3 });
        self.constants.insert(word, id);
        id
    }
}
// These are the exact non-arithmetic uses bound in the AIR by fixed
// shape, statement bytes, sponge messages and query routing respectively.
fn check_input(value: impl Tracked, expected: Input) {
    if let Some(id) = value.origin().0.checked_sub(1) {
        RECORDER.with_borrow(|active| {
            let node = active.as_ref().and_then(|g| g.nodes.get(id));
            assert!(matches!(node.map(|n| n.expr), Some(Expr::Source(kind)) if kind == expected));
        });
    }
}
pub(crate) fn announcement(value: E, index: usize) -> Word {
    check_input(value, Input::Scalar);
    let word = value.word(ACCESS);
    if value.origin().0 != 0 {
        assert_eq!(word, [ANNOUNCED[index], 0, 0]);
    }
    word
}
pub(crate) fn deferred_bytes(value: E, _: crate::aggregate::Deferred) -> [u8; 24] {
    check_input(value, Input::Deferred);
    value.tag(Origin::LITERAL, ACCESS).to_bytes()
}
pub(crate) fn packed_message(value: E, _: crate::sponge::Pack) -> [Fp; 4] {
    crate::sponge::pack(value.word(ACCESS))
}
pub(crate) fn query_position(value: K, _: crate::whir::Position) -> u64 {
    check_input(value, Input::Query);
    value.word(ACCESS)[0]
}

pub(crate) fn source<T: Tracked>(value: T, kind: Input) -> T {
    value.origin().assert_literal();
    record(value, |g| {
        value.tag(
            Origin(g.push(Expr::Source(kind), value.word(ACCESS), T::WIDTH) + 1),
            ACCESS,
        )
    })
}
pub(crate) fn binary<T: Tracked>(a: impl Tracked, b: impl Tracked, out: T, product: bool) -> T {
    let (left, right) = (a.origin(), b.origin());
    if left.0 == 0 && right.0 == 0 {
        return out;
    }
    let identity = [u64::from(product), 0, 0];
    if left.0 == 0 && a.word(ACCESS) == identity {
        return out.tag(right, ACCESS);
    }
    if right.0 == 0 && b.word(ACCESS) == identity {
        return out.tag(left, ACCESS);
    }
    if product && (left.0 == 0 && a.word(ACCESS) == [0; 3] || right.0 == 0 && b.word(ACCESS) == [0; 3]) {
        return out;
    }
    if !product && left.0 != 0 && left.0 == right.0 {
        return out;
    }
    record(out, |g| {
        let (first, second) = (g.id(a), g.id(b));
        let (first, second) = (first.min(second), first.max(second));
        let key = (product, first, second);
        if let Some(&id) = g.intern.get(&key) {
            return out.tag(Origin(id + 1), ACCESS);
        }
        let expr = if product {
            Expr::Product(first, second)
        } else {
            Expr::Sum(first, second)
        };
        let id = g.push(expr, out.word(ACCESS), g.nodes[first].width.max(g.nodes[second].width));
        g.intern.insert(key, id);
        out.tag(Origin(id + 1), ACCESS)
    })
}
// Count native predicate sites in require(), independently of the
// expression recorder. Include the nonzero predicate lowered to x·inv = 1.
pub(crate) fn native_check(error: VerifierError) {
    use VerifierError::{
        BusCountZero, GkrLayer, KeccakLayer, KeccakOpening, KeccakProduct, TableSumcheckTerminal, WhirFinalQuery,
        WhirTerminal,
    };
    if matches!(
        error,
        GkrLayer(_)
            | BusCountZero
            | TableSumcheckTerminal
            | KeccakProduct
            | KeccakLayer
            | KeccakOpening
            | WhirFinalQuery
            | WhirTerminal
    ) {
        record((), |g| g.native_check_count += 1);
    }
}

pub(crate) fn equal(a: E, b: E) {
    record((), |g| {
        let pair = (g.id(a), g.id(b));
        g.checks.push(pair);
    });
}
pub(crate) fn nonzero(x: E) {
    if x.origin().0 != 0 {
        let inv = source(x.tag(Origin::LITERAL, ACCESS).inv(), Input::Inverse);
        equal(x * inv, E::ONE);
    }
}
/// Source coordinates of a duplex block. Untagged observations are the
/// two little-endian halves of each outer digest.
pub enum Message {
    Start,
    Duplex(Vec<Option<Id>>),
    Nonce(Id),
}

// Tagged duplexes reset capacity without emitting a permutation.
pub(crate) fn tagged(domain: u64, header: u64) {
    record((), |g| g.tags.push((g.messages.len(), domain, header)));
}
pub(crate) fn permutation(state: [Fp; 16], pending: Option<&[E]>, nonce: Option<E>) {
    record((), |g| {
        g.sponge.push(state);
        let message = if let Some(value) = nonce {
            Message::Nonce(g.id(value))
        } else if let Some(waiting) = pending {
            Message::Duplex(waiting.iter().map(|x| x.origin().0.checked_sub(1)).collect())
        } else {
            Message::Start
        };
        g.messages.push(message);
    });
}
pub(crate) fn draw(index: usize, skipped: bool) {
    record((), |g| {
        g.skipped |= skipped;
        g.draws.push((g.sponge.len() - 1, index));
    });
}
pub(crate) fn query(sample: E, offset: usize, bits: usize) -> K {
    check_input(sample, Input::Challenge);
    let [a, b, c] = sample.word(ACCESS);
    let value = crate::whir::position([a, b, c], offset, bits);
    let query = source(value, Input::Query);
    record((), |g| {
        let id = g.id(sample);
        g.queries.push((id, offset, bits));
    });
    query
}
pub fn digest(value: OuterDigest) {
    record((), |g| g.digests.push(value));
}
pub(crate) fn keccak(state: [u64; 25]) {
    record((), |g| g.keccak.push(state));
}
pub(crate) fn paths(zeros: usize, positions: &[u64], levels: &[BTreeMap<u64, OuterDigest>], rows: &[Vec<K>]) {
    record((), |g| {
        for (&position, row) in positions.iter().zip(rows) {
            let siblings = levels
                .iter()
                .enumerate()
                .map(|(i, level)| level[&((position >> i) ^ 1)])
                .collect();
            g.paths.push(Path {
                position,
                zeros,
                words: row.iter().map(|x| x.limb()).collect(),
                siblings,
            });
        }
    });
}

#[derive(Debug, Clone, Copy)]
pub struct Wire {
    pub left: Id,
    pub right: Option<Id>,
    pub output: Id,
}
pub struct Cell {
    pub word: Word,
    pub width: usize,
    pub input: Option<Input>,
    pub carries: Option<Box<[i16]>>,
    pub uses: usize,
}
pub struct Witness {
    pub quotients: Vec<[i32; lift::QUOTIENT]>,
    pub cells: Vec<Cell>,
    pub wires: Vec<Wire>,
    pub checks: Vec<(Id, Id)>,
    pub sponge: Vec<[Fp; 16]>,
    pub digests: Vec<OuterDigest>,
    pub messages: Vec<Message>,
    pub tags: Vec<(usize, u64, u64)>,
    pub draws: Vec<(usize, usize)>,
    pub queries: Vec<(Id, usize, usize)>,
    pub keccak: Vec<[u64; 25]>,
    pub paths: Vec<Path>,
}
#[derive(Default)]
struct Compiler {
    quotients: Vec<[i32; lift::QUOTIENT]>,
    cells: Vec<Cell>,
    wires: Vec<Wire>,
    slots: Vec<Option<Id>>,
}
impl Compiler {
    fn push(&mut self, word: Word, width: usize, input: Option<Input>, carries: Option<Box<[i16]>>) -> Id {
        let id = self.cells.len();
        self.cells.push(Cell {
            word,
            width,
            input,
            carries,
            uses: 0,
        });
        id
    }
    fn emit(&mut self, terms: &[(Id, Option<Id>)]) -> Id {
        let mut linear = Vec::new();
        let mut products = Vec::new();
        let mut width = 1;
        let output = self.cells.len();
        for &(left, right) in terms {
            self.wires.push(Wire { left, right, output });
            for id in [Some(left), right].into_iter().flatten() {
                self.cells[id].uses += 1;
                width = width.max(self.cells[id].width);
            }
            let a = self.cells[left].word;
            if let Some(b) = right {
                products.push((a, self.cells[b].word));
            } else {
                linear.push(a);
            }
        }
        let lifted = lift::evaluate(&products, &linear);
        self.quotients.push(lifted.quotient);
        self.push(lifted.output, width, None, Some(lifted.carries[..width * 64].into()))
    }
    // If a factor is already a sum of source cells, consume those cells
    // directly in spare product slots. Never expand a nested product.
    fn linear(&self, g: &Graph, id: Id, out: &mut Vec<Id>) -> bool {
        if out.len() >= PRODUCTS {
            return false;
        }
        if let Some(slot) = self.slots[id] {
            out.push(slot);
            return true;
        }
        match g.nodes[id].expr {
            Expr::Sum(a, b) => self.linear(g, a, out) && self.linear(g, b, out),
            _ => false,
        }
    }
    // Flatten additive subexpressions up to a product or an already
    // materialized node. Spill at the signed carry limits.
    fn compile(&mut self, g: &Graph, id: Id) -> Id {
        if let Some(slot) = self.slots[id] {
            return slot;
        }
        let node = g.nodes[id];
        let mut pending = vec![id];
        let mut terms = Vec::new();
        let mut linear = Vec::new();
        let (mut products, mut adds) = (0, 0);
        'next: while let Some(k) = pending.pop() {
            let term = if let Some(slot) = self.slots[k] {
                (slot, None)
            } else {
                match g.nodes[k].expr {
                    Expr::Sum(i, j) => {
                        pending.push(j);
                        pending.push(i);
                        continue;
                    }
                    Expr::Product(i, j) => {
                        if g.distribute && products + 2 <= PRODUCTS {
                            for (factor, other) in [(i, j), (j, i)] {
                                if self.slots[factor].is_some() {
                                    continue;
                                }
                                linear.clear();
                                if self.linear(g, factor, &mut linear) && products + linear.len() <= PRODUCTS {
                                    let b = self.compile(g, other);
                                    products += linear.len();
                                    terms.extend(linear.iter().map(|&a| (a, Some(b))));
                                    continue 'next;
                                }
                            }
                        }
                        (self.compile(g, i), Some(self.compile(g, j)))
                    }
                    Expr::Source(_) | Expr::Constant => unreachable!(),
                }
            };
            if term.1.is_some() && products == PRODUCTS || term.1.is_none() && adds == ADDENDS {
                let slot = self.emit(&terms);
                terms.clear();
                terms.push((slot, None));
                products = 0;
                adds = 1;
            }
            if term.1.is_some() {
                products += 1;
            } else {
                adds += 1;
            }
            terms.push(term);
        }
        let slot = self.emit(&terms);
        assert_eq!(self.cells[slot].word, node.word);
        self.slots[id] = Some(slot);
        slot
    }
}

fn field([a, b, c]: Word) -> E {
    E::new(a, b, c)
}
impl Graph {
    fn compile(mut self, synthetic: bool) -> Witness {
        let recorded_check_count = self.checks.len();
        assert_eq!(
            self.native_check_count, recorded_check_count,
            "missing or extra field check"
        );
        if synthetic {
            // Every query is a distinct leaf. Fill all sibling slots,
            // including those the compressed proof shared with another path.
            for (i, path) in self.paths.iter_mut().enumerate() {
                path.position = (i as u64).reverse_bits() >> (64 - path.siblings.len());
                path.words.fill(u64::MAX);
                path.siblings.fill([Fp::MINUS_ONE; 4]);
            }
        }
        let mut compiler = Compiler {
            slots: vec![None; self.nodes.len()],
            ..Compiler::default()
        };
        for i in 0..self.nodes.len() {
            let node = self.nodes[i];
            if synthetic {
                self.nodes[i].word = match node.expr {
                    Expr::Source(_) => {
                        if node.width == 1 {
                            [u64::MAX, 0, 0]
                        } else {
                            [u64::MAX; 3]
                        }
                    }
                    Expr::Constant => node.word,
                    Expr::Sum(a, b) => (field(self.nodes[a].word) + field(self.nodes[b].word)).word(ACCESS),
                    Expr::Product(a, b) => (field(self.nodes[a].word) * field(self.nodes[b].word)).word(ACCESS),
                };
            }
            let input = match node.expr {
                Expr::Constant => None,
                Expr::Source(input) => Some(input),
                _ => continue,
            };
            compiler.slots[i] = Some(compiler.push(self.nodes[i].word, node.width, input, None));
        }
        let checks = self
            .checks
            .iter()
            .map(|&(a, b)| (compiler.compile(&self, a), compiler.compile(&self, b)))
            .collect();
        let slot = |id: usize| compiler.slots[id].unwrap_or_else(|| unreachable!("sponge input is a source"));
        for message in &mut self.messages {
            match message {
                Message::Start => (),
                Message::Duplex(inputs) => {
                    for input in inputs.iter_mut().flatten() {
                        *input = slot(*input);
                    }
                }
                Message::Nonce(source) => *source = slot(*source),
            }
        }
        for (id, _, _) in &mut self.queries {
            *id = slot(*id);
        }
        Witness {
            digests: self.digests,
            messages: self.messages,
            tags: self.tags,
            draws: self.draws,
            queries: self.queries,
            cells: compiler.cells,
            quotients: compiler.quotients,
            wires: compiler.wires,
            checks,
            sponge: self.sponge,
            keccak: self.keccak,
            paths: self.paths,
        }
    }
}

/// The fixed shape checks in the witness builder. The verifier must
/// additionally bind these constants in the table and key. Synthetic mode
/// exercises the same graph with dense bits and independent paths. Its
/// outputs are for sizing only.
///
/// # Errors
/// Rejects inadmissible shapes, failed reductions and false openings.
pub fn generate(
    proof: &[u8],
    claims: &AggregateClaims,
    iv: &[u8; 32],
    root: OuterDigest,
    bytecode: &[u8],
    synthetic: bool,
) -> Result<Witness, VerifierError> {
    record_proof(proof, claims, iv, root, synthetic, |_| Ok(bytecode))
}

/// Record the execution reduction once, then resume recording the opening
/// verifier with the same tagged claims. Only literal copies go to the
/// opening prover, whose intermediate values must never enter the AIR.
///
/// # Errors
/// Rejects failed reductions, openings and inadmissible shapes.
pub fn generate_opening(
    proof: &[u8],
    claims: &AggregateClaims,
    guest: &opening::Guest,
) -> Result<(Witness, Vec<u8>), VerifierError> {
    let mut timer = starkryoshka_transcript::phase("generate");
    let mut bytes = Vec::new();
    let w = record_proof(proof, claims, guest.iv(), guest.root(), false, |remaining| {
        let graph = RECORDER.take();
        let plain = remaining.each_ref().map(|claim| crate::BytecodeClaim {
            point: claim.point.iter().map(|x| field(x.word(ACCESS))).collect(),
            value: field(claim.value.word(ACCESS)),
        });
        timer.next("guest_opening");
        let result = guest.prove(&plain);
        timer.next("generate");
        RECORDER.set(graph);
        bytes = result?;
        Ok(bytes.as_slice())
    })?;
    Ok((w, bytes))
}

fn record_proof<'a>(
    proof: &[u8],
    claims: &AggregateClaims,
    iv: &[u8; 32],
    root: OuterDigest,
    synthetic: bool,
    opening_bytes: impl FnOnce(&[crate::BytecodeClaim; 2]) -> Result<&'a [u8], VerifierError>,
) -> Result<Witness, VerifierError> {
    require(
        claims.lean_xmss.len() == 4 && claims.lean_sphincs.len() == 1 && claims.da_commitment.is_some(),
        VerifierError::AnnouncedTableSizes,
    )?;
    let mut proof = AggregateProof::from_bytes(proof, 23).ok_or(VerifierError::ProofExhausted)?;
    for (i, &value) in ANNOUNCED.iter().enumerate() {
        require(
            proof.execution.get(24 * i..24 * (i + 1)) == Some(&E::new(value, 0, 0).to_bytes()),
            VerifierError::AnnouncedTableSizes,
        )?;
    }
    RECORDER.set(Some(Graph::default()));
    let run = (|| {
        for x in proof.deferred.point.iter_mut().chain([&mut proof.deferred.value]) {
            *x = source(*x, Input::Deferred);
        }
        let remaining = proof.reduce(iv, claims)?;
        let bytecode = opening_bytes(&remaining)?;
        opening::verify(iv, root, &remaining, bytecode)
    })();
    let graph = RECORDER.take().ok_or(VerifierError::WhirShape)?;
    run?;
    // The fixed schedule has no retry slots. Requiring each used lane to be
    // below p-1 in the AIR binds this restriction even for a custom prover.
    require(!graph.skipped, VerifierError::WhirShape)?;
    Ok(graph.compile(synthetic))
}

#[cfg(all(test, feature = "test-vectors"))]
mod tests {
    use super::*;
    use crate::{sponge, vectors};
    #[test]
    fn untracked_comparisons_and_limb_reads_fail_closed() {
        use std::panic::catch_unwind;
        RECORDER.set(Some(Graph::default()));
        let k = source(K::ONE, Input::Leaf);
        let e = source(E::ONE, Input::Scalar);
        assert!(catch_unwind(|| e == E::ONE).is_err());
        assert!(catch_unwind(|| K::ONE != k).is_err());
        assert!(catch_unwind(|| e.limbs()).is_err());
        assert!(catch_unwind(|| k.limb()).is_err());
        assert!(catch_unwind(|| e.to_bytes()).is_err());
        assert!(catch_unwind(|| k.to_bytes()).is_err());
        assert!(catch_unwind(|| e.inv()).is_err());
        assert!(e.matches(E::from(k)));
        let graph = RECORDER.take().unwrap_or_default();
        assert_eq!(graph.checks.len(), 1);
        // A recorder call without its corresponding native predicate.
        assert!(catch_unwind(|| graph.compile(false)).is_err());
    }

    #[test]
    fn leanvm_witness_size() -> Result<(), VerifierError> {
        let (hash, opening) = vectors::OPENING
            .split_first_chunk()
            .ok_or(VerifierError::ProofExhausted)?;
        let root = sponge::digest(hash).ok_or(VerifierError::DigestEncoding)?;
        let claims = vectors::claims().ok_or(VerifierError::ProofExhausted)?;
        for synthetic in [false, true] {
            let witness = generate(vectors::PROOF, &claims, vectors::GUEST_IV, root, opening, synthetic)?;
            assert_eq!(witness.checks.len(), 79);
            let mut histogram = BTreeMap::new();
            let mut products = 0;
            let mut adds = 0;
            for group in witness.wires.chunk_by(|a, b| a.output == b.output) {
                let count = group.iter().filter(|w| w.right.is_some()).count();
                products += count;
                adds += group.len() - count;
                *histogram.entry((count, group.len() - count)).or_insert(0usize) += 1;
            }
            let constants = witness
                .cells
                .iter()
                .filter(|cell| cell.carries.is_none() && cell.input.is_none())
                .count();
            let nodes = witness.cells.iter().filter(|cell| cell.carries.is_some()).count();
            std::println!(
                "synthetic {synthetic}, nodes {nodes}, constants {constants}, products {products}, additive receives {adds}, paths {}, sponge {}, keccak {}, checks {}",
                witness.paths.len(),
                witness.sponge.len(),
                witness.keccak.len(),
                witness.checks.len(),
            );
            std::println!("(products, linear) histogram {histogram:?}");
            assert_eq!((nodes, constants, products, adds), (27_836, 170, 57_317, 18_698));
            assert_eq!(histogram.keys().max_by_key(|(p, l)| 2 * p + l), Some(&(6, 14)));
            assert_eq!(histogram.get(&(6, 14)), Some(&1));
        }
        Ok(())
    }
}

/// Record a PIOP reduction and its openings in one expression graph.
/// # Errors
/// The verification error or a skipped lane outside the fixed AIR.
pub fn generate_leanpcs(
    synthetic: bool,
    verify: impl FnOnce() -> Result<(), VerifierError>,
) -> Result<Witness, VerifierError> {
    record_leanpcs(synthetic, false, verify)
}

/// Record a new program using distributivity within the existing lift bounds.
/// Existing fixed programs retain their original lowering.
/// # Errors
/// Rejects invalid proofs or skipped transcript lanes.
pub fn generate_compact(verify: impl FnOnce() -> Result<(), VerifierError>) -> Result<Witness, VerifierError> {
    record_leanpcs(false, true, verify)
}

fn record_leanpcs(
    synthetic: bool,
    distribute: bool,
    verify: impl FnOnce() -> Result<(), VerifierError>,
) -> Result<Witness, VerifierError> {
    require(RECORDER.with_borrow(Option::is_none), VerifierError::WhirShape)?;
    RECORDER.set(Some(Graph {
        distribute,
        ..Graph::default()
    }));
    let result = verify();
    let graph = RECORDER.take().ok_or(VerifierError::WhirShape)?;
    result?;
    require(!graph.skipped, VerifierError::WhirShape)?;
    Ok(graph.compile(synthetic))
}

/// Copy a reduced value into a source cell and constrain the copy.
pub fn claim(x: E) -> E {
    let copy = source(field(x.word(ACCESS)), Input::Claim);
    record((), |g| g.native_check_count += 1);
    equal(x, copy);
    copy
}

pub fn scalar(x: E) -> E {
    source(x, Input::Scalar)
}
pub fn public(x: K) -> K {
    source(x, Input::Public)
}
pub fn challenge(x: E) -> E {
    source(x, Input::Challenge)
}
pub fn checked_nonzero(x: E) -> bool {
    if x.origin().0 != 0 {
        native_check(VerifierError::BusCountZero);
    }
    x.nonzero()
}

/// A checked division witness, including the nonzero constraint.
pub fn checked_inverse(x: E) -> Option<E> {
    let plain = field(x.word(ACCESS));
    if plain == E::ZERO {
        return None;
    }
    let inverse = source(plain.inv(), Input::Inverse);
    record((), |g| g.native_check_count += 1);
    equal(x * inverse, E::ONE);
    Some(inverse)
}

/// Constrain a public reduction's terminal equality and check it natively.
pub fn checked_equal(left: E, right: E) -> bool {
    record((), |g| g.native_check_count += 1);
    left.matches(right)
}
