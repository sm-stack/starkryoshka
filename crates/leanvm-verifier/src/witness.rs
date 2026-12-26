//! Host witness for Case A. During one verification the field types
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

// The annotation is metadata only. Equality and hashing of K and E
// retain their original semantics.
#[derive(Clone, Copy, Debug, Default, Eq)]
pub(crate) struct Origin(usize);
impl Origin {
    pub const LITERAL: Self = Self(0);
}
impl PartialEq for Origin {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}
impl core::hash::Hash for Origin {
    fn hash<S: core::hash::Hasher>(&self, _: &mut S) {}
}

pub(crate) trait Tracked: Copy {
    const WIDTH: usize;
    fn word(self) -> Word;
    fn origin(self) -> Origin;
    fn tag(self, id: Origin) -> Self;
}
impl Tracked for E {
    const WIDTH: usize = 3;
    fn word(self) -> Word {
        [self.c0, self.c1, self.c2]
    }
    fn origin(self) -> Origin {
        self.origin
    }
    fn tag(self, origin: Origin) -> Self {
        Self { origin, ..self }
    }
}
impl Tracked for K {
    const WIDTH: usize = 1;
    fn word(self) -> Word {
        [self.0, 0, 0]
    }
    fn origin(self) -> Origin {
        self.1
    }
    fn tag(mut self, id: Origin) -> Self {
        self.1 = id;
        self
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Input {
    Scalar,
    Challenge,
    Leaf,
    Query,
    Public,
    Deferred,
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
    nodes: Vec<ExprNode>,
    constants: HashMap<Word, Id>,
    intern: HashMap<(bool, Id, Id), Id>,
    checks: Vec<(Id, Id)>,
    sponge: Vec<[Fp; 16]>,
    keccak: Vec<[u64; 25]>,
    paths: Vec<Path>,
}
pub struct Path {
    pub position: u64,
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
        let word = v.word();
        if let Some(&id) = self.constants.get(&word) {
            return id;
        }
        let id = self.push(Expr::Constant, word, if word[1..] == [0; 2] { 1 } else { 3 });
        self.constants.insert(word, id);
        id
    }
}
pub(crate) fn source<T: Tracked>(value: T, kind: Input) -> T {
    record(value, |g| {
        value.tag(Origin(g.push(Expr::Source(kind), value.word(), T::WIDTH) + 1))
    })
}
pub(crate) fn binary<T: Tracked>(a: impl Tracked, b: impl Tracked, out: T, product: bool) -> T {
    let (left, right) = (a.origin(), b.origin());
    if left.0 == 0 && right.0 == 0 {
        return out;
    }
    let identity = [u64::from(product), 0, 0];
    if left.0 == 0 && a.word() == identity {
        return out.tag(right);
    }
    if right.0 == 0 && b.word() == identity {
        return out.tag(left);
    }
    if product && (left.0 == 0 && a.word() == [0; 3] || right.0 == 0 && b.word() == [0; 3]) {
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
            return out.tag(Origin(id + 1));
        }
        let expr = if product {
            Expr::Product(first, second)
        } else {
            Expr::Sum(first, second)
        };
        let id = g.push(expr, out.word(), g.nodes[first].width.max(g.nodes[second].width));
        g.intern.insert(key, id);
        out.tag(Origin(id + 1))
    })
}
pub(crate) fn equal(a: E, b: E) {
    record((), |g| {
        let pair = (g.id(a), g.id(b));
        g.checks.push(pair);
    });
}
pub(crate) fn nonzero(x: E) {
    if x.origin.0 != 0 {
        let inv = source(x.tag(Origin::LITERAL).inv(), Input::Inverse);
        equal(x * inv, E::ONE);
    }
}
pub(crate) fn permutation(state: [Fp; 16]) {
    record((), |g| g.sponge.push(state));
}
pub(crate) fn keccak(state: [u64; 25]) {
    record((), |g| g.keccak.push(state));
}
pub(crate) fn paths(positions: &[u64], levels: &[BTreeMap<u64, OuterDigest>], rows: &[Vec<K>]) {
    record((), |g| {
        for (&position, row) in positions.iter().zip(rows) {
            let siblings = levels
                .iter()
                .enumerate()
                .map(|(i, level)| level[&((position >> i) ^ 1)])
                .collect();
            g.paths.push(Path {
                position,
                words: row.iter().map(|x| x.0).collect(),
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
    pub cells: Vec<Cell>,
    pub wires: Vec<Wire>,
    pub checks: Vec<(Id, Id)>,
    pub sponge: Vec<[Fp; 16]>,
    pub keccak: Vec<[u64; 25]>,
    pub paths: Vec<Path>,
}
#[derive(Default)]
struct Compiler {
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
        self.push(lifted.output, width, None, Some(lifted.carries[..width * 64].into()))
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
        let (mut products, mut adds) = (0, 0);
        while let Some(k) = pending.pop() {
            let term = if let Some(slot) = self.slots[k] {
                (slot, None)
            } else {
                match g.nodes[k].expr {
                    Expr::Sum(i, j) => {
                        pending.push(j);
                        pending.push(i);
                        continue;
                    }
                    Expr::Product(i, j) => (self.compile(g, i), Some(self.compile(g, j))),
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
                    Expr::Sum(a, b) => (field(self.nodes[a].word) + field(self.nodes[b].word)).word(),
                    Expr::Product(a, b) => (field(self.nodes[a].word) * field(self.nodes[b].word)).word(),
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
        Witness {
            cells: compiler.cells,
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
        opening::verify(iv, root, &remaining, bytecode)
    })();
    let graph = RECORDER.take().ok_or(VerifierError::WhirShape)?;
    run?;
    Ok(graph.compile(synthetic))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Row {
    Operand(Id, usize),
    Arithmetic(Id, usize),
    Wiring(usize),
    Assert(usize),
    Challenge(Id, usize),
    Sponge(usize, usize),
    Merkle(usize, usize, usize),
    Route(usize, usize),
    Keccak(usize, usize, usize),
    Range(usize),
}
impl Witness {
    /// Fixed schedule. A wiring row holds eight instructions with two
    /// receives and one contribution each. Linear instructions omit B.
    pub fn rows(&self) -> Vec<Row> {
        let mut rows = Vec::new();
        for (id, cell) in self.cells.iter().enumerate() {
            if let Some(carries) = &cell.carries {
                for start in (0..carries.len()).step_by(24) {
                    rows.push(Row::Arithmetic(id, start));
                }
            } else {
                for i in 0..cell.width {
                    rows.push(Row::Operand(id, i));
                }
                if cell.input == Some(Input::Challenge) {
                    for i in 0..3 {
                        rows.push(Row::Challenge(id, i));
                    }
                }
            }
        }
        for start in (0..self.wires.len()).step_by(8) {
            rows.push(Row::Wiring(start));
        }
        for start in (0..self.checks.len()).step_by(12) {
            rows.push(Row::Assert(start));
        }
        for i in 0..self.sponge.len() {
            for r in 0..3 {
                rows.push(Row::Sponge(i, r));
            }
        }
        for (i, path) in self.paths.iter().enumerate() {
            let leaves = path.words.len().div_ceil(9);
            for j in 0..leaves + path.siblings.len() {
                if j >= leaves {
                    rows.push(Row::Route(i, j - leaves));
                }
                for r in 0..3 {
                    rows.push(Row::Merkle(i, j, r));
                }
            }
        }
        for i in 0..self.keccak.len() {
            for r in 0..24 {
                for lane in 0..55 {
                    rows.push(Row::Keccak(i, r, lane));
                }
            }
        }
        rows.extend((0..lift::RANGE).map(Row::Range));
        rows
    }
}
#[cfg(all(test, feature = "test-vectors"))]
mod tests {
    use super::*;
    use crate::{sponge, vectors};
    #[test]
    fn case_a_witness_size() -> Result<(), VerifierError> {
        let (hash, opening) = vectors::OPENING
            .split_first_chunk()
            .ok_or(VerifierError::ProofExhausted)?;
        let root = sponge::digest(hash).ok_or(VerifierError::DigestEncoding)?;
        let claims = vectors::claims().ok_or(VerifierError::ProofExhausted)?;
        for synthetic in [false, true] {
            let witness = generate(vectors::PROOF, &claims, vectors::GUEST_IV, root, opening, synthetic)?;
            let rows = witness.rows();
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
            let wiring = rows.iter().filter(|row| matches!(row, Row::Wiring(_))).count();
            let chosen = if 100 * rows.len() <= 85 * (1 << 19) { 25 } else { 26 };
            std::println!(
                "synthetic {synthetic}, nodes {nodes}, constants {constants}, products {products}, additive receives {adds}, wiring {wiring}, paths {}, sponge {}, keccak {}, checks {}, rows {}, n{chosen}",
                witness.paths.len(),
                witness.sponge.len(),
                witness.keccak.len(),
                witness.checks.len(),
                rows.len()
            );
            std::println!("(products, linear) histogram {histogram:?}");
            assert_eq!((rows.len(), chosen), (786_482, 26));
            assert_eq!(
                (nodes, constants, products, adds, wiring),
                (88_523, 162, 298_631, 114_917, 51_694)
            );
            assert_eq!(histogram.keys().max_by_key(|(p, l)| 2 * p + l), Some(&(6, 14)));
            assert_eq!(histogram.get(&(6, 14)), Some(&1));
            assert!(rows.len() <= 1 << (chosen - 6));
        }
        Ok(())
    }
}
