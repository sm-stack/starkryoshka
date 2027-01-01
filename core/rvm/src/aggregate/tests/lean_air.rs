//! Exports the relation of `air.rs` to `formal/rvm` as lists of operations.
//!
//! The relation is written once over [`Arith`]. [`SymArith`] implements the four
//! operations that the trait requires and no default method, so every call of
//! `Relation::new`, `Air::selectors_at_point` and [`evaluate`] ends in one of
//! them, and each of these calls becomes one entry of a list. The recorder
//! computes nothing and drops nothing. The exported lists have each operation
//! once ([`Dag::shared`]): more than half of all calls ask for a constant again,
//! and the relations of the three machines differ in few operations. Lean proves
//! for all inputs what these lists compute.
//!
//! [`Native`] overrides two methods. Its `add` is `a + b` and the default is
//! `1 a + b`, which is the same element. Its [`Arith::absent`] skips blocks
//! whose selectors are zero, and a recorder without values never skips.
//! `native_skips_only_zero_blocks` compares both on rows of every kind, and
//! `Rvm.AirSkip` has the condition under which a skipped block is zero.
//!
//! The second module has certificates, which nobody has to trust. All calls are
//! also run on a [`Circuit`], and its rows are where the checks of
//! `Rvm.Reflect` find the operations again.

use super::{
    lean_certificate::{PAGE, PAGES, long_list, tree, wrapped},
    lean_export::{list, numbers, sample},
    *,
};
use crate::{
    air::{CONSTRAINTS, Row, evaluate},
    circuit::{Event, Region},
    layout::{INV, PAIRS, PORTS, bus, sel},
};
use alloc::collections::{BTreeMap, BTreeSet};

/// Inputs have the names below this one, and operation `i` has the name
/// `INPUTS + i`.
const INPUTS: usize = 4096;
/// Input `i` of a kind has the name `KINDS * i + kind`.
const KINDS: usize = 16;

/// The kinds of inputs, as in `AirInputs.value` of `Rvm.Spec.Types`.
#[derive(Clone, Copy)]
enum Kind {
    Main,
    Next,
    /// The running sum, the pairs and the next running sum.
    Aux,
    Selector,
    Program,
    /// Powers of `alpha`.
    Alpha,
    /// Powers of `beta`.
    Beta,
    /// `gamma`, the public sum, `beta` and `alpha`.
    Scalar,
    Word,
    Point,
}
const fn input(kind: Kind, i: usize) -> usize {
    KINDS * i + kind as usize
}

/// One call of an operation, with the names of its operands.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Op {
    Constant(Ef),
    Fma([usize; 3]),
    Dot(Vec<(usize, usize)>, usize),
    Seventh(usize, Fp),
    /// The closure that `Relation::new` gets for reciprocals.
    Inverse(usize),
}
impl Op {
    /// The same operation with other names.
    fn map(&self, f: impl Fn(usize) -> usize) -> Self {
        match self {
            Self::Constant(c) => Self::Constant(*c),
            Self::Fma(v) => Self::Fma(v.map(f)),
            Self::Dot(pairs, d) => {
                Self::Dot(pairs.iter().map(|&(a, b)| (f(a), f(b))).collect(), f(*d))
            }
            Self::Seventh(x, k) => Self::Seventh(f(*x), *k),
            Self::Inverse(x) => Self::Inverse(f(*x)),
        }
    }
}

/// The recorder. A value is a name.
#[derive(Default)]
struct SymArith {
    ops: Vec<Op>,
}
impl SymArith {
    fn push(&mut self, op: Op) -> usize {
        self.ops.push(op);
        INPUTS + self.ops.len() - 1
    }
}
impl Arith for SymArith {
    type V = usize;
    fn constant(&mut self, c: Ef) -> usize {
        self.push(Op::Constant(c))
    }
    fn fma(&mut self, a: usize, b: usize, d: usize) -> usize {
        self.push(Op::Fma([a, b, d]))
    }
    fn dot(&mut self, pairs: &[(usize, usize)], d: usize) -> usize {
        self.push(Op::Dot(pairs.to_vec(), d))
    }
    fn seventh(&mut self, x: usize, k: Fp) -> usize {
        self.push(Op::Seventh(x, k))
    }
}

/// All calls of some runs on one recorder.
#[derive(Default)]
struct Dag {
    a: SymArith,
    /// The results of each run, and the number of operations after it.
    runs: Vec<(Vec<usize>, usize)>,
}
impl Dag {
    fn run(&mut self, run: impl FnOnce(&mut SymArith) -> Vec<usize>) {
        let out = run(&mut self.a);
        self.runs.push((out, self.a.ops.len()));
    }
    /// The exported list, where no operation occurs twice with the same
    /// operands. A later copy gets the name of the first one.
    fn shared(&self) -> Shared {
        let mut ops: Vec<Op> = Vec::new();
        let mut names = Vec::new();
        for op in &self.a.ops {
            let op = op.map(|v| rename(&names, v));
            let position = ops.iter().position(|o| *o == op);
            names.push(INPUTS + position.unwrap_or(ops.len()));
            if position.is_none() {
                ops.push(op);
            }
        }
        let mut start = 0;
        let runs = self.runs.iter().map(|(out, end)| Run {
            calls: names[core::mem::replace(&mut start, *end)..*end].to_vec(),
            out: out.iter().map(|&v| rename(&names, v)).collect(),
        });
        let runs = runs.collect();
        Shared { ops, runs }
    }
}
/// The name of an input, or the new name of an operation.
fn rename(names: &[usize], v: usize) -> usize {
    v.checked_sub(INPUTS).map_or(v, |i| names[i])
}

/// A list without copies.
struct Shared {
    ops: Vec<Op>,
    runs: Vec<Run>,
}
struct Run {
    /// The name of the operation of each call.
    calls: Vec<usize>,
    /// The names of the results.
    out: Vec<usize>,
}
impl Shared {
    /// The results of a run for these inputs, computed as Lean defines it.
    fn eval(&self, run: usize, input: impl Fn(usize) -> Ef) -> Vec<Ef> {
        let mut values: Vec<Ef> = Vec::new();
        for op in &self.ops {
            let get = |v: usize| {
                v.checked_sub(INPUTS)
                    .map_or_else(|| input(v), |i| values[i])
            };
            let value = match op {
                Op::Constant(c) => *c,
                Op::Fma([a, b, d]) => get(*a) * get(*b) + get(*d),
                Op::Dot(pairs, d) => pairs.iter().fold(get(*d), |v, &(a, b)| v + get(a) * get(b)),
                Op::Seventh(x, k) => {
                    let x = get(*x) + *k;
                    x.square() * x.square() * x.square() * x
                }
                Op::Inverse(x) => some(get(*x).inv()),
            };
            values.push(value);
        }
        self.runs[run]
            .out
            .iter()
            .map(|&v| {
                v.checked_sub(INPUTS)
                    .map_or_else(|| input(v), |i| values[i])
            })
            .collect()
    }
}

/// A row with these inputs. The columns of `aux` are numbered like its openings
/// in `opened_row` of `proof.rs`, without those that are always zero.
fn row<V: Copy>(get: impl Fn(Kind, usize) -> V) -> Row<V> {
    Row::new(
        |i| get(Kind::Main, i),
        |i| get(Kind::Next, i),
        |i| get(Kind::Aux, if i < 3 { i } else { i - INV + 3 }),
        |i| get(Kind::Aux, 3 + 3 * PAIRS + i),
    )
}
fn names<const N: usize>(kind: Kind) -> [usize; N] {
    core::array::from_fn(|i| input(kind, i))
}

/// [`Relation::new`]: the powers of `beta`, the powers of `alpha` and the
/// public sum.
fn relation_run<M: Air>(a: &mut SymArith, air: &M) -> Vec<usize> {
    let [gamma, _, beta, alpha] = names(Kind::Scalar);
    let words = names(Kind::Word);
    let inverse = |a: &mut SymArith, v| Some(a.push(Op::Inverse(v)));
    let program = names(Kind::Program);
    let r = some(Relation::new(
        a,
        air,
        program,
        &words,
        [beta, gamma],
        alpha,
        inverse,
    ));
    assert_eq!((r.gamma, r.program), (gamma, program));
    [&r.beta[..], &r.alpha, &[r.public]].concat()
}
/// [`Air::selectors_at_point`].
fn selectors_run<M: Air>(a: &mut SymArith, air: &M) -> Vec<usize> {
    let point: Vec<usize> = (0..air.row_log()).map(|i| input(Kind::Point, i)).collect();
    air.selectors_at_point(a, &point).to_vec()
}
/// [`evaluate`] for any selectors and any entries of the relation.
fn evaluate_run<M: Air>(a: &mut SymArith, air: &M) -> Vec<usize> {
    let [gamma, public, ..] = names::<4>(Kind::Scalar);
    let r = Relation {
        alpha: names::<CONSTRAINTS>(Kind::Alpha),
        beta: names::<{ bus::WIDTH }>(Kind::Beta),
        gamma,
        public,
        program: names(Kind::Program),
    };
    let s = names::<{ sel::COUNT }>(Kind::Selector);
    vec![evaluate(air, a, &row(input), &s, &r)]
}

/// The runs of both aggregates and of their children, in this order.
const MACHINES: [&str; 3] = ["Two", "Four", "Child"];
fn child() -> Layout {
    Child::key([Fp::ZERO; 4]).layout
}
fn selectors_dag() -> Dag {
    let mut dag = Dag::default();
    dag.run(|a| selectors_run(a, &Aggregate::KEY.layout));
    dag.run(|a| selectors_run(a, &Aggregate4::KEY.layout));
    dag.run(|a| selectors_run(a, &child()));
    dag
}
fn evaluate_dag() -> Dag {
    let mut dag = Dag::default();
    dag.run(|a| evaluate_run(a, &Aggregate::KEY.layout));
    dag.run(|a| evaluate_run(a, &Aggregate4::KEY.layout));
    dag.run(|a| evaluate_run(a, &child()));
    dag
}
/// One run, because all machines make the same calls: each of them takes
/// [`Air::public_sum`] from [`Layout`].
fn relation_dag() -> Dag {
    let (mut dag, mut four, mut last) = (Dag::default(), Dag::default(), Dag::default());
    dag.run(|a| relation_run(a, &Aggregate::KEY.layout));
    four.run(|a| relation_run(a, &Aggregate4::KEY.layout));
    last.run(|a| relation_run(a, &child()));
    for other in [four, last] {
        assert_eq!((&dag.a.ops, &dag.runs), (&other.a.ops, &other.runs));
    }
    dag
}

/// A list as Lean prints it.
fn operations(out: &mut String, name: &str, ops: &[Op]) {
    let items: Vec<String> = ops
        .iter()
        .map(|op| match op {
            Op::Constant(c) => {
                let [x, y, z] = c.0.map(Fp::as_u64);
                format!(".constant {x} {y} {z}")
            }
            Op::Fma([a, b, d]) => format!(".fma {a} {b} {d}"),
            Op::Dot(pairs, d) => format!(".dot {pairs:?} {d}"),
            Op::Seventh(x, k) => format!(".seventh {x} {}", k.as_u64()),
            Op::Inverse(x) => format!(".inverse {x}"),
        })
        .collect();
    long_list(out, name, "AirOp", &items);
}

/// The module with all lists.
fn data(dags: &[(&str, &[&str], Shared)]) -> String {
    let mut out = String::from(
        "-- Generated by lean_export_in_sync. Do not edit.\nimport Rvm.Spec.Types\n\n\
         namespace Rvm.Compiled.Air\nopen Spec\n",
    );
    for (name, machines, dag) in dags {
        ok(writeln!(out, "\nnamespace {name}"));
        operations(&mut out, "ops", &dag.ops);
        for (machine, run) in machines.iter().zip(&dag.runs) {
            let name = format!("out{machine}");
            numbers(&mut out, &name, run.out.iter().map(|&v| v as u64));
        }
        ok(writeln!(out, "end {name}"));
    }
    out += "\nend Rvm.Compiled.Air\n";
    out
}

/// Input `v` has the cell `INPUT_CELLS + v`, above all cells of operations. The
/// reciprocals are inputs of the circuit too, and have the cells after those.
const INPUT_CELLS: usize = 1 << 14;

/// A list as a circuit.
struct Lowered {
    c: Circuit,
    /// The address of each heap cell.
    heap: Vec<usize>,
    /// The cell of each operation, and the number of references after it.
    cells: Vec<(Var, usize)>,
}
impl Lowered {
    fn new(ops: &[Op]) -> Self {
        let mut c = Circuit::new([Fp::ZERO; PUBLIC_WORDS]);
        let mut inputs = BTreeSet::new();
        for op in ops {
            match op {
                Op::Constant(_) => {}
                Op::Fma(v) => inputs.extend(v),
                Op::Dot(pairs, d) => {
                    inputs.extend(pairs.iter().flat_map(|&(a, b)| [a, b]));
                    inputs.insert(*d);
                }
                Op::Seventh(x, _) | Op::Inverse(x) => {
                    inputs.insert(*x);
                }
            }
        }
        inputs.retain(|&v| v < INPUTS);
        let vars: BTreeMap<usize, Var> =
            inputs.iter().map(|&v| (v, c.witness(sample(v)))).collect();
        let mut heap: Vec<(bool, usize)> = inputs.iter().map(|&v| (true, v)).collect();
        let mut cells: Vec<(Var, usize)> = Vec::new();
        let (mut own, mut reciprocals) = (0, 0);
        for op in ops {
            let get = |v: usize| {
                v.checked_sub(INPUTS)
                    .map_or_else(|| vars[&v], |i| cells[i].0)
            };
            let cell = match op {
                Op::Constant(x) => c.constant(*x),
                Op::Fma([a, b, d]) => c.fma(get(*a), get(*b), get(*d)),
                Op::Dot(pairs, d) => {
                    let pairs: Vec<(Var, Var)> =
                        pairs.iter().map(|&(a, b)| (get(a), get(b))).collect();
                    c.dot(&pairs, get(*d))
                }
                Op::Seventh(x, k) => c.seventh(get(*x), *k),
                Op::Inverse(x) => {
                    let value = some(c.get(get(*x)).inv());
                    heap.push((true, INPUTS + reciprocals));
                    reciprocals += 1;
                    c.witness(value)
                }
            };
            for _ in heap.len()..c.heap_len() {
                heap.push((false, own));
                own += 1;
            }
            cells.push((cell, c.events.len()));
        }
        let start = PORTS * (1 + c.constant_count().div_ceil(PORTS));
        assert!(start + own <= INPUT_CELLS);
        let heap = heap
            .iter()
            .map(|&(input, i)| if input { INPUT_CELLS + i } else { start + i })
            .collect();
        Self { c, heap, cells }
    }
    fn address(&self, v: Var) -> usize {
        match v.0 {
            Region::Fixed => v.1,
            Region::Constant => PORTS + v.1,
            Region::Heap => self.heap[v.1],
            Region::TapeIn | Region::TapeOut => unreachable!("no transcript"),
        }
    }
    /// The packed rows, as `Finished::chunks` has them, and how many there are
    /// of each kind.
    fn chunks(&self) -> (Vec<[u64; 4]>, [usize; 4]) {
        let pack = |row: [usize; PORTS]| {
            [3, 0, 1, 2].map(|k| (0..4).rev().fold(0, |w, i| w << 16 | row[4 * k + i] as u64))
        };
        let at = |v: Var| self.address(v);
        let mut rows: Vec<[usize; PORTS]> = Vec::new();
        for pair in self.c.dots.chunks(2) {
            let mut row = [0; PORTS];
            for (row, d) in row.as_chunks_mut::<8>().0.iter_mut().zip(pair) {
                *row = d.map(at);
            }
            rows.push(row);
        }
        for group in self.c.sboxes.chunks(4) {
            let mut row = [0; PORTS];
            for (i, s) in group.iter().enumerate() {
                for (j, &v) in s.iter().enumerate() {
                    row[4 * j + i] = at(v);
                }
            }
            rows.push(row);
        }
        for group in self.c.gates.chunks(4) {
            let mut row = [0; PORTS];
            for (row, g) in row.as_chunks_mut::<4>().0.iter_mut().zip(group) {
                *row = g.map(at);
            }
            rows.push(row);
        }
        let mut chunks: Vec<[u64; 4]> = rows.into_iter().map(pack).collect();
        let constants = self.c.constant_count().div_ceil(PORTS);
        for k in 0..4 * constants {
            chunks.push(core::array::from_fn(|i| {
                self.c.get(Var(Region::Constant, 4 * k + i)).0[0].as_u64()
            }));
        }
        let counts = [
            self.c.dots.len().div_ceil(2),
            self.c.sboxes.len().div_ceil(4),
            self.c.gates.len().div_ceil(4),
            constants,
        ];
        (chunks, counts)
    }
    /// The references of each operation, in their order, with the codes of
    /// `unpackEvidence`.
    fn evidence(&self) -> Vec<Vec<usize>> {
        let c = &self.c;
        let code = |kind: usize, k: usize| 4 * (k + 1) + kind;
        let mut rows = BTreeMap::new();
        rows.extend(c.dots.iter().enumerate().map(|(k, d)| (d[7], code(2, k))));
        rows.extend(c.sboxes.iter().enumerate().map(|(k, s)| (s[2], code(3, k))));
        rows.extend(c.gates.iter().enumerate().map(|(k, g)| (g[3], code(1, k))));
        let item = |e: &Event| match e {
            Event::Cell(Var(Region::Constant, k)) => code(CONSTANT, *k),
            Event::Cell(v) => rows[v],
            _ => unreachable!("no other rows"),
        };
        let mut start = 0;
        let ends = self.cells.iter().map(|c| c.1);
        ends.map(|end| {
            let start = core::mem::replace(&mut start, end);
            c.events[start..end].iter().map(item).collect()
        })
        .collect()
    }
}

/// Rows in one page of a table. Short pages are faster to read, because the
/// kernel walks a page from its front.
const ROWS: usize = 4;
/// Cells or references in one numeral, with four hexadecimal digits for each.
const CELLS: usize = 24;
/// The kind of a reference to a constant.
const CONSTANT: usize = 0;

/// The chunks, in several definitions.
fn table(out: &mut String, chunks: &[[u64; 4]]) {
    let mut parts = Vec::new();
    for (k, part) in chunks.chunks(PAGE * PAGES).enumerate() {
        let pages: Vec<(usize, String)> = part
            .chunks(ROWS)
            .map(|page| {
                let rows: Vec<String> = page
                    .iter()
                    .map(|[a, b, c, d]| format!("⟨{a}, {b}, {c}, {d}⟩"))
                    .collect();
                (page.len(), format!("(.page [{}])", rows.join(",\n  ")))
            })
            .collect();
        let pages = tree(&pages, "\n  ");
        ok(writeln!(out, "def chunks{k} : Table Packed := {pages}"));
        parts.push((part.len(), format!("chunks{k}")));
    }
    let parts = tree(&parts, " ");
    wrapped(out, &format!("def chunks : Table Packed := {parts}"));
}

/// Entries as numerals, each with the first of its entries in the lowest digits.
fn packed(cells: &[usize]) -> Vec<String> {
    let digits = |cells: &[usize]| {
        let digits = cells.iter().rev().map(|c| format!("{c:04x}"));
        digits.collect::<Vec<_>>().concat()
    };
    cells
        .chunks(CELLS)
        .map(|cells| format!("0x{}", digits(cells)))
        .collect()
}

/// References, in numerals.
fn evidence_list(out: &mut String, name: &str, codes: &[usize]) {
    assert!(codes.iter().all(|&code| code < 1 << 16));
    let words = packed(codes).join(", ");
    wrapped(
        out,
        &format!("def {name} : List Evidence := unpackEvidence [{words}]"),
    );
}

/// The module with the certificates of all lists.
fn certificates(dags: &[(&str, &[&str], Shared)]) -> String {
    let mut out = String::from(
        "-- Generated by lean_export_in_sync. Do not edit.\nimport Rvm.Reflect.Dag\n\n\
         namespace Rvm.Compiled.Air\nopen Reflect\n",
    );
    for (name, machines, dag) in dags {
        let lowered = Lowered::new(&dag.ops);
        ok(writeln!(out, "\nnamespace {name}"));
        let (chunks, [dots, sboxes, gates, constants]) = lowered.chunks();
        table(&mut out, &chunks);
        let cells: Vec<usize> = lowered.cells.iter().map(|c| lowered.address(c.0)).collect();
        list(&mut out, "outputs", "Nat", &packed(&cells));
        let evidence = lowered.evidence();
        // A constant needs no evidence here, because its cell is known.
        let mut rows = evidence.concat();
        rows.retain(|code| code % 4 != CONSTANT);
        evidence_list(&mut out, "rows", &rows);
        ok(writeln!(
            out,
            "def circuit : DagCircuit := ⟨{dots}, {sboxes}, {gates}, {constants}, chunks, packCells outputs, rows⟩"
        ));
        // A later copy of an operation refers to the rows of the first one.
        for (machine, run) in machines.iter().zip(&dag.runs) {
            let used: Vec<&[usize]> = run
                .calls
                .iter()
                .map(|&v| &evidence[v - INPUTS][..])
                .collect();
            evidence_list(&mut out, &format!("evidence{machine}"), &used.concat());
        }
        ok(writeln!(out, "end {name}"));
    }
    out += "\nend Rvm.Compiled.Air\n";
    out
}

/// Both modules.
pub(super) fn modules() -> [String; 2] {
    let dags: [(&str, &[&str], Shared); 3] = [
        ("Relation", &[""], relation_dag().shared()),
        ("Selectors", &MACHINES, selectors_dag().shared()),
        ("Evaluate", &MACHINES, evaluate_dag().shared()),
    ];
    [data(&dags), certificates(&dags)]
}

/// `SkipExact` of `Rvm.AirSkip`: every block that [`Native`] skips is zero for
/// these selectors. All other blocks are multiples of their own guards.
fn skips_are_exact(s: &[Ef; sel::COUNT]) -> bool {
    let sum = |list: &[usize]| list.iter().map(|&i| s[i]).sum::<Ef>();
    let zero = |list: &[usize]| sum(list) == Ef::ZERO;
    let wired = [sel::GATE, sel::DOT, sel::SBOX];
    let fold = [sel::BASE + 1, sel::EXT + 1];
    let rest = [sel::BASE, sel::EXT, sel::DIGITS, sel::EQUALITY];
    let program = [&wired[..], &fold, &rest].concat();
    (!zero(&[sel::TRANSCRIPT, sel::TO_CHAIN]) || zero(&[sel::TO_CHAIN]))
        && (!zero(&fold) || zero(&[sel::BASE + 1]))
        && (!zero(&program) || zero(&wired) && zero(&[fold[0], fold[1], sel::DIGITS]))
        && (!zero(&[sel::P + 2])
            || zero(&[sel::TO_CHAIN])
                && zero(&[sel::HASH, sel::TRANSCRIPT])
                && zero(&[sel::HASH_FIRST])
                && zero(&[sel::HASH_LAST]))
}

/// Whether [`Native`] computes the recorded constraint for these selectors. All
/// other inputs have no structure.
fn native_agrees<M: Air>(air: &M, dag: &Shared, run: usize, s: &[Ef; sel::COUNT]) -> bool {
    let value = |name: usize| {
        if name % KINDS == Kind::Selector as usize {
            s[name / KINDS]
        } else {
            sample(name)
        }
    };
    let get = |kind, i| value(input(kind, i));
    let relation = Relation {
        alpha: core::array::from_fn(|i| get(Kind::Alpha, i)),
        beta: core::array::from_fn(|i| get(Kind::Beta, i)),
        gamma: get(Kind::Scalar, 0),
        public: get(Kind::Scalar, 1),
        program: core::array::from_fn(|i| get(Kind::Program, i)),
    };
    vec![evaluate(air, &mut Native, &row(get), s, &relation)] == dag.eval(run, value)
}

fn check_skips<M: Air>(air: &M, dag: &Shared, run: usize) {
    // One row of every kind, and every row before and after one.
    let mut kinds = BTreeSet::new();
    for index in 0..1 << air.row_log() {
        let s = air.selectors_at_row(index);
        let kind: Vec<bool> = s[..sel::INDEX].iter().map(|&v| v == Ef::ZERO).collect();
        if kinds.insert(kind) {
            assert!(skips_are_exact(&s), "row {index}");
            assert!(native_agrees(air, dag, run, &s), "row {index}");
        }
    }
    assert!(kinds.len() > 20);
    // A point outside of the cube, as the verifier has it.
    let point: Vec<Ef> = (0..air.row_log()).map(sample).collect();
    let s = air.selectors_at_point(&mut Native, &point);
    assert!(skips_are_exact(&s) && native_agrees(air, dag, run, &s));
    // Selectors that no row has: zero, one and minus one, and mostly zero.
    let mut exact = [0; 2];
    for k in 0..4000 {
        let s = core::array::from_fn(|i| match sample(sel::COUNT * k + i).0[0].as_u64() % 12 {
            0 => Ef::ONE,
            1 => -Ef::ONE,
            _ => Ef::ZERO,
        });
        let expected = skips_are_exact(&s);
        assert_eq!(
            native_agrees(air, dag, run, &s),
            expected,
            "selectors {s:?}"
        );
        exact[usize::from(expected)] += 1;
    }
    assert!(exact[0] > 500 && exact[1] > 500, "{exact:?}");
}

/// The recorder never skips a block. [`Native`] has the same value if the four
/// conditions of `Rvm.AirSkip` hold, which they do on every row. None of them
/// can be dropped. If one fails, particular inputs can still give the same
/// value. The columns and challenges here have no structure, and with them the
/// values differ for all such selectors that the test tries.
#[test]
fn native_skips_only_zero_blocks() {
    let dag = evaluate_dag().shared();
    check_skips(&Aggregate::KEY.layout, &dag, 0);
    check_skips(&Aggregate4::KEY.layout, &dag, 1);
    check_skips(&child(), &dag, 2);
    // The selectors of `skip_conditions_needed`.
    for list in [
        &[
            (sel::TRANSCRIPT, -Ef::ONE),
            (sel::TO_CHAIN, Ef::ONE),
            (sel::P + 2, Ef::ONE),
        ][..],
        &[(sel::BASE + 1, Ef::ONE), (sel::EXT + 1, -Ef::ONE)],
        &[(sel::GATE, Ef::ONE), (sel::EQUALITY, -Ef::ONE)],
        &[(sel::TRANSCRIPT, Ef::ONE)],
    ] {
        let mut s = [Ef::ZERO; sel::COUNT];
        for &(i, v) in list {
            s[i] = v;
        }
        assert!(!skips_are_exact(&s) && !native_agrees(&child(), &dag, 2, &s));
    }
}
