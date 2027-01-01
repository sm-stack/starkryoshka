//! Exports every chunk of the two aggregates and of their shrink programs to
//! `formal/rvm`, with a certificate for each verifier in them.
//!
//! A certificate says where a verifier keeps its cells and which row each of
//! its steps uses. Lean replays the steps of `recursion::verify` on the chunks
//! of the program and looks at every row that the certificate names, so nothing
//! here has to be trusted. An error in this file makes a theorem fail.
//!
//! The circuit records its operations in order ([`Event`]). The steps of the
//! transcript separate them into the parts of the verifier, which [`Reader`]
//! walks in the order of `verify` and `whir_with`. Only the selectors have no
//! such border. They are computed again, which finds all rows in the memo.
//!
//! The chunks and the certificates of a program are in two modules, so the
//! statements of `formal/rvm` can name a program without its certificates.

use super::{
    lean_export::{Compiled, fixed_cells, list, numbers},
    *,
};
use crate::{
    aggregate::build::Machine,
    circuit::{Event, Finished, Region},
    layout::{CHUNK, sel},
    recursion::complete,
};
use alloc::collections::BTreeMap;
use starkryoshka_whir::WhirParams;

/// Chunks in a page of a table. The kernel shifts the numeral of a whole page to
/// read one of them, so a page is much longer than a list could be.
const PAGE: usize = 64;
/// Operations in one definition.
const ITEMS: usize = 128;
/// References in one numeral, with four hexadecimal digits for each.
const CODES: usize = 24;
/// The kinds of `Rvm.Reflect.unpackItem`. No kind is zero, so no code is.
pub(super) const GATE: usize = 1;
pub(super) const CONSTANT: usize = 2;
pub(super) const DOT: usize = 3;
pub(super) const SBOX: usize = 4;
pub(super) const DIGIT: usize = 5;

/// A reference to row or constant `k`.
pub(super) fn code(kind: usize, k: usize) -> usize {
    let code = 8 * k + kind;
    assert!(code < 1 << 16);
    code
}

/// What one verifier adds to a circuit.
pub(super) struct Verifier {
    events: Vec<Event>,
    /// Base folds, extension folds and equality rows before it.
    start: [usize; 3],
}

impl Verifier {
    /// Run `verify` and record what it does.
    pub(super) fn record<T>(c: &mut Circuit, verify: impl FnOnce(&mut Circuit) -> T) -> (T, Self) {
        let start = [c.folds[0].len(), c.folds[1].len(), c.equality.len()];
        c.events.clear();
        let out = verify(c);
        let events = core::mem::take(&mut c.events);
        (out, Self { events, start })
    }
}

/// The operations of one verifier, from the front.
struct Reader<'a> {
    events: &'a [Event],
    /// Padding of all messages so far, and the copies of computed ones.
    tape: Vec<Event>,
}

impl<'a> Reader<'a> {
    fn message(&mut self) -> Var {
        let [Event::Absorb(first), rest @ ..] = self.events else {
            unreachable!("no message")
        };
        let end = some(rest.iter().position(|e| *e == Event::Absorbed));
        self.tape.extend(&rest[..end]);
        self.events = &rest[end + 1..];
        *first
    }
    fn draw(&mut self) -> Var {
        // An empty block comes first if all lanes of the last one are used.
        if let [Event::Absorb(_), ..] = self.events {
            self.message();
        }
        let [Event::Draw(v), rest @ ..] = self.events else {
            unreachable!("no challenge")
        };
        self.events = rest;
        *v
    }
    fn draws(&mut self, count: usize) -> Vec<Var> {
        (0..count).map(|_| self.draw()).collect()
    }
    /// The rows before the next step of the transcript.
    fn rows(&mut self) -> &'a [Event] {
        let end = self
            .events
            .iter()
            .position(|e| matches!(e, Event::Absorb(_) | Event::Draw(_)))
            .unwrap_or(self.events.len());
        let (rows, rest) = self.events.split_at(end);
        self.events = rest;
        rows
    }
}

/// A list of lists, each on lines of its own.
fn nested(lists: impl Iterator<Item = String>) -> String {
    let lists: Vec<String> = lists.collect();
    format!("[{}]", lists.join(",\n    "))
}

/// The names of the cells and rows of one program in Lean.
struct Names<'a> {
    f: &'a Finished,
    /// The row that computes a cell.
    rows: BTreeMap<Var, usize>,
}

impl<'a> Names<'a> {
    fn new(f: &'a Finished) -> Self {
        let c = &f.circuit;
        let mut rows = BTreeMap::new();
        for (k, d) in c.dots.iter().enumerate() {
            rows.entry(d[7]).or_insert(code(DOT, k));
        }
        for (k, s) in c.sboxes.iter().enumerate() {
            rows.entry(s[2]).or_insert(code(SBOX, k));
        }
        // A later gate may compare the cell with another one.
        for (k, g) in c.gates.iter().enumerate() {
            rows.entry(g[3]).or_insert(code(GATE, k));
        }
        Self { f, rows }
    }
    fn item(&self, e: &Event) -> usize {
        match *e {
            Event::Cell(Var(Region::Constant, k)) => code(CONSTANT, k),
            Event::Cell(v) => self.rows[&v],
            Event::Gate(k) => code(GATE, k),
            Event::Digit(k) => code(DIGIT, k),
            Event::Absorb(_) | Event::Absorbed | Event::Draw(_) => unreachable!("no row"),
        }
    }
    fn cells(&self, cells: &[Var]) -> String {
        let cells: Vec<usize> = cells.iter().map(|&v| self.f.address(v)).collect();
        format!("{cells:?}")
    }
    fn lists(&self, lists: &[Vec<Var>]) -> String {
        nested(lists.iter().map(|l| self.cells(l)))
    }
    /// The wires of the gate that ends a part.
    fn equal(&self, e: Option<&Event>) -> [Var; 4] {
        let Some(&Event::Gate(k)) = e else {
            unreachable!("no comparison")
        };
        let g = self.f.circuit.gates[k];
        assert_eq!(g[1..3], [Var::ONE, Var::ZERO]);
        g
    }
}

/// The parts of `Rvm.Reflect.Sections` in order.
#[derive(Default)]
struct Sections {
    description: Vec<Event>,
    coins: Vec<Event>,
    zerocheck: Vec<Event>,
    openings: Vec<Event>,
    claims: Vec<Event>,
    terminal: Vec<Event>,
    regular: Vec<Event>,
    queries: Vec<Event>,
    selectors: Vec<Event>,
    row: Vec<Event>,
}

/// The selectors at a point with the rows that compute them.
fn selectors<M: Air>(f: &Finished, air: &M, point: &[Var]) -> ([Var; sel::COUNT], Vec<Event>) {
    let mut c = f.circuit.clone();
    c.events.clear();
    let selectors = air.selectors_at_point(&mut c, point);
    // All of them are in the program already.
    assert_eq!(c.gates.len(), f.circuit.gates.len());
    assert_eq!(c.dots.len(), f.circuit.dots.len());
    (selectors, c.events)
}

/// Write the certificate of one verifier, in the order of `Rvm.Reflect.Certificate`.
#[expect(clippy::too_many_lines, reason = "one protocol in order")]
fn certificate<M: Air>(
    out: &mut String,
    names: &Names,
    verifier: &Verifier,
    key: &Key<M>,
    params: &WhirParams,
) {
    let circuit = &names.f.circuit;
    let mut s = Sections::default();
    let mut r = Reader {
        events: &verifier.events,
        tape: Vec::new(),
    };
    let (n, rounds) = (params.log_degree as usize, params.folding_factors.len());

    let input = r.message();
    s.description.extend(r.rows());
    let main = r.message();
    s.regular.extend(r.rows());
    let [beta, gamma] = [r.draw(), r.draw()];
    let aux = r.message();
    s.regular.extend(r.rows());
    let alpha = r.draw();
    let rho = r.draws(key.layout.row_log());
    let (mut zerocheck, mut point) = (Vec::new(), Vec::new());
    for _ in &rho {
        zerocheck.push(r.message());
        point.push(r.draw());
        s.zerocheck.extend(r.rows());
    }
    let opened = [r.message(), r.message()];
    let eta = r.draw();

    // The row with its selectors, up to the comparison with the claim. Then the openings.
    let rows = r.rows();
    let end = some(rows.iter().rposition(|e| matches!(e, Event::Gate(_)))) + 1;
    let claim = names.equal(rows[..end].last())[3];
    let (chosen, computed) = selectors(names.f, &key.layout, &point);
    let at = some(
        rows[..end]
            .windows(computed.len())
            .position(|w| w == computed),
    );
    s.row.extend(&rows[..at]);
    s.row.extend(&rows[at + computed.len()..end]);
    s.selectors = computed;
    s.openings.extend(&rows[end..]);
    let mut squares = vec![eta];
    for e in &s.openings[..6] {
        let Event::Cell(v) = *e else {
            unreachable!("no square")
        };
        squares.push(v);
    }

    // `whir_with`.
    let [aux_value, main_value] = [(); 2].map(|()| {
        r.message();
        let copy = r.rows();
        r.tape.extend(copy);
        names.equal(copy.first())[0]
    });
    let [batch, scale] = [r.draw(), r.draw()];
    let rows = r.rows();
    let coins = names.equal(rows.last())[3];
    let coins = Var(coins.0, coins.1 - (n + 6));
    let (first, zeros) = rows.split_at(rows.len() - 7);
    s.claims.extend(first);
    s.coins.extend(zeros);

    let (mut fold, mut coin) = (Vec::new(), Vec::new());
    let (mut root, mut ood, mut answer, mut nonce) = (vec![], vec![], vec![], vec![]);
    let (mut work, mut query, mut value, mut mix) = (vec![], vec![], vec![], vec![]);
    let (mut folds, mut equality, mut weights, mut sums) = (vec![], vec![], vec![], vec![]);
    let [base, mut extension, mut chain] = verifier.start;
    let (mut closing, mut used) = (None, 0);
    // One fold of the claim. They all have as many rows as the first one, and the
    // last equation follows the last one.
    let mut step = None;
    let mut fold_step = |r: &mut Reader, s: &mut Sections| {
        fold.push(r.message());
        coin.push(r.draw());
        let rows = r.rows();
        let size = *step.get_or_insert(rows.len());
        let (rows, rest) = rows.split_at(size);
        s.coins.push(rows[0]);
        s.claims.extend(&rows[1..]);
        assert_eq!(s.terminal, []);
        s.terminal.extend(rest);
    };
    for i in 0..rounds {
        for _ in 0..params.folding_factors[i] {
            fold_step(&mut r, &mut s);
            used += 1;
        }
        if i + 1 < rounds {
            root.push(r.message());
            s.regular.extend(r.rows());
            ood.push(r.draw());
            s.regular.extend(r.rows());
            answer.push(r.message());
        } else {
            closing = Some(r.message());
        }
        nonce.push(r.message());
        s.regular.extend(r.rows());
        work.push(r.draw());
        s.queries.extend(r.rows());
        let count = usize::from(params.num_queries[i]);
        query.push(r.draws(count));
        s.queries.extend(r.rows());
        r.message();
        let copies = r.rows();
        r.tape.extend(copies);
        mix.push(r.draw());
        s.claims.extend(r.rows());

        let start = if i == 0 { base } else { extension };
        let list = &circuit.folds[usize::from(i > 0)][start..start + count];
        value.push(list.iter().map(|f| f.out).collect());
        folds.push((start..start + count).collect::<Vec<_>>());
        if i > 0 {
            extension += count;
        }
        // One claim for each query, and one for the point out of the domain.
        let length = (n - used).div_ceil(8);
        let claims = count + usize::from(i + 1 < rounds);
        let starts: Vec<usize> = (0..claims).map(|t| chain + t * length).collect();
        weights.push(starts.iter().map(|&k| circuit.equality[k][2]).collect());
        let ends = starts.iter().map(|&k| circuit.equality[k + length - 1][3]);
        sums.push(ends.collect());
        chain += claims * length;
        equality.push(starts);
    }
    for _ in used..n {
        fold_step(&mut r, &mut s);
    }
    assert_eq!(r.events, []);
    let last = names.equal(s.terminal.last())[3];

    let address = |v: Var| names.f.address(v);
    let sections = [
        ("description", &s.description),
        ("tape", &r.tape),
        ("coins", &s.coins),
        ("zerocheck", &s.zerocheck),
        ("openings", &s.openings),
        ("claims", &s.claims),
        ("terminal", &s.terminal),
        ("regular", &s.regular),
        ("queries", &s.queries),
        ("selectors", &s.selectors),
        ("row", &s.row),
    ];
    for (name, events) in sections {
        evidence(out, names, name, events);
    }
    let fields = [
        ("input", format!("{}", address(input))),
        // Each block of outputs follows its block of inputs, and the first one
        // belongs to the program hash.
        (
            "output",
            format!("{}", address(Var(Region::TapeOut, input.1 + 4))),
        ),
        ("coins", format!("{}", address(coins))),
        ("commits", format!("({}, {})", address(main), address(aux))),
        ("zerocheck", names.cells(&zerocheck)),
        (
            "opened",
            format!("({}, {})", address(opened[0]), address(opened[1])),
        ),
        ("fold", names.cells(&fold)),
        ("root", names.cells(&root)),
        ("answer", names.cells(&answer)),
        ("closing", format!("{}", address(some(closing)))),
        ("nonce", names.cells(&nonce)),
        (
            "bus",
            format!(
                "({}, {}, {})",
                address(beta),
                address(gamma),
                address(alpha)
            ),
        ),
        ("rho", names.cells(&rho)),
        ("point", names.cells(&point)),
        (
            "batch",
            format!("({}, {}, {})", address(eta), address(batch), address(scale)),
        ),
        ("coin", names.cells(&coin)),
        ("ood", names.cells(&ood)),
        ("work", names.cells(&work)),
        ("query", names.lists(&query)),
        ("value", names.lists(&value)),
        ("mix", names.cells(&mix)),
        ("folds", nested(folds.iter().map(|l| format!("{l:?}")))),
        (
            "equality",
            nested(equality.iter().map(|l| format!("{l:?}"))),
        ),
        ("claim", format!("{}", address(claim))),
        (
            "values",
            format!("({}, {})", address(main_value), address(aux_value)),
        ),
        ("squares", names.cells(&squares)),
        ("last", format!("{}", address(last))),
        ("weights", names.lists(&weights)),
        ("sums", names.lists(&sums)),
        ("selectors", names.cells(&chosen)),
        (
            "evidence",
            format!("⟨{}⟩", sections.map(|(name, _)| name).join(", ")),
        ),
    ];
    *out += "def certificate : Certificate where\n";
    for (name, value) in fields {
        wrapped(out, &format!("  {name} := {value}"));
    }
}

/// A line, broken after commas.
pub(super) fn wrapped(out: &mut String, line: &str) {
    let mut width = 0;
    for (i, part) in line.split(' ').enumerate() {
        let size = part.chars().count() + 1;
        if i > 0 && width + size > 100 && !part.is_empty() {
            *out += "\n    ";
            width = 4;
        } else if i > 0 {
            *out += " ";
        }
        *out += part;
        width = if part.contains('\n') { 4 } else { width + size };
    }
    *out += "\n";
}

/// The references of one part.
fn evidence(out: &mut String, names: &Names, name: &str, events: &[Event]) {
    let codes: Vec<usize> = events.iter().map(|e| names.item(e)).collect();
    evidence_list(out, name, &codes);
}

/// A raw numeral. Lean reads a long one much faster than one that could be of any
/// type.
fn numeral(digits: &str) -> String {
    format!("nat_lit 0x{digits}")
}

/// Entries of 16 bits as numerals, each with its first entry in the lowest digits.
pub(super) fn packed(entries: &[usize]) -> Vec<String> {
    let digits = |entries: &[usize]| {
        let digits = entries.iter().rev().map(|c| format!("{c:04x}"));
        digits.collect::<Vec<_>>().concat()
    };
    entries
        .chunks(CODES)
        .map(|entries| numeral(&digits(entries)))
        .collect()
}

/// References, in numerals.
pub(super) fn evidence_list(out: &mut String, name: &str, codes: &[usize]) {
    let words = packed(codes).join(",\n  ");
    ok(writeln!(
        out,
        "def {name} : List Evidence := unpackEvidence [\n  {words}]"
    ));
}

/// A list, in several definitions if it has many items.
pub(super) fn long_list(out: &mut String, name: &str, kind: &str, items: &[String]) {
    if items.len() <= ITEMS {
        return list(out, name, kind, items);
    }
    let mut parts = Vec::new();
    for (k, items) in items.chunks(ITEMS).enumerate() {
        let part = format!("{name}{k}");
        list(out, &part, kind, items);
        parts.push(part);
    }
    let brackets = parts.len() - 2;
    let end = some(parts.pop());
    let parts = format!("{} ++ {end}{}", parts.join(" ++ ("), ")".repeat(brackets));
    wrapped(out, &format!("def {name} : List {kind} := {parts}"));
}

/// A balanced tree over tables with their sizes.
fn tree(tables: &[(usize, String)]) -> String {
    if let [(_, table)] = tables {
        return table.clone();
    }
    let (low, high) = tables.split_at(tables.len().div_ceil(2));
    let size: usize = low.iter().map(|t| t.0).sum();
    format!("(.node {size} {} {})", tree(low), tree(high))
}

/// All chunks of a program or of a circuit. Each page is one numeral with 16
/// hexadecimal digits for each word. The first word of the first chunk has the
/// lowest ones.
pub(super) fn table(out: &mut String, chunks: &[[u64; CHUNK]]) {
    let mut pages = Vec::new();
    for (k, page) in chunks.chunks(PAGE).enumerate() {
        let digits = page.iter().flatten().rev().map(|w| format!("{w:016x}"));
        let digits = digits.collect::<Vec<_>>().concat();
        let size = page.len();
        ok(writeln!(
            out,
            "def page{k} : Table := .page {size}\n  ({})",
            numeral(&digits)
        ));
        pages.push((size, format!("page{k}")));
    }
    wrapped(out, &format!("def chunks : Table := {}", tree(&pages)));
}

/// Everything in a circuit: base folds, extension folds, digit rows, equality
/// rows, dots, seventh powers, gates, constants, transcript blocks and chain
/// permutations.
pub(super) type Counts = [usize; 10];

fn counts(c: &Circuit) -> Counts {
    [
        c.folds[0].len(),
        c.folds[1].len(),
        c.digits.len(),
        c.equality.len(),
        c.dots.len(),
        c.sboxes.len(),
        c.gates.len(),
        c.constant_count(),
        c.blocks.len(),
        c.chain.len(),
    ]
}

/// The module with all chunks of a program.
fn data(name: &str, f: &Finished) -> String {
    let mut out = format!(
        "-- Generated by lean_export_in_sync. Do not edit.\nimport Rvm.FullProgram\n\n\
         namespace Rvm.Compiled.{name}\nopen Reflect\n\n"
    );
    numbers(&mut out, "digest", f.program_digest().map(Fp::as_u64));
    fixed_cells(&mut out, f);
    let words: Vec<_> = f.chunks.iter().map(|c| c.map(Fp::as_u64)).collect();
    table(&mut out, &words);
    out += "def program : FullProgram := ⟨digest, fixed, publicCells, chunks⟩\n\n";
    ok(writeln!(out, "end Rvm.Compiled.{name}"));
    out
}

/// The module with the certificates of a program, which `body` writes.
fn certificates(name: &str, body: impl FnOnce(&mut String)) -> String {
    let mut out = format!(
        "-- Generated by lean_export_in_sync. Do not edit.\nimport Rvm.Reflect.Evidence\n\n\
         noncomputable section\n\nnamespace Rvm.Compiled.{name}\nopen Reflect\n"
    );
    body(&mut out);
    ok(writeln!(out, "\nend Rvm.Compiled.{name}"));
    out
}

/// The program behind a pinned key and the certificates of its verifiers.
///
/// `production` is the machine whose key is pinned and `big` the same circuit
/// with its parts.
pub(super) fn program<M: Air + PartialEq + core::fmt::Debug>(
    name: &str,
    (production, key): (&Machine<M>, &Key<M>),
    big: &Compiled,
    expected: Counts,
) -> [String; 2] {
    let f = production.finished();
    assert_eq!(&production.key(Policy::AGG_BRIDGE_N22), key);
    assert_eq!(f.program_digest(), key.program);
    assert_eq!(f.chunks, big.finished.chunks);
    assert_eq!(f.layout, big.finished.layout);
    assert_eq!(counts(&f.circuit), expected, "{name}");
    let certificates = certificates(name, |out| {
        let names = Names::new(&big.finished);
        let child = Child::key([Fp::ZERO; 4]);
        let p = ok(child.policy.schedule());
        for (k, verifier) in big.verifiers.iter().enumerate() {
            ok(writeln!(out, "\nnamespace Child{k}"));
            certificate(out, &names, verifier, &child, &p);
            ok(writeln!(out, "end Child{k}"));
        }
        let list: Vec<String> = (0..big.verifiers.len())
            .map(|k| format!("Child{k}.certificate"))
            .collect();
        let list = list.join(", ");
        wrapped(
            out,
            &format!("\ndef certificates : List Certificate := [{list}]"),
        );
    });
    [data(name, f), certificates]
}

/// References of `shrink` after its verifier, for a proof with a policy
/// `AGG_*`: 64 squarings and a comparison for each of eight cells, the
/// compression with its constant, its four coins and its eight inputs, and the
/// packed key, its two comparisons and the five other public words.
const WRAPPER: usize = 8 * 65 + (1 + 4 + 8) + (1 + 2 + 5);

/// The program that verifies a proof for `key`, and its certificate.
///
/// `pinned` is its digest and `expected` what it has before the padding.
pub(super) fn shrink_program<M: Air>(
    name: &str,
    key: &Key<M>,
    pinned: Digest,
    expected: Counts,
) -> [String; 2] {
    let statement = public(ZkVmId::LeanVm, 0);
    let (_, mut circuit) = ok(shrink(key, statement, &mut ProofReader::blank()));
    assert_eq!(counts(&circuit), expected, "{name}");
    let mut events = core::mem::take(&mut circuit.events);
    let wrapper = events.split_off(events.len() - WRAPPER);
    let verifier = Verifier {
        events,
        start: [0; 3],
    };
    // The compression is the last fold before the padding.
    let compress = circuit.folds[1].len() - 1;

    let f = ok(complete(Policy::SHRINK_N20, circuit));
    assert_eq!(f.program_digest(), pinned);
    assert_eq!(f.layout, Layout::SHRINK_N20);
    assert_eq!(f.chunks.len(), 2793);
    let certificates = certificates(name, |out| {
        let names = Names::new(&f);
        *out += "\nnamespace Inner\n";
        certificate(out, &names, &verifier, key, &ok(key.policy.schedule()));
        *out += "end Inner\n\n";
        evidence(out, &names, "wrapper", &wrapper);
        ok(writeln!(
            out,
            "def certificate : ShrinkCertificate := ⟨Inner.certificate, {compress}, wrapper⟩"
        ));
    });
    [data(name, &f), certificates]
}
