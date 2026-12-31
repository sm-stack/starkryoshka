//! Incremental n25 replay for negative tests. Only leaf payloads change,
//! so neither Fiat-Shamir challenges nor authentication siblings change.
//! Rebuild the entire main table (including all paths and range counts).
//! Cache unchanged lifts and local fractions, applying their prefix-sum
//! corrections to *every* intervening row of both late tables.
use super::*;
use alloc::collections::BTreeSet;
use starkryoshka_leanvm_verifier::witness::{Input, Wire, Word, lift};

pub(in crate::leanvm) struct Replay {
    base: Base,
    one: Columns,
    two: Columns,
    arithmetic: Arithmetic,
    words: Vec<Word>,
    q: [Ef; QUOTIENT],
}

fn evaluate(wires: &[Wire], words: &[Word]) -> lift::Lift {
    let mut products = Vec::new();
    let mut linear = Vec::new();
    for wire in wires {
        if let Some(right) = wire.right {
            products.push((words[wire.left], words[right]));
        } else {
            linear.push(words[wire.left]);
        }
    }
    lift::evaluate(&products, &linear)
}

impl Replay {
    pub(in crate::leanvm) fn new(exec: &Execution, rel: &Relation) -> Result<Self> {
        let Compiled { base, rows: n, .. } = exec.compile()?;
        let (one, arithmetic) = exec.first_trace(&base, n, &rel.point)?;
        let two = Execution::second_with(&base, n, &rel.point, &one, &rel.bus)?;
        let words = exec.w.cells.iter().map(|c| c.word).collect();
        let q = exec.quotient(&rel.point.early)?;
        Ok(Self {
            base,
            one,
            two,
            arithmetic,
            words,
            q,
        })
    }

    // Nodes are topologically ordered. Replace all 443 weighted quotient
    // coefficients for each affected node, even if its binary output cancels.
    fn relift(&mut self, exec: &mut Execution) -> BTreeSet<usize> {
        let mut dirty = vec![false; self.words.len()];
        let mut words: Vec<_> = exec.w.cells.iter().map(|c| c.word).collect();
        for (id, (old, new)) in self.words.iter().zip(&words).enumerate() {
            if old != new {
                assert_eq!(exec.w.cells[id].input, Some(Input::Leaf));
                dirty[id] = true;
            }
        }
        let changed =
            |wire: &Wire, dirty: &[bool]| dirty[wire.left] || wire.right.is_some_and(|i| dirty[i]);
        exec.assert_quotient_alignment();
        for (group, cached) in exec
            .w
            .wires
            .chunk_by(|a, b| a.output == b.output)
            .zip(&mut exec.w.quotients)
        {
            if !group.iter().any(|w| changed(w, &dirty)) {
                continue;
            }
            let id = group[0].output;
            dirty[id] = true;
            let before = evaluate(group, &self.words);
            let after = evaluate(group, &words);
            *cached = after.quotient;
            let c = &mut exec.w.cells[id];
            assert_eq!(before.output, c.word);
            c.word = after.output;
            words[id] = c.word;
            c.carries = Some(after.carries[..64 * c.width].into());
            let weight = self.arithmetic.powers[id];
            for ((q, a), b) in self.q.iter_mut().zip(before.quotient).zip(after.quotient) {
                *q += weight * field(b - a);
            }
        }
        self.words = words;
        let mut rows = BTreeSet::new();
        let mut at = 0;
        for (i, cell) in exec.w.cells.iter().enumerate() {
            let len = if cell.carries.is_some() {
                (64 * cell.width).div_ceil(24)
            } else {
                cell.width
            };
            if dirty[i] {
                rows.extend(at..at + len);
            }
            at += len;
        }
        for group in exec.w.wires.chunks(4) {
            if group.iter().any(|w| changed(w, &dirty)) {
                rows.insert(at);
            }
            at += 1;
        }
        for group in exec.w.checks.chunks(4) {
            if group.iter().any(|&(x, y)| dirty[x] || dirty[y]) {
                rows.insert(at);
            }
            at += 1;
        }
        rows
    }

    #[expect(
        clippy::too_many_lines,
        reason = "Replay checks both dependent bus prefixes and the reference trace in the same order"
    )]
    pub(in crate::leanvm) fn scan(
        &mut self,
        exec: &mut Execution,
        rel: &mut Relation,
        cross_check: bool,
    ) -> Result<[usize; 3]> {
        let mut rows = self.relift(exec);
        let old = &rel.point;
        let early = Early {
            bus: Lookup::new(&mut Native, old.early.bus.powers[1], old.early.bus.gamma),
            rho: old.early.rho,
        };
        let point = Point::new(&mut Native, early, [old.z, old.w], &self.q);
        assert_ne!(point.quotient, old.quotient);
        let mut delta = [Ef::ZERO, old.quotient - point.quotient, Ef::ZERO];
        rel.point = point;
        let Compiled {
            base: [fixed, main],
            rows: n,
            ..
        } = exec.compile()?;
        assert!(fixed == self.base[0], "mutation changed fixed wiring");
        drop(fixed);
        for (i, (prev, next)) in self.base[1].chunks(256).zip(main.chunks(256)).enumerate() {
            if prev != next {
                for (j, (a, b)) in prev.iter().zip(next).enumerate() {
                    if a != b {
                        rows.insert((256 * i + j) % HEIGHT);
                    }
                }
            }
        }
        self.base[1] = main;
        let acc = &mut self.arithmetic;
        let mut start = 1;
        for &r in &rows {
            let f = row(&self.base[0], r);
            let m = row(&self.base[1], r);
            let step = |t: &[Fp], col| load(t, r + 1, col) - load(t, r, col);
            let prior = [step(&self.one, 0), step(&self.one, 3), step(&self.two, 0)];
            acc.rho = load(&self.one, r, 6);
            acc.sum = Ef::ZERO;
            acc.arithmetic_row(
                &mut self.one,
                r,
                &self.base[0],
                &self.base[1],
                Arithmetic::contribution(&f, &m, &rel.point),
                &rel.point,
            );
            let bus1 = Arithmetic::first_bus(
                |i, v| store(&mut self.one, r, 15 + 3 * i, v),
                &f,
                &m,
                &rel.point,
            )?;
            if f[END] == Ef::ONE {
                let id =
                    usize::try_from(f[12].0[0].as_u64() - 1).map_err(|_| RvmError::Relation)?;
                let value = acc.values.pop().ok_or(RvmError::Relation)?;
                acc.values[id] = value;
                assert_eq!(acc.powers.pop(), Some(acc.powers[id]));
            }
            let bus2 = second_row(
                |i, v| store(&mut self.two, r, 3 + 3 * i, v),
                r,
                &self.base,
                &rel.point,
                &self.one,
                &rel.bus,
            )?;
            for (i, (col, next)) in [(0, bus1), (3, acc.sum), (0, bus2)].into_iter().enumerate() {
                let table = if i == 2 { &mut self.two } else { &mut self.one };
                for (limb, offset) in delta[i].0.into_iter().enumerate() {
                    if offset != Fp::ZERO {
                        for v in &mut table
                            [slot(HEIGHT, start, col + limb)..=slot(HEIGHT, r, col + limb)]
                        {
                            *v += offset;
                        }
                    }
                }
                delta[i] += next - prior[i];
            }
            start = r + 1;
        }
        assert_eq!(delta, [Ef::ZERO; 3]);
        if cross_check {
            // Compare every coefficient and every cell with a clean build.
            assert_eq!(self.q, exec.quotient(&rel.point.early)?);
            assert!(
                self.one == exec.first_with(&self.base, n, &rel.point)?,
                "late-1 mismatch"
            );
            assert!(
                self.two == Execution::second_with(&self.base, n, &rel.point, &self.one, &rel.bus)?,
                "late-2 mismatch"
            );
        }
        // A constant shift of a running sum cancels in every interior
        // transition. Scan both endpoints and both sides of each change.
        let scan: BTreeSet<_> = rows
            .into_iter()
            .flat_map(|r| [r - 1, r])
            .chain([0, n - 1, HEIGHT - 1])
            .collect();
        let mut failures = [0; 3];
        for r in scan {
            let open = [
                self.base[0].as_ref(),
                self.base[1].as_ref(),
                &self.one,
                &self.two,
            ]
            .map(|t| row(t, r));
            if LeanVm.evaluate(&mut Native, &open, rel) != Ef::ZERO {
                let kind = if open[0][WIRE] == Ef::ONE && open[0][36..40].contains(&Ef::ONE) {
                    0
                } else if open[0][crate::leanvm::ADD] == Ef::ONE {
                    1
                } else {
                    2
                };
                failures[kind] += 1;
            }
        }
        Ok(failures)
    }
}
