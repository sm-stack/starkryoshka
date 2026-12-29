//! Build both late tables from one compilation of the base columns.
use super::{Base, Columns, Execution, HEIGHT, Result, RvmError, SIZE, lift, slot};
use crate::leanvm::{
    Air, CANON, CaseA, END, Ef, Fp, NODE, Node, RefCell, Relation, SOURCE, WEIGHT, WIRE, X,
    late_terms, main_terms, parts,
};
use crate::{
    air::Native,
    proof::late::{BaseTables, Early, Lookup, Point, Prover, QUOTIENT},
};
use alloc::{vec, vec::Vec};
use rayon::prelude::*;

#[cfg(all(test, feature = "test-vectors"))]
pub(in crate::leanvm) mod replay;

fn field(value: i32) -> Fp {
    let magnitude = Fp::from_u64(u64::from(value.unsigned_abs()));
    if value < 0 { -magnitude } else { magnitude }
}
fn store(table: &mut [Fp], r: usize, col: usize, v: Ef) {
    for (i, x) in v.0.into_iter().enumerate() {
        table[slot(r, col + i)] = x;
    }
}
fn load(table: &[Fp], r: usize, col: usize) -> Ef {
    Ef(core::array::from_fn(|i| table[slot(r, col + i)]))
}

fn pairs<const N: usize>(mut write: impl FnMut(usize, Ef), terms: [(Ef, Ef); N]) -> Result<Ef> {
    let mut den = terms.map(|(count, value)| if count == Ef::ZERO { Ef::ONE } else { value });
    Ef::batch_inv_in_place(&mut den, &mut [Ef::ZERO; N]).map_err(|_| RvmError::Relation)?;
    let mut sum = Ef::ZERO;
    for i in 0..N / 2 {
        let value = terms[2 * i].0 * den[2 * i] + terms[2 * i + 1].0 * den[2 * i + 1];
        write(i, value);
        sum += value;
    }
    Ok(sum)
}
pub(in crate::leanvm) fn row(table: &[Fp], r: usize) -> [Ef; 84] {
    core::array::from_fn(|i| {
        if i >= 64 && r + 1 == HEIGHT {
            Ef::ZERO
        } else {
            Ef::from_base(table[slot(r + i / 64, i % 64)])
        }
    })
}

struct Arithmetic {
    powers: Vec<Ef>,
    values: Vec<Ef>,
    sum: Ef,
    rho: Ef,
    value: Ef,
    carry: Ef,
}

impl Arithmetic {
    fn new(point: &Point) -> Self {
        Self {
            powers: Vec::new(),
            values: Vec::new(),
            sum: Ef::ZERO - point.quotient,
            rho: Ef::ONE,
            value: Ef::ZERO,
            carry: Ef::ZERO,
        }
    }
    // This expensive part of each row only reads the base tables. The
    // prefix, wire reads and writes below still follow instruction order.
    fn contribution(f: &[Ef; 84], m: &[Ef; 84], point: &Point) -> Option<[Ef; 2]> {
        if f[SOURCE] != Ef::ONE && f[NODE] != Ef::ONE {
            return None;
        }
        let mut native = Native;
        let ctx = RefCell::new(&mut native);
        let x = |v| X(&ctx, v);
        Some(parts(&f.map(x), &m.map(x), x(point.z), x(point.w)).map(|x| x.1))
    }

    fn arithmetic_row(
        &mut self,
        table: &mut [Fp],
        r: usize,
        fixed: &[Fp],
        main: &[Fp],
        contribution: Option<[Ef; 2]>,
        point: &Point,
    ) {
        if fixed[slot(r, WIRE)] == Fp::ONE {
            self.instruction(table, r, &row(fixed, r));
            return;
        }
        if let Some([value, carry]) = contribution {
            store(table, r, 6, self.rho);
            store(table, r, 9, self.value);
            store(table, r, 12, self.carry);
            self.value += value;
            self.carry += carry;
            if fixed[slot(r, END)] == Fp::ONE {
                self.values.push(self.value);
                self.powers.push(self.rho);
                if fixed[slot(r, NODE)] == Fp::ONE {
                    self.sum -= self.rho * (self.value + self.carry + self.carry);
                    self.rho *= point.early.rho;
                }
                self.value = Ef::ZERO;
                self.carry = Ef::ZERO;
            }
        }
        if fixed[slot(r, CANON)] == Fp::ONE {
            let hi = (32..64)
                .rev()
                .fold(Fp::ZERO, |v, i| v * Fp::TWO + main[slot(r, i)]);
            table[slot(r, 60)] = (Fp::from_u64(0xffff_ffff) - hi).inv().unwrap_or_default();
        }
    }

    fn first_bus(
        write: impl FnMut(usize, Ef),
        f: &[Ef; 84],
        m: &[Ef; 84],
        point: &Point,
    ) -> Result<Ef> {
        if f[WIRE] == Ef::ONE {
            return Ok(Ef::ZERO);
        }
        let bus = &point.early.bus;
        let mut native = Native;
        let ctx = RefCell::new(&mut native);
        let x = |v| X(&ctx, v);
        let terms = main_terms(
            &f.map(x),
            &m.map(x),
            x(bus.powers[1]),
            x(bus.powers[192]),
            x(bus.gamma),
        );
        pairs(write, terms.map(|(num, den)| (num.1, den.1)))
    }
    fn instruction(&mut self, late: &mut [Fp], r: usize, f: &[Ef; 84]) {
        for j in 0..4 {
            let at = 3 * j;
            let mut v = [Ef::ONE; 3];
            for k in 0..3 {
                if f[16 + at + k] != Ef::ZERO {
                    let mut address = f[at + k].0[0].as_u64() - 1;
                    let table = if k == 2 {
                        address -= WEIGHT;
                        &self.powers
                    } else {
                        &self.values
                    };
                    v[k] = table[usize::try_from(address).unwrap_or_default()];
                }
                store(late, r, 15 + 3 * (at + k), v[k]);
            }
            if f[32 + j] == Ef::ONE {
                self.sum += v[0] * v[1] * v[2];
            }
        }
    }
}

fn second_row(
    write: impl FnMut(usize, Ef),
    r: usize,
    [fixed, main]: &Base,
    point: &Point,
    first: &[Fp],
    bus: &Lookup,
) -> Result<Ef> {
    if fixed[slot(r, WIRE)] == Fp::ZERO && fixed[slot(r, END)] == Fp::ZERO {
        return Ok(Ef::ZERO);
    }
    let mut native = Native;
    let ctx = RefCell::new(&mut native);
    let x = |v| X(&ctx, v);
    let f = row(fixed, r).map(x);
    let m = row(main, r).map(x);
    let l = row(first, r).map(x);
    let output = parts(&f, &m, x(point.z), x(point.w))[0];
    let node = Node {
        output: output + x(load(first, r, 9)),
        carry: x(Ef::ZERO),
        weight: x(load(first, r, 6)),
    };
    let terms = late_terms(
        &f,
        &l,
        &node,
        x(bus.powers[1]),
        x(bus.powers[192]),
        x(bus.gamma),
    );
    pairs(write, terms.map(|(num, den)| (num.1, den.1)))
}

impl Execution {
    pub(in crate::leanvm) fn first_with(
        &self,
        base: &Base,
        count: usize,
        point: &Point,
    ) -> Result<Columns> {
        Ok(self.first_trace(base, count, point)?.0)
    }
    fn first_trace(
        &self,
        [fixed, main]: &Base,
        count: usize,
        point: &Point,
    ) -> Result<(Columns, Arithmetic)> {
        let mut table = vec![Fp::ZERO; SIZE];
        let mut sum = Ef::ZERO;
        let mut acc = Arithmetic::new(point);
        // Inversions and polynomial evaluations are independent. Keep the dependencies,
        // wire reads and exclusive bus prefix in their original order.
        for start in (0..count).step_by(8192) {
            let batch = (start..count.min(start + 8192))
                .into_par_iter()
                .map(|r| {
                    let mut fractions = [Ef::ZERO; 12];
                    let (f, m) = (row(fixed, r), row(main, r));
                    let step = Arithmetic::first_bus(|i, v| fractions[i] = v, &f, &m, point)?;
                    Ok((fractions, step, Arithmetic::contribution(&f, &m, point)))
                })
                .collect::<Result<Vec<_>>>()?;
            for (r, (fractions, step, contribution)) in (start..).zip(batch) {
                if r > 0 {
                    store(&mut table, r, 3, acc.sum);
                }
                store(&mut table, r, 0, sum);
                sum += step;
                if fixed[slot(r, WIRE)] == Fp::ZERO {
                    for (i, v) in fractions.into_iter().enumerate() {
                        store(&mut table, r, 15 + 3 * i, v);
                    }
                }
                acc.arithmetic_row(&mut table, r, fixed, main, contribution, point);
            }
        }
        if sum != Ef::ZERO || acc.sum != Ef::ZERO || acc.values.len() != self.w.cells.len() {
            return Err(RvmError::Relation);
        }
        Ok((table, acc))
    }
    pub(in crate::leanvm) fn second_with(
        base: &Base,
        count: usize,
        point: &Point,
        first: &[Fp],
        bus: &Lookup,
    ) -> Result<Columns> {
        let mut table = vec![Fp::ZERO; SIZE];
        let mut sum = Ef::ZERO;
        for start in (0..count).step_by(8192) {
            let batch = (start..count.min(start + 8192))
                .into_par_iter()
                .map(|r| {
                    let mut fractions = [Ef::ZERO; 7];
                    let step = second_row(|i, v| fractions[i] = v, r, base, point, first, bus)?;
                    Ok((fractions, step))
                })
                .collect::<Result<Vec<_>>>()?;
            for (r, (fractions, step)) in (start..).zip(batch) {
                store(&mut table, r, 0, sum);
                sum += step;
                for (i, v) in fractions.into_iter().enumerate() {
                    store(&mut table, r, 3 + 3 * i, v);
                }
            }
        }
        if sum != Ef::ZERO {
            return Err(RvmError::Relation);
        }
        Ok(table)
    }
    /// Evaluate the actual AIR at every committed row, including both
    /// lookup endpoints, before spending time on polynomial commitments.
    ///
    /// # Errors
    /// Returns an error if the witness or its arithmetic lift is invalid.
    pub fn check(&self, relation: &Relation) -> Result<Option<usize>> {
        let (base, count) = self.compile()?;
        let one = self.first_with(&base, count, &relation.point)?;
        let two = Self::second_with(&base, count, &relation.point, &one, &relation.bus)?;
        for r in 0..HEIGHT {
            let open = [base[0].as_ref(), base[1].as_ref(), &one, &two].map(|t| row(t, r));
            if CaseA.evaluate(&mut Native, &open, relation) != Ef::ZERO {
                return Ok(Some(r));
            }
        }
        Ok(None)
    }
}

impl Prover for Execution {
    fn base(&self) -> Result<BaseTables> {
        let (columns, rows) = self.compile()?;
        Ok(BaseTables { columns, rows })
    }
    fn quotient(&self, early: &Early) -> Result<[Ef; QUOTIENT]> {
        // Fix the weight of each node before distributing independent lifts.
        let mut power = Ef::ONE;
        let cells = &self.w.cells;
        let groups: Vec<_> = self
            .w
            .wires
            .chunk_by(|x, y| x.output == y.output)
            .map(|group| {
                let weight = power;
                power *= early.rho;
                (group, weight)
            })
            .collect();
        let zero = || [Ef::ZERO; QUOTIENT];
        groups
            .into_par_iter()
            .with_min_len(256)
            .try_fold(zero, |mut out, (group, power)| {
                let mut products = Vec::new();
                let mut linear = Vec::new();
                for wire in group {
                    let v = cells[wire.left].word;
                    if let Some(right) = wire.right {
                        products.push((v, cells[right].word));
                    } else {
                        linear.push(v);
                    }
                }
                let lifted = lift::evaluate(&products, &linear);
                if lifted.output != cells[group[0].output].word {
                    return Err(RvmError::Relation);
                }
                for (dest, c) in out.iter_mut().zip(lifted.quotient) {
                    *dest += power * field(c);
                }
                Ok(out)
            })
            .try_reduce(zero, |mut a, b| {
                for (x, y) in a.iter_mut().zip(b) {
                    *x += y;
                }
                Ok(a)
            })
    }
    fn first(&self, base: &BaseTables, point: &Point) -> Result<Columns> {
        self.first_with(&base.columns, base.rows, point)
    }
    fn second(
        &self,
        base: &BaseTables,
        point: &Point,
        first: &[Fp],
        bus: &Lookup,
    ) -> Result<Columns> {
        Self::second_with(&base.columns, base.rows, point, first, bus)
    }
}
