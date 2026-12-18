use super::{Counts, Engine, Fp, Invalid, LOG, Program, Result, SIZE, WIDTH, eq};
enum Op {
    Input(usize),
    Zero,
    Linear(usize, usize, Fp),
}
/// Host-side linear circuit and assigned witness. Only the padded witness
/// is committed. Wiring and gate order are reproduced by the verifier.
#[derive(Default)]
pub struct Trace {
    ops: Vec<Op>,
    pub(super) rows: Vec<(usize, [usize; WIDTH])>,
    /// Single committed table.
    pub witness: Vec<Fp>,
    /// Dimensions before padding.
    pub counts: Counts,
}
impl Trace {
    pub(super) fn input(&mut self, index: usize, v: Fp) -> usize {
        let id = self.ops.len();
        self.ops.push(Op::Input(index));
        if id == 0 {
            self.ops.push(Op::Zero);
        }
        if self.witness.is_empty() {
            self.witness.resize(SIZE, Fp::ZERO);
        }
        self.witness[index] = v;
        id
    }
    pub(super) fn linear(&mut self, a: usize, b: usize, f: Fp) -> usize {
        let id = self.ops.len();
        self.ops.push(Op::Linear(a, b, f));
        id
    }
    /// Evaluate every virtual row from the committed cells.
    /// # Errors
    /// Rejects any failed assertion, product, bit or S-box.
    pub fn columns(&self) -> Result<[Vec<Fp>; WIDTH]> {
        if self.witness.len() != SIZE || self.witness[0] != Fp::ONE {
            return Err(Invalid);
        }
        let mut values: Vec<Fp> = Vec::with_capacity(self.ops.len());
        for op in &self.ops {
            values.push(match *op {
                Op::Input(i) => self.witness[i],
                Op::Zero => Fp::ZERO,
                Op::Linear(a, b, f) => values[a] + values[b] * f,
            });
        }
        let mut cols = core::array::from_fn(|_| vec![Fp::ZERO; SIZE]);
        for &(i, row) in &self.rows {
            let [x, a, b, y] = row.map(|j| values[j]);
            if x.square().square() * x + a * b != y {
                return Err(Invalid);
            }
            for (dst, v) in cols.iter_mut().zip([x, a, b, y]) {
                dst[i] = v;
            }
        }
        Ok(cols)
    }
    /// Transpose the fixed wiring against a random combination of terminals.
    /// # Errors
    /// Rejects wrong row dimension.
    pub fn weights(&self, point: &[Fp], mix: [Fp; WIDTH]) -> Result<Vec<Fp>> {
        if point.len() != LOG as usize {
            return Err(Invalid);
        }
        let mut adj = vec![Fp::ZERO; self.ops.len()];
        for &(i, row) in &self.rows {
            let e = eq(i, point);
            for (&idx, m) in row.iter().zip(mix) {
                adj[idx] += m * e;
            }
        }
        let mut weights = vec![Fp::ZERO; SIZE];
        for (i, op) in self.ops.iter().enumerate().rev() {
            let x = adj[i];
            match *op {
                Op::Input(j) => weights[j] += x,
                Op::Linear(a, b, f) => {
                    adj[a] += x;
                    adj[b] += x * f;
                }
                Op::Zero => {}
            }
        }
        Ok(weights)
    }
}
impl Program {
    /// Assign a compact Stage A proof to the fixed circuit.
    /// # Errors
    /// Rejects malformed encoding or layout overflow. Call `columns` to check identities.
    pub fn trace(self, proof: &[u8]) -> Result<Trace> {
        let e = Engine::new(None);
        let counts = self.run(&e, Some(proof))?;
        let mut trace = e.trace.into_inner();
        let mut used = vec![false; SIZE];
        for op in &trace.ops {
            if let Op::Input(i) = op
                && core::mem::replace(&mut used[*i], true)
            {
                return Err(Invalid);
            }
        }
        used.fill(false);
        for &(i, _) in &trace.rows {
            if core::mem::replace(&mut used[i], true) {
                return Err(Invalid);
            }
        }
        trace.counts = counts;
        trace.witness.resize(SIZE, Fp::ZERO);
        Ok(trace)
    }
}

impl Program {
    /// Export the fixed map for the offline tensor compiler. The S-box
    /// interiors are translations of the first tile, emitted only once.
    /// # Errors
    /// Rejects invalid schedules or statements.
    pub fn wiring(self) -> Result<Vec<(usize, usize, usize, Fp)>> {
        use std::collections::BTreeMap;
        let e = Engine::new(None);
        self.run(&e, None)?;
        let trace = e.trace.into_inner();
        let mut entries = Vec::new();
        for (i, row) in trace.rows {
            if i >= 225 * 128 && i % 128 >= 8 {
                continue;
            }
            for (col, j) in row.into_iter().enumerate() {
                let mut pending = BTreeMap::from([(j, Fp::ONE)]);
                while let Some((id, c)) = pending.pop_last() {
                    if c == Fp::ZERO {
                        continue;
                    }
                    match trace.ops[id] {
                        Op::Zero => {}
                        Op::Input(x) => entries.push((i, col, x, c)),
                        Op::Linear(a, b, k) => {
                            *pending.entry(a).or_default() += c;
                            *pending.entry(b).or_default() += c * k;
                        }
                    }
                }
            }
        }
        Ok(entries)
    }
}
