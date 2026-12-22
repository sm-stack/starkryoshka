//! Host-side assignment, hint expansion, transposed wiring and export.
use super::{
    Counts, Invalid, LOG, Program, Result, SIZE, WIDTH,
    engine::{Engine, Layout, Mode, Op, Plan, Projection, Reader, W, eq_table},
    pcs::Hints,
};
use core::cell::Cell;
use starkryoshka_field::{Ef, Fp};
use starkryoshka_merkle::quaternary::{leaf, node};
use starkryoshka_transcript::poseidon2::decode;
use starkryoshka_whir::WrapMode;
use std::collections::BTreeMap;

/// Exported affine map with the permutation interiors factored out.
pub struct Wiring {
    /// Sparse `(row, column, slot, coefficient)` entries.
    pub entries: Vec<(usize, usize, usize, Fp)>,
    /// Full-tile base slot of every permutation.
    pub perms: Vec<usize>,
}

/// Linear circuit and assigned witness. Only the witness is committed.
/// The verifier reproduces the wiring and the gate order.
#[derive(Default)]
pub struct Trace {
    pub(super) ops: Vec<Op>,
    pub(super) rows: Vec<(u32, [u32; WIDTH])>,
    pub(super) perms: Vec<(u32, [u32; 16])>,
    /// Single committed table.
    pub witness: Vec<Fp>,
    /// Fixed dimensions.
    pub counts: Counts,
}

fn digest(w: &[W; 4]) -> [Fp; 4] {
    w.map(|x| x.v.0[0])
}

/// Expand a canonical multiproof into one path per draw and the cap hints.
pub(super) fn expand(
    r: &mut Reader,
    id: u8,
    k: usize,
    levels: usize,
    draws: &[u64],
    root: [W; 4],
) -> Result<Hints> {
    let width = 1 << k;
    let mut indices = draws.to_vec();
    indices.sort_unstable();
    indices.dedup();
    let mut payloads = BTreeMap::new();
    let mut queue = Vec::new();
    for &i in &indices {
        let (values, d) = if id == 0 {
            let v = (0..width)
                .map(|_| Fp::from_be_bytes(&r.take()?).ok_or(Invalid))
                .collect::<Result<Vec<_>>>()?;
            let d = leaf(id, i, &v).map_err(|_| Invalid)?;
            (v, d)
        } else {
            let v = (0..width)
                .map(|_| Ef::from_be_bytes(&r.take()?).ok_or(Invalid))
                .collect::<Result<Vec<_>>>()?;
            let d = leaf(id, i, &v).map_err(|_| Invalid)?;
            (v.iter().flat_map(|x| x.0).collect(), d)
        };
        payloads.insert(i, values);
        queue.push((i, d));
    }
    let mut children: Vec<BTreeMap<u64, [[Fp; 4]; 4]>> = vec![BTreeMap::new(); levels];
    for depth in (0..levels).rev() {
        let mut next = Vec::new();
        let mut read = 0;
        while read < queue.len() {
            let parent = queue[read].0 / 4;
            let mut group = [[Fp::ZERO; 4]; 4];
            for (j, g) in (4 * parent..).zip(&mut group) {
                if read < queue.len() && queue[read].0 == j {
                    *g = queue[read].1;
                    read += 1;
                } else {
                    *g = decode(&r.take()?).ok_or(Invalid)?;
                }
            }
            let depth32 = u32::try_from(depth).map_err(|_| Invalid)?;
            next.push((parent, node(id, depth32, group)));
            children[depth].insert(parent, group);
        }
        queue = next;
    }
    if queue.first().map(|x| x.1) != Some(digest(&root)) {
        return Err(Invalid);
    }
    let mut out = Hints::default();
    for &x in draws {
        out.leaves.push(payloads.get(&x).cloned().ok_or(Invalid)?);
        let mut path = Vec::new();
        for level in 0..levels - 2 {
            let depth = levels - 1 - level;
            let pos = (x >> (2 * level) & 3) as usize;
            let ch = children[depth]
                .get(&(x >> (2 * level + 2)))
                .ok_or(Invalid)?;
            let pair = if pos < 2 {
                [ch[2], ch[3]]
            } else {
                [ch[0], ch[1]]
            };
            path.push([ch[pos ^ 1], pair[0], pair[1]]);
        }
        out.siblings.push(path);
    }
    let top = children[0].get(&0).ok_or(Invalid)?;
    out.upper = *top;
    for m in 0..4 {
        if let Some(g) = children[1].get(&(m as u64)) {
            out.active[m] = true;
            out.cap[4 * m..4 * m + 4].copy_from_slice(g);
        }
    }
    Ok(out)
}

impl Trace {
    /// Slot of the first full-round S-box of every permutation, in order.
    pub fn permutations(&self) -> impl Iterator<Item = usize> + '_ {
        self.perms.iter().map(|&(f, _)| f as usize)
    }
    fn values(&self) -> Result<Vec<Fp>> {
        if self.witness.len() != SIZE || self.witness[0] != Fp::ONE {
            return Err(Invalid);
        }
        let mut values: Vec<Fp> = Vec::with_capacity(self.ops.len());
        for op in &self.ops {
            values.push(match *op {
                Op::Input(i) => self.witness[i as usize],
                Op::Zero => Fp::ZERO,
                Op::Linear(a, b, f) => values[a as usize] + values[b as usize] * f,
                Op::Virtual(a, _) => values[a as usize],
            });
        }
        Ok(values)
    }
    /// Evaluate every virtual row from the committed cells.
    /// # Errors
    /// Rejects any failed assertion, product, bit or S-box.
    pub fn columns(&self) -> Result<[Vec<Ef>; WIDTH]> {
        let values = self.values()?;
        let mut cols = core::array::from_fn(|_| vec![Ef::ZERO; SIZE]);
        for &(i, row) in &self.rows {
            let [x, a, b, y] = row.map(|j| values[j as usize]);
            let x2 = x.square();
            if x2.square() * x2 * x + a * b != y {
                return Err(Invalid);
            }
            for (dst, v) in cols.iter_mut().zip([x, a, b, y]) {
                dst[i as usize] = Ef::from_base(v);
            }
        }
        Ok(cols)
    }
    /// Index of the first unsatisfied row, for diagnostics.
    #[must_use]
    pub fn first_failure(&self) -> Option<usize> {
        let values = self.values().ok()?;
        self.rows.iter().position(|&(_, row)| {
            let [x, a, b, y] = row.map(|j| values[j as usize]);
            let x2 = x.square();
            x2.square() * x2 * x + a * b != y
        })
    }
    /// Transpose the fixed wiring against a random combination of terminals.
    /// # Errors
    /// Rejects wrong row dimension.
    pub fn weights(&self, point: &[Ef], mix: [Ef; WIDTH]) -> Result<Vec<Ef>> {
        if point.len() != LOG as usize {
            return Err(Invalid);
        }
        let (rlo, rhi) = (eq_table(&point[..9]), eq_table(&point[9..]));
        let mut adj = vec![Ef::ZERO; self.ops.len()];
        for &(i, row) in &self.rows {
            let i = i as usize;
            let e = rlo[i % 512] * rhi[i / 512];
            for (&idx, m) in row.iter().zip(mix) {
                adj[idx as usize] += m * e;
            }
        }
        let mut weights = vec![Ef::ZERO; SIZE];
        for (i, op) in self.ops.iter().enumerate().rev() {
            let x = adj[i];
            if x == Ef::ZERO {
                continue;
            }
            match *op {
                Op::Input(j) => weights[j as usize] += x,
                Op::Linear(a, b, f) => {
                    adj[a as usize] += x;
                    adj[b as usize] += x * f;
                }
                Op::Virtual(a, _) => adj[a as usize] += x,
                Op::Zero => {}
            }
        }
        Ok(weights)
    }
}

impl Program {
    fn validate(self) -> Result<()> {
        let p = self.params;
        p.validate().map_err(|_| Invalid)?;
        if p.log_degree != 16
            || p.folding_factors.len() != 2
            || p.domain_shrink != [1, 1]
            || p.batch_size != 1
            || p.frontier_depth != 0
            || p.grinding_bits_queries
                .iter()
                .any(|&w| !(1..=32).contains(&w))
        {
            return Err(Invalid);
        }
        let n = p.log_degree + u32::from(self.private());
        for (i, &k) in p.folding_factors.iter().enumerate() {
            let height = n + p.log_inv_rate - u32::from(i == 1) - u32::from(k);
            if !height.is_multiple_of(2) || height < 6 {
                return Err(Invalid);
            }
        }
        Ok(())
    }
    fn queries(self) -> [usize; 2] {
        [0, 1].map(|i| usize::from(self.params.num_queries[i]))
    }
    fn run(self, e: &Engine, bytes: Option<&[u8]>) -> Result<()> {
        self.validate()?;
        let mut r = Reader { bytes };
        let root = r.digest(e)?;
        let o = self.inner(e, &mut r, root)?;
        self.pcs(e, &mut r, root, &o)?;
        if e.failed.get() || e.layout.borrow().overflow {
            return Err(Invalid);
        }
        Ok(())
    }
    fn plan(self) -> Result<Plan> {
        let e = Engine::new(
            Mode::Dry,
            Layout::new(self.queries(), None),
            None,
            self.public,
        );
        self.run(&e, None)?;
        e.layout.borrow().plan()
    }
    fn engine(self, mode: Mode, proj: Option<Projection<'_>>) -> Result<Engine<'_>> {
        let plan = self.plan()?;
        Ok(Engine::new(
            mode,
            Layout::new(self.queries(), Some(plan)),
            proj,
            self.public,
        ))
    }
    /// Fixed dimensions of the program.
    /// # Errors
    /// Rejects unsupported schedules and layouts beyond `2^17` slots.
    pub fn counts(self) -> Result<Counts> {
        let plan = self.plan()?;
        let e = self.engine(Mode::Dry, None)?;
        self.run(&e, None)?;
        let mut c = e.counts();
        c.cells += 1;
        c.blocks = plan.blocks();
        Ok(c)
    }
    /// Assign a compact Stage A proof to the fixed circuit.
    /// # Errors
    /// Rejects malformed encoding or layout overflow. Call `columns` to check identities.
    pub fn trace(self, proof: &[u8]) -> Result<Trace> {
        let e = self.engine(Mode::Trace, None)?;
        self.run(&e, Some(proof))?;
        let mut c = e.counts();
        c.cells += 1;
        c.blocks = self.plan()?.blocks();
        let mut trace = e.trace.into_inner();
        let mut used = vec![false; SIZE];
        used[0] = true;
        for op in &trace.ops[1..] {
            if let Op::Input(i) = op
                && core::mem::replace(&mut used[*i as usize], true)
            {
                return Err(Invalid);
            }
        }
        used.fill(false);
        for &(i, _) in &trace.rows {
            if core::mem::replace(&mut used[i as usize], true) {
                return Err(Invalid);
            }
        }
        trace.counts = c;
        Ok(trace)
    }
    /// Evaluate the batched wiring on the WHIR terminal tensor.
    /// # Errors
    /// Rejects wrong dimensions or invalid schedules.
    pub fn project(self, point: &[Ef], mix: [Ef; WIDTH], coins: &[Ef], poly: &[Ef]) -> Result<Ef> {
        if point.len() != LOG as usize || coins.len() != 9 || poly.len() > SIZE >> 9 {
            return Err(Invalid);
        }
        let proj = Projection {
            low: eq_table(coins),
            poly,
            rlo: eq_table(&point[..9]),
            rhi: eq_table(&point[9..]),
            mix,
            sum: Cell::new(Ef::ZERO),
        };
        let e = self.engine(Mode::Project, Some(proj))?;
        self.run(&e, None)?;
        Ok(e.proj.as_ref().ok_or(Invalid)?.sum.get())
    }
    /// Export the fixed affine map outside the permutation interiors.
    ///
    /// Returns sparse `(row, column, slot, coefficient)` entries and the
    /// full-tile base of every permutation. S-box rows are omitted. Virtual
    /// row `SIZE + f + m` carries input lane `m` of the permutation at `f`
    /// and virtual slot `SIZE + f + 112 + m` its output lane `m`.
    /// # Errors
    /// Rejects invalid schedules.
    pub fn wiring(self) -> Result<Wiring> {
        let e = self.engine(Mode::Trace, None)?;
        self.run(&e, None)?;
        let trace = e.trace.into_inner();
        let mut sbox = vec![false; SIZE];
        for &(f, _) in &trace.perms {
            let f = f as usize;
            let p = f / 512 * 512 + 384 + (f % 512) / 128 * 32;
            for i in (f..f + 128).chain(p..p + 22) {
                sbox[i] = true;
            }
        }
        let resolve = |row: usize, col: usize, j: u32, out: &mut Vec<(usize, usize, usize, Fp)>| {
            let mut pending = BTreeMap::from([(j, Fp::ONE)]);
            while let Some((id, c)) = pending.pop_last() {
                if c == Fp::ZERO {
                    continue;
                }
                match trace.ops[id as usize] {
                    Op::Zero => {}
                    Op::Input(x) | Op::Virtual(_, x) => out.push((row, col, x as usize, c)),
                    Op::Linear(a, b, k) => {
                        *pending.entry(a).or_default() += c;
                        *pending.entry(b).or_default() += c * k;
                    }
                }
            }
        };
        let mut entries = Vec::new();
        for &(i, row) in &trace.rows {
            if sbox[i as usize] {
                continue;
            }
            for (col, j) in row.into_iter().enumerate() {
                resolve(i as usize, col, j, &mut entries);
            }
        }
        for &(f, inputs) in &trace.perms {
            for (m, j) in inputs.into_iter().enumerate() {
                resolve(SIZE + f as usize + m, 0, j, &mut entries);
            }
        }
        let perms = trace.perms.iter().map(|&(f, _)| f as usize).collect();
        Ok(Wiring { entries, perms })
    }
    /// Whether the Stage A schedule is private.
    #[must_use]
    pub fn private(self) -> bool {
        self.params.wrap_mode == WrapMode::Zk
    }
}
