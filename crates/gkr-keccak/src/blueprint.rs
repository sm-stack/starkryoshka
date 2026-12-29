//! Immutable circuit layout and native interpreter.
use crate::{
    Proof,
    edsl::{BuildError, Op},
    reduction::{Reader, check, reduce_blueprint},
};
use alloc::{vec, vec::Vec};
use starkryoshka_leanpcs::{HashSuite, PcsError, shake320, sponge_block};

/// Private words and bits in their respective declaration orders.
#[derive(Default, Clone)]
pub struct Inputs {
    /// Packed words, including four words per digest.
    pub words: Vec<u64>,
    /// One entry per private bit.
    pub bits: Vec<bool>,
}
/// Static circuit with a domain-separated SHAKE256-320 verifying key.
pub struct Blueprint {
    ops: Vec<Op>,
    pub(super) constraints: Vec<Constraint>,
    pub(super) public_count: usize,
    key: [u8; 40],
    // Row-major cell -> native register or literal. Digest lanes are outputs.
    #[cfg(feature = "prover")]
    cells: Vec<Cell>,
}
#[cfg_attr(
    not(feature = "prover"),
    allow(dead_code, reason = "native table values are read only by the prover")
)]
#[derive(Clone, Copy)]
enum Cell {
    Free,
    Literal(u64),
    Wire(usize),
}
pub(super) enum Constraint {
    Copy(usize, usize),
    Xor([usize; 4]),
    ConstPin(usize, u64),
    PublicPin(usize, usize),
    Broadcast(usize),
    Mux(usize),
    Add64(usize),
}
impl Blueprint {
    pub(crate) fn compile(ops: Vec<Op>, count: usize) -> Result<Self, BuildError> {
        use BuildError::Capacity;
        use Constraint as C;
        if count > 2048 || ops.len() > 4096 {
            return Err(Capacity);
        }
        let mut cells = vec![Cell::Free; 2048];
        let mut positions = vec![None; count];
        let mut constraints = Vec::new();

        let hashes = ops.iter().filter(|op| matches!(op, Op::Hash(..))).count();
        let muxes = ops.iter().filter(|op| matches!(op, Op::Select(..))).count();
        let mut add = hashes + muxes.div_ceil(6);
        if add + ops.iter().filter(|op| matches!(op, Op::Add(..))).count() > 64 {
            return Err(Capacity);
        }
        let (mut hash, mut mux, mut start) = (0, 0, 0);
        let mut description = b"binary-circuit/v1".to_vec();
        for op in &ops {
            let mut write = |index: usize, id: usize| {
                cells[index] = Cell::Wire(id);
                if let Some(first) = positions[id] {
                    constraints.push(C::Copy(index, first));
                } else {
                    positions[id] = Some(index);
                }
            };
            // Fixed arity per opcode except length-prefixed hash inputs.
            let fields = match op {
                Op::Private => vec![0],
                Op::Bit => vec![1],
                Op::Public => vec![2],
                Op::Constant(_) => vec![3],
                Op::Hash(mode, input) => {
                    let base = 32 * hash;
                    hash += 1;
                    for (l, &id) in input.iter().enumerate() {
                        write(base + l, id);
                    }
                    for l in 0..4 {
                        write(base + 26 + l, start + l);
                    }
                    for l in input.len()..25 {
                        let value = if l == input.len() {
                            u64::from(mode.suffix())
                        } else {
                            0
                        } ^ if l == 16 { 1 << 63 } else { 0 };
                        cells[base + l] = Cell::Literal(value);
                        constraints.push(C::ConstPin(base + l, value));
                    }
                    let mut fields = vec![4, usize::from(mode.suffix()), input.len()];
                    fields.extend(input);
                    fields
                }
                Op::Select(t, a, b) => {
                    let base = 32 * (hashes + mux / 6) + 4 * (mux % 6);
                    mux += 1;
                    for (i, id) in [*t, *a, *b, start].into_iter().enumerate() {
                        write(base + i, id);
                    }
                    constraints.push(C::Mux(base));
                    vec![5, *t, *a, *b]
                }
                Op::Add(a, b) => {
                    let base = 32 * add;
                    add += 1;
                    for (i, id) in [*a, *b, start, start + 1, start + 2]
                        .into_iter()
                        .enumerate()
                    {
                        write(base + i, id);
                    }
                    constraints.push(C::Add64(base));
                    vec![6, *a, *b]
                }
                Op::Difference(a, b) => vec![7, *a, *b],
                Op::Equal(a, b) => vec![8, *a, *b],
                Op::Xor(a, b, c) => vec![9, *a, *b, *c],
            };
            for field in fields {
                description.extend((field as u64).to_le_bytes());
            }
            if let Op::Constant(v) = op {
                description.extend(v.to_le_bytes());
            }
            start += op.width();
        }
        let public_count = finish_layout(&ops, &mut cells, positions, &mut constraints)?;
        Ok(Self {
            ops,
            #[cfg(feature = "prover")]
            cells,
            constraints,
            public_count,
            key: shake320(&description),
        })
    }
    /// Canonical digest of opcodes, literals, padding modes and register indices.
    #[must_use]
    pub fn verifying_key(&self) -> [u8; 40] {
        self.key
    }
    /// Evaluate the relation against independently supplied public words.
    #[must_use]
    pub fn eval_native(&self, inputs: &Inputs, public: &[u64]) -> bool {
        self.run(inputs, public).is_some()
    }
    fn run(&self, inputs: &Inputs, public: &[u64]) -> Option<Vec<u64>> {
        let mut w = inputs.words.iter().copied();
        let mut bits = inputs.bits.iter().copied();
        let mut p = public.iter().copied();
        let mut v: Vec<u64> = Vec::new();
        for op in &self.ops {
            let result = match *op {
                Op::Private => w.next()?,
                Op::Bit => 0u64.wrapping_sub(u64::from(bits.next()?)),
                Op::Public => p.next()?,
                Op::Constant(value) => value,
                Op::Hash(mode, ref ids) => {
                    let bytes: Vec<_> = ids.iter().flat_map(|&i| v[i].to_le_bytes()).collect();
                    let block = sponge_block(&bytes, mode.suffix());
                    v.extend(
                        block[..32]
                            .as_chunks()
                            .0
                            .iter()
                            .copied()
                            .map(u64::from_le_bytes),
                    );
                    continue;
                }
                Op::Select(t, a, b) => {
                    if v[t] == 0 {
                        v[a]
                    } else {
                        v[b]
                    }
                }
                Op::Xor(a, b, c) => v[a] ^ v[b] ^ v[c],
                Op::Add(a, b) => {
                    let sum = v[a].checked_add(v[b])?;
                    let cin = sum ^ v[a] ^ v[b];
                    v.extend([sum, cin, cin >> 1]);
                    continue;
                }
                Op::Difference(a, b) => v[b].checked_sub(v[a])?,
                Op::Equal(a, b) => {
                    if v[a] != v[b] {
                        return None;
                    }
                    continue;
                }
            };
            v.push(result);
        }
        (w.len() + bits.len() + p.len() == 0).then_some(v)
    }
    /// Verify a proof under this exact key and public input sequence.
    /// # Errors
    /// Rejects malformed proofs, wrong arity and unsatisfied equations.
    pub fn verify<H: HashSuite>(&self, public: &[u64], proof: &Proof<H>) -> Result<(), PcsError> {
        let mut reader = Reader(&proof.stream);
        let claim = reduce_blueprint::<H>(self, public, proof.root, &mut reader)?;
        check(reader.0.is_empty())?;
        starkryoshka_leanpcs::verify(&claim, &proof.opening)
    }
    #[cfg(feature = "prover")]
    pub(crate) fn batch(
        &self,
        inputs: &Inputs,
        public: &[u64],
    ) -> Option<crate::prover::KeccakBatch> {
        let registers = self.run(inputs, public)?;
        let table: Vec<[u64; 32]> = self
            .cells
            .as_chunks()
            .0
            .iter()
            .map(|row: &[Cell; 32]| {
                row.map(|cell| match cell {
                    Cell::Free => 0,
                    Cell::Literal(x) => x,
                    Cell::Wire(i) => registers[i],
                })
            })
            .collect();
        let mut batch = crate::prover::KeccakBatch::trace(
            table
                .iter()
                .map(|row| core::array::from_fn(|i| row[i]))
                .collect(),
        )?;
        for (row, src) in batch.table.iter_mut().zip(table) {
            row[25] = src[25];
            row[30..].copy_from_slice(&src[30..]);
        }
        Some(batch)
    }
    #[cfg(feature = "prover")]
    /// Produce a fresh single-opening proof. Use synthetic inputs only.
    /// # Errors
    /// Rejects inconsistent inputs, entropy failures and failed protocol guards.
    pub fn prove<H: HashSuite>(
        &self,
        inputs: &Inputs,
        public: &[u64],
    ) -> Result<Proof<H>, crate::prover::Error> {
        use crate::prover::Error;
        let batch = self.batch(inputs, public).ok_or(Error::Witness)?;
        let mut seed = [0; 32];
        getrandom::fill(&mut seed).map_err(|_| Error::Entropy)?;
        crate::prover::build_blueprint::<H>(self, public, &batch, seed).map_err(Error::Protocol)
    }
}

// Resolve registers used only in linear constraints after fixing the nonlinear rows.
fn finish_layout(
    ops: &[Op],
    cells: &mut [Cell],
    positions: Vec<Option<usize>>,
    constraints: &mut Vec<Constraint>,
) -> Result<usize, BuildError> {
    use BuildError::Capacity;
    use Constraint as C;
    let mut public_count = 0;
    let mut free = (0..2048)
        .filter(|i| !(26..30).contains(&(i % 32)) && matches!(cells[*i], Cell::Free))
        .collect::<Vec<_>>()
        .into_iter();
    let mut pos = Vec::new();
    for (id, place) in positions.into_iter().enumerate() {
        let index = if let Some(i) = place {
            i
        } else {
            let i = free.next().ok_or(Capacity)?;
            cells[i] = Cell::Wire(id);
            i
        };
        pos.push(index);
    }
    let mut start = 0;
    for op in ops {
        match *op {
            Op::Constant(v) => constraints.push(C::ConstPin(pos[start], v)),
            Op::Bit => constraints.push(C::Broadcast(pos[start])),
            Op::Public => {
                constraints.push(C::PublicPin(pos[start], public_count));
                public_count += 1;
            }
            Op::Equal(a, b) => constraints.push(C::Copy(pos[a], pos[b])),
            Op::Xor(a, b, c) => constraints.push(C::Xor([pos[start], pos[a], pos[b], pos[c]])),
            _ => (),
        }
        start += op.width();
    }
    Ok(public_count)
}
