//! Compile the fixed leanVM schedule to fixed and main columns. The
//! compiler makes routing decisions from source indices, never values.
use super::{
    ADD, ADVANCE, BITS, CANON, END, FIRST, FIXED, Fp, NODE, P2, PACK, RANGE, SOURCE, START, WEIGHT,
    WIRE, WORK,
};
use crate::{
    proof::{Result, RvmError},
    witness::permutation,
};
use alloc::{vec, vec::Vec};
use starkryoshka_leanvm_verifier::{
    AggregateClaims, AggregateProof,
    aggregate::statement_digest,
    witness::{self, Input, Witness, lift},
};
use starkryoshka_transcript::poseidon2::Digest;
pub(crate) mod hashes;
pub(crate) mod prover;

pub(super) const HEIGHT: usize = 1 << (super::N25.log_degree - 6);

type Columns = Vec<Fp>;
pub(crate) type Base = [alloc::sync::Arc<Columns>; 2];

/// Index in the first lookup bus. Zero is reserved for the carry range.
/// The address is the emitting row and slot plus one.
#[derive(Copy, Clone)]
pub(crate) struct Port {
    address: usize,
    pub(crate) value: Fp,
}
type Bytes = [Port; 8];
pub(crate) type Hash = [Port; 4];
impl Port {
    const ZERO: Self = Self {
        address: 0,
        value: Fp::ZERO,
    };
    fn byte(self) -> u8 {
        self.value.as_u64().to_le_bytes()[0]
    }
}

pub(crate) struct Builder {
    height: usize,
    fixed: Columns,
    main: Columns,
    next: usize,
    pub(crate) zero: Port,
    counts: Vec<usize>,
}
fn fp(x: usize) -> Fp {
    Fp::from_u64(x as u64)
}
fn slot(height: usize, row: usize, col: usize) -> usize {
    col * height + row
}
fn bit(x: u64, i: usize) -> Fp {
    Fp::from_u64((x >> i) & 1)
}
impl Builder {
    pub(crate) fn new(height: usize) -> Self {
        Self {
            height,
            fixed: vec![Fp::ZERO; 64 * height],
            main: vec![Fp::ZERO; 64 * height],
            next: 0,
            zero: Port::ZERO,
            counts: vec![0; lift::RANGE],
        }
    }
    pub(crate) fn row(&mut self, op: usize) -> usize {
        let row = self.next;
        assert!(row < self.height);
        self.next += 1;
        self.flag(row, op);
        row
    }
    pub(crate) fn flag(&mut self, row: usize, col: usize) {
        self.fixed[slot(self.height, row, col)] = Fp::ONE;
    }
    fn bits(&mut self, row: usize, col: usize, value: u8) {
        for i in 0..8 {
            self.main[slot(self.height, row, col + i)] = bit(u64::from(value), i);
        }
    }
    fn write(&mut self, row: usize, col: usize, value: Fp) -> Port {
        let address = 16 * row + col + 1;
        self.fixed[slot(self.height, row, col)] = fp(address);
        Port { address, value }
    }
    fn read(&mut self, row: usize, col: usize, p: Port) {
        let src = p.address - 1;
        self.fixed[slot(self.height, src / 16, 16 + src % 16)] -= Fp::ONE;
        self.fixed[slot(self.height, row, col)] = fp(p.address);
        self.flag(row, 16 + col);
    }
    pub(crate) fn get(&mut self, row: usize, col: usize, p: Port) {
        self.read(row, col, p);
        self.main[slot(self.height, row, col)] = p.value;
    }
    fn put(&mut self, row: usize, col: usize, v: Fp) -> Port {
        self.main[slot(self.height, row, col)] = v;
        self.write(row, col, v)
    }
    fn take_byte(&mut self, row: usize, col: usize, p: Port) {
        self.read(row, col, p);
        self.bits(row, 8 * col, p.byte());
    }
    fn give_byte(&mut self, row: usize, col: usize, x: u8) -> Port {
        self.bits(row, 8 * col, x);
        self.write(row, col, Fp::from_u64(u64::from(x)))
    }
    pub(crate) fn constants<const N: usize>(&mut self, values: [Fp; N]) -> [Port; N] {
        let mut row = 0;
        core::array::from_fn(|i| {
            if i % 8 == 0 {
                row = self.row(FIXED);
            }
            self.fixed[slot(self.height, row, 32 + i % 8)] = values[i];
            self.put(row, i % 8, values[i])
        })
    }
    pub(crate) fn constant(&mut self, x: u64) -> Port {
        self.constants([Fp::from_u64(x)])[0]
    }
    pub(crate) fn literal<const N: usize>(&mut self, x: [u8; N]) -> [Port; N] {
        self.constants(x.map(|b| fp(usize::from(b))))
    }
    fn private(&mut self, bytes: &[u8]) -> Vec<Port> {
        let mut out = Vec::new();
        for group in bytes.chunks(8) {
            let r = self.row(BITS);
            for (i, &b) in group.iter().enumerate() {
                out.push(self.give_byte(r, i, b));
            }
        }
        out
    }
    pub(crate) fn same(&mut self, x: &[Port], y: &[Port]) {
        assert_eq!(x.len(), y.len());
        for (left, right) in x.chunks(4).zip(y.chunks(4)) {
            let r = self.row(ADD);
            for (i, (&a, &b)) in left.iter().zip(right).enumerate() {
                self.get(r, i, a);
                self.get(r, i + 4, self.zero);
                self.get(r, i + 8, b);
            }
        }
    }
    pub(crate) fn sources(&mut self, w: &Witness) -> Vec<Vec<Port>> {
        let mut fan = vec![0; w.cells.len()];
        let mut uses: Vec<_> = w.cells.iter().map(|v| v.uses).collect();
        for wire in &w.wires {
            fan[wire.output] += 1;
        }
        for &(x, y) in &w.checks {
            uses[x] += 1;
            uses[y] += 1;
        }
        let mut sources = Vec::new();
        for (id, c) in w.cells.iter().enumerate() {
            let start = self.next;
            let mut bytes = Vec::new();
            if let Some(carries) = &c.carries {
                for (j, chunk) in carries.chunks(24).enumerate() {
                    let r = self.row(NODE);
                    self.flag(r, 32 + j);
                    for k in 0..24 {
                        let i = 24 * j + k;
                        self.main[slot(self.height, r, k)] = bit(c.word[i / 64], i % 64);
                        let v = usize::try_from(
                            i32::from(chunk.get(k).copied().unwrap_or(0)) + lift::BIAS,
                        )
                        .unwrap_or_default();
                        self.main[slot(self.height, r, 24 + k)] = fp(v);
                        self.counts[v] += 1;
                    }
                }
            } else {
                for j in 0..c.width {
                    let r = self.row(SOURCE);
                    self.flag(r, BITS);
                    self.flag(r, 32 + j);
                    for (i, b) in c.word[j].to_le_bytes().into_iter().enumerate() {
                        bytes.push(self.give_byte(r, i, b));
                    }
                }
                sources.push(bytes);
            }
            let end = self.next - 1;
            self.flag(start, START);
            self.flag(end, END);
            self.fixed[slot(self.height, end, 12)] = fp(id + 1);
            self.fixed[slot(self.height, end, 13)] = fp(uses[id]);
            self.fixed[slot(self.height, end, 14)] = fp(fan[id]);
        }
        self.flag(0, FIRST);
        for i in 0..self.next - 1 {
            self.flag(i, ADVANCE);
        }
        sources
    }
    pub(crate) fn edges(&mut self, w: &Witness) {
        for group in w.wires.chunks(4) {
            let r = self.row(WIRE);
            for (j, edge) in group.iter().enumerate() {
                self.flag(r, 32 + j);
                for (k, id) in [Some(edge.left), edge.right, Some(edge.output)]
                    .into_iter()
                    .enumerate()
                {
                    if let Some(id) = id {
                        let i = 3 * j + k;
                        self.fixed[slot(self.height, r, i)] = fp(id + 1)
                            + if k == 2 {
                                Fp::from_u64(WEIGHT)
                            } else {
                                Fp::ZERO
                            };
                        self.flag(r, 16 + i);
                    }
                }
            }
        }
        for group in w.checks.chunks(4) {
            let r = self.row(WIRE);
            for (j, &(x, y)) in group.iter().enumerate() {
                self.flag(r, 36 + j);
                for (k, id) in [x, y].into_iter().enumerate() {
                    self.fixed[slot(self.height, r, 3 * j + k)] = fp(id + 1);
                    self.flag(r, 16 + 3 * j + k);
                }
            }
        }
        for i in 0..lift::RANGE {
            let r = self.row(RANGE);
            self.fixed[slot(self.height, r, 32)] = fp(i);
            self.main[slot(self.height, r, 0)] = fp(self.counts[i]);
        }
    }
    pub(crate) fn poseidon(&mut self, input: [Port; 16]) -> [Port; 16] {
        let start = self.row(P2);
        self.row(P2 + 1);
        self.row(P2 + 2);
        for (i, &p) in input.iter().enumerate() {
            self.read(start, i, p);
        }
        permutation(&input.map(|p| p.value), None, |row, col, v| {
            self.main[slot(self.height, start + row, col)] = v;
        });
        core::array::from_fn(|i| {
            self.write(
                start + 2,
                i,
                self.main[slot(self.height, start + 2, 36 + i)],
            )
        })
    }
    fn feed(&mut self, input: &[Port], output: &[Port]) -> Hash {
        let r = self.row(ADD);
        core::array::from_fn(|i| {
            self.get(r, i, input[i]);
            self.get(r, 4 + i, output[i]);
            self.put(r, 8 + i, input[i].value + output[i].value)
        })
    }
    pub(crate) fn pack(&mut self, bytes: &[Port]) -> Vec<Port> {
        let mut out = Vec::new();
        for chunk in bytes.chunks(12) {
            let r = self.row(PACK);
            for (i, group) in chunk.chunks(6).enumerate() {
                let mut word = 0;
                for j in 0..6 {
                    let p = group.get(j).copied().unwrap_or(self.zero);
                    self.get(r, 7 * i + j, p);
                    word |= u64::from(p.byte()) << (8 * j);
                }
                out.push(self.put(r, 7 * i + 6, Fp::from_u64(word)));
            }
        }
        out
    }
    pub(crate) fn canonical(
        &mut self,
        value: Fp,
        input: Option<Port>,
        draw: bool,
        work: bool,
    ) -> (Port, Bytes) {
        let r = self.row(BITS);
        self.flag(r, CANON);
        if draw {
            self.flag(r, 32);
        }
        if work {
            self.flag(r, WORK);
        }
        let bytes = value.to_be_bytes();
        let bytes = core::array::from_fn(|i| self.give_byte(r, i, bytes[7 - i]));
        let v = if let Some(p) = input {
            self.read(r, 8, p);
            p
        } else {
            self.write(r, 8, value)
        };
        (v, bytes)
    }
}

/// The complete arithmetic graph and ordered hash operations of one
/// binary verifier execution.
pub struct Binary<T> {
    pub(crate) w: Witness,
    pub(crate) app: T,
    /// Public statement digest.
    pub pvh: [u8; 32],
}
pub(crate) trait Program: Sized {
    fn compile(exec: &Binary<Self>) -> Result<(Base, usize)>;
}
impl<T> Binary<T> {
    pub(crate) fn compile(&self) -> Result<(Base, usize)>
    where
        T: Program,
    {
        T::compile(self)
    }
}
impl Builder {
    pub(crate) fn finish(self) -> (Base, usize) {
        ([self.fixed.into(), self.main.into()], self.next)
    }
}
/// Fixed guest parameters and aggregate claims.
pub struct GuestInput {
    root: Digest,
    iv: [u8; 32],
    claims: AggregateClaims,
}
/// Compiled leanVM aggregate and guest opening.
pub type Execution = Binary<GuestInput>;
impl Execution {
    /// Parse an aggregate and generate the leanVM witness.
    ///
    /// # Errors
    /// Returns an error on an inadmissible shape or failed verification.
    pub fn new(
        proof: &[u8],
        claims: &AggregateClaims,
        iv: [u8; 32],
        root: Digest,
        opening: &[u8],
    ) -> Result<Self> {
        let w = witness::generate(proof, claims, &iv, root, opening, false)
            .map_err(|_| RvmError::Relation)?;
        Self::from_witness(proof, claims, iv, root, w)
    }

    /// Record the reduction and prove the guest opening in the same pass.
    ///
    /// # Errors
    /// Rejects invalid witnesses and failed openings.
    pub fn with_guest(
        proof: &[u8],
        claims: &AggregateClaims,
        guest: &starkryoshka_leanvm_verifier::opening::Guest,
    ) -> Result<(Self, Vec<u8>)> {
        let (w, bytes) =
            witness::generate_opening(proof, claims, guest).map_err(|_| RvmError::Relation)?;
        let _timer = starkryoshka_transcript::phase("generate");
        Ok((
            Self::from_witness(proof, claims, *guest.iv(), guest.root(), w)?,
            bytes,
        ))
    }

    fn from_witness(
        proof: &[u8],
        claims: &AggregateClaims,
        iv: [u8; 32],
        root: Digest,
        w: Witness,
    ) -> Result<Self> {
        let parsed = AggregateProof::from_bytes(proof, 23).ok_or(RvmError::Encoding)?;
        let pvh = statement_digest(&iv, claims, &parsed.deferred);
        Ok(Self {
            w,
            app: GuestInput {
                root,
                iv,
                claims: claims.clone(),
            },
            pvh,
        })
    }
}
impl Program for GuestInput {
    fn compile(exec: &Execution) -> Result<(Base, usize)> {
        let mut b = Builder::new(HEIGHT);
        let sources = b.sources(&exec.w);
        b.edges(&exec.w);
        b.zero = b.constant(0);
        let mut scalar = 0;
        for (id, bytes) in sources.iter().enumerate() {
            let cell = &exec.w.cells[id];
            let literal = match cell.input {
                Some(Input::Scalar) => {
                    scalar += 1;
                    witness::ANNOUNCED.get(scalar - 1).map(|&v| [v, 0, 0])
                }
                None => Some(cell.word),
                _ => None,
            };
            if let Some(word) = literal {
                for (limb, chunk) in word.iter().zip(bytes.chunks(8)) {
                    let constant = b.literal(limb.to_le_bytes());
                    b.same(chunk, &constant);
                }
            }
        }
        b.hashes(exec, &sources)?;
        Ok(b.finish())
    }
}
