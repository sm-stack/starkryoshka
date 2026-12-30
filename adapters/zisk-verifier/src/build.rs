//! Compile the release verifier into the fixed and main tables. Index zero
//! is the constrained zero wire. Only ROM and setup data become constants.
use crate::{
    Vadcop,
    air::{BASE, CONST, CUBIC, FIRST, PERM, PORTS, PUBLIC, SELECT, permutation},
};
use alloc::{collections::BTreeMap, sync::Arc, vec, vec::Vec};
use starkryoshka_field::{Ef, Fp};
use starkryoshka_rvm::{
    RvmError,
    air::Native,
    proof::late::{self, Early, Lookup, Point, Prover, QUOTIENT},
};
use starkryoshka_transcript::poseidon2::encode;
use zisk_verifier::VADCOP_FINAL_VK_POSEIDON2;

mod protocol;
mod tables;
const HEIGHT: usize = 1 << 16;
type Wire = usize;
type Ext = [Wire; 3];
type Digest = [Wire; 4];
const ZERO: Ext = [0; 3];
const ONE: Ext = [1, 0, 0];

struct Row {
    op: usize,
    inputs: [Wire; PORTS],
    extra: [Fp; 64],
}

#[derive(Default)]
struct Builder {
    values: Vec<Fp>,
    constants: BTreeMap<u64, Wire>,
    rows: Vec<Row>,
    // A partially filled row for each packed opcode.
    open: [Option<(usize, usize)>; 3],
    failed: bool,
}

impl Builder {
    fn wire(&mut self, x: Fp) -> Wire {
        self.values.push(x);
        self.values.len() - 1
    }
    fn value(&self, x: Ext) -> Ef {
        Ef(x.map(|i| self.values[i]))
    }
    fn extension(&mut self, x: Ef) -> Ext {
        x.0.map(|v| self.wire(v))
    }
    fn row(&mut self, op: usize, inputs: &[Wire]) -> usize {
        let i = self.rows.len();
        let mut row = Row {
            op,
            inputs: [0; PORTS],
            extra: [Fp::ZERO; 64],
        };
        row.inputs[..inputs.len()].copy_from_slice(inputs);
        self.rows.push(row);
        i
    }
    fn pack(&mut self, op: usize, wires: &[Wire], limit: usize) {
        let slot = op - CONST;
        let (i, offset) = self.open[slot].unwrap_or_else(|| (self.row(op, &[]), 0));
        let end = offset + wires.len();
        self.rows[i].inputs[offset..end].copy_from_slice(wires);
        self.open[slot] = (end < limit).then_some((i, end));
    }
    fn constant(&mut self, v: u64) -> Wire {
        if let Some(&w) = self.constants.get(&v) {
            return w;
        }
        let w = self.wire(Fp::from_u64(v));
        self.constants.insert(v, w);
        self.pack(CONST, &[w], 6);
        w
    }
    fn base(&mut self, x: Wire, y: Wire, z: Wire) -> Wire {
        let v = self.wire(self.values[x] * self.values[y] + self.values[z]);
        self.pack(BASE, &[x, y, z, v], PORTS);
        v
    }
    fn assert_equal(&mut self, x: Wire, y: Wire) {
        self.failed |= self.values[x] != self.values[y];
        self.pack(BASE, &[x, 1, 0, y], PORTS);
    }
    fn equal<const N: usize>(&mut self, x: [Wire; N], y: [Wire; N]) {
        for (x, y) in x.into_iter().zip(y) {
            self.assert_equal(x, y);
        }
    }
    fn fma(&mut self, x: Ext, y: Ext, z: Ext) -> Ext {
        let out = self.extension(self.value(x) * self.value(y) + self.value(z));
        self.pack(CUBIC, [x, y, z, out].as_flattened(), PORTS);
        out
    }
    fn mul(&mut self, x: Ext, y: Ext) -> Ext {
        self.fma(x, y, ZERO)
    }
    fn sub(&mut self, x: Ext, y: Ext) -> Ext {
        let minus = self.constant(Fp::MINUS_ONE.as_u64());
        self.fma(y, [minus, 0, 0], x)
    }
    fn inverse(&mut self, x: Ext) -> Ext {
        let v = self.extension(self.value(x).inv().unwrap_or_default());
        let product = self.mul(x, v);
        self.equal(product, ONE);
        v
    }
    fn bits(&mut self, x: Wire, n: usize) -> Vec<Wire> {
        let raw = self.values[x].as_u64();
        let two = self.constant(2);
        let mut out = vec![0; n];
        let mut sum = 0;
        for i in (0..n).rev() {
            let bit = self.wire(Fp::from_u64((raw >> i) & 1));
            self.pack(BASE, &[bit, bit, 0, bit], PORTS);
            out[i] = bit;
            sum = self.base(sum, two, bit);
            if n == 64 && i == 32 {
                // Reject high = 0xffffffff. This also excludes the one
                // canonical draw p-1, as in Track 2.
                let offset = self.constant((-Fp::from_u64(u64::from(u32::MAX))).as_u64());
                let delta = self.base(sum, 1, offset);
                self.inverse([delta, 0, 0]);
            }
        }
        self.assert_equal(sum, x);
        out
    }
    fn select(&mut self, children: [Wire; 16], bits: &[Wire]) -> Digest {
        let index = usize::from(self.values[bits[0]] == Fp::ONE)
            + 2 * usize::from(self.values[bits[1]] == Fp::ONE);
        let out = core::array::from_fn(|j| self.wire(self.values[children[index * 4 + j]]));
        let i = self.row(SELECT, &children);
        self.rows[i].inputs[16..18].copy_from_slice(&bits[..2]);
        self.rows[i].inputs[18..22].copy_from_slice(&out);
        out
    }
    fn permute(&mut self, input: [Wire; 16]) -> [Wire; 16] {
        let mut state = input.map(|w| Ef::from_base(self.values[w]));
        for part in 0..3 {
            let i = self.row(PERM + part, if part == 0 { &input } else { &[] });
            let row = &mut self.rows[i];
            for (dst, v) in row.extra.iter_mut().zip(state) {
                *dst = v.0[0];
            }
            permutation(&mut Native, part, state, |_, slot, v| {
                if slot < 64 {
                    row.extra[slot] = v.0[0];
                } else {
                    state[slot - 64] = v;
                }
                v
            });
        }
        let out = state.map(|v| self.wire(v.0[0]));
        self.row(0, &out);
        out
    }
    fn finish(self, hash: Digest, rom: [u64; 4]) -> Result<Execution, RvmError> {
        if self.failed || self.rows.len() > HEIGHT {
            return Err(RvmError::Relation);
        }
        let mut fixed = vec![Fp::ZERO; HEIGHT * 64];
        let mut main = vec![Fp::ZERO; HEIGHT * 64];
        fixed[FIRST * HEIGHT] = Fp::ONE;
        let mut sender = vec![None; self.values.len()];
        let mut counts = [0; 9];
        for (i, row) in self.rows.iter().enumerate() {
            if row.op != 0 {
                fixed[row.op * HEIGHT + i] = Fp::ONE;
                counts[row.op - CONST] += 1;
            } else {
                counts[8] += 1;
            }
            let ports = match row.op {
                PERM | 0 => 16,
                op if op > PERM => 0,
                CONST => 6,
                PUBLIC => 4,
                SELECT => 22,
                _ => PORTS,
            };
            for (j, &v) in row.extra.iter().enumerate() {
                main[j * HEIGHT + i] = v;
            }
            for (j, &w) in row.inputs[..ports].iter().enumerate() {
                let at = j * HEIGHT + i;
                main[at] = self.values[w];
                fixed[at] = Fp::from_u64(w as u64 + 1);
                if row.op == CONST {
                    fixed[at + 48 * HEIGHT] = self.values[w];
                }
                let weight = at + PORTS * HEIGHT;
                if let Some(first) = sender[w] {
                    fixed[weight] = Fp::ONE;
                    fixed[first] -= Fp::ONE;
                } else {
                    sender[w] = Some(weight);
                }
            }
        }
        Ok(Execution {
            fixed: fixed.into(),
            main: main.into(),
            rom,
            counts,
            hash: encode(hash.map(|w| self.values[w])),
        })
    }
}

/// A complete, fixed-schedule trace for one `ZisK` ROM.
pub struct Execution {
    fixed: Arc<Vec<Fp>>,
    main: Arc<Vec<Fp>>,
    rom: [u64; 4],
    counts: [usize; 9],
    hash: [u8; 32],
}

impl Execution {
    /// Compile the proof after native verification.
    ///
    /// # Errors
    /// Refuses invalid leaves, inconsistent arithmetic and capacity overflow.
    pub fn new(rom: [u64; 4], proof: &[u8]) -> Result<Self, RvmError> {
        crate::verify(&rom, proof).map_err(|_| RvmError::Relation)?;
        let words = crate::decode(proof).map_err(|_| RvmError::Encoding)?;
        Self::compile(rom, &words, false)
    }

    fn compile(rom: [u64; 4], words: &[u64], blank: bool) -> Result<Self, RvmError> {
        let mut b = Builder::default();
        b.constant(0);
        b.constant(1);
        let hash = b.run(rom, words)?;
        b.row(PUBLIC, &hash);
        if blank {
            b.failed = false;
        }
        b.finish(hash, rom)
    }

    /// Commit the wiring derived from a blank proof, independent of all prover inputs.
    ///
    /// # Errors
    /// Rejects an unsupported shape or failed commitment.
    pub fn registration(rom: [u64; 4]) -> Result<late::Key, RvmError> {
        Self::blank(rom)?.key()
    }

    fn blank(rom: [u64; 4]) -> Result<Self, RvmError> {
        Self::compile(rom, &vec![0; crate::SIZE / 8], true)
    }
    /// Check the full fixed table against the independently compiled blank
    /// program before committing the latter for registration.
    ///
    /// # Errors
    /// Rejects inconsistent wiring or a failed registration.
    pub fn checked_registration(&self) -> Result<late::Key, RvmError> {
        self.checked_registration_with_fixed().map(|(key, _)| key)
    }

    /// Retain the independently compiled wiring commitment for proving.
    ///
    /// # Errors
    /// Rejects inconsistent wiring or a failed registration.
    pub fn checked_registration_with_fixed(
        &self,
    ) -> Result<(late::Key, late::FixedCommitment), RvmError> {
        let blank = Self::blank(self.rom)?;
        if blank.fixed != self.fixed {
            return Err(RvmError::Statement);
        }
        let fixed = late::FixedCommitment::new(&Vadcop, blank.fixed)?;
        Ok((self.key_with(fixed.commitment()), fixed))
    }

    /// Commit this trace's fixed columns for comparison with registration.
    ///
    /// # Errors
    /// Rejects a failed commitment.
    pub fn key(&self) -> Result<late::Key, RvmError> {
        Ok(self.key_with(late::fixed_commitment(&Vadcop, &self.fixed)?))
    }

    fn key_with(&self, fixed: late::Commitment) -> late::Key {
        late::Key {
            bytecode: self.rom.map(Fp::from_u64),
            iv: encode(VADCOP_FINAL_VK_POSEIDON2.map(Fp::from_u64)),
            fixed,
        }
    }
    /// Digest of the 64 checked output words.
    #[must_use]
    pub const fn hash(&self) -> [u8; 32] {
        self.hash
    }
    /// Occupied rows by instruction, from constants through permutation outputs.
    #[must_use]
    pub const fn counts(&self) -> [usize; 9] {
        self.counts
    }
}

impl Prover for Execution {
    fn base(&self) -> Result<late::BaseTables, RvmError> {
        Ok(late::BaseTables {
            columns: [self.fixed.clone(), self.main.clone()],
            rows: self.counts.iter().sum(),
        })
    }
    // Native cubic arithmetic needs no binary quotient or second bus.
    fn quotient(&self, _: &Early) -> Result<[Ef; QUOTIENT], RvmError> {
        Ok([Ef::ZERO; QUOTIENT])
    }
    fn first(&self, _: &late::BaseTables, point: &Point) -> Result<Vec<Fp>, RvmError> {
        let bus = &point.early.bus;
        let (table, sum) = starkryoshka_rvm::witness::lookup_table(HEIGHT, |i, row| {
            // One inversion per active row. Omit zero-count ports even
            // when their unused pole vanishes, just as in the scalar sum.
            let mut den = [Ef::ZERO; PORTS];
            let mut ports = [0; PORTS];
            let mut n = 0;
            for k in 0..PORTS {
                let at = k * HEIGHT + i;
                if self.fixed[at + PORTS * HEIGHT] != Fp::ZERO {
                    den[n] =
                        bus.gamma + bus.powers[1] * self.main[at] + bus.powers[2] * self.fixed[at];
                    ports[n] = k;
                    n += 1;
                }
            }
            Ef::batch_inv_in_place(&mut den[..n], &mut [Ef::ZERO; PORTS][..n])
                .map_err(|_| RvmError::Relation)?;
            let mut pairs = [Ef::ZERO; PORTS / 2];
            for (&k, &inverse) in ports.iter().zip(&den).take(n) {
                pairs[k / 2] += inverse * self.fixed[(k + PORTS) * HEIGHT + i];
            }
            let mut sum = Ef::ZERO;
            for (j, v) in pairs.into_iter().enumerate() {
                sum += v;
                row[3 + 3 * j..6 + 3 * j].copy_from_slice(&v.0);
            }
            Ok(sum)
        })?;
        if sum != Ef::ZERO {
            return Err(RvmError::Relation);
        }
        Ok(table)
    }
    fn second(
        &self,
        _: &late::BaseTables,
        _: &Point,
        _: &[Fp],
        _: &Lookup,
    ) -> Result<Vec<Fp>, RvmError> {
        Ok(vec![Fp::ZERO; HEIGHT * 64])
    }
}

#[cfg(test)]
mod tests {
    use super::{Builder, Execution, HEIGHT};
    use crate::{
        Vadcop,
        air::{BASE, CONST, CUBIC, PERM, PUBLIC, SELECT},
    };
    use starkryoshka_field::{Ef, Fp};
    use starkryoshka_rvm::{
        RvmError,
        air::Native,
        proof::late::{Air, Early, Lookup, Openings, Point, Prover, Relation},
    };
    use starkryoshka_transcript::poseidon2::decode;

    fn bus() -> Lookup {
        let beta = Ef([Fp::TWO, Fp::ONE, Fp::ZERO]);
        Lookup {
            powers: core::array::from_fn(|i| beta.pow(i as u64)),
            gamma: Ef::from_u64(173),
        }
    }

    const PROOF: &[u8] = include_bytes!("../fixtures/poseidon2_leaf.bin");
    const ROM: [u64; 4] = [
        7_446_428_795_450_488_681,
        14_079_471_120_546_152_230,
        10_336_116_091_114_721_665,
        560_677_452_129_968_275,
    ];

    fn relation(execution: &Execution) -> Result<Relation, RvmError> {
        let mut public = [Ef::ZERO; 9];
        public[5..].copy_from_slice(
            &decode(&execution.hash)
                .ok_or(RvmError::Encoding)?
                .map(Ef::from_base),
        );
        Ok(Relation {
            point: Point {
                early: Early {
                    bus: bus(),
                    rho: Ef::ZERO,
                },
                z: Ef::ZERO,
                w: Ef::ZERO,
                quotient: Ef::ZERO,
            },
            bus: bus(),
            alpha: Ef([Fp::ONE, Fp::TWO, Fp::ONE]),
            public,
        })
    }

    fn openings(execution: &Execution, first: &[Fp], i: usize) -> Openings {
        let open = |table: &[Fp]| {
            core::array::from_fn(|j| {
                let r = i + j / 64;
                if r == HEIGHT {
                    Ef::ZERO
                } else {
                    Ef::from_base(table[j % 64 * HEIGHT + r])
                }
            })
        };
        [
            open(&execution.fixed),
            open(&execution.main),
            open(first),
            [Ef::ZERO; 84],
        ]
    }

    #[test]
    fn mutated_leaf_fails_the_circuit_without_the_native_oracle() -> Result<(), RvmError> {
        const ROOT: usize = 7 + 64;
        const EVAL: usize = ROOT + 3 * 4;
        const LEAF: usize = EVAL + 130 * 3;
        const SIBLING: usize = LEAF + 54 * 47;
        const CAP: usize = SIBLING + 54 * 8 * 12;
        const FRI_LEAF: usize = LEAF + 54 * (47 + 48 + 12 + 21 + 4 * 8 * 12) + 4 * 64 + 4 * 4;
        const NONCE: usize = crate::SIZE / 8 - 6;
        let mut words = crate::decode(PROOF).map_err(|_| RvmError::Encoding)?;
        let valid = Execution::compile(ROM, &words, false)?;
        let relation = relation(&valid)?;
        for (name, index) in [
            ("root", ROOT),
            ("evaluation", EVAL),
            ("leaf", LEAF),
            ("sibling", SIBLING),
            ("cap", CAP),
            ("FRI leaf", FRI_LEAF),
            ("terminal", NONCE - 96),
            ("nonce", NONCE),
            ("output", 7),
        ] {
            words[index] ^= 1;
            // Exercise the same gates without passing through verify_saved_words.
            // Keep the rejected trace for AIR evaluation with fresh lookup sums.
            let mut b = Builder::default();
            b.constant(0);
            b.constant(1);
            let hash = b.run(ROM, &words)?;
            b.row(PUBLIC, &hash);
            assert!(b.failed, "builder accepted {name}");
            b.failed = false;
            let invalid = b.finish(hash, ROM)?;
            assert!(invalid.fixed == valid.fixed, "changed wiring for {name}");
            let first = invalid.first(&invalid.base()?, &relation.point)?;
            assert!(
                (0..HEIGHT).any(|i| {
                    Vadcop.evaluate(&mut Native, &openings(&invalid, &first, i), &relation)
                        != Ef::ZERO
                }),
                "AIR accepted {name}"
            );
            words[index] ^= 1;
        }
        Ok(())
    }

    #[test]
    fn every_row_and_independent_mutations() -> Result<(), RvmError> {
        let execution = Execution::new(ROM, PROOF)?;
        let relation = relation(&execution)?;
        let first = execution.first(&execution.base()?, &relation.point)?;
        let row = |i| openings(&execution, &first, i);
        for i in 0..HEIGHT {
            assert_eq!(
                Vadcop.evaluate(&mut Native, &row(i), &relation),
                Ef::ZERO,
                "row {i}"
            );
        }
        for (op, col) in [
            (CONST, 0),
            (BASE, 3),
            (CUBIC, 9),
            (SELECT, 18),
            (PUBLIC, 2),
            (PERM, 19),
            (PERM + 1, 30),
            (PERM + 2, 15),
        ] {
            let at = (0..HEIGHT)
                .find(|&i| execution.fixed[op * HEIGHT + i] == Fp::ONE)
                .ok_or(RvmError::Statement)?;
            let mut altered = row(at);
            altered[1][col] += Ef::ONE;
            assert_ne!(Vadcop.evaluate(&mut Native, &altered, &relation), Ef::ZERO);
        }
        let mut altered = row(0);
        altered[2][3] += Ef::ONE;
        assert_ne!(Vadcop.evaluate(&mut Native, &altered, &relation), Ef::ZERO);
        Ok(())
    }

    #[test]
    fn draw_boundary() {
        let mut b = Builder::default();
        b.constant(0);
        b.constant(1);
        let x = b.wire(Fp::MINUS_ONE - Fp::ONE);
        b.bits(x, 64);
        assert!(!b.failed);
        let y = b.wire(Fp::MINUS_ONE);
        b.bits(y, 64);
        assert!(b.failed);
    }
}
