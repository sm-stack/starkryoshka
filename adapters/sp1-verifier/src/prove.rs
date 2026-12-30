//! Stream the fixed and both witness tables from the same instruction schedule.
use super::{
    Shrink,
    air::{GROUP, TERMS},
    execute,
    row::{LAST, MAX_HI, PART, PUBLIC, Row, field, full, limb, physical},
};
use alloc::{vec, vec::Vec};
use starkryoshka_field::{Ef, Fp};
use starkryoshka_rvm::{
    RvmError,
    proof::late::{self, Early, Lookup, Point, Prover, QUOTIENT},
};
use starkryoshka_transcript::poseidon2::encode;

const HEIGHT: usize = 1 << 20;
const CELLS: usize = HEIGHT * 64;
const TABLE: usize = 65536 + 32513;
const VK: [u32; 8] = [
    1_843_197_303,
    1_189_877_595,
    323_121_421,
    879_073_421,
    1_108_714_432,
    1_560_759_808,
    795_257_326,
    276_992_684,
];
fn digest(words: [u32; 8]) -> [Fp; 4] {
    core::array::from_fn(|i| {
        Fp::from_u64((u64::from(words[2 * i]) << 32) | u64::from(words[2 * i + 1]))
    })
}
/// A validated SP1 witness. Only the requested table columns are materialized.
pub struct Execution<'a> {
    guest: [u32; 8],
    proof: &'a [u8],
    hash: [u8; 32],
    rows: usize,
}

impl<'a> Execution<'a> {
    /// Check the complete shrink STARK and record its statement.
    ///
    /// # Errors
    /// Rejects invalid or noncanonical proofs.
    pub fn new(guest: [u32; 8], proof: &'a [u8]) -> Result<Self, RvmError> {
        let mut rows = 0;
        let hash = execute::run(guest, proof, false, |_, _| rows += 1)?;
        Ok(Self {
            guest,
            proof,
            hash,
            rows,
        })
    }
    /// Validate the proof and emit all three challenge-independent tables in one replay.
    ///
    /// # Errors
    /// Rejects invalid proofs or table overflows.
    pub fn prepare_proof(
        guest: [u32; 8],
        proof: &'a [u8],
    ) -> Result<(Self, late::Prepared), RvmError> {
        let ([fixed, main, first], hash, rows) = replay(guest, proof, false, [true; 3])?;
        let execution = Self {
            guest,
            proof,
            hash,
            rows,
        };
        let base = late::BaseTables {
            columns: [fixed.into(), main.into()],
            rows,
        };
        Ok((execution, (base, Some(first))))
    }
    /// Register the exact public columns emitted by this replay. Keep
    /// the same allocation for the prover's fixed-table identity check.
    ///
    /// # Errors
    /// Rejects commitment failures or invalid table dimensions.
    pub fn prepare_registered(
        guest: [u32; 8],
        proof: &'a [u8],
    ) -> Result<(Self, late::Prepared, late::Key, late::FixedCommitment), RvmError> {
        let (exec, prepared) = Self::prepare_proof(guest, proof)?;
        let handle = late::FixedCommitment::new(&Shrink, prepared.0.columns[0].clone())?;
        Ok((
            exec,
            prepared,
            Self::key(guest, handle.commitment()),
            handle,
        ))
    }

    /// Verified committed values digest.
    #[must_use]
    pub const fn hash(&self) -> [u8; 32] {
        self.hash
    }
    /// Rows before padding.
    #[must_use]
    pub const fn rows(&self) -> usize {
        self.rows
    }
    /// Commit the program with no proof input.
    ///
    /// # Errors
    /// Refuses invalid keys and unsupported shapes.
    pub fn registration(guest: [u32; 8]) -> Result<late::Key, RvmError> {
        let [fixed, _, _] = tables(guest, &[], true, [true, false, false])?;
        Ok(Self::key(guest, late::fixed_commitment(&Shrink, &fixed)?))
    }

    /// Register the same proof-independent program and retain its public
    /// commitment for [`late::prove_with_fixed`].
    ///
    /// # Errors
    /// Refuses invalid keys, unsupported shapes or scratch I/O failures.
    pub fn registration_with_fixed(
        guest: [u32; 8],
    ) -> Result<(late::Key, late::FixedCommitment), RvmError> {
        let [fixed, _, _] = tables(guest, &[], true, [true, false, false])?;
        let handle = late::FixedCommitment::new(&Shrink, fixed)?;
        Ok((Self::key(guest, handle.commitment()), handle))
    }

    fn key(guest: [u32; 8], fixed: late::Commitment) -> late::Key {
        late::Key {
            bytecode: digest(guest),
            iv: encode(digest(VK)),
            fixed,
        }
    }
}

fn cubes(op: usize) -> usize {
    if full(op) {
        return 8;
    }
    if !(PART..LAST).contains(&op) {
        return 0;
    }
    match (op - PART) % 5 {
        0 | 1 => 4,
        2 => 2,
        _ => 0,
    }
}
fn square_limb(j: usize, external: bool, delta: usize) -> usize {
    if external {
        limb(j * 7 + 1 + delta, true)
    } else {
        limb(j * 12 + 6 + delta, false)
    }
}
// The first appearance sends to all other uses, even when row packing
// schedules an operand before the row computing its value. Tags 0 and 1
// belong to the two range tables, so wire addresses start at 2.
fn wiring(fixed: &mut [Fp], sender: &mut Vec<usize>, i: usize, r: &Row) {
    fixed[(48 + r.op % 8) * HEIGHT + i] = Fp::ONE;
    fixed[(56 + r.op / 8) * HEIGHT + i] = Fp::ONE;
    if full(r.op) {
        fixed[63 * HEIGHT + i] = Fp::ONE;
    }
    for (j, &id) in r.ids.iter().enumerate() {
        if id == 0 {
            continue;
        }
        if sender.len() <= id {
            sender.resize(id + 1, 0);
        }
        fixed[j * HEIGHT + i] = Fp::from_u64(id as u64 + 1);
        let pos = (24 + j) * HEIGHT + i;
        if sender[id] == 0 {
            sender[id] = pos;
        } else {
            fixed[pos] = Fp::ONE;
            fixed[sender[id]] -= Fp::ONE;
        }
    }
    let start = if full(r.op) { 16 } else { 12 };
    for (j, &x) in r.aux.iter().enumerate() {
        if x != 0 {
            fixed[(start + j) * HEIGHT + i] = field(x);
        }
    }
}

// All counts enter late-1 before the bus challenge is sampled.
fn ranges(frequency: &mut [u64], values: &[Fp; 128], op: usize) -> bool {
    let mut invalid = false;

    let mut record = |col: usize, offset: usize| {
        let x = usize::try_from(values[col].as_u64()).unwrap_or(usize::MAX);
        if x >= 65536 || x + offset >= TABLE {
            invalid = true;
        } else {
            frequency[x + offset] += 1;
        }
    };
    for j in 0..16 {
        record(36 + 3 * j, 0);
        record(37 + 3 * j, 65536);
    }
    for col in 84..127 {
        record(col, 0);
    }
    for j in 0..cubes(op) {
        record(square_limb(j, full(op), 1), 65536);
    }
    if full(op) {
        for col in 16..29 {
            record(col, 0);
        }
    }

    !invalid
}

fn tables(
    guest: [u32; 8],
    proof: &[u8],
    blank: bool,
    needed: [bool; 3],
) -> Result<[Vec<Fp>; 3], RvmError> {
    Ok(replay(guest, proof, blank, needed)?.0)
}

type Replay = ([Vec<Fp>; 3], [u8; 32], usize);

fn inverse_lut() -> &'static [Fp] {
    extern crate std;
    static LUT: std::sync::OnceLock<Vec<Fp>> = std::sync::OnceLock::new();
    LUT.get_or_init(|| {
        (0..=MAX_HI)
            .map(|n| field(n - MAX_HI).inv().unwrap_or_default())
            .collect()
    })
}

fn replay(
    guest: [u32; 8],
    proof: &[u8],
    blank: bool,
    needed: [bool; 3],
) -> Result<Replay, RvmError> {
    let [mut fixed, mut main, mut first] = needed.map(|need| {
        if need {
            vec![Fp::ZERO; CELLS]
        } else {
            Vec::new()
        }
    });
    let mut sender = Vec::<usize>::new();
    let mut frequency = vec![0u64; TABLE];
    let mut invalid = false;
    let mut count = 0;
    let inverses = inverse_lut();
    let hash = execute::run(guest, proof, blank, |i, r| {
        count += 1;
        if i >= HEIGHT {
            invalid = true;
            return;
        }
        if needed[0] {
            wiring(&mut fixed, &mut sender, i, &r);
        }
        if !needed[1] && !needed[2] {
            return;
        }
        let mut values = r.v.map(field);
        for j in 0..16 {
            let pos = 36 + 3 * j;
            let Some(&inverse) =
                inverses.get(usize::try_from(values[pos + 1].as_u64()).unwrap_or(usize::MAX))
            else {
                invalid = true;
                return;
            };
            values[pos + 2] = values[pos] * inverse;
        }
        if (PUBLIC..PUBLIC + 4).contains(&r.op) {
            let hi = values[..4]
                .iter()
                .fold(Fp::ZERO, |v, &x| v * Fp::from_u64(256) + x);
            values[8] = (hi - Fp::from_u64(u64::from(u32::MAX)))
                .inv()
                .unwrap_or_default();
        }
        if full(r.op) {
            let lo = values[limb(50, true)];
            let hi = values[limb(51, true)];
            if let Some(&inv) = inverses.get(usize::try_from(hi.as_u64()).unwrap_or(usize::MAX)) {
                values[35] = lo * inv;
            } else {
                invalid = true;
                return;
            }
        }
        if needed[2] && !ranges(&mut frequency, &values, r.op) {
            invalid = true;
            return;
        }
        for (j, x) in values.into_iter().enumerate() {
            let col = physical(j);
            if col < 64 && needed[1] {
                main[col * HEIGHT + i] = x;
            }
            if col >= 64 && needed[2] {
                first[(col - 64) * HEIGHT + i] = x;
            }
        }
    })?;
    if invalid || count > HEIGHT {
        return Err(RvmError::Relation);
    }
    if needed[0] {
        fixed[60 * HEIGHT] = Fp::ONE;
        for i in 0..TABLE {
            fixed[61 * HEIGHT + i] = Fp::from_u64((i % 65536) as u64);
            if i >= 65536 {
                fixed[62 * HEIGHT + i] = Fp::ONE;
            }
        }
    }
    if needed[2] {
        let padding = (HEIGHT - count) as u64;
        frequency[0] += 59 * padding;
        frequency[65536] += 16 * padding;
        for (i, n) in frequency.into_iter().enumerate() {
            first[63 * HEIGHT + i] = -Fp::from_u64(n);
        }
    }
    Ok(([fixed, main, first], hash, count))
}
fn sums(fixed: &[Fp], main: &[Fp], first: &[Fp], bus: &Lookup) -> Result<Vec<Fp>, RvmError> {
    const N: usize = TERMS.div_ceil(GROUP);
    let lut = inverse_lut();
    let (result, sum) = starkryoshka_rvm::witness::lookup_blocks(HEIGHT, |start, rows, sums| {
        // Write each numerator multiplied by all other denominators.
        // One batch inverse then normalizes every group in the block.
        for (offset, (row, den)) in rows.iter_mut().zip(&mut *sums).enumerate() {
            let row_index = start + offset;
            let fixed_at = |j: usize| fixed[j * HEIGHT + row_index];
            let value = |j: usize| {
                let k = physical(j);
                if k < 64 {
                    main[k * HEIGHT + row_index]
                } else {
                    first[(k - 64) * HEIGHT + row_index]
                }
            };
            let op = (1..=LAST)
                .find(|&op| fixed_at(48 + op % 8) * fixed_at(56 + op / 8) == Fp::ONE)
                .unwrap_or(0);
            let cube_count = cubes(op);
            let mut nums = [Ef::ZERO; N];
            let mut dens = [Ef::ONE; N];
            let mut products = [Ef::ONE; N];
            let mut total = Ef::ONE;
            for j in 0..N {
                for t in GROUP * j..TERMS.min(GROUP * (j + 1)) {
                    let (x, tag, mult) = match t {
                        0..24 => (value(t), fixed_at(t), fixed_at(t + 24)),
                        24..40 => (value(37 + 3 * (t - 24)), Fp::ONE, Fp::ONE),
                        40..56 => (value(36 + 3 * (t - 40)), Fp::ZERO, Fp::ONE),
                        56..99 => (value(84 + t - 56), Fp::ZERO, Fp::ONE),
                        99..112 => (value(16 + t - 99), Fp::ZERO, fixed_at(63)),
                        112..120 => (value(limb((t - 112) * 7 + 2, true)), Fp::ONE, fixed_at(63)),
                        120..124 => (
                            value(limb((t - 120) * 12 + 7, false)),
                            Fp::ONE,
                            if !full(op) && t - 120 < cube_count {
                                Fp::ONE
                            } else {
                                Fp::ZERO
                            },
                        ),
                        _ => (fixed_at(61), fixed_at(62), value(127)),
                    };
                    if mult != Fp::ZERO {
                        let pole = bus.gamma + bus.powers[1] * x + bus.powers[2] * tag;
                        nums[j] = nums[j] * pole + dens[j] * mult;
                        dens[j] *= pole;
                    }
                }
                products[j] = total;
                total *= dens[j];
            }
            *den = total;
            let mut inv = Ef::ONE;
            for j in (0..N).rev() {
                let fraction = nums[j] * inv * products[j];
                inv *= dens[j];
                row[3 + 3 * j..6 + 3 * j].copy_from_slice(&fraction.0);
            }
            for j in 0..cube_count.min(7) {
                let pos = square_limb(j, full(op), 0);
                let high = value(square_limb(j, full(op), 1));
                let index = usize::try_from(high.as_u64()).map_err(|_| RvmError::Relation)?;
                row[57 + j] = value(pos) * *lut.get(index).ok_or(RvmError::Relation)?;
            }
        }
        Ef::batch_inv_in_place(sums, &mut vec![Ef::ZERO; sums.len()])
            .map_err(|_| RvmError::Relation)?;
        for (row, den) in rows.iter_mut().zip(sums) {
            let mut contribution = Ef::ZERO;
            for limbs in row[3..3 + 3 * N].as_chunks_mut::<3>().0 {
                let v = Ef(*limbs) * *den;
                *limbs = v.0;
                contribution += v;
            }
            *den = contribution;
        }
        Ok(())
    })?;
    if sum != Ef::ZERO {
        return Err(RvmError::Relation);
    }
    Ok(result)
}
impl Prover for Execution<'_> {
    fn prepare(&self) -> Result<(late::BaseTables, Option<Vec<Fp>>), RvmError> {
        let [fixed, main, first] = tables(self.guest, self.proof, false, [true; 3])?;
        Ok((
            late::BaseTables {
                columns: [fixed.into(), main.into()],
                rows: self.rows,
            },
            Some(first),
        ))
    }
    fn base(&self) -> Result<late::BaseTables, RvmError> {
        let [fixed, main, _] = tables(self.guest, self.proof, false, [true, true, false])?;
        Ok(late::BaseTables {
            columns: [fixed.into(), main.into()],
            rows: self.rows,
        })
    }
    fn quotient(&self, _: &Early) -> Result<[Ef; QUOTIENT], RvmError> {
        Ok([Ef::ZERO; QUOTIENT])
    }
    fn first(&self, _: &late::BaseTables, _: &Point) -> Result<Vec<Fp>, RvmError> {
        let [_, _, first] = tables(self.guest, self.proof, false, [false, false, true])?;
        Ok(first)
    }
    fn second(
        &self,
        base: &late::BaseTables,
        _: &Point,
        first: &[Fp],
        bus: &Lookup,
    ) -> Result<Vec<Fp>, RvmError> {
        let [fixed, main] = &base.columns;
        sums(fixed, main, first, bus)
    }
}

#[cfg(test)]
mod tests {
    use super::{Execution, HEIGHT, sums, tables};
    use crate::{
        PROGRAM, Shrink,
        row::{MAX_HI, MIX, MUL, PART, QUARTIC, field, limb, physical},
    };
    use starkryoshka_field::{Ef, Fp};
    use starkryoshka_rvm::{
        RvmError,
        air::Native,
        proof::late::{Air, Early, Lookup, Openings, Point, Relation},
    };
    use starkryoshka_transcript::poseidon2::decode;
    fn bus() -> Lookup {
        let beta = Ef([Fp::ONE, Fp::TWO, Fp::ONE]);
        Lookup {
            powers: core::array::from_fn(|i| beta.pow(i as u64)),
            gamma: Ef::from_u64(79),
        }
    }
    fn reject_mutations(open: &Openings, op: usize, r: &Relation) {
        let reject = |table: usize, col: usize| {
            let mut altered = *open;
            altered[table][col] += Ef::ONE;
            assert_ne!(
                Shrink.evaluate(&mut Native, &altered, r),
                Ef::ZERO,
                "op {op}, table {table}, column {col}"
            );
        };
        let witness = |index| {
            let col = physical(index);
            reject(1 + col / 64, col % 64);
        };
        reject(3, 3); // late-2 fraction
        witness(127); // late-1 range multiplicity
        let mut altered = *open;
        altered[1][physical(36)] = Ef::ONE;
        altered[1][physical(37)] = Ef::from_base(field(MAX_HI));
        assert_ne!(Shrink.evaluate(&mut Native, &altered, r), Ef::ZERO);
        if op > 0 {
            // The last partial matrix uses the previous eight lanes at 26..34.
            witness(if op == PART + 9 { 26 } else { 0 });
        }
        if matches!(op, MUL | QUARTIC | MIX | PART) {
            witness(36); // low remainder
            witness(37); // high remainder
            witness(limb(0, op == MIX)); // quotient low limb
            if op == PART {
                witness(limb(1, false)); // high quotient
                witness(limb(3, false)); // signed carry
            }
        }
        if op == MUL {
            reject(0, 24); // signed fan-out of the first operand
            witness(limb(1, false)); // high quotient limb
        }
        if op == MIX {
            witness(limb(1, true)); // intermediate square, low
            witness(limb(2, true)); // intermediate square, high
        }
    }

    #[test]
    #[cfg_attr(debug_assertions, ignore = "full n26 tables, run in release")]
    fn all_rows() -> Result<(), RvmError> {
        let data = include_bytes!("../fixtures/shrink.words");
        let exec = Execution::new(PROGRAM, data)?;
        let mut public = [Ef::ZERO; 9];
        public[5..].copy_from_slice(
            &decode(&exec.hash())
                .ok_or(RvmError::Encoding)?
                .map(Ef::from_base),
        );
        let r = Relation {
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
            alpha: Ef([Fp::TWO, Fp::ONE, Fp::ONE]),
            public,
        };
        let [fixed, main, first] = tables(PROGRAM, data, false, [true; 3])?;
        let [blank, _, _] = tables(PROGRAM, &[], true, [true, false, false])?;
        assert!(fixed == blank, "wiring depends on proof");
        drop(blank);
        let second = sums(&fixed, &main, &first, &r.bus)?;
        let mut seen = [false; 27];
        for i in 0..HEIGHT {
            let open: Openings = [&fixed, &main, &first, &second].map(|table| {
                core::array::from_fn(|col| {
                    let row = i + col / 64;
                    if row == HEIGHT {
                        Ef::ZERO
                    } else {
                        Ef::from_base(table[col % 64 * HEIGHT + row])
                    }
                })
            });
            let op = (1..27)
                .find(|&j| open[0][48 + j % 8] * open[0][56 + j / 8] == Ef::ONE)
                .unwrap_or(0);
            assert_eq!(
                Shrink.evaluate(&mut Native, &open, &r),
                Ef::ZERO,
                "row {i}, op {op}"
            );
            if !seen[op] {
                seen[op] = true;
                reject_mutations(&open, op, &r);
            }
        }
        assert!(seen.iter().all(|&s| s));
        Ok(())
    }
}
