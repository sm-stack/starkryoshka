//! Lower the straight-line n20 verifier expressions directly into rows.
//! Var is only a compile-time identity. No variable IDs enter the AIR.
use super::{
    CHAIN, COMMIT_TAG, CONST, COUNT, DIGITS, DOT, Digest, EQ, Ef, FIRST, FOLDS, Fp, GATES, HASH,
    IMAGE, INDEX, LOG, MAIN_OPENINGS, POWERS, PUBLIC, QUERY, Row, SBOX, STEP, Selectors, TAPE,
    TRANSCRIPT_TAG, USED, air, at_row, evaluate, links, proof, small, statement, terminal,
};
use crate::{
    Key, Policy, RvmError,
    accelerator::{self, Job},
    circuit::{Circuit, Region, Var},
    gkr,
    layout::{Layout, slot},
    poly::{eq_table, interpolate},
    proof::{Result, public_words},
    recursion::{self, ProofReader},
    witness::permutation,
};
use alloc::{collections::BTreeMap, vec, vec::Vec};
use rayon::prelude::*;
use starkryoshka_adapter_common::PublicInputs;
use starkryoshka_transcript::{poseidon2::StageATranscript, protocol::Coins};

const ROWS: usize = 1 << LOG;
struct Builder {
    values: Vec<Fp>,
    cycles: BTreeMap<Var, Vec<usize>>,
}
impl Builder {
    fn set(&mut self, row: usize, col: usize, x: Fp) {
        self.values[slot(row, col, LOG)] = x;
    }
    fn ef(&mut self, row: usize, j: usize, x: Ef) {
        for (k, y) in x.0.into_iter().enumerate() {
            self.set(row, 3 * j + k, y);
        }
    }
    fn wire(&mut self, c: &Circuit, row: usize, j: usize, var: Var) {
        self.cycles
            .entry(var)
            .or_default()
            .push(16 * (row - FIRST) + j);
        self.ef(row, j, c.get(var));
    }
    fn perm(&mut self, p: usize, input: &[Fp; 16]) -> [Fp; 16] {
        permutation(input, |r, i, v| self.set(3 * p + r, i, v))
    }
    fn hashes(&mut self, c: &Circuit) {
        self.perm(0, &[Fp::ZERO; 16]);
        for (j, block) in c.blocks.iter().enumerate() {
            self.perm(TAPE + j, block);
            for (offset, kind) in [(0, Region::TapeIn), (4, Region::TapeOut)] {
                for k in 0..4 {
                    self.wire(
                        c,
                        FIRST + j / 2,
                        8 * (j % 2) + offset + k,
                        Var(kind, 4 * j + k),
                    );
                }
            }
        }
        for (j, link) in c.chain.iter().enumerate() {
            self.perm(CHAIN + j, &link.input);
            let r = 3 * (CHAIN + j) - 1;
            if let Some(bits) = link.node {
                self.set(r, 61, Fp::ONE);
                self.set(r, 62, small(bits & 1).0[0]);
                self.set(r, 63, small(bits >> 1).0[0]);
            } else if !link.first {
                self.set(r, 60, Fp::ONE);
            }
            if link.base {
                self.set(r, 59, Fp::ONE);
            }
            if !link.first {
                self.set(r, 58, link.point);
                self.set(r, 59, link.generator);
            }
            self.set(
                r + 3,
                54,
                Fp::from_u64(u64::from(link.node.is_none() && !link.base)),
            );
            self.set(r + 3, 55, link.index);
            self.set(r + 3, 56, link.point);
            self.set(r + 3, 57, link.generator);
            self.set(r + 3, 58, link.point);
        }
    }
    fn queries(&mut self, c: &Circuit) -> Result<()> {
        for (j, f) in c.folds.iter().flatten().enumerate() {
            let r = FOLDS + 2 * j;
            let base = j < 30;
            for k in 0..if base { 12 } else { 16 } {
                let (leaf, pos) = if base { (k / 6, k % 6) } else { (0, k) };
                let a = f.leaves[leaf].ok_or(RvmError::Statement)?.at(pos);
                self.ef(r, k, c.get(a));
                if j == 75 && k < 8 {
                    self.wire(c, STEP, k, a);
                }
            }
            if base {
                self.ef(r, 12, c.get(f.batch));
            }
            self.wire(c, QUERY + j, 12, if base { f.batch } else { Var::ZERO });
            for (k, &x) in f.middle.iter().enumerate() {
                self.ef(r, 16 + k, x);
            }
            let mut data = [Var::ZERO; 12];
            for (k, a) in data[..4].iter_mut().enumerate() {
                *a = f.coins.at(k);
            }
            data[4] = f.out;
            data[5] = f.index;
            for (k, root) in f.roots.iter().enumerate() {
                if let Some(v) = root {
                    data[6 + 2 * k] = *v;
                    data[7 + 2 * k] = v.at(1);
                }
            }
            data[10] = f.generator;
            data[11] = f.out.at(1);
            for (k, v) in data.into_iter().enumerate() {
                self.wire(c, QUERY + j, k, v);
                self.ef(r + 1, if k < 5 { k + 1 } else { k + 2 }, c.get(v));
            }
            let x = Fp::COSET_SHIFT * c.get(f.generator).0[0].pow(c.get(f.index).0[0].as_u64());
            self.set(r + 1, 19, x);
            let mut y = x.inv().ok_or(RvmError::Relation)?;
            for k in [0, 1, 2, 18] {
                self.set(r + 1, k, y);
                y = y.square();
            }
        }
        for (j, d) in c.digits.iter().enumerate() {
            let r = DIGITS + j;
            for (k, v) in [d.input, d.output].into_iter().enumerate() {
                self.wire(c, INDEX + j, k, v);
                self.ef(r, k, c.get(v));
            }
            let x = c.get(d.input).0[0].as_u64();
            for k in 0..32 {
                self.set(r, 6 + k, Fp::from_u64((x >> (2 * k)) & 3));
            }
            let gap = Fp::from_u64(x >> 32) - Fp::from_u64(u64::from(u32::MAX));
            self.set(r, 38, gap.inv().ok_or(RvmError::Relation)?);
            for k in 8..d.width {
                self.set(r, 40 + k, Fp::ONE);
            }
        }
        for (j, &[coins, point, weight, out]) in c.equality.iter().enumerate() {
            let r = POWERS + j;
            let (mut x, mut w) = (c.get(point), c.get(weight));
            for k in 0..12 {
                let v = if k < 8 {
                    coins.at(k)
                } else {
                    [point, weight, out, out.at(1)][k - 8]
                };
                self.wire(c, EQ + j, k, v);
                self.ef(r, k, c.get(v));
                if k < 6 {
                    w *= Ef::ONE + c.get(v) * (x - Ef::ONE);
                    x = x.square();
                    if k % 2 == 1 {
                        self.ef(r, 12 + k / 2, x);
                        self.ef(r, 15 + k / 2, w);
                    }
                }
            }
        }
        Ok(())
    }
    fn arithmetic(&mut self, c: &Circuit) {
        for (j, g) in c.dots.iter().enumerate() {
            for (k, &v) in g.iter().enumerate() {
                self.wire(c, DOT + j / 2, 8 * (j % 2) + k, v);
            }
        }
        for (j, g) in c.sboxes.iter().enumerate() {
            let x = c.get(g[0]) + c.get(g[1]);
            self.ef(SBOX + j / 4, 12 + j % 4, x.square() * x);
            for (k, &v) in g.iter().enumerate() {
                self.wire(c, SBOX + j / 4, 4 * k + j % 4, v);
            }
        }
        for (j, g) in c.gates.iter().enumerate() {
            for (k, &v) in g.iter().enumerate() {
                self.wire(c, GATES + j / 4, 4 * (j % 4) + k, v);
            }
        }
        for k in 0..16 {
            self.wire(c, PUBLIC, k, Var(Region::Fixed, k));
        }
        for k in 0..256 {
            self.wire(c, CONST + k / 16, k % 16, Var(Region::Constant, k));
        }
    }
    fn image(&mut self) -> Digest {
        // Unused ports are singleton cycles. Group real uses in deterministic
        // encounter order, then forget every compiler identity.
        let mut dest: Vec<_> = (0..16 * (USED - FIRST)).collect();
        for group in self.cycles.values() {
            for (&a, &b) in group.iter().zip(group.iter().cycle().skip(1)) {
                dest[a] = b;
            }
        }
        let mut lanes = Vec::with_capacity(HASH * 12);
        for (j, &d) in dest.iter().enumerate() {
            self.set(FIRST + j / 16, 48 + j % 16, small(d).0[0]);
        }
        for chunk in dest.as_chunks::<4>().0 {
            lanes.push(Fp::from_u64(
                chunk.iter().rev().fold(0, |w, &x| (w << 16) + x as u64),
            ));
        }
        for k in 0..256 {
            lanes.push(self.values[slot(CONST + k / 16, 3 * (k % 16), LOG)]);
        }
        let mut state = [Fp::ZERO; 16];
        state[12] = air::HASH_TAG;
        for (p, chunk) in lanes.as_chunks::<12>().0.iter().enumerate() {
            state[..12].copy_from_slice(chunk);
            state = self.perm(p + 1, &state);
        }
        // The tape begins on the last image permutation. Its rate has
        // no circuit consumers and occupies four singleton cycles.
        for (k, &x) in state[..12].iter().enumerate() {
            self.set(FIRST, 12 + k, x);
        }
        core::array::from_fn(|k| state[k])
    }
}

fn lower(mut c: Circuit) -> Result<(Vec<Fp>, Digest)> {
    // Pure zero copies (including transcript padding) need no arithmetic
    // gate here. Bind every occurrence directly to the permanent zero
    // cycle. Only compiler identities participate, never witness values.
    let mut zeros = alloc::collections::BTreeSet::new();
    c.gates.retain(|&[x, y, z, out]| {
        if [x, y, z] == [Var::ZERO, Var::ONE, Var::ZERO] {
            zeros.insert(out);
            false
        } else {
            true
        }
    });
    // A final empty block exposes the last draw on the preceding row.
    if c.blocks.len() + 1 != CHAIN - TAPE
        || c.chain.len() != FOLDS / 3 - CHAIN
        || c.folds[0].len() != 30
        || c.folds[1].len() != 46
        || c.digits.len() != POWERS - DIGITS
        || c.equality.len() != FIRST - POWERS
        || c.dots.len().div_ceil(2) != SBOX - DOT
        || c.sboxes.len().div_ceil(4) != GATES - SBOX
        || c.gates.len() > (PUBLIC - GATES) * 4
        || c.constant_count() > 16 * (STEP - CONST)
    {
        return Err(RvmError::Statement);
    }
    // Group digit rows by width so all index and work checks are
    // contiguous. Wiring keeps every digit linked to its original draw.
    c.digits.sort_by_key(|d| core::cmp::Reverse(d.width));
    c.absorb(&[Ef::ZERO; 4]);
    let mut b = Builder {
        values: vec![Fp::ZERO; 64 * ROWS],
        cycles: BTreeMap::new(),
    };
    b.hashes(&c);
    b.queries(&c)?;
    b.arithmetic(&c);
    for id in zeros {
        if let Some(slots) = b.cycles.remove(&id) {
            b.cycles.entry(Var::ZERO).or_default().extend(slots);
        }
    }
    let digest = b.image();
    Ok((b.values, digest))
}

/// Directly lower the n20 verifier, keeping the program digest private.
///
/// # Errors
/// Reject a malformed n20 proof or any change in the fixed wiring image.
pub fn materialize(
    program: Digest,
    public: PublicInputs,
    bytes: &[u8],
) -> Result<(PublicInputs, Vec<Fp>)> {
    let key = Key {
        program,
        policy: Policy::SHRINK_N20,
        layout: Layout::SHRINK_N20,
    };
    proof::verify(&key, public, bytes)?;
    materialize_proved(&key, public, bytes)
}

/// Lower a freshly generated n20 proof for recursive proving. The caller
/// must verify the final proof before releasing it.
///
/// # Errors
/// Rejects a wrong key, malformed proof or changed wiring image.
pub fn materialize_proved(
    key: &Key,
    public: PublicInputs,
    bytes: &[u8],
) -> Result<(PublicInputs, Vec<Fp>)> {
    if key.policy != Policy::SHRINK_N20 || key.layout != Layout::SHRINK_N20 {
        return Err(RvmError::Statement);
    }
    let (outer, c) = recursion::shrink(key, public, &mut ProofReader::new(bytes))?;
    let (values, digest) = lower(c)?;
    if digest != IMAGE {
        return Err(RvmError::Statement);
    }
    Ok((outer, values))
}

const WIDTH: usize = MAIN_OPENINGS + COUNT;
fn extended(table: &[Fp], i: usize) -> [Ef; WIDTH] {
    let mut a = [Ef::ZERO; WIDTH];
    for (k, x) in a[..MAIN_OPENINGS].iter_mut().enumerate() {
        if i + k / 64 < ROWS {
            *x = Ef::from_base(table[slot(i + k / 64, k % 64, LOG)]);
        }
    }
    a[MAIN_OPENINGS..].copy_from_slice(&at_row(i));
    a
}
fn split(x: &[Ef; WIDTH]) -> (Row<Ef>, Selectors) {
    let main = core::array::from_fn(|j| x[j]);
    (
        proof::one_tree_row(&main),
        core::array::from_fn(|j| x[MAIN_OPENINGS + j]),
    )
}

fn copy_rows(table: &[Fp], coins: [Ef; 2]) -> (Vec<[Ef; WIDTH]>, Vec<[Ef; 2]>) {
    let mut leaves = vec![[Ef::ZERO, Ef::ONE]; ROWS * gkr::LEAVES];
    let rows = leaves
        .as_chunks_mut::<{ gkr::LEAVES }>()
        .0
        .par_iter_mut()
        .enumerate()
        .map(|(i, chunk)| {
            let a = extended(table, i);
            let (row, s) = split(&a);
            chunk[..24].copy_from_slice(&links(&row, &s, coins));
            a
        })
        .collect();
    (rows, leaves)
}

fn fold_rows(rows: &[[Ef; WIDTH]], r: Ef) -> Vec<[Ef; WIDTH]> {
    rows.as_chunks::<2>()
        .0
        .par_iter()
        .with_min_len(32)
        .map(|[a, b]| core::array::from_fn(|k| a[k] + r * (b[k] - a[k])))
        .collect()
}

/// One-tree machine reduction, before opening its commitment.
pub struct OneTreePrefix {
    /// Private lookup and zerocheck messages.
    pub bytes: Vec<u8>,
    /// Capacity after absorbing the openings.
    pub state: Digest,
    /// Public challenges and openings in transcript order.
    pub public: Vec<Ef>,
    /// Linear claim coefficients on the table in column-major order.
    pub weights: Vec<Ef>,
    /// Claimed inner product.
    pub value: Ef,
}

/// Batch the openings into one inner product with the table. Returns its
/// weights and value.
fn opening_weights(openings: &[Ef], eq: &[Ef], eta: Ef) -> (Vec<Ef>, Ef) {
    let mut powers = [Ef::ONE; MAIN_OPENINGS];
    for j in 1..MAIN_OPENINGS {
        powers[j] = powers[j - 1] * eta;
    }
    let value = openings.iter().zip(&powers).map(|(&x, &p)| x * p).sum();
    // The last openings read the first columns again, one row further.
    let mut dense = vec![Ef::ZERO; 64 * ROWS];
    let columns = dense.par_chunks_exact_mut(ROWS).enumerate();
    columns.for_each(|(col, column)| {
        for (shift, &power) in powers[col..].iter().step_by(64).enumerate() {
            for (weight, &e) in column[shift..].iter_mut().zip(eq) {
                *weight += power * e;
            }
        }
    });
    (dense, value)
}

/// Prove the copy sum and row identities. The caller supplies the seed
/// *after* the BEEP commitment and its four DEEP answers. Only private
/// GKR and zerocheck messages appear in the returned `bytes`. The public
/// PCS reduction already binds the seed and the 84 openings.
///
/// # Errors
/// Reject a false trace, degenerate challenge, or malformed input.
pub fn prefix(public: PublicInputs, table: &[Fp], seed: Digest) -> Result<OneTreePrefix> {
    if table.len() != 64 * ROWS {
        return Err(RvmError::Statement);
    }
    let words = public_words(public);
    let mut t = StageATranscript::new([TRANSCRIPT_TAG, Fp::ZERO, Fp::ZERO, Fp::ZERO]);
    t.absorb_fields(b"statement", 0, &statement(&words))?;
    let [x, y, z, w] = seed;
    t.absorb_fields(
        b"commit",
        0,
        &[Ef([x, y, z]), Ef::from_base(w), Ef::from_u64(COMMIT_TAG)],
    )?;
    let mut coins = [Ef::ZERO; 2];
    t.challenge_fields(b"copies", 0, &mut coins)?;
    let mut bytes = Vec::new();
    let mut timer = starkryoshka_transcript::phase("gkr");
    let (mut rows, leaves) = copy_rows(table, coins);
    let leaf = gkr::prove(&mut t, &mut bytes, leaves, LOG, Ef::ZERO, true)?;
    let alpha = t.challenge_field(b"alpha", 0)?;
    let weights = proof::batch(&leaf.term, leaf.lambda);
    let mut claim = proof::native::leaf_weight(alpha) * leaf.claim;
    let mut published = coins.to_vec();
    published.extend(leaf.term);
    published.extend([leaf.lambda, alpha]);
    timer.next("zc");
    let mut device = accelerator::start(ROWS, |a| {
        a.start(Job::Fixed(table, &words, coins, alpha, &weights))
    })?;
    for j in 0..LOG {
        let eq = eq_table(&leaf.row[j + 1..LOG]);
        let zero = || [Ef::ZERO; 9];
        let mut values = if let Some(d) = &mut device {
            d.samples(&eq, 0)?
        } else {
            rows.as_chunks::<2>()
                .0
                .par_iter()
                .zip(&eq)
                .with_min_len(8)
                .fold(zero, |mut sums, (pair, &w)| {
                    let mut a = pair[0];
                    let delta: [Ef; WIDTH] = core::array::from_fn(|k| pair[1][k] - a[k]);
                    for value in &mut sums {
                        let (row, s) = split(&a);
                        *value += w * evaluate(&row, &s, &words, coins, alpha, &weights);
                        for (x, &d) in a.iter_mut().zip(&delta) {
                            *x += d;
                        }
                    }
                    sums
                })
                .reduce(zero, |a, b| core::array::from_fn(|k| a[k] + b[k]))
        };
        if values[0] + leaf.row[j] * (values[1] - values[0]) != claim {
            return Err(RvmError::Relation);
        }
        interpolate(&mut values).ok_or(RvmError::Relation)?;
        let message: [Ef; 8] = core::array::from_fn(|k| values[k + 1]);
        bytes.extend(message.iter().flat_map(|x| x.to_be_bytes()));
        let r = proof::sumcheck_round(&mut t, b"zerocheck", j, &message, leaf.row[j], &mut claim)?;
        published.push(r);
        if device.is_some() {
            rows.truncate(eq.len());
            accelerator::fold(&mut device, r, eq.len(), rows.as_flattened_mut())?;
        } else {
            rows = fold_rows(&rows, r);
        }
    }
    let openings = &rows[0][..MAIN_OPENINGS];
    published.extend_from_slice(openings);
    t.absorb_fields(b"main", 0, openings)?;
    let eta = t.challenge_field(b"eta", 0)?;
    published.push(eta);
    let machine = published
        .as_slice()
        .try_into()
        .map_err(|_| RvmError::Encoding)?;
    if terminal(&words, machine) != claim {
        return Err(RvmError::Relation);
    }
    let (dense, value) = opening_weights(openings, &eq_table(&published[9..22]), eta);
    Ok(OneTreePrefix {
        bytes,
        state: t.state(),
        public: published,
        weights: dense,
        value,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use starkryoshka_adapter_common::ZkVmId;
    use starkryoshka_transcript::poseidon2::{Poseidon2, decode};

    #[test]
    fn fixed_image_and_geometry_across_guests() -> Result<()> {
        // Blank readers compile the verifier without requiring a proof for
        // each synthetic key. Exercise the real lowering and image hash.
        let mut reference = None;
        let mut state = [Fp::ZERO; 16];
        for _ in 0..17 {
            // Start with the zero program, then reproducible pseudorandom digests.
            let program = core::array::from_fn(|i| state[i]);
            let key = Key {
                program,
                policy: Policy::SHRINK_N20,
                layout: Layout::SHRINK_N20,
            };
            for (id, number) in [(ZkVmId::Zisk, 0), (ZkVmId::Sp1, 1), (ZkVmId::LeanVm, 3)] {
                assert_eq!(id as u8, number);
                let public = PublicInputs {
                    zkvm_id: id,
                    program_vkey: [7; 32],
                    public_values_hash: [11; 32],
                };
                let (outer, c) = recursion::shrink(&key, public, &mut ProofReader::blank())?;
                assert_eq!(outer.zkvm_id, id);
                assert_eq!(
                    outer.program_vkey,
                    crate::registry::step(&program, &public.program_vkey)
                );
                let shape = [
                    c.blocks.len(),
                    c.chain.len(),
                    c.folds[0].len(),
                    c.folds[1].len(),
                    c.digits.len(),
                    c.equality.len(),
                    c.dots.len(),
                    c.sboxes.len(),
                    c.gates.len(),
                    c.constant_count(),
                ];
                let (table, digest) = lower(c)?;
                assert_eq!(digest, IMAGE);
                assert_eq!((USED, ROWS, table.len()), (8114, 8192, 1 << 19));
                // Compare the actual cycle successors independently of the
                // digest. The public row still carries the guest's own words.
                let wiring: Vec<_> = (FIRST..USED)
                    .flat_map(|row| (48..64).map(move |col| slot(row, col, LOG)))
                    .map(|i| table[i])
                    .collect();
                if let Some((expected_shape, expected_wiring)) = &reference {
                    assert_eq!(&shape, expected_shape);
                    assert_eq!(&wiring, expected_wiring);
                } else {
                    reference = Some((shape, wiring));
                }
                for (i, word) in public_words(outer).into_iter().enumerate() {
                    assert_eq!(table[slot(PUBLIC, 12 + 3 * i, LOG)], word);
                }
            }
            Poseidon2::permute(&mut state);
        }
        Ok(())
    }

    fn production() -> Result<(PublicInputs, Vec<Fp>)> {
        let program = decode(include_bytes!("../../fixtures/shrink_n20.program"))
            .ok_or(RvmError::Encoding)?;
        let raw = include_bytes!("../../fixtures/shrink_n20.statement");
        let public = PublicInputs {
            zkvm_id: ZkVmId::LeanVm,
            program_vkey: core::array::from_fn(|k| raw[1 + k]),
            public_values_hash: core::array::from_fn(|k| raw[33 + k]),
        };
        materialize(
            program,
            public,
            include_bytes!("../../fixtures/shrink_n20.bin"),
        )
    }

    #[test]
    fn altered_wires_do_not_balance() -> Result<()> {
        let (public, mut table) = production()?;
        let seed = [Fp::ONE, Fp::TWO, Fp::ZERO, Fp::ONE];
        // A successor, an input of I-5, a query index, and lane 15
        // of the first base leaf each break a different link.
        for (row, col) in [(FIRST, 48), (STEP, 0), (QUERY, 15), (FOLDS, 15)] {
            let at = slot(row, col, LOG);
            table[at] += Fp::ONE;
            assert!(
                matches!(prefix(public, &table, seed), Err(RvmError::Relation)),
                "row {row} lane {col}"
            );
            table[at] -= Fp::ONE;
        }
        Ok(())
    }

    #[test]
    fn production_rows() -> Result<()> {
        let (outer, t) = production()?;
        let a = Ef([Fp::from_u64(27), Fp::ONE, Fp::TWO]);
        let coins = [a.square(), a.pow(13)];
        let terms = air::Batch {
            num: [Ef::ZERO; 24],
            den: [Ef::ZERO; 24],
            rest: Ef::ZERO,
        };
        let mut map = BTreeMap::<[u64; 3], Ef>::new();
        let mut sums = [Ef::ZERO; 2];
        let mut denoms = Vec::new();
        let mut nums = Vec::new();
        for i in 0..ROWS {
            let (row, s) = split(&extended(&t, i));
            assert_eq!(
                evaluate(&row, &s, &public_words(outer), coins, a, &terms),
                Ef::ZERO,
                "row {i}"
            );
            for (j, [n, d]) in links(&row, &s, coins).into_iter().enumerate() {
                if n != Ef::ZERO {
                    if j >= 16 {
                        *map.entry(d.0.map(Fp::as_u64)).or_default() += n;
                    }
                    denoms.push(d);
                    nums.push((j, n));
                }
            }
        }
        map.retain(|_, v| *v != Ef::ZERO);
        assert!(map.is_empty(), "{} unmatched packets", map.len());
        let mut scratch = vec![Ef::ZERO; denoms.len()];
        Ef::batch_inv_in_place(&mut denoms, &mut scratch).map_err(|_| RvmError::Relation)?;
        for ((k, x), d) in nums.into_iter().zip(denoms) {
            sums[usize::from(k >= 16)] += x * d;
        }
        assert_eq!(sums, [Ef::ZERO; 2]);
        let transcript = prefix(outer, &t, [Fp::ONE, Fp::TWO, Fp::ZERO, Fp::ONE])?;
        assert_eq!(transcript.public.len(), 107);
        assert_eq!(transcript.bytes.len(), (90 * 4 + 13 * 8) * 24);
        assert_eq!(
            transcript.value,
            t.iter()
                .zip(&transcript.weights)
                .map(|(&x, &w)| w * x)
                .sum::<Ef>()
        );
        Ok(())
    }
}
