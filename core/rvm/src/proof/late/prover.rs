//! Commit each table once. Large trees spill to anonymous scratch files
//! while all four coefficient tables stay available to the prover.
use super::{
    Air, Batch, Coins, Commitment, DEGREE, Digest, Early, Ef, Fp, Key, Lookup, Openings, Point,
    PublicInputs, QUOTIENT, RegisteredTable, Relation, Result, RvmError, StageA, StageATranscript,
    batch, begin, bind_quotient, continuation, encode, finish, horner, main_coins, second_bus,
    sumcheck_round,
};
use crate::{
    accelerator::{self, Job},
    air::Native,
    layout::COLS,
    poly::{eq_table, interpolate},
    proof::{prover::weights, prover_arith::ProverArith},
};
use alloc::{sync::Arc, vec, vec::Vec};
use rayon::prelude::*;
use starkryoshka_transcript::prover_pool;
use starkryoshka_whir::{Committed, SharedSetup, StagedSetup, Tensor};

/// The same base columns feed both late phases, zerocheck and the opening.
pub struct BaseTables {
    /// Fixed wiring followed by main, in column-major order.
    pub columns: [Arc<Vec<Fp>>; 2],
    /// Number of rows before padding.
    pub rows: usize,
}

/// Base columns and optional challenge-independent first table, consumed once.
pub type Prepared = (BaseTables, Option<Vec<Fp>>);

/// Witness phases. Each table has 64 columns in column-major order.
pub trait Prover {
    /// Expected number of completed arithmetic cells for leanVM.
    fn cell_count(&self) -> Option<usize> {
        None
    }
    /// Fixed wiring, then main. The result must be deterministic.
    ///
    /// # Errors
    /// Rejects an inadmissible witness.
    fn base(&self) -> Result<BaseTables>;
    /// Like [`Self::base`], but take over the table of an earlier proof of
    /// the same program if the compiler's fingerprint matches. Otherwise it
    /// builds both tables, and the caller has to compare them. Also returns
    /// the fixed table in the form to register.
    ///
    /// `registered` must belong to this very program, see [`RegisteredTable`].
    ///
    /// # Errors
    /// Same as [`Self::base`].
    fn base_with(
        &self,
        _registered: Option<&RegisteredTable>,
    ) -> Result<(BaseTables, RegisteredTable)> {
        let base = self.base()?;
        let table = RegisteredTable::new(base.columns[0].clone());
        Ok((base, table))
    }
    /// Compile challenge-independent first columns together with main when possible.
    ///
    /// # Errors
    /// Propagates base compilation errors.
    fn prepare(&self) -> Result<Prepared> {
        Ok((self.base()?, None))
    }
    /// Aggregate quotients in node order, before z and w exist.
    ///
    /// # Errors
    /// Rejects an invalid arithmetic witness.
    fn quotient(&self, early: &Early) -> Result<[Ef; QUOTIENT]>;
    /// First lookup sums and point evaluations.
    ///
    /// # Errors
    /// Rejects a pole or invalid witness.
    fn first(&self, base: &BaseTables, point: &Point) -> Result<Vec<Fp>>;
    /// Second lookup sums over the now committed late values.
    ///
    /// # Errors
    /// Rejects a pole or invalid witness.
    fn second(
        &self,
        base: &BaseTables,
        point: &Point,
        first: &[Fp],
        bus: &Lookup,
    ) -> Result<Vec<Fp>>;
    /// Take back the base tables of a finished proof. Unmapping hundreds of
    /// MiB takes tens of milliseconds, so the default does it on a thread of
    /// its own.
    fn release(&self, base: BaseTables) {
        extern crate std;
        // Without a thread, the closure and its tables drop right here.
        let _ = std::thread::Builder::new().spawn(move || drop(base));
    }
}

/// Commit to the wiring independently at registration.
///
/// # Errors
/// Rejects a table of the wrong size.
pub fn fixed_commitment(air: &impl Air, fixed: &[Fp]) -> Result<Commitment> {
    let policy = air.schedule();
    prover_pool()?.install(|| commit(policy, fixed))
}

fn resident(schedule: super::Schedule) -> bool {
    schedule.log_degree <= super::N22.log_degree
        && schedule.log_degree.saturating_add(schedule.log_inv_rate) <= 26
}

/// Immutable public wiring for repeated proofs under one schedule, with any
/// work per round. A relation and its [`MoreWork`](super::MoreWork) therefore
/// share one handle.
/// Large trees keep one anonymous scratch file until the handle is dropped.
pub struct FixedCommitment(SharedSetup);

impl FixedCommitment {
    /// Register the fixed columns once, independently of any witness challenges.
    ///
    /// # Errors
    /// Rejects malformed tables, invalid parameters or scratch I/O failures.
    pub fn new(air: &impl Air, fixed: impl Into<Arc<Vec<Fp>>>) -> Result<Self> {
        let schedule = air.schedule();
        let table = fixed.into();
        prover_pool()?.install(|| {
            SharedSetup::new(schedule, table, !resident(schedule))
                .map(Self)
                .map_err(|_| RvmError::Whir)
        })
    }

    /// The same root and first coefficient as [`fixed_commitment`].
    #[must_use]
    pub fn commitment(&self) -> Commitment {
        (self.0.staged().root(), self.0.table()[0])
    }
}

// Inside run, keep every commitment on the caller's selected pool.
fn commit(policy: super::Schedule, table: &[Fp]) -> Result<Commitment> {
    let tree = Committed::<StageA>::commit_setup(policy, table).map_err(|_| RvmError::Whir)?;
    Ok((tree.root(), table[0]))
}

fn send(out: &mut Vec<u8>, (root, first): Commitment) {
    out.extend(encode(root));
    out.extend(first.to_be_bytes());
}

// Compute the first rounds directly from the four borrowed base-field
// tables. After five folds, even 336 extension cells per row fit in 252 MiB.
// Gather consecutive pairs while the source cache lines are hot. A
// shifted column has an implicit zero just past its last row.
fn gather(tables: [&[Fp]; 4], start: usize, folds: &[Ef], rows: &mut [Openings]) {
    for (index, table) in tables.iter().enumerate() {
        let height = table.len() / COLS;
        for col in 0..super::MAIN_OPENINGS {
            let base = col % COLS * height;
            let shifted = col / COLS;
            let column = &table[base..base + height];
            for (r, row) in rows.iter_mut().enumerate() {
                let offset = (start + r) * folds.len() + shifted;
                let values = &column[offset..height.min(offset + folds.len())];
                row[index][col] = if folds.len() == 1 {
                    Ef::from_base(values.first().copied().unwrap_or_default())
                } else {
                    values.iter().zip(folds).map(|(&v, &e)| e * v).sum()
                };
            }
        }
    }
}

fn difference(a: &Openings, b: &mut Openings) {
    for (dst, &v) in b.as_flattened_mut().iter_mut().zip(a.as_flattened()) {
        *dst -= v;
    }
}

const LAZY: usize = 4;

// Six variables select the 64 columns. The fifth row fold creates the
// cache from which zerocheck reads the final opening.
fn row_variables(log_degree: u32) -> Result<usize> {
    let height = log_degree.saturating_sub(6) as usize;
    if height <= LAZY {
        return Err(RvmError::Statement);
    }
    Ok(height)
}

#[test]
fn zerocheck_requires_five_row_variables() {
    assert_eq!(row_variables(5), Err(RvmError::Statement));
    assert_eq!(row_variables(10), Err(RvmError::Statement));
    assert_eq!(row_variables(11), Ok(5));
}

fn sample_block(
    air: &impl Air,
    relation: &Relation,
    rows: &[Openings],
    weights: &[Ef],
    omit: usize,
) -> [Ef; DEGREE + 1] {
    let mut sums = [Ef::ZERO; DEGREE + 1];
    for (pair, &weight) in rows.as_chunks::<2>().0.iter().zip(weights) {
        let mut at = pair[0];
        let mut step = pair[1];
        // Repeated padding has a constant restriction. Check the
        // entire pair including shifted columns, not only flags.
        if at == step {
            if omit != 2 {
                let term = weight * air.evaluate(&mut ProverArith, &at, relation);
                for v in &mut sums {
                    *v += term;
                }
            }
            continue;
        }
        difference(&at, &mut step);
        let line = air.samples(&mut ProverArith, &mut at, &step, relation, omit);
        for (v, y) in sums.iter_mut().zip(line) {
            *v += weight * y;
        }
    }
    sums
}

fn fold_rows(cache: &[Openings], coin: Ef) -> Vec<Openings> {
    (0..cache.len() / 2)
        .into_par_iter()
        .with_min_len(8)
        .map(|i| {
            let mut left = cache[2 * i];
            let mut step = cache[2 * i + 1];
            difference(&left, &mut step);
            for (x, &delta) in left.as_flattened_mut().iter_mut().zip(step.as_flattened()) {
                *x += coin * delta;
            }
            left
        })
        .collect()
}

fn zerocheck(
    t: &mut StageATranscript,
    out: &mut Vec<u8>,
    tables: [&[Fp]; 4],
    handles: [Option<&dyn starkryoshka_whir::accelerator::Resident>; 4],
    air: &(impl Air + Sync),
    relation: &Relation,
) -> Result<(Vec<Ef>, Openings)> {
    const BLOCK: usize = 8;
    const EMPTY: Openings = [[Ef::ZERO; super::MAIN_OPENINGS]; 4];
    let height = row_variables(air.schedule().log_degree)?;
    let mut target = vec![Ef::ZERO; height];
    t.challenge_fields(b"row", 0, &mut target)?;
    let mut point = Vec::with_capacity(height);
    let mut claim = Ef::ZERO;
    let mut cache = Vec::<Openings>::new();
    let mut device = accelerator::start(1 << height, |a| {
        a.committed(Job::Late(air.shape().as_ref(), relation, tables), &handles)
    })?;
    if device.is_none() && tables.iter().any(|t| t.is_empty()) {
        return Err(RvmError::Relation);
    }
    for (j, &rho) in target.iter().enumerate() {
        #[cfg(test)]
        if height == 20 {
            extern crate std;
            std::println!("n26 zerocheck round {}", j + 1);
        }
        let eq = eq_table(&target[j + 1..]);
        let folds = if device.is_none() && cache.is_empty() {
            eq_table(&point)
        } else {
            Vec::new()
        };
        if device.is_none() && cache.is_empty() && j == LAZY {
            // Reuse this gather for the fold. The 504 MiB cache shrinks
            // by half after each challenge.
            cache = vec![EMPTY; 2 * eq.len()];
            cache
                .par_chunks_mut(BLOCK)
                .enumerate()
                .for_each(|(i, rows)| gather(tables, i * BLOCK, &folds, rows));
        }
        let omit = if j == 0 {
            2
        } else {
            usize::from(rho != Ef::ZERO)
        };
        let zero = || [Ef::ZERO; DEGREE + 1];
        let mut values = if let Some(d) = &mut device {
            d.samples(&eq, if j == 0 { 3 } else { 1 << omit })?
        } else {
            eq.par_chunks(BLOCK / 2)
                .enumerate()
                .map_init(
                    || vec![EMPTY; BLOCK],
                    |buf, (block, weights)| {
                        let start = block * BLOCK;
                        let count = weights.len() * 2;
                        let rows = if cache.is_empty() {
                            gather(tables, start, &folds, &mut buf[..count]);
                            &buf[..count]
                        } else {
                            &cache[start..start + count]
                        };
                        sample_block(air, relation, rows, weights, omit)
                    },
                )
                .reduce(zero, |a, b| core::array::from_fn(|i| a[i] + b[i]))
        };
        if j != 0 {
            if let Some(inv) = rho.inv() {
                values[1] = values[0] + (claim - values[0]) * inv;
            } else {
                values[0] = claim;
            }
        }
        interpolate(&mut values).ok_or(RvmError::Statement)?;
        let message = &values[1..];
        for &v in message {
            out.extend(v.to_be_bytes());
        }
        let coin = sumcheck_round(t, b"zerocheck", j, message, rho, &mut claim)?;
        if device.is_some() {
            if eq.len() == accelerator::TAIL {
                cache.resize(accelerator::TAIL, EMPTY);
            }
            accelerator::fold(
                &mut device,
                coin,
                eq.len(),
                cache.as_flattened_mut().as_flattened_mut(),
            )?;
        } else if !cache.is_empty() {
            cache = fold_rows(&cache, coin);
        }
        point.push(coin);
    }
    let open = cache.pop().ok_or(RvmError::Statement)?;
    if air.evaluate(&mut Native, &open, relation) != claim {
        return Err(RvmError::Relation);
    }
    Ok((point, open))
}

fn attach<'a>(
    setup: StagedSetup<'a, StageA>,
    witness: &'a [Fp],
    keep: bool,
) -> Result<Committed<'a, StageA>> {
    if keep {
        setup.attach_stage_a(witness)
    } else {
        setup.attach_spilled(witness)
    }
    .map_err(|_| RvmError::Whir)
}

impl Batch<'_> {
    fn prove_pair(
        &self,
        index: usize,
        context: Digest,
        [setup, witness]: [Fp; 2],
        weights: &[Tensor<'_>],
        trees: Committed<'_, StageA>,
    ) -> Result<(Vec<u8>, Digest)> {
        let (w, s) = trees.roots();
        if self.commitments[index] != (s, setup) || self.commitments[index + 1] != (w, witness) {
            return Err(RvmError::Statement);
        }
        let (proof, state) = trees
            .prove_direct_dual_state(
                context,
                weights,
                Ef::from_base(witness),
                Ef::from_base(setup),
                horner(&self.open[index + 1], self.eta),
                horner(&self.open[index], self.eta),
            )
            .map_err(|_| RvmError::Whir)?;
        Ok((proof.encode(), state))
    }
}

/// Prove the four-table relation.
///
/// # Errors
/// Rejects an invalid key, malformed table or unsatisfied relation.
pub fn prove(
    air: &(impl Air + Sync),
    key: &Key,
    public: PublicInputs,
    witness: &(impl Prover + Sync),
) -> Result<Vec<u8>> {
    prove_inner(air, key, public, witness, None, None)
}

/// As [`prove`], reusing public wiring from registration.
///
/// # Errors
/// Also rejects a different fixed table, root or first coefficient, and a
/// schedule that differs in more than its work per round.
pub fn prove_with_fixed(
    air: &(impl Air + Sync),
    key: &Key,
    public: PublicInputs,
    witness: &(impl Prover + Sync),
    fixed: &FixedCommitment,
) -> Result<Vec<u8>> {
    prove_inner(air, key, public, witness, Some(fixed), None)
}

/// Prove from tables already built during admission or registration.
/// Supply the result of preparing this same witness. Shared wiring is
/// checked against the registration just as in [`prove_with_fixed`].
///
/// # Errors
/// Rejects invalid dimensions, registration or relation.
pub fn prove_prepared(
    air: &(impl Air + Sync),
    key: &Key,
    public: PublicInputs,
    witness: &(impl Prover + Sync),
    fixed: Option<&FixedCommitment>,
    prepared: Prepared,
) -> Result<Vec<u8>> {
    prove_inner(air, key, public, witness, fixed, Some(prepared))
}

fn prove_inner(
    air: &(impl Air + Sync),
    key: &Key,
    public: PublicInputs,
    witness: &(impl Prover + Sync),
    fixed: Option<&FixedCommitment>,
    prepared: Option<Prepared>,
) -> Result<Vec<u8>> {
    prover_pool()?.install(|| {
        run(
            air,
            key,
            public,
            (witness, prepared),
            resident(air.schedule()),
            fixed,
            |t, early| {
                let q = witness.quotient(early)?;
                Ok((bind_quotient(t, &q)?, q))
            },
        )
    })
}

fn prepare(
    witness: &impl Prover,
    tables: Option<Prepared>,
    policy: super::Schedule,
) -> Result<Prepared> {
    let (base, prepared) = match tables {
        Some(tables) => tables,
        None => witness.prepare()?,
    };
    let len = 1usize << policy.log_degree;
    if base.columns.iter().any(|c| c.len() != len)
        || base.rows > len / COLS
        || prepared.as_ref().is_some_and(|c| c.len() != len)
    {
        return Err(RvmError::Statement);
    }
    Ok((base, prepared))
}

fn share_fixed(shared: Option<&FixedCommitment>, fixed: &mut Arc<Vec<Fp>>) -> Result<()> {
    if let Some(handle) = shared {
        if !Arc::ptr_eq(fixed, handle.0.table()) && fixed != handle.0.table() {
            return Err(RvmError::Statement);
        }
        // Release the compiler's duplicate 512 MiB before building the late tables.
        *fixed = Arc::clone(handle.0.table());
    }
    Ok(())
}

pub(super) fn run(
    air: &(impl Air + Sync),
    key: &Key,
    public: PublicInputs,
    (witness, tables): (&impl Prover, Option<Prepared>),
    keep: bool,
    shared: Option<&FixedCommitment>,
    quotient: impl FnOnce(&mut StageATranscript, &Early) -> Result<([Ef; 2], [Ef; QUOTIENT])>,
) -> Result<Vec<u8>> {
    let mut timer = starkryoshka_transcript::phase("prep");
    let policy = air.schedule();
    let mut t = begin(air, key, public)?;
    let mut out = Vec::new();
    let (mut base, prepared) = prepare(witness, tables, policy)?;
    timer.next("commit");
    share_fixed(shared, &mut base.columns[0])?;
    let setup = if let Some(handle) = shared {
        let staged = handle.0.staged_for(policy);
        staged.map_err(|_| RvmError::Statement)?
    } else {
        Committed::<StageA>::commit_setup(policy, &base.columns[0]).map_err(|_| RvmError::Whir)?
    };
    let [fixed, values] = &base.columns;
    if (setup.root(), fixed[0]) != key.fixed {
        return Err(RvmError::Statement);
    }
    let base_trees = attach(setup, values, keep)?;
    let main = (base_trees.roots().0, values[0]);
    send(&mut out, main);
    let early = main_coins(&mut t, main)?;
    timer.next("quotient");
    let (coords, q) = quotient(&mut t, &early)?;
    for v in q {
        out.extend(v.to_be_bytes());
    }
    let point = Point::new(&mut Native, early, coords, &q);
    timer.next("first");
    let job = witness
        .cell_count()
        .filter(|_| prepared.is_none())
        .map(|cells| accelerator::Lookup::First(fixed, base.rows, cells, &point));
    let (first, source, head) = accelerator::generate(job, &base_trees.residents(), || {
        prepared.map_or_else(|| witness.first(&base, &point), Ok)
    })?;
    timer.next("commit");
    let staged = source.setup(policy, &first)?;
    let one = (staged.root(), head);
    send(&mut out, one);
    let bus = second_bus(&mut t, one)?;
    timer.next("second");
    let [f, m] = base_trees.residents();
    let shape = air.shape();
    let job = accelerator::Lookup::Second(shape.as_ref(), base.rows, &point, &bus);
    let (second, source, head) =
        accelerator::generate(Some(job), &[f, m, staged.resident()], || {
            if first.is_empty() {
                return Err(RvmError::Relation);
            }
            witness.second(&base, &point, &first, &bus)
        })?;
    timer.next("commit");
    let late_trees = source.attach(staged, policy, &second, !keep)?;
    let two = (late_trees.roots().0, head);
    send(&mut out, two);
    let relation = finish(&mut t, public, point, bus, two)?;
    timer.next("zc");
    let [fixed_tree, main_tree] = base_trees.residents();
    let [first_tree, second_tree] = late_trees.residents();
    let (point, open) = zerocheck(
        &mut t,
        &mut out,
        [fixed, values, &first, &second],
        [fixed_tree, main_tree, first_tree, second_tree],
        air,
        &relation,
    )?;
    for &v in open.as_flattened() {
        out.extend(v.to_be_bytes());
    }
    timer.next("whir");
    let (eta, context) = batch(&mut t, &open)?;
    let batch = Batch {
        policy,
        point: &point,
        eta,
        open: &open,
        commitments: [key.fixed, main, one, two],
    };
    // Both openings share the point and batching challenge.
    let weights = weights(eq_table(&point), eta);
    let (late, state) = batch.prove_pair(2, context, [one.1, two.1], &weights, late_trees)?;
    #[cfg(test)]
    assert_eq!(state, batch.verify_pair(2, context, &late)?);
    drop((first, second));
    let length = u32::try_from(late.len()).map_err(|_| RvmError::Encoding)?;
    out.extend(length.to_be_bytes());
    out.extend(late);
    out.extend(
        batch
            .prove_pair(
                0,
                continuation(state),
                [fixed[0], values[0]],
                &weights,
                base_trees,
            )?
            .0,
    );
    witness.release(base);
    Ok(out)
}
