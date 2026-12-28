//! Commit in transcript order. Rebuild one pair at a time for openings
//! so four n26 trees are never resident together.
use super::{
    Air, Batch, Coins, Commitment, DEGREE, Digest, Early, Ef, Fp, Key, Lookup, Openings, Point,
    PublicInputs, QUOTIENT, Relation, Result, RvmError, StageA, StageATranscript, batch, begin,
    bind_quotient, continuation, encode, finish, horner, main_coins, second_bus, sumcheck_round,
};
use crate::{
    air::Native,
    layout::COLS,
    poly::{eq_table, interpolate},
    proof::prover::weights,
};
use alloc::{borrow::Cow, vec, vec::Vec};
use rayon::prelude::*;
use starkryoshka_transcript::prover_pool;
use starkryoshka_whir::Committed;

/// Witness phases. Each table has 64 columns in column-major order.
/// At n26 the base pair is regenerated for opening after the late pair is released.
pub trait Prover {
    /// Fixed wiring, then main. The result must be deterministic.
    ///
    /// # Errors
    /// Rejects an inadmissible witness.
    fn base(&self) -> Result<[Vec<Fp>; 2]>;
    /// Aggregate quotients in node order, before z and w exist.
    ///
    /// # Errors
    /// Rejects an invalid arithmetic witness.
    fn quotient(&self, early: &Early) -> Result<[Ef; QUOTIENT]>;
    /// First lookup sums and point evaluations.
    ///
    /// # Errors
    /// Rejects a pole or invalid witness.
    fn first(&self, point: &Point) -> Result<Vec<Fp>>;
    /// Second lookup sums over the now committed late values.
    ///
    /// # Errors
    /// Rejects a pole or invalid witness.
    fn second(&self, point: &Point, first: &[Fp], bus: &Lookup) -> Result<Vec<Fp>>;
}

/// Commit to the wiring independently at registration.
///
/// # Errors
/// Rejects a table of the wrong size.
pub fn fixed_commitment(air: &impl Air, fixed: &[Fp]) -> Result<Commitment> {
    let policy = air.schedule();
    prover_pool()?.install(|| commit(policy, fixed))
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
fn folded(tables: [&[Fp]; 4], r: usize, folds: &[Ef]) -> Openings {
    tables.map(|table| {
        let height = table.len() / COLS;
        core::array::from_fn(|col| {
            let start = (col % COLS) * height;
            let offset = r * folds.len() + col / COLS;
            let values = &table[start + offset..start + height.min(offset + folds.len())];
            if folds.len() == 1 {
                // Empty point, so the only equality weight is one. The
                // shifted column of the last row has an empty slice.
                return Ef::from_base(values.first().copied().unwrap_or_default());
            }
            values.iter().zip(folds).map(|(&v, &e)| e * v).sum()
        })
    })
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

fn zerocheck(
    t: &mut StageATranscript,
    out: &mut Vec<u8>,
    tables: [&[Fp]; 4],
    air: &(impl Air + Sync),
    relation: &Relation,
) -> Result<(Vec<Ef>, Openings)> {
    let height = row_variables(air.schedule().log_degree)?;
    let mut target = vec![Ef::ZERO; height];
    t.challenge_fields(b"row", 0, &mut target)?;
    let mut point = Vec::with_capacity(height);
    let mut claim = Ef::ZERO;
    let mut cache = Vec::<Openings>::new();
    for (j, &rho) in target.iter().enumerate() {
        #[cfg(test)]
        if height == 20 {
            extern crate std;
            std::println!("n26 zerocheck round {}", j + 1);
        }
        let eq = eq_table(&target[j + 1..]);
        let folds = if j <= LAZY {
            eq_table(&point)
        } else {
            Vec::new()
        };
        let row = |r| {
            if j <= LAZY {
                folded(tables, r, &folds)
            } else {
                cache[r]
            }
        };
        // The field sums are exact. Only the final coefficients go into
        // the transcript, in the same order for every worker count.
        let zero = || [Ef::ZERO; DEGREE + 1];
        let mut values = eq
            .par_iter()
            .enumerate()
            .with_min_len(8)
            .fold(zero, |mut sums, (i, &weight)| {
                let mut at = row(2 * i);
                let mut step = row(2 * i + 1);
                difference(&at, &mut step);
                for (index, v) in sums.iter_mut().enumerate() {
                    if index != 0 {
                        starkryoshka_field::packed::advance(
                            at.as_flattened_mut(),
                            step.as_flattened(),
                        );
                    }
                    *v += weight * air.evaluate(&mut Native, &at, relation);
                }
                sums
            })
            .reduce(zero, |a, b| core::array::from_fn(|i| a[i] + b[i]));
        if values[0] + rho * (values[1] - values[0]) != claim {
            return Err(RvmError::Relation);
        }
        interpolate(&mut values).ok_or(RvmError::Statement)?;
        let message = &values[1..];
        for &v in message {
            out.extend(v.to_be_bytes());
        }
        let coin = sumcheck_round(t, b"zerocheck", j, message, rho, &mut claim)?;
        if j >= LAZY {
            cache = (0..eq.len())
                .into_par_iter()
                .with_min_len(8)
                .map(|i| {
                    let mut left = row(2 * i);
                    let mut step = row(2 * i + 1);
                    difference(&left, &mut step);
                    for (x, &delta) in left.as_flattened_mut().iter_mut().zip(step.as_flattened()) {
                        *x += coin * delta;
                    }
                    left
                })
                .collect();
        }
        point.push(coin);
    }
    let open = cache.pop().ok_or(RvmError::Statement)?;
    if air.evaluate(&mut Native, &open, relation) != claim {
        return Err(RvmError::Relation);
    }
    Ok((point, open))
}

fn commit_pair<'a>(
    policy: super::Schedule,
    setup: &'a [Fp],
    witness: &'a [Fp],
) -> Result<Committed<'a, StageA>> {
    Committed::commit_setup(policy, setup)
        .and_then(|s| s.attach_witness(witness))
        .map_err(|_| RvmError::Whir)
}

impl Batch<'_> {
    fn prove_pair(
        &self,
        index: usize,
        context: Digest,
        [setup, witness]: [&[Fp]; 2],
        cached: Option<Committed<'_, StageA>>,
    ) -> Result<Vec<u8>> {
        let trees = match cached {
            Some(trees) => trees,
            None => commit_pair(self.policy, setup, witness)?,
        };
        let (w, s) = trees.roots();
        if self.commitments[index] != (s, setup[0])
            || self.commitments[index + 1] != (w, witness[0])
        {
            return Err(RvmError::Statement);
        }
        let proof = trees
            .prove_direct_dual(
                context,
                &weights(eq_table(self.point), self.eta),
                Ef::from_base(witness[0]),
                Ef::from_base(setup[0]),
                horner(&self.open[index + 1], self.eta),
                horner(&self.open[index], self.eta),
            )
            .map_err(|_| RvmError::Whir)?;
        Ok(proof.encode())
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
    prover_pool()?.install(|| {
        let schedule = air.schedule();
        let keep = schedule.log_degree <= super::N22.log_degree
            && schedule.log_degree.saturating_add(schedule.log_inv_rate) <= 26;
        run(air, key, public, witness, keep, |t, early| {
            let q = witness.quotient(early)?;
            Ok((bind_quotient(t, &q)?, q))
        })
    })
}

pub(super) fn run(
    air: &(impl Air + Sync),
    key: &Key,
    public: PublicInputs,
    witness: &impl Prover,
    keep: bool,
    quotient: impl FnOnce(&mut StageATranscript, &Early) -> Result<([Ef; 2], [Ef; QUOTIENT])>,
) -> Result<Vec<u8>> {
    let policy = air.schedule();
    let mut t = begin(air, key, public)?;
    let mut out = Vec::new();
    // Four n22 tables use 128 MiB. Their pruned trees fit alongside them.
    // At n26 release commitments immediately and rebuild one pair at a time.
    let resident = keep.then(|| witness.base()).transpose()?;
    let base_tables = || match &resident {
        Some(tables) => Ok(Cow::Borrowed(tables)),
        None => witness.base().map(Cow::Owned),
    };
    let (main, base_trees) = if let Some([fixed, main]) = &resident {
        let trees = commit_pair(policy, fixed, main)?;
        ((trees.roots().0, main[0]), Some(trees))
    } else {
        (commit(policy, &witness.base()?[1])?, None)
    };
    #[cfg(test)]
    if policy.log_degree == 26 {
        extern crate std;
        std::println!("n26 committed main");
    }
    send(&mut out, main);
    let early = main_coins(&mut t, main)?;
    let (coords, q) = quotient(&mut t, &early)?;
    for v in q {
        out.extend(v.to_be_bytes());
    }
    let point = Point::new(&mut Native, early, coords, &q);
    let first = witness.first(&point)?;
    let staged = Committed::<StageA>::commit_setup(policy, &first).map_err(|_| RvmError::Whir)?;
    let one = (staged.root(), first[0]);
    let staged = keep.then_some(staged);
    send(&mut out, one);
    #[cfg(test)]
    if policy.log_degree == 26 {
        extern crate std;
        std::println!("n26 committed late-1");
    }
    let bus = second_bus(&mut t, one)?;
    let second = witness.second(&point, &first, &bus)?;
    let (two, late_trees) = if let Some(staged) = staged {
        let trees = staged.attach_witness(&second).map_err(|_| RvmError::Whir)?;
        ((trees.roots().0, second[0]), Some(trees))
    } else {
        (commit(policy, &second)?, None)
    };
    send(&mut out, two);
    let relation = finish(&mut t, public, point, bus, two)?;
    let base = base_tables()?;
    if base.iter().any(|v| v.len() != 1 << policy.log_degree) {
        return Err(RvmError::Statement);
    }
    let (point, open) = zerocheck(
        &mut t,
        &mut out,
        [&base[0], &base[1], &first, &second],
        air,
        &relation,
    )?;
    drop(base);
    for &v in open.as_flattened() {
        out.extend(v.to_be_bytes());
    }
    let (eta, context) = batch(&mut t, &open)?;
    let batch = Batch {
        policy,
        point: &point,
        eta,
        open: &open,
        commitments: [key.fixed, main, one, two],
    };
    #[cfg(test)]
    if policy.log_degree == 26 {
        extern crate std;
        std::println!("n26 opening late tables");
    }
    let late = batch.prove_pair(2, context, [&first, &second], late_trees)?;
    drop((first, second));
    let state = batch.verify_pair(2, context, &late)?;
    out.extend(
        u32::try_from(late.len())
            .map_err(|_| RvmError::Encoding)?
            .to_be_bytes(),
    );
    out.extend(late);
    #[cfg(test)]
    if policy.log_degree == 26 {
        extern crate std;
        std::println!("n26 opening base tables");
    }
    let base = base_tables()?;
    out.extend(batch.prove_pair(0, continuation(state), [&base[0], &base[1]], base_trees)?);
    Ok(out)
}
