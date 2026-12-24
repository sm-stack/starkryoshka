//! Host-side WHIR commitments and compact proof writer.
use super::{
    Backend, Claim, Coins, Ef, Error, Fp, LinearClaim, Proof, Queries, Result, SETUP, Statement,
    WhirParams, base_point, horner, interpolate, ood, rank::Rank, root, round, sample_zk_mask,
    sumcheck, tree_id,
};
use rayon::prelude::*;
fn fold(table: &mut Vec<Ef>, coin: Ef) {
    for j in 0..table.len() / 2 {
        table[j] = interpolate(table[2 * j], table[2 * j + 1], coin);
    }
    table.truncate(table.len() / 2);
}

/// Evaluate a Boolean table with the low variable first.
///
/// # Errors
/// Fails for an inconsistent dimension.
pub fn evaluate<T: Copy + Into<Ef>>(table: &[T], point: &[Ef]) -> Result<Ef> {
    if !table.len().is_power_of_two() || table.len().trailing_zeros() as usize != point.len() {
        return Err(Error::Claim);
    }
    let mut values = table.iter().copied().map(Into::into).collect();
    for &coin in point {
        fold(&mut values, coin);
    }
    Ok(values[0])
}

// Each column is a complete NTT on a different shift. Natural domain
// index j lies in column j % rate, row j / rate.
// Four consecutive columns form a binary subtree in every row. For
// large single-tree commitments, hash those two levels before transposing.
trait Scalar: starkryoshka_field::Coefficient + Sync + Send + core::ops::Add<Output = Self> {}
impl Scalar for Fp {}
impl Scalar for Ef {}
#[expect(
    clippy::too_many_lines,
    reason = "Batched coset NTT and grouped leaf/parent hashing share per-thread buffers"
)]
fn commit<H: Backend, T: Scalar, const COLUMNS: usize>(
    p: WhirParams,
    i: usize,
    id: u8,
    table: &[T],
) -> Result<H::Tree> {
    let size = 1usize.checked_shl(p.domain(i)).ok_or(Error::Params)?;
    let rate = size / table.len();
    let k = p.k(i);
    let width = 1usize << k;
    let rows = table.len() / width;
    let log_n = table.len().trailing_zeros();
    let row_bits = log_n - k;
    let groups = rate / COLUMNS;
    let omega = root(p.domain(i))?;
    let plan = starkryoshka_field::DifPlan::new(log_n).map_err(|_| Error::Params)?;
    // Apply the shared COSET_SHIFT once to `table` instead of once per coset.
    let mut base_table = table.to_vec();
    if base_table.len() >= 8 {
        let mut pows = [Fp::ONE; 8];
        for j in 1..8 {
            pows[j] = pows[j - 1] * Fp::COSET_SHIFT;
        }
        let step = pows[7] * Fp::COSET_SHIFT;
        for chunk in base_table.as_chunks_mut::<8>().0 {
            for j in 0..8 {
                chunk[j] *= pows[j];
                pows[j] *= step;
            }
        }
    } else {
        let mut power = Fp::ONE;
        for v in &mut base_table {
            *v *= power;
            power *= Fp::COSET_SHIFT;
        }
    }
    let mut rev_width = [0usize; super::MAX_BLOCK];
    for (l, slot) in rev_width.iter_mut().take(width).enumerate() {
        *slot = if k == 0 {
            0
        } else {
            l.reverse_bits() >> (usize::BITS - k)
        };
    }
    let mut columns = vec![H::Digest::default(); rows * groups];
    let algebraic_group = COLUMNS == 4 && H::ALGEBRAIC;
    let binary_group = COLUMNS == 4 && !H::ALGEBRAIC;
    columns.par_chunks_mut(rows).enumerate().try_for_each_init(
        || {
            (
                vec![T::default(); table.len()],
                vec![H::Digest::default(); if binary_group { rows } else { 0 }],
                vec![[H::Digest::default(); 4]; if algebraic_group { rows } else { 0 }],
            )
        },
        |(values, left, children), (group, roots)| -> Result<()> {
            let mut payloads = [[T::default(); super::MAX_BLOCK]; 4];
            let mut col_shift = omega.pow_u64((group * COLUMNS) as u64);
            let row_of = |chunk_idx: usize| {
                if row_bits == 0 {
                    0
                } else {
                    chunk_idx.reverse_bits() >> (usize::BITS - row_bits)
                }
            };
            #[expect(
                clippy::needless_range_loop,
                reason = "offset indexes column shifts and child slots inside the grouped batch"
            )]
            for offset in 0..COLUMNS {
                let col = group * COLUMNS + offset;
                plan.coset_scale_and_transform_bit_reversed(&base_table, values, col_shift)
                    .map_err(|_| Error::Params)?;
                col_shift *= omega;
                // In bit-reversed DIF output, natural index `row + l * rows` sits
                // at `bitrev(row) * width + bitrev(l)`, so each leaf is contiguous.
                if rows >= 4 {
                    for (batch_idx, batch) in values.chunks_exact(4 * width).enumerate() {
                        let base_chunk = 4 * batch_idx;
                        let r = [
                            row_of(base_chunk),
                            row_of(base_chunk + 1),
                            row_of(base_chunk + 2),
                            row_of(base_chunk + 3),
                        ];
                        for lane in 0..4 {
                            let chunk = &batch[lane * width..(lane + 1) * width];
                            for l in 0..width {
                                payloads[lane][l] = chunk[rev_width[l]];
                            }
                        }
                        let indices = [
                            (r[0] * rate + col) as u64,
                            (r[1] * rate + col) as u64,
                            (r[2] * rate + col) as u64,
                            (r[3] * rate + col) as u64,
                        ];
                        let digests = H::leaf_x4(
                            id,
                            indices,
                            [
                                &payloads[0][..width],
                                &payloads[1][..width],
                                &payloads[2][..width],
                                &payloads[3][..width],
                            ],
                        )?;
                        if COLUMNS == 1 {
                            for lane in 0..4 {
                                roots[r[lane]] = digests[lane];
                            }
                        } else if algebraic_group {
                            for lane in 0..4 {
                                children[r[lane]][offset] = digests[lane];
                            }
                        } else if offset % 2 == 0 {
                            for lane in 0..4 {
                                left[r[lane]] = digests[lane];
                            }
                        } else {
                            let depth = p.height(i) - 1;
                            let pairs = H::parent_x4(
                                id,
                                depth,
                                [
                                    (left[r[0]], digests[0]),
                                    (left[r[1]], digests[1]),
                                    (left[r[2]], digests[2]),
                                    (left[r[3]], digests[3]),
                                ],
                            )?;
                            if offset == 1 {
                                for lane in 0..4 {
                                    roots[r[lane]] = pairs[lane];
                                }
                            } else {
                                let grand = H::parent_x4(
                                    id,
                                    depth - 1,
                                    [
                                        (roots[r[0]], pairs[0]),
                                        (roots[r[1]], pairs[1]),
                                        (roots[r[2]], pairs[2]),
                                        (roots[r[3]], pairs[3]),
                                    ],
                                )?;
                                for lane in 0..4 {
                                    roots[r[lane]] = grand[lane];
                                }
                            }
                        }
                    }
                } else {
                    for (chunk_idx, chunk) in values.chunks_exact(width).enumerate() {
                        let row = row_of(chunk_idx);
                        for l in 0..width {
                            payloads[0][l] = chunk[rev_width[l]];
                        }
                        let leaf = H::leaf(id, (row * rate + col) as u64, &payloads[0][..width])?;
                        if COLUMNS == 1 {
                            roots[row] = leaf;
                        } else if algebraic_group {
                            children[row][offset] = leaf;
                        } else if offset % 2 == 0 {
                            left[row] = leaf;
                        } else {
                            let depth = p.height(i) - 1;
                            let pair = H::parent(id, depth, left[row], leaf)?;
                            roots[row] = if offset == 1 {
                                pair
                            } else {
                                H::parent(id, depth - 1, roots[row], pair)?
                            };
                        }
                    }
                }
            }
            if algebraic_group {
                if rows >= 4 {
                    for (dst, src) in roots
                        .as_chunks_mut::<4>()
                        .0
                        .iter_mut()
                        .zip(children.as_chunks::<4>().0)
                    {
                        *dst = H::parent4_x4(*src)?;
                    }
                } else {
                    for (dst, &src) in roots.iter_mut().zip(children.iter()) {
                        *dst = H::parent4(src)?;
                    }
                }
            }
            Ok(())
        },
    )?;
    let roots = (0..columns.len())
        .into_par_iter()
        .map(|j| columns[(j % groups) * rows + j / groups])
        .collect();
    drop(columns);
    H::build(id, roots)
}

// Reduce modulo X^width - x^width, then evaluate on the tiny coset.
// This takes one coefficient scan per row instead of width Horner scans.
fn row_at<T: Scalar>(
    table: &[T],
    p: WhirParams,
    i: usize,
    index: u64,
    row: &mut [T],
) -> Result<()> {
    let x = base_point(p, i, index)?;
    let jump = x.pow_u64(row.len() as u64);
    row.fill(T::default());
    for chunk in table.rchunks_exact(row.len()) {
        for (dst, &v) in row.iter_mut().zip(chunk) {
            *dst = *dst * jump + v;
        }
    }
    starkryoshka_field::coset_ntt_in_place(row, x).map_err(|_| Error::Params)
}

#[derive(Clone, Copy)]
enum Storage {
    Full,
    Pruned,
    Pruned4,
    #[cfg(test)]
    Dense,
}

struct Oracle<H: Backend, T: Scalar> {
    table: Vec<T>,
    tree: H::Tree,
    storage: Storage,
}
impl<H: Backend, T: Scalar> Oracle<H, T> {
    fn new(p: WhirParams, i: usize, id: u8, table: Vec<T>, storage: Storage) -> Result<Self> {
        let tree = match storage {
            Storage::Full => commit::<H, T, 1>(p, i, id, &table)?,
            Storage::Pruned | Storage::Pruned4 => commit::<H, T, 4>(p, i, id, &table)?,
            #[cfg(test)]
            Storage::Dense => dense::<H, T>(p, i, &table)?,
        };
        Ok(Self {
            table,
            tree,
            storage,
        })
    }
    fn open(
        &self,
        p: WhirParams,
        i: usize,
        indices: &[u64],
        stop: u32,
        out: &mut Proof,
    ) -> Result<()> {
        let mut buf = [T::default(); super::MAX_BLOCK];
        let row = &mut buf[..1 << p.k(i)];
        for &index in indices {
            row_at(&self.table, p, i, index, row)?;
            for &v in row.iter() {
                for x in v.coefficients() {
                    out.0.extend(x.to_be_bytes());
                }
            }
        }
        let id = tree_id(i);
        if matches!(self.storage, Storage::Pruned4) {
            let mut parents = Vec::new();
            for group in indices.chunk_by(|a, b| a / 4 == b / 4) {
                let parent = group[0] / 4;
                parents.push(parent);
                for child in 4 * parent..4 * parent + 4 {
                    if !group.contains(&child) {
                        row_at(&self.table, p, i, child, row)?;
                        let digest = H::leaf(id, child, row)?;
                        H::write_root(out, digest);
                    }
                }
            }
            return H::open(&self.tree, &parents, stop, out);
        }
        if !matches!(self.storage, Storage::Pruned) {
            return H::open(&self.tree, indices, stop, out);
        }
        let mut leaf = |index| {
            row_at(&self.table, p, i, index, row)?;
            H::leaf(id, index, row)
        };
        let mut active = indices.to_vec();
        for level in 0..2 {
            for &j in &active {
                let sibling = j ^ 1;
                if active.binary_search(&sibling).is_err() {
                    let digest = if level == 0 {
                        leaf(sibling)?
                    } else {
                        H::parent(
                            id,
                            p.height(i) - 1,
                            leaf(2 * sibling)?,
                            leaf(2 * sibling + 1)?,
                        )?
                    };
                    H::write_root(out, digest);
                }
            }
            for j in &mut active {
                *j >>= 1;
            }
            active.dedup();
        }
        H::open(&self.tree, &active, stop, out)
    }
}

#[cfg(test)]
fn dense<H: Backend, T: Scalar>(p: WhirParams, i: usize, table: &[T]) -> Result<H::Tree> {
    let mut values = table.to_vec();
    values.resize(1 << p.domain(i), T::default());
    starkryoshka_field::coset_ntt_in_place(&mut values, Fp::COSET_SHIFT)
        .map_err(|_| Error::Params)?;
    let n = values.len() >> p.k(i);
    let leaves = (0..n)
        .map(|j| {
            let row: Vec<_> = values[j..].iter().step_by(n).copied().collect();
            H::leaf(tree_id(i), j as u64, &row)
        })
        .collect::<Result<_>>()?;
    H::build(tree_id(i), leaves)
}
/// A single-use commitment. Consuming it prevents reusing masks across openings.
pub struct Committed<'a, H: Backend> {
    params: WhirParams<'a>,
    witness: Oracle<H, Fp>,
    setup: Option<Oracle<H, Fp>>,
}

/// First committed base table of a two-round dual commitment (`batch_size == 2`, `NonZk`).
///
/// Allows committing the main table in round 1, deriving Fiat-Shamir challenges from its root,
/// and attaching the auxiliary table in round 2 without re-committing the first table.
pub struct StagedSetup<'a, H: Backend> {
    params: WhirParams<'a>,
    setup: Oracle<H, Fp>,
}

impl<'a, H: Backend> StagedSetup<'a, H> {
    /// Merkle root of the committed first (`setup`) table.
    #[must_use]
    pub fn root(&self) -> H::Digest {
        H::root(&self.setup.tree)
    }

    /// Commit the second (`witness`) table and combine both into a dual [`Committed`] handle.
    ///
    /// # Errors
    /// Rejects invalid dimensions or tree construction failures.
    pub fn attach_witness(self, witness: &[Fp]) -> Result<Committed<'a, H>> {
        if witness.len() != 1 << self.params.log_degree {
            return Err(Error::Params);
        }
        let storage = self.setup.storage;
        let witness = Oracle::new(self.params, 0, 0, witness.to_vec(), storage)?;
        Ok(Committed {
            params: self.params,
            witness,
            setup: Some(self.setup),
        })
    }
}

fn weights<D: Copy>(p: WhirParams, s: Statement<D>, beta: Ef) -> Vec<Ef> {
    let mut weights = vec![Ef::ZERO; 1 << p.log_degree];
    if let Some(l) = s.linear {
        weights[l.offset..l.offset + l.weights.len()].copy_from_slice(l.weights);
    }
    for claim in s.claims.iter().rev() {
        let mut eq = vec![Ef::ONE];
        for &z in claim.point {
            let len = eq.len();
            for j in 0..len {
                let high = eq[j] * z;
                eq[j] -= high;
                eq.push(high);
            }
        }
        for (w, e) in weights.iter_mut().zip(eq) {
            *w = *w * beta + e;
        }
    }
    if p.zk() {
        // Lift once, using the absolute logical index even for sparse terms.
        let mut factor = Ef::ONE;
        return weights
            .into_iter()
            .flat_map(|e| {
                let pair = [e, -factor * e];
                factor *= Ef::BASE_GENERATOR;
                pair
            })
            .collect();
    }
    weights
}

fn messages(table: &[Ef], weights: &[Ef]) -> [Ef; 2] {
    let mut result = [Ef::ZERO; 2];
    for (a, b) in table
        .as_chunks::<2>()
        .0
        .iter()
        .zip(weights.as_chunks::<2>().0.iter())
    {
        result[0] += a[0] * b[0];
        result[1] += (a[1].double() - a[0]) * (b[1].double() - b[0]);
    }
    result
}

impl<'a, H: Backend> Committed<'a, H> {
    /// Commit to the logical witness and optional fixed setup. Private mode
    /// independently samples every odd coordinate from the OS.
    ///
    /// # Errors
    /// Rejects invalid dimensions, entropy failures or tree construction errors.
    pub fn new(params: WhirParams<'a>, witness: &[Fp], setup: Option<&[Fp]>) -> Result<Self> {
        params.validate_suite(H::ALGEBRAIC)?;
        if witness.len() != 1 << params.log_degree
            || setup.is_some() != (params.batch_size == 2)
            || setup.is_some_and(|s| s.len() != witness.len())
        {
            return Err(Error::Params);
        }
        let table = if params.zk() {
            let mut expanded = Vec::with_capacity(2 * witness.len());
            let mut factor = Fp::ONE;
            for &v in witness {
                let mask = sample_zk_mask().map_err(|_| Error::Entropy)?;
                expanded.extend([v + factor * mask, mask]);
                factor *= Fp::PRIMITIVE_ROOT;
            }
            expanded
        } else {
            witness.to_vec()
        };
        // For algebraic commitments, each quaternary parent folds four columns at once
        // without changing the expansion across rounds.
        let storage = if H::ALGEBRAIC && params.log_inv_rate >= 2 {
            Storage::Pruned4
        } else if !H::ALGEBRAIC
            && params.batch_size == 1
            && params.domain(0) >= 24
            && params.log_inv_rate >= 2
        {
            Storage::Pruned
        } else {
            Storage::Full
        };
        let witness = Oracle::new(params, 0, 0, table, storage)?;
        let setup_storage = if H::ALGEBRAIC && params.log_inv_rate >= 2 {
            Storage::Pruned4
        } else {
            Storage::Full
        };
        let setup = setup
            .map(|s| {
                let table = if params.zk() {
                    s.iter().flat_map(|&v| [v, Fp::ZERO]).collect()
                } else {
                    s.to_vec()
                };
                Oracle::new(params, 0, SETUP, table, setup_storage)
            })
            .transpose()?;
        Ok(Self {
            params,
            witness,
            setup,
        })
    }

    /// Commit only the first (`setup`) base table of a two-round `NonZk` dual commitment.
    ///
    /// # Errors
    /// Rejects non-dual or private parameters, mismatched lengths, or tree construction errors.
    pub fn commit_setup(params: WhirParams<'a>, setup: &[Fp]) -> Result<StagedSetup<'a, H>> {
        params.validate_suite(H::ALGEBRAIC)?;
        if params.batch_size != 2 || params.zk() || setup.len() != 1 << params.log_degree {
            return Err(Error::Params);
        }
        let storage = if H::ALGEBRAIC && params.log_inv_rate >= 2 {
            Storage::Pruned4
        } else {
            Storage::Full
        };
        let oracle = Oracle::new(params, 0, SETUP, setup.to_vec(), storage)?;
        Ok(StagedSetup {
            params,
            setup: oracle,
        })
    }
    /// Public witness and setup roots, respectively.
    #[must_use]
    pub fn roots(&self) -> (H::Digest, H::Digest) {
        (
            H::root(&self.witness.tree),
            self.setup
                .as_ref()
                .map_or_else(Default::default, |s| H::root(&s.tree)),
        )
    }
    /// Extract the setup frontier for deployment or replay.
    ///
    /// # Errors
    /// Fails if the requested level cannot be copied.
    pub fn frontier(&self) -> Result<Option<Vec<H::Digest>>> {
        if self.params.frontier_depth == 0 {
            return Ok(None);
        }
        Ok(Some(H::get_frontier(
            &self.setup.as_ref().ok_or(Error::Params)?.tree,
        )?))
    }
    /// Prove the evaluation batch and check private response rank before release.
    ///
    /// # Errors
    /// Rejects inconsistent claims, failed openings or deficient mask rank.
    pub fn prove(self, context: H::Digest, claims: &[Claim]) -> Result<Proof> {
        self.prove_batch(context, claims, None)
    }

    fn combined_table(&self, alpha: Ef) -> Vec<Ef> {
        let mut table: Vec<_> = self
            .witness
            .table
            .iter()
            .copied()
            .map(Ef::from_base)
            .collect();
        if let Some(setup) = &self.setup {
            for (v, &fixed) in table.iter_mut().zip(&setup.table) {
                *v += alpha * fixed;
            }
        }
        table
    }

    fn setup_inner(&self, linear: Option<LinearClaim>) -> Result<Option<Ef>> {
        let (Some(l), Some(setup)) = (linear, &self.setup) else {
            return Ok(None);
        };
        let stride = 1 << usize::from(self.params.zk());
        let end = l.offset.checked_add(l.weights.len()).ok_or(Error::Claim)?;
        if end > 1 << self.params.log_degree {
            return Err(Error::Claim);
        }
        Ok(Some(
            setup.table[stride * l.offset..stride * end]
                .iter()
                .step_by(stride)
                .zip(l.weights)
                .map(|(&x, &w)| w * x)
                .sum(),
        ))
    }

    /// Open point claims and an optional logical witness slice in one proof.
    ///
    /// # Errors
    /// Rejects invalid claims, failed openings or deficient private rank.
    pub fn prove_batch(
        self,
        context: H::Digest,
        claims: &[Claim],
        linear: Option<LinearClaim>,
    ) -> Result<Proof> {
        self.open_batch(context, claims, linear, None)
    }

    /// Open a context-derived full linear functional and the constant in slot zero.
    /// The verifier must independently derive the functional from the context.
    /// # Errors
    /// Rejects mismatched dimensions, false relations and private or dual profiles.
    pub fn prove_direct(self, context: H::Digest, weights: &[Ef], value: Ef) -> Result<Proof> {
        self.prove_direct_prefix(context, weights, Ef::ONE, value, None)
    }

    /// Encode only a verifier-fixed prefix of the terminal polynomial.
    /// Absorb the full coefficient vector, including the omitted zeros.
    /// `first` is the verifier-known value of slot zero.
    /// # Errors
    /// Rejects nonzero omitted coefficients, bad lengths and invalid direct claims.
    pub fn prove_direct_prefix(
        self,
        context: H::Digest,
        weights: &[Ef],
        first: Ef,
        value: Ef,
        prefix: Option<usize>,
    ) -> Result<Proof> {
        let point = [Ef::ZERO; super::MAX_N];
        if weights.len() != self.witness.table.len() {
            return Err(Error::Claim);
        }
        let claims = [Claim {
            point: &point[..self.params.log_degree as usize],
            value: first,
            setup: Ef::ZERO,
        }];
        self.open_batch(
            context,
            &claims,
            None,
            Some((weights, value, Ef::ZERO, prefix)),
        )
    }

    /// Open a shared context-derived linear functional simultaneously on both committed
    /// base tables (`witness` and `setup`, `batch_size == 2`, `NonZk`) in one WHIR proof.
    ///
    /// # Errors
    /// Rejects non-dual/private parameters, mismatched lengths, or false inner-product claims.
    pub fn prove_direct_dual(
        self,
        context: H::Digest,
        weights: &[Ef],
        first_witness: Ef,
        first_setup: Ef,
        value_witness: Ef,
        value_setup: Ef,
    ) -> Result<Proof> {
        let point = [Ef::ZERO; super::MAX_N];
        if self.params.batch_size != 2 || weights.len() != self.witness.table.len() {
            return Err(Error::Claim);
        }
        let claims = [Claim {
            point: &point[..self.params.log_degree as usize],
            value: first_witness,
            setup: first_setup,
        }];
        self.open_batch(
            context,
            &claims,
            None,
            Some((weights, value_witness, value_setup, None)),
        )
    }
    #[expect(
        clippy::too_many_lines,
        reason = "keep transcript state transitions in wire order"
    )]
    fn open_batch(
        self,
        context: H::Digest,
        claims: &[Claim],
        linear: Option<LinearClaim>,
        direct: Option<(&[Ef], Ef, Ef, Option<usize>)>,
    ) -> Result<Proof> {
        let p = self.params;
        let (witness_root, setup_root) = self.roots();
        let statement = Statement {
            context,
            setup_root,
            witness_root,
            claims,
            linear,
        };
        let fixed = self.setup_inner(linear)?;
        let mut st =
            super::initialize::<H>(p, statement, fixed, direct.map(|(_, vw, vs, _)| (vw, vs)))?;
        let mut table = self.combined_table(st.alpha);
        let storage = self.witness.storage;
        let mut first = Some(self.witness);
        let mut oracle: Option<Oracle<H, Ef>> = None;
        let mut weight = weights(p, statement, st.beta);
        if let Some((w, _, _, _)) = direct {
            for (dst, &v) in weight.iter_mut().zip(w) {
                *dst += st.beta * v;
            }
        }
        if table.iter().zip(&weight).map(|(&x, &y)| x * y).sum::<Ef>() != st.claim {
            return Err(Error::Claim);
        }
        let mut out = Proof(Vec::new());
        if let Some(value) = fixed {
            out.field(value);
        }
        let mut used = 0;
        let mut rank = p.zk().then(|| Rank::new(p, &weight, linear));
        for i in 0..p.rounds() {
            let last = i + 1 == p.rounds();
            let before = rank.as_ref().map(Rank::snapshot);
            for _ in 0..p.k(i) {
                let msg = messages(&table, &weight);
                for value in msg {
                    out.field(value);
                }
                let coin = sumcheck(&mut st.t, used, msg, &mut st.claim, p.zk())?;
                used += 1;
                if let Some(check) = &mut rank {
                    check.fold(&weight, coin)?;
                }
                fold(&mut table, coin);
                fold(&mut weight, coin);
            }
            let mut constraints = Vec::new();
            let mut next = None;
            if last {
                let len = direct.and_then(|d| d.3).unwrap_or(table.len());
                if len == 0 || len > table.len() || table[len..].iter().any(|&v| v != Ef::ZERO) {
                    return Err(Error::Claim);
                }
                for &value in &table[..len] {
                    out.field(value);
                }
                st.t.absorb_fields(b"closing", round(i), &table)?;
                if let Some(check) = &mut rank {
                    check.terminal(table.len());
                }
            } else {
                let committed =
                    Oracle::<H, Ef>::new(p, i + 1, tree_id(i + 1), table.clone(), storage)?;
                let digest = H::root(&committed.tree);
                H::write_root(&mut out, digest);
                st.t.absorb_digest(b"root", round(i + 1), &digest)?;
                next = Some(committed);
                let point = ood(&mut st.t, round(i + 1), p.n() - used, p.domain(i + 1))?;
                let answer = horner(&table, point);
                if let Some(check) = &mut rank {
                    check.ood(point);
                }
                constraints.push((point, answer));
                out.field(answer);
                st.t.absorb_field(b"answer", round(i + 1), answer)?;
            }
            let nonce = st.t.grind(round(i), p.grinding_bits_queries[i].into())?;
            out.0.extend(nonce.to_be_bytes());
            let queries = Queries::sample(&mut st.t, p, i)?;
            if i == 0 {
                first
                    .take()
                    .ok_or(Error::Params)?
                    .open(p, i, queries.indices(), 0, &mut out)?;
            } else {
                oracle
                    .take()
                    .ok_or(Error::Params)?
                    .open(p, i, queries.indices(), 0, &mut out)?;
            }
            if i == 0
                && let Some(setup) = &self.setup
            {
                setup.open(p, i, queries.indices(), p.frontier_depth.into(), &mut out)?;
            }
            if let (Some(check), Some(snapshot)) = (&mut rank, before) {
                for &index in queries.indices() {
                    check.coset(&snapshot, base_point(p, i, index)?, 1 << p.k(i), last);
                }
            }
            if let Some(committed) = next {
                oracle = Some(committed);
            } else if !H::ALGEBRAIC {
                continue;
            }
            let mut answers = Vec::new();
            for &index in &queries.draws[..queries.count] {
                let point = Ef::from_base(base_point(p, i, index)?.pow_u64(1 << p.k(i)));
                let value = horner(&table, point);
                constraints.push((point, value));
                answers.push(value);
            }
            st.t.absorb_fields(b"shift", round(i), &answers)?;
            let gamma = st.t.challenge_field(b"gamma", round(i))?;
            combine(&mut st.claim, &mut weight, gamma, constraints);
            if last {
                // Only public data remain. Reduce the final evaluations and
                // the residual inner product together, with no new oracle.
                finish(&mut st, &mut out, used, &mut table, &mut weight)?;
            }
        }
        if let Some(check) = rank {
            check.verify()?;
        }
        Ok(out)
    }
}

fn combine(claim: &mut Ef, weight: &mut [Ef], gamma: Ef, constraints: Vec<(Ef, Ef)>) {
    let mut power = Ef::ONE;
    for (point, value) in constraints {
        power *= gamma;
        *claim += power * value;
        let mut scale = power;
        for w in &mut *weight {
            *w += scale;
            scale *= point;
        }
    }
}

fn finish<H: Backend>(
    st: &mut super::Start<H>,
    out: &mut Proof,
    mut used: u32,
    table: &mut Vec<Ef>,
    weight: &mut Vec<Ef>,
) -> Result<()> {
    while table.len() > 1 {
        let msg = messages(table, weight);
        for v in msg {
            out.field(v);
        }
        let x = sumcheck(&mut st.t, used, msg, &mut st.claim, false)?;
        fold(table, x);
        fold(weight, x);
        used += 1;
    }
    if table[0] * weight[0] != st.claim {
        return Err(Error::Relation);
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn streaming_matches_dense_ntt() -> Result<()> {
    use starkryoshka_transcript::Keccak256Hasher as K;
    let params = WhirParams {
        log_degree: 12,
        log_inv_rate: 2,
        folding_factors: &[4, 5],
        domain_shrink: &[1, 1],
        num_queries: &[18, 15],
        grinding_bits_queries: &[4, 3],
        num_ood_samples: &[1],
        batch_size: 1,
        constraint_degree: 3,
        hash_size_bits: 256,
        wrap_mode: super::WrapMode::NonZk,
        frontier_depth: 0,
        min_zk_blinding_dof: 0,
    };
    let table: Vec<_> = (1..=4096).map(Fp::from_u64).collect();
    let point = [Ef::from_u64(7); 12];
    let claims = [Claim {
        point: &point,
        value: evaluate(&table, &point)?,
        setup: Ef::ZERO,
    }];
    let run = |storage| -> Result<_> {
        let witness = Oracle::<K, Fp>::new(params, 0, 0, table.clone(), storage)?;
        let mut siblings = Proof(Vec::new());
        witness.open(
            params,
            0,
            &[0, 1, 2, 3, 4, 6, 30, 31, 1023],
            0,
            &mut siblings,
        )?;
        let oracle = Committed {
            params,
            witness,
            setup: None,
        };
        Ok((
            oracle.roots(),
            siblings.encode(),
            oracle.prove([9; 32], &claims)?.encode(),
        ))
    };
    let reference = run(Storage::Dense)?;
    assert_eq!(reference, run(Storage::Full)?);
    assert_eq!(reference, run(Storage::Pruned)?);
    let x = base_point(params, 0, 37)?;
    let step = root(4)?;
    let mut row = [Fp::ZERO; 16];
    row_at(&table, params, 0, 37, &mut row)?;
    for (j, y) in row.into_iter().enumerate() {
        let x = x * step.pow(j as u64);
        assert_eq!(y, table.iter().rev().fold(Fp::ZERO, |a, &v| a * x + v));
    }
    Ok(())
}

#[cfg(test)]
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "end-to-end dual-tree roundtrip and tamper test"
)]
fn stage_a_dual_tree_direct_roundtrip_and_tamper() -> Result<()> {
    use super::{StageA, WhirVerifier};
    let params = WhirParams {
        log_degree: 12,
        log_inv_rate: 4,
        folding_factors: &[4, 4],
        domain_shrink: &[2, 1],
        num_queries: &[6, 4],
        grinding_bits_queries: &[4, 4],
        num_ood_samples: &[1],
        batch_size: 2,
        constraint_degree: 3,
        hash_size_bits: 256,
        wrap_mode: super::WrapMode::NonZk,
        frontier_depth: 0,
        min_zk_blinding_dof: 0,
    };
    let n = 1usize << params.log_degree;
    let main_table: Vec<Fp> = (0..n).map(|i| Fp::from_u64((i as u64) * 3 + 7)).collect();
    let aux_table: Vec<Fp> = (0..n).map(|i| Fp::from_u64((i as u64) * 5 + 11)).collect();

    // Two-round staged commit: main first, then aux.
    let staged = Committed::<StageA>::commit_setup(params, &main_table)?;
    let root_main = staged.root();
    let dual = staged.attach_witness(&aux_table)?;
    let (root_aux, root_main_check) = dual.roots();
    assert_eq!(root_main, root_main_check);

    // Context-derived shared linear functional: eq(point, .) over all 12 bits.
    let point: Vec<Ef> = (0..12)
        .map(|i| {
            Ef([
                Fp::from_u64(i + 2),
                Fp::from_u64(i + 17),
                Fp::from_u64(i + 31),
            ])
        })
        .collect();
    let mut weights = vec![Ef::ONE];
    for &r in &point {
        let len = weights.len();
        for j in 0..len {
            let hi = weights[j] * r;
            weights[j] -= hi;
            weights.push(hi);
        }
    }
    let val_main: Ef = main_table.iter().zip(&weights).map(|(&x, &w)| w * x).sum();
    let val_aux: Ef = aux_table.iter().zip(&weights).map(|(&x, &w)| w * x).sum();
    let first_main = Ef::from_base(main_table[0]);
    let first_aux = Ef::from_base(aux_table[0]);

    let context = [
        Fp::from_u64(1),
        Fp::from_u64(2),
        Fp::from_u64(3),
        Fp::from_u64(4),
    ];
    let proof = dual
        .prove_direct_dual(context, &weights, first_aux, first_main, val_aux, val_main)?
        .encode();

    let project = |coins: &[Ef], poly: &[Ef]| -> Result<Ef> {
        let mut inner = Ef::ONE;
        for (&r, &c) in point.iter().zip(coins) {
            inner *= (Ef::ONE - r) * (Ef::ONE - c) + r * c;
        }
        Ok(inner * poly[0])
    };

    let check = |rm, rw, fm, fw, vm, vw, bytes: &[u8]| {
        WhirVerifier::<StageA>::verify_direct_dual(
            params, context, rw, rm, fw, fm, vw, vm, bytes, project,
        )
    };
    check(
        root_main, root_aux, first_main, first_aux, val_main, val_aux, &proof,
    )?;

    let mut bad_rm = root_main;
    bad_rm[0] += Fp::ONE;
    assert!(
        check(
            bad_rm, root_aux, first_main, first_aux, val_main, val_aux, &proof
        )
        .is_err()
    );
    assert!(
        check(
            root_main,
            root_aux,
            first_main,
            first_aux,
            val_main + Ef::ONE,
            val_aux,
            &proof
        )
        .is_err()
    );
    assert!(
        check(
            root_main,
            root_aux,
            first_main,
            first_aux,
            val_main,
            val_aux + Ef::ONE,
            &proof
        )
        .is_err()
    );
    assert!(
        check(
            root_main,
            root_aux,
            first_main + Ef::ONE,
            first_aux,
            val_main,
            val_aux,
            &proof
        )
        .is_err()
    );
    let mut bad_proof = proof;
    let last = bad_proof.len() - 1;
    bad_proof[last] ^= 1;
    assert!(
        check(
            root_main, root_aux, first_main, first_aux, val_main, val_aux, &bad_proof
        )
        .is_err()
    );
    Ok(())
}
