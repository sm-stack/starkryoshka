//! Host-side WHIR commitments and compact proof writer.
use super::{
    Backend, Claim, Coins, Error, Fp, LinearClaim, Proof, Queries, Result, SETUP, Statement,
    WhirParams, base_point, horner, interpolate, ood, rank::Rank, root, round, sample_zk_mask,
    sumcheck, tree_id,
};
use rayon::prelude::*;
fn fold(table: &mut Vec<Fp>, coin: Fp) {
    for j in 0..table.len() / 2 {
        table[j] = interpolate(table[2 * j], table[2 * j + 1], coin);
    }
    table.truncate(table.len() / 2);
}

/// Evaluate a Boolean table with the low variable first.
///
/// # Errors
/// Fails for an inconsistent dimension.
pub fn evaluate(table: &[Fp], point: &[Fp]) -> Result<Fp> {
    if !table.len().is_power_of_two() || table.len().trailing_zeros() as usize != point.len() {
        return Err(Error::Claim);
    }
    let mut values = table.to_vec();
    for &coin in point {
        fold(&mut values, coin);
    }
    Ok(values[0])
}

// Each column is a complete NTT on a different shift. Natural domain
// index j lies in column j % rate, row j / rate.
// Four consecutive columns form a binary subtree in every row. For
// large single-tree commitments, hash those two levels before transposing.
fn commit<H: Backend, const COLUMNS: usize>(
    p: WhirParams,
    i: usize,
    id: u8,
    table: &[Fp],
) -> Result<H::Tree> {
    let size = 1usize.checked_shl(p.domain(i)).ok_or(Error::Params)?;
    let rate = size / table.len();
    let width = 1 << p.k(i);
    let rows = table.len() / width;
    let groups = rate / COLUMNS;
    let omega = root(p.domain(i))?;
    let mut columns = vec![H::Digest::default(); rows * groups];
    columns.par_chunks_mut(rows).enumerate().try_for_each_init(
        || {
            (
                vec![Fp::ZERO; table.len()],
                vec![H::Digest::default(); if COLUMNS == 4 { rows } else { 0 }],
            )
        },
        |(values, left), (group, roots)| -> Result<()> {
            let mut payload = [Fp::ZERO; super::MAX_BLOCK];
            for offset in 0..COLUMNS {
                let col = group * COLUMNS + offset;
                values.copy_from_slice(table);
                starkryoshka_field::coset_ntt_in_place(
                    values,
                    Fp::COSET_SHIFT * omega.pow_u64(col as u64),
                )
                .map_err(|_| Error::Params)?;
                for row in 0..rows {
                    for l in 0..width {
                        payload[l] = values[row + l * rows];
                    }
                    let leaf = H::leaf(id, (row * rate + col) as u64, &payload[..width])?;
                    if COLUMNS == 1 {
                        roots[row] = leaf;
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
fn row_at(table: &[Fp], p: WhirParams, i: usize, index: u64, row: &mut [Fp]) -> Result<()> {
    let x = base_point(p, i, index)?;
    let jump = x.pow_u64(row.len() as u64);
    row.fill(Fp::ZERO);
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
    #[cfg(test)]
    Dense,
}

struct Oracle<H: Backend> {
    table: Vec<Fp>,
    tree: H::Tree,
    storage: Storage,
}
impl<H: Backend> Oracle<H> {
    fn new(p: WhirParams, i: usize, id: u8, table: Vec<Fp>, storage: Storage) -> Result<Self> {
        let tree = match storage {
            Storage::Full => commit::<H, 1>(p, i, id, &table)?,
            Storage::Pruned => commit::<H, 4>(p, i, id, &table)?,
            #[cfg(test)]
            Storage::Dense => dense::<H>(p, i, &table)?,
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
        let mut buf = [Fp::ZERO; super::MAX_BLOCK];
        let row = &mut buf[..1 << p.k(i)];
        for &index in indices {
            row_at(&self.table, p, i, index, row)?;
            for &v in row.iter() {
                out.field(v);
            }
        }
        if !matches!(self.storage, Storage::Pruned) {
            return H::open(&self.tree, indices, stop, out);
        }
        let id = tree_id(i);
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
fn dense<H: Backend>(p: WhirParams, i: usize, table: &[Fp]) -> Result<H::Tree> {
    let mut values = table.to_vec();
    values.resize(1 << p.domain(i), Fp::ZERO);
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
    witness: Oracle<H>,
    setup: Option<Oracle<H>>,
}

fn weights<D: Copy>(p: WhirParams, s: Statement<D>, beta: Fp) -> Vec<Fp> {
    let mut weights = vec![Fp::ZERO; 1 << p.log_degree];
    if let Some(l) = s.linear {
        weights[l.offset..l.offset + l.weights.len()].copy_from_slice(l.weights);
    }
    for claim in s.claims.iter().rev() {
        let mut eq = vec![Fp::ONE];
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
        let mut factor = Fp::ONE;
        return weights
            .into_iter()
            .flat_map(|e| {
                let pair = [e, -factor * e];
                factor *= Fp::PRIMITIVE_ROOT;
                pair
            })
            .collect();
    }
    weights
}

fn messages(table: &[Fp], weights: &[Fp]) -> [Fp; 2] {
    let mut result = [Fp::ZERO; 2];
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
        // For binary single-tree commitments, the expansion never decreases
        // across rounds. At least four columns are needed at every level.
        let storage = if !H::ALGEBRAIC
            && params.batch_size == 1
            && params.domain(0) >= 24
            && params.log_inv_rate >= 2
        {
            Storage::Pruned
        } else {
            Storage::Full
        };
        let witness = Oracle::new(params, 0, 0, table, storage)?;
        let setup = setup
            .map(|s| {
                let table = if params.zk() {
                    s.iter().flat_map(|&v| [v, Fp::ZERO]).collect()
                } else {
                    s.to_vec()
                };
                Oracle::new(params, 0, SETUP, table, Storage::Full)
            })
            .transpose()?;
        Ok(Self {
            params,
            witness,
            setup,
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

    fn combined_table(&self, alpha: Fp) -> Vec<Fp> {
        let mut table = self.witness.table.clone();
        if let Some(setup) = &self.setup {
            for (v, &fixed) in table.iter_mut().zip(&setup.table) {
                *v += alpha * fixed;
            }
        }
        table
    }

    fn setup_inner(&self, linear: Option<LinearClaim>) -> Result<Option<Fp>> {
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
                .map(|(&x, &w)| x * w)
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
    pub fn prove_direct(self, context: H::Digest, weights: &[Fp], value: Fp) -> Result<Proof> {
        self.prove_direct_prefix(context, weights, value, None)
    }

    /// Encode only a verifier-fixed prefix of the terminal polynomial.
    /// Absorb the full coefficient vector, including the omitted zeros.
    /// # Errors
    /// Rejects nonzero omitted coefficients, bad lengths and invalid direct claims.
    pub fn prove_direct_prefix(
        self,
        context: H::Digest,
        weights: &[Fp],
        value: Fp,
        prefix: Option<usize>,
    ) -> Result<Proof> {
        let point = [Fp::ZERO; super::MAX_N];
        if weights.len() != self.witness.table.len() {
            return Err(Error::Claim);
        }
        let claims = [Claim {
            point: &point[..self.params.log_degree as usize],
            value: Fp::ONE,
            setup: Fp::ZERO,
        }];
        self.open_batch(context, &claims, None, Some((weights, value, prefix)))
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
        direct: Option<(&[Fp], Fp, Option<usize>)>,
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
        let mut st = super::initialize::<H>(p, statement, fixed, direct.map(|(_, v, _)| v))?;
        let mut table = self.combined_table(st.alpha);
        let mut oracle = self.witness;
        let mut weight = weights(p, statement, st.beta);
        if let Some((w, _, _)) = direct {
            for (dst, &v) in weight.iter_mut().zip(w) {
                *dst += st.beta * v;
            }
        }
        if table.iter().zip(&weight).map(|(&x, &y)| x * y).sum::<Fp>() != st.claim {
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
                let len = direct.and_then(|d| d.2).unwrap_or(table.len());
                if len == 0 || len > table.len() || table[len..].iter().any(|&v| v != Fp::ZERO) {
                    return Err(Error::Claim);
                }
                for &value in &table[..len] {
                    out.field(value);
                }
                st.t.absorb_fields(b"final", round(i), &table)?;
                if let Some(check) = &mut rank {
                    check.terminal(table.len());
                }
            } else {
                let committed =
                    Oracle::<H>::new(p, i + 1, tree_id(i + 1), table.clone(), oracle.storage)?;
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
            oracle.open(p, i, queries.indices(), 0, &mut out)?;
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
                oracle = committed;
            } else if !H::ALGEBRAIC {
                continue;
            }
            let mut answers = Vec::new();
            for &index in &queries.draws[..queries.count] {
                let point = base_point(p, i, index)?.pow_u64(1 << p.k(i));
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

fn combine(claim: &mut Fp, weight: &mut [Fp], gamma: Fp, constraints: Vec<(Fp, Fp)>) {
    let mut power = Fp::ONE;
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
    table: &mut Vec<Fp>,
    weight: &mut Vec<Fp>,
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
    let point = [Fp::from_u64(7); 12];
    let claims = [Claim {
        point: &point,
        value: evaluate(&table, &point)?,
        setup: Fp::ZERO,
    }];
    let run = |storage| -> Result<_> {
        let witness = Oracle::<K>::new(params, 0, 0, table.clone(), storage)?;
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
    let mut row = [Fp::ZERO; 16];
    row_at(&table, params, 0, 37, &mut row)?;
    for (j, y) in row.into_iter().enumerate() {
        assert_eq!(y, horner(&table, x * root(4)?.pow_u64(j as u64)));
    }
    Ok(())
}
