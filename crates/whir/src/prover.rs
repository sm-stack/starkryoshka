//! Host-side WHIR commitments and compact proof writer.
use super::{
    Claim, Digest, Error, Fp, Hasher, Proof, Queries, Result, SETUP, Statement, WhirParams,
    base_point, horner, interpolate, ood, rank::Rank, root, round, sample_zk_mask, start, sumcheck,
    tree_id,
};
use rayon::prelude::*;
use starkryoshka_merkle::{MerkleTree, hash_leaf};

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
fn commit<H: Hasher>(p: WhirParams, i: usize, id: u8, table: &[Fp]) -> Result<MerkleTree<H>> {
    let size = 1usize.checked_shl(p.domain(i)).ok_or(Error::Params)?;
    let rate = size / table.len();
    let width = 1 << p.k(i);
    let omega = root(p.domain(i))?;
    let columns = (0..rate)
        .into_par_iter()
        .map(|col| {
            let mut values = table.to_vec();
            starkryoshka_field::coset_ntt_in_place(
                &mut values,
                Fp::COSET_SHIFT * omega.pow_u64(col as u64),
            )
            .map_err(|_| Error::Params)?;
            Ok(values)
        })
        .collect::<Result<Vec<_>>>()?;
    let leaves = (0..size / width)
        .into_par_iter()
        .map(|j| {
            let mut payload = [0; 24 * super::MAX_BLOCK];
            for l in 0..width {
                let value = columns[j % rate][j / rate + l * (table.len() / width)];
                payload[l * 24..(l + 1) * 24].copy_from_slice(&value.to_be_bytes());
            }
            hash_leaf::<H>(id, j as u64, &payload[..24 * width]).map_err(Error::from)
        })
        .collect::<Result<Vec<_>>>()?;
    drop(columns);
    Ok(MerkleTree::from_leaf_digests(id, &leaves)?)
}

struct Oracle<H: Hasher> {
    table: Vec<Fp>,
    tree: MerkleTree<H>,
}
impl<H: Hasher> Oracle<H> {
    fn new(p: WhirParams, i: usize, id: u8, table: Vec<Fp>) -> Result<Self> {
        Ok(Self {
            tree: commit::<H>(p, i, id, &table)?,
            table,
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
        let omega = root(p.k(i))?;
        for &index in indices {
            let mut x = base_point(p, i, index)?;
            for _ in 0..1 << p.k(i) {
                out.field(horner(&self.table, x));
                x *= omega;
            }
        }
        out.0.extend_from_slice(
            self.tree
                .open_multi_to_frontier(indices, stop)?
                .as_flattened(),
        );
        Ok(())
    }
}

/// A single-use commitment. Consuming it prevents reusing masks across openings.
pub struct Committed<'a, H: Hasher> {
    params: WhirParams<'a>,
    witness: Oracle<H>,
    setup: Option<Oracle<H>>,
}

fn weights(p: WhirParams, claims: &[Claim], beta: Fp, linear: bool) -> Vec<Fp> {
    let mut weights = vec![Fp::ZERO; 1 << p.n()];
    for claim in claims.iter().rev() {
        let mut eq = if linear {
            claim.point.to_vec()
        } else {
            vec![Fp::ONE]
        };
        for &z in if linear { &[] } else { claim.point } {
            let len = eq.len();
            for j in 0..len {
                let high = eq[j] * z;
                eq[j] -= high;
                eq.push(high);
            }
        }
        if p.zk() {
            let mut factor = Fp::ONE;
            for (pair, e) in weights.as_chunks_mut::<2>().0.iter_mut().zip(eq) {
                pair[0] = pair[0] * beta + e;
                pair[1] = pair[1] * beta - factor * e;
                factor *= Fp::PRIMITIVE_ROOT;
            }
        } else {
            for (w, e) in weights.iter_mut().zip(eq) {
                *w = *w * beta + e;
            }
        }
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

impl<'a, H: Hasher> Committed<'a, H> {
    /// Commit to the logical witness and optional fixed setup. Private mode
    /// independently samples every odd coordinate from the OS.
    ///
    /// # Errors
    /// Rejects invalid dimensions, entropy failures or tree construction errors.
    pub fn new(params: WhirParams<'a>, witness: &[Fp], setup: Option<&[Fp]>) -> Result<Self> {
        params.validate()?;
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
        let witness = Oracle::new(params, 0, 0, table)?;
        let setup = setup
            .map(|s| {
                let table = if params.zk() {
                    s.iter().flat_map(|&v| [v, Fp::ZERO]).collect()
                } else {
                    s.to_vec()
                };
                Oracle::new(params, 0, SETUP, table)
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
    pub fn roots(&self) -> (Digest, Digest) {
        (
            self.witness.tree.root(),
            self.setup.as_ref().map_or([0; 32], |s| s.tree.root()),
        )
    }
    /// Extract the setup frontier for deployment or replay.
    ///
    /// # Errors
    /// Fails if the requested level cannot be copied.
    pub fn frontier(&self) -> Result<Option<Vec<Digest>>> {
        if self.params.frontier_depth == 0 {
            return Ok(None);
        }
        Ok(Some(
            self.setup.as_ref().ok_or(Error::Params)?.tree.frontier(9)?,
        ))
    }
    /// Prove the evaluation batch and check private response rank before release.
    ///
    /// # Errors
    /// Rejects inconsistent claims, failed openings or deficient mask rank.
    pub fn prove(self, context: Digest, claims: &[Claim]) -> Result<Proof> {
        self.open_batch(context, claims, false)
    }

    /// Authenticate one public inner product on a private witness. Omitted
    /// trailing weights are zero. Uses a separate transcript label.
    ///
    /// # Errors
    /// Fails on invalid weights, schedule, opening or privacy rank.
    pub fn prove_linear(self, context: Digest, weights: &[Fp], value: Fp) -> Result<Proof> {
        self.open_batch(
            context,
            &[Claim {
                point: weights,
                value,
                setup: Fp::ZERO,
            }],
            true,
        )
    }

    fn open_batch(self, context: Digest, claims: &[Claim], linear: bool) -> Result<Proof> {
        let p = self.params;
        let (witness_root, setup_root) = self.roots();
        let mut st = start::<H>(
            p,
            Statement {
                context,
                setup_root,
                witness_root,
                claims,
            },
            linear,
        )?;
        let mut oracle = self.witness;
        let mut table = oracle.table.clone();
        if let Some(setup) = &self.setup {
            for (v, &fixed) in table.iter_mut().zip(&setup.table) {
                *v += st.alpha * fixed;
            }
        }
        let mut weight = weights(p, claims, st.beta, linear);
        if table.iter().zip(&weight).map(|(&x, &y)| x * y).sum::<Fp>() != st.claim {
            return Err(Error::Claim);
        }
        let mut out = Proof(Vec::new());
        let mut used = 0;
        let mut rank = p.zk().then(|| Rank::new(p, &weight));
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
                for &value in &table {
                    out.field(value);
                }
                st.t.absorb_fields(b"final", round(i), &table)?;
                if let Some(check) = &mut rank {
                    check.terminal(table.len());
                }
            } else {
                let committed = Oracle::<H>::new(p, i + 1, tree_id(i + 1), table.clone())?;
                let digest = committed.tree.root();
                out.0.extend(digest);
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
