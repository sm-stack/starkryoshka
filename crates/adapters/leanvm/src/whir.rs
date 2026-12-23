//! Binary-field WHIR / Ligerito PCS verifier and Case A prover matching
//! `leanEthereum/leanVM` (`crates/verifier/src/whir.rs`), with Goldilocks Poseidon2
//! outer Merkle and Fiat-Shamir.

use alloc::boxed::Box;
use alloc::vec;
use alloc::vec::Vec;

use crate::VerifierError;
use crate::field::{E, K, powers};
use crate::multilinear::multilinear_eval;
use crate::poseidon2::Digest;
use crate::trace::LeanVmTrace;
use crate::transcript::{BinaryPoseidonTree, ProverTranscript, Transcript, sumcheck};

/// Minimum `log_inv_rate` admitted by `leanVM`.
pub const MIN_LOG_INV_RATE: usize = 1;
/// Maximum `log_inv_rate` admitted by `leanVM`.
pub const MAX_LOG_INV_RATE: usize = 4;
/// Minimum stacked log size admitted by `leanVM`.
pub const MIN_STACKED_LOG: usize = 16;
/// Maximum stacked log size admitted by `leanVM`.
pub const MAX_STACKED_LOG: usize = 30;
/// Level-0 fold factor (`2^6 = 64` lanes per leaf).
pub const INITIAL_FOLDING_FACTOR: usize = 6;
/// Subsequent level fold factor (`2^4 = 16` lanes per leaf).
pub const SUBSEQUENT_FOLDING_FACTOR: usize = 4;
/// RS domain reduction after level 0.
pub const RS_DOMAIN_INITIAL_REDUCTION_FACTOR: usize = 3;
/// RS domain reduction after subsequent levels.
pub const RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR: usize = 1;
/// Maximum residual variables sent in the clear.
pub const RESIDUAL_MAX_LOG: usize = 5;
/// Upstream `leanVM` query grinding bits per level.
pub const QUERY_GRINDING_BITS: u32 = 17;

/// Exact upstream `leanVM` tabulated query ladder (`WHIR_QUERIES`).
#[rustfmt::skip]
const WHIR_QUERIES: [[&[usize]; MAX_STACKED_LOG - MIN_STACKED_LOG + 1]; MAX_LOG_INV_RATE - MIN_LOG_INV_RATE + 1] = [
    [&[223,56,30], &[223,56,31], &[223,56,32], &[223,56,32], &[223,56,32,22], &[223,56,32,22], &[224,56,32,23], &[224,56,32,23], &[224,56,32,23,17], &[224,56,32,23,17], &[224,56,32,23,18], &[225,56,32,23,18], &[225,56,32,23,18,14], &[225,56,32,23,18,14], &[226,56,32,23,18,14]],
    [&[112,45,27], &[112,45,28], &[112,45,28], &[112,45,28], &[112,45,28,20], &[112,45,28,20], &[112,45,28,21], &[112,45,28,21], &[112,45,28,21,16], &[112,45,28,21,16], &[112,45,28,21,16], &[112,45,28,21,16], &[112,45,28,21,16,13], &[113,45,28,21,16,14], &[113,45,28,21,17,14]],
    [&[75,37,24], &[75,37,25], &[75,38,25], &[75,38,25], &[75,38,25,18], &[75,38,25,19], &[75,38,25,19], &[75,38,25,19], &[75,38,25,19,15], &[75,38,25,19,15], &[75,38,25,19,15], &[75,38,25,19,15], &[75,38,25,19,15,13], &[75,38,25,19,15,13], &[75,38,25,19,16,13]],
    [&[56,32,22], &[56,32,22], &[56,32,23], &[56,32,23], &[56,32,23,17], &[56,32,23,17], &[56,32,23,18], &[56,32,23,18], &[56,32,23,18,14], &[56,32,23,18,14], &[56,32,23,18,14], &[56,32,23,18,15], &[56,32,23,18,15,12], &[57,32,23,18,15,12], &[57,33,23,18,15,12]],
];

/// WHIR opening geometry and query schedule.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WhirConfig {
    /// Log inverse code rate at each level.
    pub log_inv_rates: Vec<usize>,
    /// Fold count at each level.
    pub folds: Vec<usize>,
    /// Query count at each level.
    pub queries: Vec<usize>,
    /// Grinding bits before each level's query draw.
    pub grinding_bits: u32,
}

/// Tabulated upstream `leanVM` query counts for `(log_n, log_inv_rate)`.
#[must_use]
pub fn whir_queries(log_n: usize, log_inv_rate: usize) -> Option<&'static [usize]> {
    WHIR_QUERIES
        .get(log_inv_rate.checked_sub(MIN_LOG_INV_RATE)?)?
        .get(log_n.checked_sub(MIN_STACKED_LOG)?)
        .copied()
}

/// Derive the production `leanVM` WHIR config for `(log_n, log_inv_rate)`.
///
/// # Errors
/// Fails if `(log_n, log_inv_rate)` is outside the upstream admitted table.
pub fn derive_config(log_n: usize, log_inv_rate: usize) -> Result<WhirConfig, VerifierError> {
    let queries = whir_queries(log_n, log_inv_rate).ok_or(VerifierError::WhirShape)?;
    let mut folds = vec![INITIAL_FOLDING_FACTOR];
    let mut log_inv_rates = vec![log_inv_rate];
    let mut remaining = log_n - INITIAL_FOLDING_FACTOR;
    while remaining > RESIDUAL_MAX_LOG {
        let reduction = if folds.len() == 1 {
            RS_DOMAIN_INITIAL_REDUCTION_FACTOR
        } else {
            RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR
        };
        let next_rate = log_inv_rates[log_inv_rates.len() - 1] + folds[folds.len() - 1] - reduction;
        log_inv_rates.push(next_rate);
        let fold = SUBSEQUENT_FOLDING_FACTOR.min(remaining);
        remaining -= fold;
        folds.push(fold);
    }
    if queries.len() != folds.len() {
        return Err(VerifierError::QueryCountLadder);
    }
    Ok(WhirConfig {
        log_inv_rates,
        folds,
        queries: queries.to_vec(),
        grinding_bits: QUERY_GRINDING_BITS,
    })
}

/// Test-only reduced WHIR configuration for small `log_n` (e.g. `log_n = 10..12`, fast grinding).
#[must_use]
pub fn test_config(
    log_n: usize,
    log_inv_rate: usize,
    queries: Vec<usize>,
    grinding_bits: u32,
) -> WhirConfig {
    let mut folds = vec![INITIAL_FOLDING_FACTOR.min(log_n)];
    let mut log_inv_rates = vec![log_inv_rate];
    let mut remaining = log_n.saturating_sub(folds[0]);
    while remaining > RESIDUAL_MAX_LOG {
        let reduction = if folds.len() == 1 {
            RS_DOMAIN_INITIAL_REDUCTION_FACTOR.min(folds[0])
        } else {
            RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR
        };
        let next_rate = log_inv_rates[log_inv_rates.len() - 1] + folds[folds.len() - 1] - reduction;
        log_inv_rates.push(next_rate);
        let fold = SUBSEQUENT_FOLDING_FACTOR.min(remaining);
        remaining -= fold;
        folds.push(fold);
    }
    WhirConfig {
        log_inv_rates,
        folds,
        queries,
        grinding_bits,
    }
}

/// Normalizers `W_i(beta_i)` of the binary subspace polynomials `W_i` for `i <= log_n`.
#[must_use]
pub fn subspace_roots(log_n: usize) -> Vec<K> {
    let mut roots = vec![K::ONE];
    let mut layer: Vec<K> = (1..=log_n).map(|i| K(1u64 << i)).collect();
    for _ in 0..log_n {
        let root = roots[roots.len() - 1];
        for value in &mut layer {
            *value = value.square() + root * *value;
        }
        roots.push(layer.remove(0));
    }
    roots
}

/// Normalized subspace polynomials `What_i = W_i / W_i(beta_i)` for `i <= mu`.
#[derive(Clone, Debug)]
pub struct Subspace {
    roots: Vec<K>,
    inverses: Vec<K>,
}

impl Subspace {
    /// Precompute normalizers and inverses for `mu` message variables.
    #[must_use]
    pub fn new(mu: usize) -> Self {
        let roots = subspace_roots(mu);
        let inverses = roots.iter().map(|v| v.inv()).collect();
        Self { roots, inverses }
    }

    /// Evaluate `What_i(x)` for `i <= mu`, optionally recording `K`-muls in `trace`.
    #[must_use]
    pub fn at(&self, x: K, trace: Option<&mut LeanVmTrace>) -> Vec<K> {
        let mut basis = x;
        let mut values = Vec::with_capacity(self.roots.len());
        match trace {
            Some(tr) => {
                for (&root, &inv) in self.roots.iter().zip(&self.inverses) {
                    values.push(tr.mul_k(basis, inv));
                    let sq = tr.mul_k(basis, basis);
                    let prod = tr.mul_k(root, basis);
                    basis = sq + prod;
                }
            }
            None => {
                for (&root, &inv) in self.roots.iter().zip(&self.inverses) {
                    values.push(basis * inv);
                    basis = basis.square() + root * basis;
                }
            }
        }
        values
    }
}

/// Novel polynomial basis `X_c(x) = prod_{i: c_i = 1} What_i(x)` for `c < count`.
#[must_use]
pub fn novel_basis(what: &[K], count: usize, mut trace: Option<&mut LeanVmTrace>) -> Vec<K> {
    let mut basis = vec![K::ONE];
    for &value in what {
        if basis.len() >= count {
            break;
        }
        let len = basis.len();
        for idx in 0..len {
            let b = basis[idx];
            let prod = match trace.as_deref_mut() {
                Some(tr) => tr.mul_k(b, value),
                None => b * value,
            };
            basis.push(prod);
        }
    }
    basis.truncate(count);
    basis
}

/// Evaluate `P(x) = sum_c p_c X_c(x)` in the novel basis.
#[must_use]
pub fn novel_eval(coefficients: &[E], what: &[K], mut trace: Option<&mut LeanVmTrace>) -> E {
    let basis = novel_basis(what, coefficients.len(), trace.as_deref_mut());
    let mut acc = E::ZERO;
    match trace {
        Some(tr) => {
            for (&p, b) in coefficients.iter().zip(basis) {
                let term = tr.mul_ek(p, b);
                acc = tr.add_e(acc, term);
            }
        }
        None => {
            for (&p, b) in coefficients.iter().zip(basis) {
                acc += p * b;
            }
        }
    }
    acc
}

/// Additive NTT: evaluate a novel-basis polynomial `coeffs` (length `2^mu`) at all
/// `2^depth` points `K(0)..K(2^depth - 1)` of the RS domain (`depth >= mu`).
#[must_use]
pub fn additive_ntt_k(coeffs: &[K], mu: usize, depth: usize) -> Vec<K> {
    let sub = Subspace::new(mu);
    let total = 1usize << depth;
    let msg_len = 1usize << mu;
    let mut buf = Vec::with_capacity(total);
    for _ in 0..(1usize << (depth - mu)) {
        buf.extend_from_slice(&coeffs[..msg_len]);
    }
    for bit in (0..mu).rev() {
        let half = 1usize << bit;
        let step = half << 1;
        for base in (0..total).step_by(step) {
            let twiddle = sub.at(K(base as u64), None)[bit];
            for idx in 0..half {
                let lo = buf[base + idx];
                let hi = buf[base + half + idx];
                let new_lo = lo + twiddle * hi;
                buf[base + idx] = new_lo;
                buf[base + half + idx] = new_lo + hi;
            }
        }
    }
    buf
}

/// Additive NTT over `E`: evaluate `coeffs` (length `2^mu`) at `K(0)..K(2^depth - 1)`.
#[must_use]
pub fn additive_ntt_e(coeffs: &[E], mu: usize, depth: usize) -> Vec<E> {
    let sub = Subspace::new(mu);
    let total = 1usize << depth;
    let msg_len = 1usize << mu;
    let mut buf = Vec::with_capacity(total);
    for _ in 0..(1usize << (depth - mu)) {
        buf.extend_from_slice(&coeffs[..msg_len]);
    }
    for bit in (0..mu).rev() {
        let half = 1usize << bit;
        let step = half << 1;
        for base in (0..total).step_by(step) {
            let twiddle = sub.at(K(base as u64), None)[bit];
            for idx in 0..half {
                let lo = buf[base + idx];
                let hi = buf[base + half + idx];
                let new_lo = lo + hi * twiddle;
                buf[base + idx] = new_lo;
                buf[base + half + idx] = new_lo + hi;
            }
        }
    }
    buf
}

/// Fold an opened leaf row with `alphas` in `eq_kernel` order.
#[must_use]
pub fn fold_row(mut values: Vec<E>, alphas: &[E], mut trace: Option<&mut LeanVmTrace>) -> E {
    for &alpha in alphas {
        let half = values.len() / 2;
        for i in 0..half {
            let v0 = values[2 * i];
            let v1 = values[2 * i + 1];
            values[i] = match trace.as_deref_mut() {
                Some(tr) => {
                    let diff = tr.add_e(v0, v1);
                    let prod = tr.mul_e(alpha, diff);
                    tr.add_e(v0, prod)
                }
                None => v0 + alpha * (v0 + v1),
            };
        }
        values.truncate(half);
    }
    values.first().copied().unwrap_or(E::ZERO)
}

/// Batched query weight in the novel basis: `sum_q w_q prod_k (1 + p_k (1 + What_k(x_q)))`.
#[must_use]
pub fn induced_weight(
    message_log: usize,
    queries: &[u64],
    query_weights: &[E],
    point: &[E],
    mut trace: Option<&mut LeanVmTrace>,
) -> E {
    let subspace = Subspace::new(message_log);
    let mut total = E::ZERO;
    for (&weight, &query) in query_weights.iter().zip(queries) {
        let what = subspace.at(K(query), trace.as_deref_mut());
        let mut product = weight;
        for (&challenge, &value) in point.iter().zip(&what) {
            let factor = match trace.as_deref_mut() {
                Some(tr) => {
                    let scaled = tr.mul_ek(challenge, K::ONE + value);
                    tr.add_e(E::ONE, scaled)
                }
                None => E::ONE + challenge * (K::ONE + value),
            };
            product = match trace.as_deref_mut() {
                Some(tr) => tr.mul_e(product, factor),
                None => product * factor,
            };
        }
        total = match trace.as_deref_mut() {
            Some(tr) => tr.add_e(total, product),
            None => total + product,
        };
    }
    total
}

fn ext_row(words: &[K]) -> Vec<E> {
    words
        .as_chunks::<3>()
        .0
        .iter()
        .map(|&[c0, c1, c2]| E::new(c0.0, c1.0, c2.0))
        .collect()
}

/// Sample `count` positions in `0..2^depth`, packing `192 / depth` indices per `E` challenge.
pub fn sample_queries_from<F>(mut sample: F, depth: usize, count: usize) -> Vec<u64>
where
    F: FnMut() -> E,
{
    let per_word = 192 / depth;
    let mask = (1u64 << depth) - 1;
    let mut result = Vec::with_capacity(count);
    while result.len() < count {
        let s = sample();
        let limbs = [s.c0, s.c1, s.c2, 0];
        let take = per_word.min(count - result.len());
        for chunk in 0..take {
            let bit_off = chunk * depth;
            let limb = bit_off / 64;
            let shift = bit_off % 64;
            let window = (u128::from(limbs[limb]) | (u128::from(limbs[limb + 1]) << 64)) >> shift;
            #[allow(clippy::cast_possible_truncation)]
            result.push((window as u64) & mask);
        }
    }
    result
}

type WeightAt = Box<dyn Fn(&[E], &mut LeanVmTrace) -> E>;

struct GluedClaim {
    scalar: E,
    fold_start: usize,
    weight_at: WeightAt,
}

fn traced_eq_eval(left: &[E], right: &[E], trace: &mut LeanVmTrace) -> E {
    let mut result = E::ONE;
    for (&x, &y) in left.iter().zip(right) {
        let xy = trace.add_e(x, y);
        let term = trace.add_e(E::ONE, xy);
        result = trace.mul_e(result, term);
    }
    result
}

fn traced_multilinear_eval(
    mle: &[E],
    point: &[E],
    trace: &mut LeanVmTrace,
) -> Result<E, VerifierError> {
    if point.len() >= usize::BITS as usize || mle.len() != 1usize << point.len() {
        return Err(VerifierError::MultilinearSize);
    }
    let mut cur = mle.to_vec();
    for &r in point {
        let half = cur.len() / 2;
        for i in 0..half {
            let diff = trace.add_e(cur[2 * i], cur[2 * i + 1]);
            let prod = trace.mul_e(r, diff);
            cur[i] = trace.add_e(cur[2 * i], prod);
        }
        cur.truncate(half);
    }
    Ok(cur[0])
}

/// Verify a Case A `leanVM` WHIR opening under an explicit [`WhirConfig`].
///
/// # Errors
/// Fails on any transcript, Merkle, `PoW`, query-fold, or terminal mismatch.
#[allow(clippy::too_many_lines)]
pub fn verify_whir_with_config(
    transcript: &mut Transcript<'_, '_>,
    log_n: usize,
    lanes: usize,
    config: &WhirConfig,
    target: E,
    root: Digest,
    evaluate_basis: &dyn Fn(&[E], &mut LeanVmTrace) -> E,
) -> Result<(), VerifierError> {
    let levels = config.folds.len();
    if levels == 0 || config.log_inv_rates.len() != levels || config.queries.len() != levels {
        return Err(VerifierError::WhirShape);
    }

    let mut claim = target;
    let mut folds: Vec<E> = Vec::new();
    let mut glued: Vec<GluedClaim> = Vec::new();
    let mut current_root = root;

    for level in 0..levels {
        let fold_count = config.folds[level];
        let level_rate = config.log_inv_rates[level];
        let eqs = vec![None; fold_count];
        let (level_folds, folded) = sumcheck(transcript, claim, 3, &eqs)?;
        claim = folded;
        folds.extend_from_slice(&level_folds);

        let mu = log_n
            .checked_sub(folds.len())
            .ok_or(VerifierError::WhirShape)?;
        let final_level = level + 1 == levels;
        let depth = mu + level_rate;
        let leaf_words = if level == 0 {
            1usize << fold_count
        } else {
            3usize << fold_count
        };
        let row_words = if level == 0 { lanes } else { leaf_words };
        let lanes_of = |row: &[K]| -> Vec<E> {
            if level == 0 {
                row.iter().rev().map(|&w| E::from(w)).collect()
            } else {
                ext_row(row)
            }
        };

        if final_level {
            let residual = transcript.next_scalars(1usize << mu)?;
            transcript.grind_check(config.grinding_bits)?;
            let queries = sample_queries_from(|| transcript.sample(), depth, config.queries[level]);
            let words = transcript.merkle(current_root, depth, &queries, row_words, leaf_words)?;
            if transcript.checked() {
                let subspace = Subspace::new(mu);
                for (&query, row) in queries.iter().zip(words) {
                    let folded_leaf =
                        fold_row(lanes_of(&row), &level_folds, Some(transcript.trace()));
                    let what = subspace.at(K(query), Some(transcript.trace()));
                    let expected = novel_eval(&residual, &what, Some(transcript.trace()));
                    if folded_leaf != expected {
                        return Err(VerifierError::WhirFinalQuery);
                    }
                }
            }
            let tail_eqs = vec![None; mu];
            let (tail, final_claim) = sumcheck(transcript, claim, 3, &tail_eqs)?;
            if !transcript.checked() {
                return Ok(());
            }
            let mut point = Vec::with_capacity(folds.len() + tail.len());
            point.extend_from_slice(&folds);
            point.extend_from_slice(&tail);
            let lane_folds = config.folds[0];
            let mut rotated = Vec::with_capacity(point.len());
            rotated.extend_from_slice(&point[lane_folds..]);
            rotated.extend_from_slice(&point[..lane_folds]);
            let mut weight = evaluate_basis(&rotated, transcript.trace());
            for gc in &glued {
                let w = (gc.weight_at)(&point[gc.fold_start..], transcript.trace());
                let term = transcript.trace().mul_e(gc.scalar, w);
                weight = transcript.trace().add_e(weight, term);
            }
            let eval = traced_multilinear_eval(&residual, &tail, transcript.trace())?;
            let terminal = transcript.trace().mul_e(weight, eval);
            if terminal != final_claim {
                return Err(VerifierError::WhirTerminal);
            }
            return Ok(());
        }

        let next_root = transcript.next_digest()?;
        let ood_point = transcript.samples(mu);
        let ood_value = transcript.next_scalar()?;
        transcript.grind_check(config.grinding_bits)?;
        let queries = sample_queries_from(|| transcript.sample(), depth, config.queries[level]);
        let lambda = transcript.sample();
        let query_weights = powers(lambda, queries.len());
        let words = transcript.merkle(current_root, depth, &queries, row_words, leaf_words)?;
        let mut batched = E::ZERO;
        for (row, &qw) in words.iter().zip(&query_weights) {
            let folded_leaf = fold_row(lanes_of(row), &level_folds, Some(transcript.trace()));
            let term = transcript.trace().mul_e(qw, folded_leaf);
            batched = transcript.trace().add_e(batched, term);
        }
        let ood_term = transcript.trace().mul_e(lambda, ood_value);
        claim = transcript.trace().add_e(claim, ood_term);
        let fold_start = folds.len();
        glued.push(GluedClaim {
            scalar: lambda,
            fold_start,
            weight_at: Box::new(move |x, tr| traced_eq_eval(&ood_point, x, tr)),
        });
        let lambda2 = transcript.trace().mul_e(lambda, lambda);
        let q_term = transcript.trace().mul_e(lambda2, batched);
        claim = transcript.trace().add_e(claim, q_term);
        glued.push(GluedClaim {
            scalar: lambda2,
            fold_start,
            weight_at: Box::new(move |x, tr| {
                induced_weight(mu, &queries, &query_weights, x, Some(tr))
            }),
        });
        current_root = next_root;
    }
    Err(VerifierError::WhirNoTerminalLevel)
}

/// Verify a Case A `leanVM` WHIR opening using the production upstream query ladder.
///
/// # Errors
/// Fails on invalid shape or verification failure.
pub fn verify_whir(
    transcript: &mut Transcript<'_, '_>,
    log_n: usize,
    lanes: usize,
    log_inv_rate: usize,
    target: E,
    root: Digest,
    evaluate_basis: &dyn Fn(&[E], &mut LeanVmTrace) -> E,
) -> Result<(), VerifierError> {
    let config = derive_config(log_n, log_inv_rate)?;
    verify_whir_with_config(
        transcript,
        log_n,
        lanes,
        &config,
        target,
        root,
        evaluate_basis,
    )
}

/// Level-0 commitment rows and binary Poseidon2 Merkle tree.
#[derive(Clone, Debug)]
pub struct Level0Commitment {
    /// Reversed-lane codeword rows (`2^depth0` rows of `2^fold0` words).
    pub rows: Vec<Vec<K>>,
    /// Binary Goldilocks Poseidon2 Merkle tree over `rows`.
    pub tree: BinaryPoseidonTree,
}

/// Commit a level-0 `K`-polynomial (reshaped into `2^fold0` lanes of length `2^(log_n - fold0)`)
/// using additive NTT and binary Goldilocks Poseidon2 Merkle tree.
///
/// # Errors
/// Fails if `poly.len() != 2^log_n` or `lanes > 2^fold0`.
pub fn commit_level0(
    poly: &[K],
    log_n: usize,
    lanes: usize,
    config: &WhirConfig,
) -> Result<Level0Commitment, VerifierError> {
    if poly.len() != 1usize << log_n {
        return Err(VerifierError::MultilinearSize);
    }
    let fold0 = config.folds[0];
    let total_lanes = 1usize << fold0;
    if lanes > total_lanes {
        return Err(VerifierError::WhirShape);
    }
    let mu0 = log_n.checked_sub(fold0).ok_or(VerifierError::WhirShape)?;
    let depth0 = mu0 + config.log_inv_rates[0];
    let n_rows = 1usize << depth0;
    let m = 1usize << mu0;

    // Lane l holds poly[l * m .. (l + 1) * m], evaluated on 2^depth0 points.
    let mut lane_evals = Vec::with_capacity(total_lanes);
    for l in 0..total_lanes {
        let coeffs = &poly[l * m..(l + 1) * m];
        lane_evals.push(additive_ntt_k(coeffs, mu0, depth0));
    }

    // Row q stores lanes in reversed order so lanes_of reverses back to 0..total_lanes.
    let mut rows = vec![Vec::with_capacity(total_lanes); n_rows];
    for lane in lane_evals.iter().rev() {
        for (row, &val) in rows.iter_mut().zip(lane) {
            row.push(val);
        }
    }
    let tree = BinaryPoseidonTree::build(n_rows, |q| rows[q].clone())?;
    Ok(Level0Commitment { rows, tree })
}

/// Run quadratic sumcheck rounds `sum_i poly[i] * weight[i] = claim`, folding LSB-first.
fn prove_sumcheck_rounds(
    transcript: &mut ProverTranscript,
    poly: &mut Vec<E>,
    weight: &mut Vec<E>,
    rounds: usize,
) -> Vec<E> {
    let mut challenges = Vec::with_capacity(rounds);
    for _ in 0..rounds {
        let half = poly.len() / 2;
        let mut c0 = E::ZERO;
        let mut c2 = E::ZERO;
        for i in 0..half {
            let p0 = poly[2 * i];
            let p1 = poly[2 * i + 1];
            let w0 = weight[2 * i];
            let w1 = weight[2 * i + 1];
            c0 += p0 * w0;
            c2 += (p0 + p1) * (w0 + w1);
        }
        transcript.add_round_poly(&[c0, E::ZERO, c2], false);
        let r = transcript.sample();
        challenges.push(r);
        for i in 0..half {
            poly[i] = poly[2 * i] + r * (poly[2 * i] + poly[2 * i + 1]);
            weight[i] = weight[2 * i] + r * (weight[2 * i] + weight[2 * i + 1]);
        }
        poly.truncate(half);
        weight.truncate(half);
    }
    challenges
}

/// Generate a valid Case A binary WHIR opening proof matching [`verify_whir_with_config`].
///
/// `poly` has `2^log_n` base-field `K` entries indexed by `(low_msg_bits, high_lane_bits)`
/// (i.e. lane `l` sits at `poly[l * 2^mu0 .. (l+1) * 2^mu0]`).
/// `weights` has `2^log_n` extension-field `E` weights in the same `(low_msg_bits, high_lane_bits)`
/// order (so `evaluate_basis` receives `[msg_point, lane_point]`).
///
/// # Errors
/// Fails on size mismatch or grinding failure.
#[allow(clippy::too_many_lines)]
pub fn prove_whir_with_config(
    transcript: &mut ProverTranscript,
    poly_k: &[K],
    weights_in: &[E],
    log_n: usize,
    lanes: usize,
    config: &WhirConfig,
    level0: &Level0Commitment,
) -> Result<(), VerifierError> {
    let num_levels = config.folds.len();
    let fold0 = config.folds[0];
    let mu0 = log_n.checked_sub(fold0).ok_or(VerifierError::WhirShape)?;
    let n_lanes0 = 1usize << fold0;
    let m0 = 1usize << mu0;

    // Reshape from lane-major [l * m0 + j] to LSB-lane-first [j * n_lanes0 + l] so the
    // first `fold0` LSB sumcheck rounds fold the lane variables `0..fold0`.
    let mut poly = vec![E::ZERO; 1usize << log_n];
    let mut weight = vec![E::ZERO; 1usize << log_n];
    for l in 0..n_lanes0 {
        for j in 0..m0 {
            poly[j * n_lanes0 + l] = E::from(poly_k[l * m0 + j]);
            weight[j * n_lanes0 + l] = weights_in[l * m0 + j];
        }
    }

    let mut current_tree_rows_e: Option<Vec<Vec<K>>> = None;
    let mut current_tree: Option<BinaryPoseidonTree> = None;

    for level in 0..num_levels {
        let fold_count = config.folds[level];
        let level_rate = config.log_inv_rates[level];
        let _folds = prove_sumcheck_rounds(transcript, &mut poly, &mut weight, fold_count);
        let mu = poly.len().trailing_zeros() as usize;
        let depth = mu + level_rate;
        let final_level = level + 1 == num_levels;

        let open_level = |queries: &[u64]| -> Vec<u8> {
            if level == 0 {
                let drop_prefix = n_lanes0 - lanes;
                level0
                    .tree
                    .open(queries, |q| level0.rows[q][drop_prefix..].iter().copied())
            } else {
                match (&current_tree, &current_tree_rows_e) {
                    (Some(tree), Some(rows)) => tree.open(queries, |q| rows[q].iter().copied()),
                    _ => Vec::new(),
                }
            }
        };

        if final_level {
            transcript.add_scalars(&poly);
            transcript.grind(config.grinding_bits)?;
            let queries = sample_queries_from(|| transcript.sample(), depth, config.queries[level]);
            transcript.add_merkle_opening(open_level(&queries));
            let _tail = prove_sumcheck_rounds(transcript, &mut poly, &mut weight, mu);
            return Ok(());
        }

        // Next level commits `poly` reshaped into `2^next_fold` lanes of length `2^(mu - next_fold)`.
        let next_fold = config.folds[level + 1];
        let next_lanes = 1usize << next_fold;
        let next_mu = mu - next_fold;
        let next_depth = next_mu + config.log_inv_rates[level + 1];
        let next_rows_n = 1usize << next_depth;
        let next_m = 1usize << next_mu;

        // Recall LSB folding splits indices by `j * next_lanes + l`, so lane `l` has
        // message coefficients `poly[j * next_lanes + l]` for `j = 0..next_m`!
        let mut next_lane_evals = Vec::with_capacity(next_lanes);
        for l in 0..next_lanes {
            let mut lane_coeffs = Vec::with_capacity(next_m);
            for j in 0..next_m {
                lane_coeffs.push(poly[j * next_lanes + l]);
            }
            next_lane_evals.push(additive_ntt_e(&lane_coeffs, next_mu, next_depth));
        }
        let mut next_rows = Vec::with_capacity(next_rows_n);
        for q in 0..next_rows_n {
            let mut words = Vec::with_capacity(3 * next_lanes);
            for lane in &next_lane_evals {
                let v = lane[q];
                words.push(K(v.c0));
                words.push(K(v.c1));
                words.push(K(v.c2));
            }
            next_rows.push(words);
        }
        let next_tree = BinaryPoseidonTree::build(next_rows_n, |q| next_rows[q].clone())?;
        transcript.add_digest(next_tree.root());

        let ood_point = transcript.samples(mu);
        let ood_value = multilinear_eval(&poly, &ood_point)?;
        transcript.add_scalar(ood_value);

        transcript.grind(config.grinding_bits)?;
        let queries = sample_queries_from(|| transcript.sample(), depth, config.queries[level]);
        let lambda = transcript.sample();
        let query_weights = powers(lambda, queries.len());
        transcript.add_merkle_opening(open_level(&queries));

        // Update running weight table with OOD + batched query novel-basis weights!
        let ood_eq = crate::multilinear::eq_kernel(&ood_point);
        for (w, e) in weight.iter_mut().zip(ood_eq) {
            *w += lambda * e;
        }
        let lambda2 = lambda * lambda;
        let subspace = Subspace::new(mu);
        for (&query, &qw) in queries.iter().zip(&query_weights) {
            let scale = lambda2 * qw;
            let what = subspace.at(K(query), None);
            let basis = novel_basis(&what, poly.len(), None);
            for (w, b) in weight.iter_mut().zip(basis) {
                *w += scale * b;
            }
        }

        current_tree = Some(next_tree);
        current_tree_rows_e = Some(next_rows);
    }
    Ok(())
}

/// Evaluate `eq(point, .)` on a weight table for convenience in tests.
pub fn point_claim_weight(point: &[E]) -> impl Fn(&[E], &mut LeanVmTrace) -> E + '_ {
    move |x, tr| traced_eq_eval(point, x, tr)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::multilinear::{dot, eq_kernel};
    use starkryoshka_field::Fp;

    fn sample_poly(log_n: usize) -> Vec<K> {
        let mut s = 0x2545_f491_4f6c_dd1du64;
        (0..1usize << log_n)
            .map(|_| {
                s ^= s << 13;
                s ^= s >> 7;
                s ^= s << 17;
                K(s)
            })
            .collect()
    }

    #[test]
    fn additive_ntt_matches_novel_eval() {
        let mu = 5;
        let depth = 7;
        let coeffs = sample_poly(mu);
        let evals = additive_ntt_k(&coeffs, mu, depth);
        let sub = Subspace::new(mu);
        let coeffs_e: Vec<E> = coeffs.iter().map(|&c| E::from(c)).collect();
        for (q, &val) in evals.iter().enumerate() {
            let what = sub.at(K(q as u64), None);
            assert_eq!(E::from(val), novel_eval(&coeffs_e, &what, None));
        }
    }

    #[test]
    fn whir_case_a_roundtrip_and_tamper_rejection() {
        let log_n = 12;
        let lanes = 64;
        let config = test_config(log_n, 2, vec![12, 8], 8);
        let poly = sample_poly(log_n);
        let level0 = commit_level0(&poly, log_n, lanes, &config)
            .unwrap_or_else(|e| unreachable!("commit failed: {e:?}"));
        let root = level0.tree.root();
        let iv = [
            Fp::from_u64(1),
            Fp::from_u64(2),
            Fp::from_u64(3),
            Fp::from_u64(4),
        ];
        let pub_in = [
            Fp::from_u64(5),
            Fp::from_u64(6),
            Fp::from_u64(7),
            Fp::from_u64(8),
        ];

        // Prover side
        let mut pt = ProverTranscript::new(iv, pub_in);
        pt.add_digest(root);
        let z = pt.samples(log_n);
        let weights = eq_kernel(&z);
        let poly_e: Vec<E> = poly.iter().map(|&k| E::from(k)).collect();
        let target = dot(&poly_e, &weights);
        pt.add_scalar(target);
        assert!(
            prove_whir_with_config(&mut pt, &poly, &weights, log_n, lanes, &config, &level0)
                .is_ok()
        );
        let proof = pt.into_proof();

        // Verifier side (with full trace recording)
        let mut trace = LeanVmTrace::full();
        let mut vt = Transcript::new(&proof, iv, pub_in, &mut trace, true);
        let v_root = vt.next_digest().unwrap_or_else(|e| unreachable!("{e:?}"));
        assert_eq!(v_root, root);
        let v_z = vt.samples(log_n);
        assert_eq!(v_z, z);
        let v_target = vt.next_scalar().unwrap_or_else(|e| unreachable!("{e:?}"));
        assert_eq!(v_target, target);
        assert!(
            verify_whir_with_config(
                &mut vt,
                log_n,
                lanes,
                &config,
                v_target,
                v_root,
                &point_claim_weight(&v_z),
            )
            .is_ok()
        );
        assert!(vt.finish().is_ok());
        assert!(trace.stats.poseidon2_perms > 0);
        assert!(trace.stats.e_muls > 0);
        assert_eq!(trace.e_muls.len(), trace.stats.e_muls);
        assert_eq!(trace.perms.len(), trace.stats.poseidon2_perms);

        // Tamper checks: corrupt first byte, middle byte, last byte
        for pos in [0, 32, proof.len() / 2, proof.len() - 1] {
            let mut bad = proof.clone();
            bad[pos] ^= 1;
            let mut tr = LeanVmTrace::counts_only();
            let res = (|| -> Result<(), VerifierError> {
                let mut vt = Transcript::new(&bad, iv, pub_in, &mut tr, true);
                let vr = vt.next_digest()?;
                let vz = vt.samples(log_n);
                let vtar = vt.next_scalar()?;
                verify_whir_with_config(
                    &mut vt,
                    log_n,
                    lanes,
                    &config,
                    vtar,
                    vr,
                    &point_claim_weight(&vz),
                )?;
                vt.finish()
            })();
            assert!(res.is_err(), "tampered byte {pos} unexpectedly accepted");
        }
    }
}
