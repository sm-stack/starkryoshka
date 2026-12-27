//! WHIR opening.

use crate::count::{Op, add};
use crate::field::{E, K, powers};
use crate::layout::{MAX_STACKED_LOG, MIN_STACKED_LOG};
use crate::multilinear::{eq_eval, multilinear_eval};
use crate::sponge::OuterDigest;
use crate::transcript::{Transcript, sumcheck};
use crate::{VerifierError, require};
use alloc::{boxed::Box, vec, vec::Vec};

/// The smallest `log_inv_rate` a proof can use, its code rate being `2^-log_inv_rate`.
pub const MIN_LOG_INV_RATE: usize = 1;
/// The largest `log_inv_rate` a proof can use.
pub const MAX_LOG_INV_RATE: usize = 4;
/// Level 0's fold count, which is also the number of lanes a level-0 leaf holds, `2^INITIAL_FOLDING_FACTOR`.
pub const INITIAL_FOLDING_FACTOR: usize = 6;
/// Every later level's fold count.
pub const SUBSEQUENT_FOLDING_FACTOR: usize = 4;
/// Bits the domain shrinks by after level 0's fold.
pub const RS_DOMAIN_INITIAL_REDUCTION_FACTOR: usize = 3;
/// Bits the domain shrinks by after every later fold.
pub const RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR: usize = 1;
/// Folding stops once at most this many variables remain: the final level is sent in clear.
pub const RESIDUAL_MAX_LOG: usize = 5;
/// Before each level's query message: its positions and, below the final level, the level's lambda.
pub const QUERY_GRINDING_BITS: u32 = 17;

// A fold raises the rate by its size minus the domain's reduction (`derive_config`).
const _: () = assert!(RS_DOMAIN_INITIAL_REDUCTION_FACTOR <= INITIAL_FOLDING_FACTOR);
const _: () = assert!(RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR <= SUBSEQUENT_FOLDING_FACTOR);
// The recursion guest rotates the terminal point left by the lane fold to index it by witness coordinate, and the
// residual segment is what the last lane challenges rotate past, so the residual may never be longer than that fold
// (`aggregation`'s placeholder emitter re-checks this per derived candidate).
const _: () = assert!(RESIDUAL_MAX_LOG <= INITIAL_FOLDING_FACTOR);

#[rustfmt::skip]
const WHIR_QUERIES: [[&[usize]; MAX_STACKED_LOG - MIN_STACKED_LOG + 1]; MAX_LOG_INV_RATE - MIN_LOG_INV_RATE + 1] = [
    [&[223,56,30], &[223,56,31], &[223,56,32], &[223,56,32], &[223,56,32,22], &[223,56,32,22], &[224,56,32,23], &[224,56,32,23], &[224,56,32,23,17], &[224,56,32,23,17], &[224,56,32,23,18], &[225,56,32,23,18], &[225,56,32,23,18,14], &[225,56,32,23,18,14], &[226,56,32,23,18,14]],
    [&[112,45,27], &[112,45,28], &[112,45,28], &[112,45,28], &[112,45,28,20], &[112,45,28,20], &[112,45,28,21], &[112,45,28,21], &[112,45,28,21,16], &[112,45,28,21,16], &[112,45,28,21,16], &[112,45,28,21,16], &[112,45,28,21,16,13], &[113,45,28,21,16,14], &[113,45,28,21,17,14]],
    [&[75,37,24], &[75,37,25], &[75,38,25], &[75,38,25], &[75,38,25,18], &[75,38,25,19], &[75,38,25,19], &[75,38,25,19], &[75,38,25,19,15], &[75,38,25,19,15], &[75,38,25,19,15], &[75,38,25,19,15], &[75,38,25,19,15,13], &[75,38,25,19,15,13], &[75,38,25,19,16,13]],
    [&[56,32,22], &[56,32,22], &[56,32,23], &[56,32,23], &[56,32,23,17], &[56,32,23,17], &[56,32,23,18], &[56,32,23,18], &[56,32,23,18,14], &[56,32,23,18,14], &[56,32,23,18,14], &[56,32,23,18,15], &[56,32,23,18,15,12], &[57,32,23,18,15,12], &[57,33,23,18,15,12]],
];

pub struct WhirConfig {
    pub log_inv_rates: Vec<usize>,
    pub folds: Vec<usize>,
    pub queries: &'static [usize],
}

/// The tabulated query counts at stacked size `log_n` and rate, `None` outside the admitted shapes.
#[doc(hidden)]
pub fn whir_queries(log_n: usize, log_inv_rate: usize) -> Option<&'static [usize]> {
    WHIR_QUERIES
        .get(log_inv_rate.checked_sub(MIN_LOG_INV_RATE)?)?
        .get(log_n.checked_sub(MIN_STACKED_LOG)?)
        .copied()
}

/// The opening shape at this size and rate: the ladder geometry, then the tabulated query counts.
///
/// # Errors
/// Outside the tabulated shapes.
pub fn derive_config(log_n: usize, log_inv_rate: usize) -> Result<WhirConfig, VerifierError> {
    let queries = whir_queries(log_n, log_inv_rate).ok_or(VerifierError::WhirShape)?;
    let mut folds = vec![INITIAL_FOLDING_FACTOR];
    let mut log_inv_rates = vec![log_inv_rate];
    let mut remaining = log_n
        .checked_sub(INITIAL_FOLDING_FACTOR)
        .ok_or(VerifierError::WhirShape)?;
    // The previous level's rate and fold; a fold raises the rate by its size less the domain's reduction, which the
    // assertions above keep no larger than the fold.
    let (mut rate, mut fold) = (log_inv_rate, INITIAL_FOLDING_FACTOR);
    while remaining > RESIDUAL_MAX_LOG {
        let reduction = if folds.len() == 1 {
            RS_DOMAIN_INITIAL_REDUCTION_FACTOR
        } else {
            RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR
        };
        rate = (rate + fold).checked_sub(reduction).ok_or(VerifierError::WhirShape)?;
        log_inv_rates.push(rate);
        fold = SUBSEQUENT_FOLDING_FACTOR.min(remaining);
        remaining -= fold;
        folds.push(fold);
    }
    require(queries.len() == folds.len(), VerifierError::QueryCountLadder)?;
    Ok(WhirConfig {
        log_inv_rates,
        folds,
        queries,
    })
}

/// Regroup a level's leaf words into the E values they encode, three per lane.
fn ext_row(words: &[K]) -> Vec<E> {
    words
        .as_chunks()
        .0
        .iter()
        .map(|&[c0, c1, c2]| E::new(c0.limb(), c1.limb(), c2.limb()))
        .collect()
}

// Offsets can straddle limbs. depth is in 1..64 and offset + depth <= 192.
pub(crate) fn position([a, b, c]: [u64; 3], offset: usize, depth: usize) -> K {
    let limbs = [a, b, c, 0];
    let (limb, shift) = (offset / 64, offset % 64);
    let window = (u128::from(limbs[limb]) | u128::from(limbs[limb + 1]) << 64) >> shift;
    K(u64::try_from(window & ((1u128 << depth) - 1)).unwrap_or_default())
}

#[cfg(feature = "witness")]
pub(crate) struct Position(());
#[cfg(feature = "witness")]
fn query_position(value: K) -> u64 {
    crate::witness::query_position(value, Position(()))
}
#[cfg(not(feature = "witness"))]
fn query_position(value: K) -> u64 {
    value.limb()
}

/// `count` positions in a block of `2^depth` rows, `192 / depth` from each challenge. A depth outside `1..64` is an
/// error.
fn sample_queries(transcript: &mut Transcript, depth: usize, count: usize) -> Result<Vec<K>, VerifierError> {
    require((1..64).contains(&depth), VerifierError::WhirShape)?;
    let per_word = 192 / depth;
    add(Op::Queries, count as u64);
    add(Op::QueryBits, (count * depth) as u64);
    let mut result = Vec::with_capacity(count);
    while result.len() < count {
        let sample = transcript.sample();
        for chunk in 0..per_word.min(count - result.len()) {
            #[cfg(feature = "witness")]
            let query = crate::witness::query(sample, chunk * depth, depth);
            #[cfg(not(feature = "witness"))]
            let query = position(sample.limbs(), chunk * depth, depth);
            result.push(query);
        }
    }
    Ok(result)
}

/// The subspace polynomials' normalizers. The subspaces are spanned by powers of x, so every one lies in K.
pub fn subspace_roots(log_n: usize) -> Vec<K> {
    let mut roots = vec![K::ONE];
    let mut layer: Vec<K> = (1..=log_n).map(|i| K(1 << i)).collect();
    for _ in 0..log_n {
        let root = roots[roots.len() - 1];
        for value in &mut layer {
            *value = value.square() + root * *value;
        }
        roots.push(layer.remove(0));
    }
    roots
}

/// The normalized subspace polynomials `What_i = W_i / W_i(beta_i)` for `i <= mu`, at points of the RS domain.
pub struct Subspace {
    roots: Vec<K>,
    inverses: Vec<K>,
}

impl Subspace {
    pub fn new(mu: usize) -> Self {
        let roots = subspace_roots(mu);
        let inverses = roots.iter().map(|value| value.inv()).collect();
        Self { roots, inverses }
    }

    /// `What_i(x)` for `i <= mu`, by `W_(i+1) = W_i^2 + W_i(beta_i) W_i`.
    pub fn at(&self, x: K) -> Vec<K> {
        let mut basis = x;
        let mut values = Vec::with_capacity(self.roots.len());
        for (&root, &inverse) in self.roots.iter().zip(&self.inverses) {
            values.push(basis * inverse);
            basis = basis.square() + root * basis;
        }
        values
    }
}

/// `X_c(x) = prod_{i: c_i = 1} What_i(x)` for every `c < count`, from `What_i(x)` (Annex D's novel basis). The basis
/// needs `What_i` for every bit of its indices: an error without.
fn novel_basis(what: &[K], count: usize) -> Result<Vec<K>, VerifierError> {
    let mut basis = vec![K::ONE];
    for &value in what {
        if basis.len() >= count {
            break;
        }
        let doubled: Vec<K> = basis.iter().map(|&b| b * value).collect();
        basis.extend(doubled);
    }
    require(basis.len() >= count, VerifierError::WhirShape)?;
    basis.truncate(count);
    Ok(basis)
}

/// `P(x) = sum_c p_c X_c(x)`, `p` the coefficients in the novel basis.
fn novel_eval(coefficients: &[E], what: &[K]) -> Result<E, VerifierError> {
    let basis = novel_basis(what, coefficients.len())?;
    Ok(coefficients.iter().zip(basis).map(|(&p, b)| p * b).sum())
}

/// One opened row, its lanes in `eq_kernel` order, folded round by round as the prover folds the lanes: round `j`
/// takes lanes `2m` and `2m + 1` to `(1 + alpha_j) v_2m + alpha_j v_(2m+1)`. One round per lane variable: a row of
/// another width is an error.
fn fold_row(mut values: Vec<E>, alphas: &[E]) -> Result<E, VerifierError> {
    for &alpha in alphas {
        let half = values.len() / 2;
        for i in 0..half {
            values[i] = values[2 * i] + alpha * (values[2 * i] + values[2 * i + 1]);
        }
        values.truncate(half);
    }
    match values[..] {
        [value] => Ok(value),
        _ => Err(VerifierError::WhirShape),
    }
}

/// The level's batched query claims, as one weight at `point`, of `message_log` coordinates: each query's novel-basis
/// column weight (Annex D, `lem:colweight`), `prod_k (1 + p_k (1 + What_k(x_q)))`, scaled by its power of the level's
/// batching challenge.
fn induced_weight(message_log: usize, queries: &[K], query_weights: &[E], point: &[E]) -> E {
    let subspace = Subspace::new(message_log);
    let mut total = E::ZERO;
    for (&weight, &query) in query_weights.iter().zip(queries) {
        let what = subspace.at(query);
        let mut product = weight;
        for (&challenge, &value) in point.iter().zip(&what) {
            product *= E::ONE + challenge * (K::ONE + value);
        }
        total += product;
    }
    total
}

type WeightAt = Box<dyn Fn(&[E]) -> Result<E, VerifierError>>;

/// One claim glued into the running claim, and the weight it owes back.
///
/// A level's batched queries and its OOD claim differ only in that weight: both are a power of the level's lambda
/// times a function of the terminal point, restricted to the level's own message coordinates.
struct GluedClaim {
    scalar: E,         // the power of lambda it was glued with
    fold_start: usize, // how many folds preceded the level
    weight_at: WeightAt,
}

/// Verify the base-field multilevel opening with a one-point terminal check.
///
/// Each fold round is a degree-2 sumcheck round, its challenge folding the next lane variable of the oracle and of the
/// weight, so the folds are the weight's point. A non-final level then commits the folded polynomial, and glues its
/// OOD claim and its queries, each opened row folded as the lanes were. The final level sends the folded polynomial,
/// checks the queries against it, and closes with a sumcheck over it. Level 0 commits the first `lanes` of its lanes,
/// the others zero.
pub fn verify_whir(
    transcript: &mut Transcript,
    log_n: usize,
    lanes: usize,
    log_inv_rate: usize,
    target: E,
    root: OuterDigest,
    evaluate_basis: &dyn Fn(&[E]) -> Result<E, VerifierError>,
) -> Result<(), VerifierError> {
    let config = derive_config(log_n, log_inv_rate)?;
    verify_config(transcript, log_n, lanes, target, root, evaluate_basis, &config)
}

pub(crate) fn verify_config(
    transcript: &mut Transcript,
    log_n: usize,
    lanes: usize,
    target: E,
    root: OuterDigest,
    evaluate_basis: &dyn Fn(&[E]) -> Result<E, VerifierError>,
    config: &WhirConfig,
) -> Result<(), VerifierError> {
    let levels = config.folds.len();

    let mut claim = target;
    let mut folds: Vec<E> = Vec::new();
    let mut glued: Vec<GluedClaim> = Vec::new();
    let mut current_root = root;

    let shape = config.folds.iter().zip(&config.log_inv_rates).zip(config.queries);
    for (level, ((&fold_count, &level_rate), &query_count)) in shape.enumerate() {
        let (level_folds, folded) = sumcheck(transcript, claim, 3, &vec![None; fold_count])?;
        claim = folded;
        folds.extend(&level_folds);

        let mu = log_n.checked_sub(folds.len()).ok_or(VerifierError::WhirShape)?;
        let final_level = level + 1 == levels;
        let depth = mu + level_rate;
        // Level 0 committed the K witness, one leaf word per lane, its row behind the zero words of the lanes the
        // commitment leaves out; every deeper level a folded E one, three words per lane.
        let leaf_words = if level == 0 { 1 << fold_count } else { 3 << fold_count };
        let row_words = if level == 0 { lanes } else { leaf_words };
        // The opened rows' lanes in eq_kernel order: level 0's leaf image reversed.
        let lanes_of = |row: &[K]| -> Vec<E> {
            if level == 0 {
                row.iter()
                    .rev()
                    .map(|&word| {
                        #[cfg(feature = "witness")]
                        let word = crate::witness::source(word, crate::witness::Input::Leaf);
                        E::from(word)
                    })
                    .collect()
            } else {
                let values = ext_row(row);
                #[cfg(feature = "witness")]
                let values = values
                    .into_iter()
                    .map(|x| crate::witness::source(x, crate::witness::Input::Leaf))
                    .collect();
                values
            }
        };

        if final_level {
            let residual = transcript.next_scalars(1 << mu)?;
            transcript.grind_check(QUERY_GRINDING_BITS)?;
            let queries = sample_queries(transcript, depth, query_count)?;
            let words = transcript.merkle(
                current_root,
                depth,
                &queries.iter().copied().map(query_position).collect::<Vec<_>>(),
                row_words,
                leaf_words,
            )?;
            let subspace = Subspace::new(mu);
            for (&query, row) in queries.iter().zip(words) {
                require(
                    fold_row(lanes_of(&row), &level_folds)?.matches(novel_eval(&residual, &subspace.at(query))?),
                    VerifierError::WhirFinalQuery,
                )?;
            }
            let (tail, claim) = sumcheck(transcript, claim, 3, &vec![None; mu])?;
            // Each glued claim is rebound at the terminal point: the folds drawn after it was made, then the tail.
            let point = [&folds[..], &tail].concat();
            let (lanes_point, rest) = point
                .split_at_checked(INITIAL_FOLDING_FACTOR)
                .ok_or(VerifierError::WhirShape)?;
            let mut weight = evaluate_basis(&[rest, lanes_point].concat())?;
            for glued_claim in &glued {
                let at = point.get(glued_claim.fold_start..).ok_or(VerifierError::WhirShape)?;
                weight += glued_claim.scalar * (glued_claim.weight_at)(at)?;
            }
            let terminal = weight * multilinear_eval(&residual, &tail)?;
            return require(terminal.matches(claim), VerifierError::WhirTerminal);
        }

        let next_root = transcript.next_digest()?;
        let ood_point = transcript.samples(mu);
        let ood_value = transcript.next_scalar()?;
        // The queries and lambda, one message.
        transcript.grind_check(QUERY_GRINDING_BITS)?;
        let queries = sample_queries(transcript, depth, query_count)?;
        let lambda = transcript.sample();
        let query_weights = powers(lambda, queries.len());
        let words = transcript.merkle(
            current_root,
            depth,
            &queries.iter().copied().map(query_position).collect::<Vec<_>>(),
            row_words,
            leaf_words,
        )?;
        let mut batched = E::ZERO;
        for (row, &query_weight) in words.iter().zip(&query_weights) {
            batched += query_weight * fold_row(lanes_of(row), &level_folds)?;
        }
        // The OOD claim takes lambda, the query batch lambda^2 times its own powers of lambda.
        claim += lambda * ood_value;
        glued.push(GluedClaim {
            scalar: lambda,
            fold_start: folds.len(),
            weight_at: Box::new(move |x| eq_eval(&ood_point, x)),
        });
        let lambda2 = lambda * lambda;
        claim += lambda2 * batched;
        glued.push(GluedClaim {
            scalar: lambda2,
            fold_start: folds.len(),
            weight_at: Box::new(move |x| Ok(induced_weight(mu, &queries, &query_weights, x))),
        });
        current_root = next_root;
    }

    Err(VerifierError::WhirNoTerminalLevel)
}

#[cfg(test)]
#[allow(clippy::expect_used, reason = "tests")]
mod tests {
    use super::*;
    use crate::field::random_e;

    /// `W_i(x) = prod_(u in span(1, x, ..., x^(i-1))) (x + u)`, straight from the definition.
    fn vanishing(i: usize, x: K) -> K {
        (0..1u64 << i).fold(K::ONE, |acc, u| acc * (x + K(u)))
    }

    fn reference_what(i: usize, x: K) -> K {
        vanishing(i, x) * vanishing(i, K(1 << i)).inv()
    }

    /// `What_i(x)` and `P(x) = sum_c p_c X_c(x)` against the vanishing polynomials multiplied out.
    #[test]
    fn novel_basis_matches_the_vanishing_products() {
        let mut next = random_e(0x2545_F491_4F6C_DD1D);
        let mu = 4;
        let subspace = Subspace::new(mu);
        let coefficients: Vec<E> = (0..(1 << mu) + 3).map(|_| next()).collect();
        for x in [K(0), K(5), K(1 << mu), K(next().limbs()[0])] {
            let what = subspace.at(x);
            for (i, &value) in what.iter().enumerate() {
                assert_eq!(value, reference_what(i, x), "What_{i}({x:?})");
            }
            let expected = coefficients
                .iter()
                .enumerate()
                .map(|(c, &p)| {
                    (0..=mu)
                        .filter(|i| c >> i & 1 == 1)
                        .fold(p, |acc, i| acc * reference_what(i, x))
                })
                .sum();
            assert_eq!(novel_eval(&coefficients, &what), Ok(expected));
        }
    }

    /// A row of lane values folds to the folded lane's value at its point.
    #[test]
    fn row_fold_is_the_folded_lane() {
        let mut next = random_e(0x2545_F491_4F6C_DD1D);
        let (mu, k) = (4, 3);
        let subspace = Subspace::new(mu);
        let mut lanes: Vec<Vec<E>> = (0..1 << k).map(|_| (0..1 << mu).map(|_| next()).collect()).collect();
        let alphas: Vec<E> = (0..k).map(|_| next()).collect();
        let points: Vec<K> = (0..4).map(|_| K(next().limbs()[0])).collect();
        let rows: Vec<Vec<E>> = points
            .iter()
            .map(|&x| {
                lanes
                    .iter()
                    .map(|lane| novel_eval(lane, &subspace.at(x)))
                    .collect::<Result<_, _>>()
            })
            .collect::<Result<_, _>>()
            .expect("the basis covers every coefficient");
        for &alpha in &alphas {
            lanes = lanes
                .as_chunks::<2>()
                .0
                .iter()
                .map(|[f0, f1]| f0.iter().zip(f1).map(|(&a, &b)| a + alpha * (a + b)).collect())
                .collect();
        }
        for (&x, row) in points.iter().zip(rows) {
            assert_eq!(fold_row(row, &alphas), novel_eval(&lanes[0], &subspace.at(x)));
        }
    }
}
