//! WHIR opening.

use crate::count::{Op, add};
use crate::field::{E, K, powers};
use crate::layout::{MAX_STACKED_LOG, MIN_STACKED_LOG};
use crate::multilinear::{dot, eq_eval, eq_kernel, multilinear_eval};
#[cfg(test)]
mod reference;
use crate::sponge::{Duplex, LeafOrder, OuterDigest};
use crate::transcript::{Transcript, sumcheck, sumcheck_ground};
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

#[derive(Clone, Copy, Debug)]
pub struct Shape {
    pub initial_fold: usize,
    pub initial_reduction: usize,
    pub fold: usize,
    pub reduction: usize,
    pub residual_max: usize,
    pub grind: u32,
    pub order: LeafOrder,
}
impl Shape {
    pub const LEANVM: Self = Self {
        initial_fold: INITIAL_FOLDING_FACTOR,
        initial_reduction: RS_DOMAIN_INITIAL_REDUCTION_FACTOR,
        fold: SUBSEQUENT_FOLDING_FACTOR,
        reduction: RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR,
        residual_max: RESIDUAL_MAX_LOG,
        grind: QUERY_GRINDING_BITS,
        order: LeafOrder::Descending,
    };
}
pub struct WhirConfig {
    pub shape: Shape,
    pub fold_grind: Vec<u32>,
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
    derive_config_with(
        Shape::LEANVM,
        log_n,
        log_inv_rate,
        whir_queries(log_n, log_inv_rate).ok_or(VerifierError::WhirShape)?,
        &[],
    )
}

/// An empty grind table denotes zero work before all folds.
/// # Errors
/// Rejects inconsistent ladders and work factors.
pub fn derive_config_with(
    shape: Shape,
    log_n: usize,
    log_inv_rate: usize,
    queries: &'static [usize],
    grinds: &[u32],
) -> Result<WhirConfig, VerifierError> {
    require(
        log_n <= 32
            && (1..=4).contains(&log_inv_rate)
            && (1..=6).contains(&shape.initial_fold)
            && (1..=6).contains(&shape.fold)
            && shape.residual_max <= 6
            && shape.grind < 64
            && shape.initial_reduction <= shape.initial_fold
            && shape.reduction <= shape.fold
            && !queries.contains(&0)
            && grinds.iter().all(|&g| g < 64),
        VerifierError::WhirShape,
    )?;
    let mut folds = vec![shape.initial_fold];
    let mut log_inv_rates = vec![log_inv_rate];
    let mut remaining = log_n.checked_sub(shape.initial_fold).ok_or(VerifierError::WhirShape)?;
    // The previous level's rate and fold; a fold raises the rate by its size less the domain's reduction, which the
    // assertions above keep no larger than the fold.
    let (mut rate, mut fold) = (log_inv_rate, shape.initial_fold);
    while remaining > shape.residual_max {
        let reduction = if folds.len() == 1 {
            shape.initial_reduction
        } else {
            shape.reduction
        };
        rate = (rate + fold).checked_sub(reduction).ok_or(VerifierError::WhirShape)?;
        log_inv_rates.push(rate);
        fold = shape.fold.min(remaining);
        remaining -= fold;
        folds.push(fold);
    }
    require(queries.len() == folds.len(), VerifierError::QueryCountLadder)?;
    require(
        grinds.is_empty() || grinds.len() == folds.len(),
        VerifierError::QueryCountLadder,
    )?;
    Ok(WhirConfig {
        shape,
        fold_grind: if grinds.is_empty() {
            vec![0; folds.len()]
        } else {
            grinds.to_vec()
        },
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
fn sample_queries(
    transcript: &mut Transcript<impl Duplex>,
    depth: usize,
    count: usize,
) -> Result<Vec<K>, VerifierError> {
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

/// Split the residual into blocks of eight. For the largest residual the
/// two bases have lengths eight and four, instead of one table of 32.
fn novel_eval(coefficients: &[E], what: &[K]) -> Result<E, VerifierError> {
    let (low, high) = what.split_at(what.len().min(3));
    let inner = novel_basis(low, coefficients.len().min(8))?;
    let outer = novel_basis(high, coefficients.len().div_ceil(8))?;
    let value = coefficients
        .chunks(8)
        .zip(outer)
        .map(|(block, b)| block.iter().zip(&inner).map(|(&p, &a)| p * a).sum::<E>() * b)
        .sum();
    #[cfg(test)]
    let value = {
        let x = if crate::oracle::dense() {
            reference::novel_eval(coefficients, what)?
        } else {
            value
        };
        crate::oracle::novel(x);
        x
    };
    Ok(value)
}

/// The same multilinear functional folds every authenticated row at this level.
fn fold_row(values: &[E], kernel: &[E]) -> Result<E, VerifierError> {
    require(values.len() == kernel.len(), VerifierError::WhirShape)?;
    dot(values, kernel)
}

/// For consecutive coordinates, expand `(a + b W_i)(c + d W_{i+1})`.
/// Absorb the two normalizers into b and d once for the entire level.
/// Only the unnormalized subspace recurrence and `W_i W_{i+1}` use K per query.
fn induced_weight(message_log: usize, queries: &[K], query_weights: &[E], point: &[E]) -> E {
    let space = Subspace::new(message_log);
    let coefficients: Vec<_> = point
        .chunks(2)
        .enumerate()
        .map(|(i, pair)| {
            let a = E::ONE + pair[0];
            let b = pair[0] * space.inverses[2 * i];
            let second = pair.get(1).copied().unwrap_or(E::ZERO);
            let c = E::ONE + second;
            let d = second * space.inverses[2 * i + 1];
            [a * c, b * c, a * d, b * d]
        })
        .collect();
    let total = query_weights
        .iter()
        .zip(queries)
        .map(|(&weight, &query)| {
            let mut x = query;
            let mut product = weight;
            for (i, &[constant, left, right, both]) in coefficients.iter().enumerate() {
                let y = x.square() + space.roots[2 * i] * x;
                product *= constant + left * x + right * y + both * (x * y);
                x = y.square() + space.roots[2 * i + 1] * y;
            }
            product
        })
        .sum();
    #[cfg(test)]
    let total = {
        let x = if crate::oracle::dense() {
            reference::induced_weight(message_log, queries, query_weights, point)
        } else {
            total
        };
        crate::oracle::induced(x);
        x
    };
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

/// The opened rows' lanes in `eq_kernel` order: level 0's leaf image reversed.
fn lanes_of(level: usize, row: &[K], order: LeafOrder) -> Vec<E> {
    if level == 0 {
        (0..row.len())
            .map(|i| {
                let word = row[order.lane(i, row.len())];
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
}

/// Verify the opening with the caller's pinned shape.
/// # Errors
/// Rejects invalid openings or malformed transcripts.
pub fn verify_config<S: Duplex>(
    transcript: &mut Transcript<S>,
    log_n: usize,
    lanes: usize,
    target: E,
    root: S::Root,
    evaluate_basis: &dyn Fn(&[E]) -> Result<E, VerifierError>,
    config: &WhirConfig,
) -> Result<(), VerifierError> {
    verify_roots(transcript, log_n, lanes, target, (root, None), evaluate_basis, config)
}

/// A second base oracle shares every query position and lane challenge.
/// The caller binds both roots before sampling the combination coefficient.
/// # Errors
/// Rejects malformed openings and single-level schedules for paired roots.
pub fn verify_roots<S: Duplex>(
    transcript: &mut Transcript<S>,
    log_n: usize,
    lanes: usize,
    target: E,
    (root, second): (S::Root, Option<(S::Root, E)>),
    evaluate_basis: &dyn Fn(&[E]) -> Result<E, VerifierError>,
    config: &WhirConfig,
) -> Result<(), VerifierError> {
    let levels = config.folds.len();
    require(second.is_none() || levels > 1, VerifierError::WhirShape)?;

    let mut claim = target;
    let mut folds: Vec<E> = Vec::new();
    let mut glued: Vec<GluedClaim> = Vec::new();
    let mut current_root = root;

    let shape = config.folds.iter().zip(&config.log_inv_rates).zip(config.queries);
    for (level, ((&fold_count, &level_rate), &query_count)) in shape.enumerate() {
        let grind = config.fold_grind[level];
        let (level_folds, folded) = sumcheck_ground(transcript, claim, 3, &vec![None; fold_count], grind)?;
        claim = folded;
        folds.extend(&level_folds);

        let mu = log_n.checked_sub(folds.len()).ok_or(VerifierError::WhirShape)?;
        let final_level = level + 1 == levels;
        let depth = mu + level_rate;
        // Level 0 committed the K witness, one leaf word per lane, its row behind the zero words of the lanes the
        // commitment leaves out; every deeper level a folded E one, three words per lane.
        let leaf_words = if level == 0 { 1 << fold_count } else { 3 << fold_count };
        let row_words = if level == 0 { lanes } else { leaf_words };
        let kernel = eq_kernel(&level_folds);
        let fold = |row: &[K]| {
            let values = lanes_of(level, row, config.shape.order);
            #[cfg(test)]
            if crate::oracle::dense() {
                let x = reference::fold_row(values, &level_folds)?;
                crate::oracle::fold(x);
                return Ok::<_, VerifierError>(x);
            }
            let x = fold_row(&values, &kernel)?;
            #[cfg(test)]
            crate::oracle::fold(x);
            Ok::<_, VerifierError>(x)
        };
        if final_level {
            let residual = transcript.next_scalars(1 << mu)?;
            transcript.grind_check(config.shape.grind)?;
            let queries = sample_queries(transcript, depth, query_count)?;
            let positions = queries.iter().copied().map(query_position).collect::<Vec<_>>();
            let words = transcript.merkle(current_root, depth, &positions, row_words, leaf_words)?;
            let subspace = Subspace::new(mu);
            for (&query, row) in queries.iter().zip(words) {
                require(
                    fold(&row)?.matches(novel_eval(&residual, &subspace.at(query))?),
                    VerifierError::WhirFinalQuery,
                )?;
            }
            let (tail, claim) = sumcheck(transcript, claim, 3, &vec![None; mu])?;
            // Each glued claim is rebound at the terminal point: the folds drawn after it was made, then the tail.
            let point = [&folds[..], &tail].concat();
            let (lanes_point, rest) = point
                .split_at_checked(config.shape.initial_fold)
                .ok_or(VerifierError::WhirShape)?;
            let mut weight = evaluate_basis(&[rest, lanes_point].concat())?;
            for glued_claim in &glued {
                let at = point.get(glued_claim.fold_start..).ok_or(VerifierError::WhirShape)?;
                weight += glued_claim.scalar * (glued_claim.weight_at)(at)?;
            }
            let terminal = weight * multilinear_eval(&residual, &tail)?;
            #[cfg(test)]
            crate::oracle::terminal(terminal);
            return require(terminal.matches(claim), VerifierError::WhirTerminal);
        }

        let next_root = transcript.next_digest()?;
        let ood_point = transcript.samples(mu);
        let ood_value = transcript.next_scalar()?;
        // The queries and lambda, one message.
        transcript.grind_check(config.shape.grind)?;
        let queries = sample_queries(transcript, depth, query_count)?;
        let lambda = transcript.sample();
        let query_weights = powers(lambda, queries.len());
        let positions = queries.iter().copied().map(query_position).collect::<Vec<_>>();
        let mut authenticate = |root| {
            let words = transcript.merkle(root, depth, &positions, row_words, leaf_words)?;
            let mut sum = E::ZERO;
            for (row, &weight) in words.iter().zip(&query_weights) {
                sum += weight * fold(row)?;
            }
            Ok::<_, VerifierError>(sum)
        };
        let mut batched = authenticate(current_root)?;
        // Linearity lets us multiply by gamma once after the weighted sum.
        if level == 0
            && let Some((other, gamma)) = second
        {
            batched += gamma * authenticate(other)?;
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
            assert_eq!(
                fold_row(&row, &eq_kernel(&alphas)),
                novel_eval(&lanes[0], &subspace.at(x))
            );
        }
    }
}
