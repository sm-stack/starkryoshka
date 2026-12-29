//! Original per-query arithmetic.
use super::*;

/// `P(x) = sum_c p_c X_c(x)`, `p` the coefficients in the novel basis.
pub(super) fn novel_eval(coefficients: &[E], what: &[K]) -> Result<E, VerifierError> {
    let basis = novel_basis(what, coefficients.len())?;
    Ok(coefficients.iter().zip(basis).map(|(&p, b)| p * b).sum())
}

/// One opened row, its lanes in `eq_kernel` order, folded round by round as the prover folds the lanes: round `j`
/// takes lanes `2m` and `2m + 1` to `(1 + alpha_j) v_2m + alpha_j v_(2m+1)`. One round per lane variable: a row of
/// another width is an error.
pub(super) fn fold_row(mut values: Vec<E>, alphas: &[E]) -> Result<E, VerifierError> {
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
pub(super) fn induced_weight(message_log: usize, queries: &[K], query_weights: &[E], point: &[E]) -> E {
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
