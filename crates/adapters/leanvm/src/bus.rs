//! `leanVM` 3-tree grand-product bus GKR verifier and Case A prover
//! matching `leanEthereum/leanVM/crates/verifier/src/bus.rs`.

use alloc::vec;
use alloc::vec::Vec;

use crate::VerifierError;
use crate::field::E;
use crate::multilinear::eq_kernel;
use crate::trace::LeanVmTrace;
use crate::transcript::{ProverTranscript, Transcript, sumcheck, traced_poly_eval};

/// Number of batched grand-product trees in `leanVM`'s bus (push, pull, count).
pub const N_TREES: usize = 3;

/// Output of `verify_gkr_grand_products`: count root, leaf point `zeta`, and 3 leaf claims.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BusGkrOutput {
    /// Root of the count product tree (must be nonzero).
    pub count_root: E,
    /// Shared leaf evaluation point `zeta`.
    pub point: Vec<E>,
    /// Claimed leaf values `[push(zeta), pull(zeta), count(zeta)]`.
    pub values: [E; N_TREES],
}

fn traced_multilinear_eval_small(
    mle: &[E],
    point: &[E],
    trace: &mut LeanVmTrace,
) -> Result<E, VerifierError> {
    if mle.len() != 1usize << point.len() {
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

/// Verify `leanVM`'s batched 3-tree grand-product GKR (`push == pull`, `count != 0`).
///
/// # Errors
/// Fails if `count == 0`, any layer check fails, or the transcript is truncated.
pub fn verify_gkr_grand_products(
    depth: usize,
    transcript: &mut Transcript<'_, '_>,
) -> Result<BusGkrOutput, VerifierError> {
    let shared = transcript.next_scalar()?;
    let count = transcript.next_scalar()?;
    if transcript.checked() && count == E::ZERO {
        return Err(VerifierError::BusCountZero);
    }
    let mut values = [shared, shared, count];
    let mut point: Vec<E> = Vec::with_capacity(depth);

    let mut layer = depth;
    while layer > 0 {
        let step = if layer & 1 == 1 { 1 } else { 2 };
        let combiner = transcript.sample();
        let claim = traced_poly_eval(&values, combiner, transcript.trace());
        let equalities: Vec<Option<E>> = point.iter().copied().map(Some).collect();
        let (x, sc_claim) = sumcheck(transcript, claim, (1usize << step) + 1, &equalities)?;

        let mut children = Vec::with_capacity(N_TREES);
        for _ in 0..N_TREES {
            children.push(transcript.next_scalars(1usize << step)?);
        }
        if transcript.checked() {
            let mut products = [E::ONE; N_TREES];
            for (t, child) in children.iter().enumerate() {
                let mut prod = E::ONE;
                for &v in child {
                    prod = transcript.trace().mul_e(prod, v);
                }
                products[t] = prod;
            }
            let expected = traced_poly_eval(&products, combiner, transcript.trace());
            if sc_claim != expected {
                return Err(VerifierError::GkrLayer(layer));
            }
        }

        let y = transcript.samples(step);
        for (t, child) in children.iter().enumerate() {
            values[t] = traced_multilinear_eval_small(child, &y, transcript.trace())?;
        }
        let mut next_point = Vec::with_capacity(y.len() + x.len());
        next_point.extend_from_slice(&y);
        next_point.extend_from_slice(&x);
        point = next_point;
        layer -= step;
    }

    Ok(BusGkrOutput {
        count_root: count,
        point,
        values,
    })
}

/// Evaluate a degree-`d` product of `d` linear polynomials `(a_k + b_k X)` in monomial basis.
fn product_of_linears(linears: &[(E, E)]) -> Vec<E> {
    let mut poly = vec![E::ONE];
    for &(a, b) in linears {
        let mut next = vec![E::ZERO; poly.len() + 1];
        for (i, &c) in poly.iter().enumerate() {
            next[i] += c * a;
            next[i + 1] += c * b;
        }
        poly = next;
    }
    poly
}

/// Prove `leanVM`'s 3-tree grand-product GKR over leaf tables `[push, pull, count]`
/// of length `2^depth` (where `prod(push) == prod(pull)` and `prod(count) != 0`).
///
/// # Errors
/// Fails if leaf table sizes do not match `2^depth` or roots violate bus balance.
#[allow(clippy::too_many_lines)]
pub fn prove_gkr_grand_products(
    leaves: [&[E]; N_TREES],
    depth: usize,
    transcript: &mut ProverTranscript,
) -> Result<BusGkrOutput, VerifierError> {
    let n = 1usize << depth;
    for table in leaves {
        if table.len() != n {
            return Err(VerifierError::MultilinearSize);
        }
    }

    // Build all product tree layers bottom-up (layers[0] = leaves, layers[depth] = [root]).
    let mut trees: [Vec<Vec<E>>; N_TREES] = [Vec::new(), Vec::new(), Vec::new()];
    for t in 0..N_TREES {
        let mut cur = leaves[t].to_vec();
        trees[t].push(cur.clone());
        while cur.len() > 1 {
            let next: Vec<E> = cur.as_chunks::<2>().0.iter().map(|p| p[0] * p[1]).collect();
            trees[t].push(next.clone());
            cur = next;
        }
    }
    let push_root = trees[0][depth][0];
    let pull_root = trees[1][depth][0];
    let count_root = trees[2][depth][0];
    if push_root != pull_root {
        return Err(VerifierError::GkrLayer(depth));
    }
    if count_root == E::ZERO {
        return Err(VerifierError::BusCountZero);
    }
    transcript.add_scalar(push_root);
    transcript.add_scalar(count_root);

    let mut point: Vec<E> = Vec::with_capacity(depth);
    let mut layer = depth;
    let mut values = [push_root, pull_root, count_root];

    while layer > 0 {
        let step = if layer & 1 == 1 { 1 } else { 2 };
        let fanout = 1usize << step;
        let child_layer = layer - step;
        let combiner = transcript.sample();
        let comb_powers = [E::ONE, combiner, combiner * combiner];

        // Extract `fanout` child tables of length `2^k` where `k = point.len()`.
        let parent_len = 1usize << point.len();
        let mut child_tables: Vec<Vec<Vec<E>>> = (0..N_TREES)
            .map(|t| {
                (0..fanout)
                    .map(|c| {
                        (0..parent_len)
                            .map(|j| trees[t][child_layer][j * fanout + c])
                            .collect()
                    })
                    .collect()
            })
            .collect();

        // Run `point.len()` eq-factored sumcheck rounds of degree `fanout`.
        let mut x = Vec::with_capacity(point.len());
        for round in 0..point.len() {
            let suffix_eq = eq_kernel(&point[round + 1..]);
            let half = suffix_eq.len();
            let mut poly = vec![E::ZERO; fanout + 1];
            for j in 0..half {
                let eq_w = suffix_eq[j];
                for (tree_children, &comb) in child_tables.iter().zip(&comb_powers) {
                    let scale = eq_w * comb;
                    let mut linears = Vec::with_capacity(fanout);
                    for tbl in tree_children {
                        let a = tbl[2 * j];
                        let b = a + tbl[2 * j + 1];
                        linears.push((a, b));
                    }
                    let prod_poly = product_of_linears(&linears);
                    for (deg, &coeff) in prod_poly.iter().enumerate() {
                        poly[deg] += scale * coeff;
                    }
                }
            }
            transcript.add_round_poly(&poly, true);
            let r = transcript.sample();
            x.push(r);
            for tree_children in &mut child_tables {
                for tbl in tree_children {
                    for j in 0..half {
                        tbl[j] = tbl[2 * j] + r * (tbl[2 * j] + tbl[2 * j + 1]);
                    }
                    tbl.truncate(half);
                }
            }
        }

        // Send child evaluations at `x`.
        let mut children = Vec::with_capacity(N_TREES);
        for tree_children in &child_tables {
            let ch: Vec<E> = tree_children.iter().map(|tbl| tbl[0]).collect();
            transcript.add_scalars(&ch);
            children.push(ch);
        }

        let y = transcript.samples(step);
        for (t, ch) in children.iter().enumerate() {
            values[t] = crate::multilinear::multilinear_eval(ch, &y)?;
        }
        let mut next_point = Vec::with_capacity(y.len() + x.len());
        next_point.extend_from_slice(&y);
        next_point.extend_from_slice(&x);
        point = next_point;
        layer -= step;
    }

    Ok(BusGkrOutput {
        count_root,
        point,
        values,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use starkryoshka_field::Fp;

    #[test]
    fn bus_gkr_roundtrip_even_and_odd_depths() {
        let iv = [
            Fp::from_u64(10),
            Fp::from_u64(20),
            Fp::from_u64(30),
            Fp::from_u64(40),
        ];
        let pub_in = [
            Fp::from_u64(1),
            Fp::from_u64(2),
            Fp::from_u64(3),
            Fp::from_u64(4),
        ];
        for depth in [3usize, 4, 5] {
            let n = 1usize << depth;
            let push: Vec<E> = (0..n)
                .map(|i| E::new(i as u64 + 7, (i as u64) * 3 + 1, 5))
                .collect();
            let mut pull = push.clone();
            pull.reverse(); // Same multiset -> identical grand product!
            let count: Vec<E> = (0..n)
                .map(|i| E::new(i as u64 + 11, 1, (i as u64) + 2))
                .collect();

            let mut pt = ProverTranscript::new(iv, pub_in);
            let p_out = prove_gkr_grand_products([&push, &pull, &count], depth, &mut pt)
                .unwrap_or_else(|e| unreachable!("{e:?}"));
            let proof = pt.into_proof();

            let mut trace = LeanVmTrace::full();
            let mut vt = Transcript::new(&proof, iv, pub_in, &mut trace, true);
            let v_out =
                verify_gkr_grand_products(depth, &mut vt).unwrap_or_else(|e| unreachable!("{e:?}"));
            assert!(vt.finish().is_ok());
            assert_eq!(p_out, v_out);
            for (t, tbl) in [push, pull, count].iter().enumerate() {
                let eval = crate::multilinear::multilinear_eval(tbl, &v_out.point)
                    .unwrap_or_else(|e| unreachable!("{e:?}"));
                assert_eq!(eval, v_out.values[t]);
            }
        }
    }
}
