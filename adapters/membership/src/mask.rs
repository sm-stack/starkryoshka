//! Support of the masks in Theorems 1 and 5 and their pruned versions.
//! The extra query in the unopened-row hybrid fits below 2^9 at every rate.
pub const D: [usize; 4] = [0, 1, 2, 3];
pub const S: [usize; 6] = [4, 8, 16, 17, 18, 19];
pub const R: usize = 9;
pub const RUN: usize = 1 << (R + 3);
pub const H_RUN: usize = 64;

pub fn partner(g: usize) -> bool {
    D.contains(&g) || S.contains(&g)
}
pub fn w_lane_masked(lane: usize) -> bool {
    lane.is_multiple_of(2) || partner(lane / 2)
}
pub fn t_lane_masked(lane: usize) -> bool {
    if lane.is_multiple_of(2) {
        lane / 2 < 25
    } else {
        partner(lane / 2)
    }
}
pub fn kernel_index(m: usize, f: usize, a: usize, g: usize, x: usize) -> usize {
    x + ((f + 4 * (a + 2 * g)) << (m - 4))
}

#[cfg(all(test, feature = "prover"))]
mod tests {
    use super::*;
    use crate::{E, K, scalar::Scalar, v5z::verifier::limb_coordinates};
    use starkryoshka_leanvm_verifier::{Subspace, pcs::eq_kernel};

    fn rank(mut rows: Vec<Vec<E>>) -> usize {
        let mut n = 0;
        for i in 0..rows[0].len() {
            let Some(pivot) = (n..rows.len()).find(|&r| rows[r][i] != E::ZERO) else {
                continue;
            };
            rows.swap(n, pivot);
            let p = rows[n].clone();
            let inv = p[i].inv();
            for row in &mut rows[n + 1..] {
                let scale = row[i] * inv;
                for (x, &y) in row.iter_mut().zip(&p) {
                    *x += scale * y;
                }
            }
            n += 1;
        }
        n
    }

    // The Moore matrix has E-rank equal to the K-rank of the elements.
    fn conjugates(row: Vec<E>) -> Vec<Vec<E>> {
        let mut rows = vec![row];
        for i in 0..2 {
            rows.push(rows[i].iter().map(|x| x.frobenius()).collect());
        }
        rows
    }

    #[test]
    fn dense_basis_and_pruned_separation() {
        let alpha: Vec<_> = (1..=6).map(|i| E::new(i, 11 + i * i, 7 * i)).collect();
        let p: Vec<_> = (1..=5).map(|i| E::new(i + 5, i * i, 3)).collect();
        let weights = eq_kernel(&alpha[1..]);
        // Stage 1, Lemmas 3 and 6. The four dense partner weights span
        // E over K. In T the three free limb slots modulo κ are independent.
        assert_eq!(rank(conjugates(D.map(|i| weights[i] * alpha[0]).to_vec())), 3);
        let (limbs, _) = limb_coordinates();
        let fw = eq_kernel(&limbs);
        assert_eq!(rank(conjugates(fw.clone())), 3);
        assert_eq!(fw[0] + fw[2] + fw[3], E::ZERO);
        // Five partial evaluations must be independent modulo the three
        // conjugate equations for the folded column (Lemmas 3′ and 6′).
        let mut rows = conjugates(weights);
        for j in 0..5 {
            rows.push(eq_kernel(&[&alpha[1..=j], &p[j..]].concat()));
        }
        assert_eq!(rank(rows.clone()), 8);
        let restrict = |groups: &[usize]| {
            rows.iter()
                .map(|row| groups.iter().map(|&g| row[g]).collect())
                .collect()
        };
        assert_eq!(rank(restrict(&[D.as_slice(), S.as_slice()].concat())), 8);
        assert!(rank(restrict(&(0..8).collect::<Vec<_>>())) < 8);
    }

    // The four maximal minors give a K-linear dependence between four
    // extension elements (all cofactor signs are positive in characteristic 2).
    fn dependence(values: [E; 4]) -> [K; 4] {
        let columns = values.map(|v| v.limbs().map(K));
        std::array::from_fn(|i| {
            let [a, b, c] = [1, 2, 3].map(|j| columns[(i + j) % 4]);
            a[0] * (b[1] * c[2] + b[2] * c[1]) + a[1] * (b[2] * c[0] + b[0] * c[2]) + a[2] * (b[0] * c[1] + b[1] * c[0])
        })
    }

    #[test]
    fn pruned_views_cancel_on_encoded_rows() -> Result<(), crate::Error> {
        use starkryoshka_leanpcs::{LeafOrder, Poseidon2Goldilocks, Poseidon2Rate4, multilinear_eval, schedule};
        use starkryoshka_leanvm_verifier::opening::encode_rows;

        // Lemmas 3′ and 6′. Change the data in group 4 and compensate
        // with three dense partners. The same lane relation kills every
        // coefficient of the first folded polynomial.
        let coins: Vec<_> = (1..=6).map(|i| E::new(i, 11 + i * i, 7 * i)).collect();
        let weights = eq_kernel(&coins);
        let lanes = [8, 1, 3, 5];
        let mix = dependence(lanes.map(|i| weights[i]));
        assert_ne!(mix[0], K::ZERO);
        for (copy, d) in [(false, 12), (true, 14)] {
            let size = 1 << d;
            let run = if copy { size / 4 } else { size / 2 };
            let mut point: Vec<_> = (1..=d as u64).map(|i| E::new(i + 5, i * i, 3)).collect();
            if copy {
                point[d - 2..].copy_from_slice(&limb_coordinates().0);
            } else {
                point[d - 1] = E::ONE;
            }
            let low = eq_kernel(&point[..2]);
            let data = dependence([low[0], low[1], low[2], low[3]]);
            assert_ne!(data[0], K::ZERO);
            for config in [
                schedule::<Poseidon2Goldilocks>(d + 6)?,
                schedule::<Poseidon2Rate4>(d + 6)?,
            ] {
                assert_eq!(config.shape.order, LeafOrder::Ascending);
                let coset = (1 << config.log_inv_rates[0]) - 1;
                let w = Subspace::new(d).at(K((coset << d) as u64));
                // Throughout the queried subspace the high bits are fixed.
                // Cancel W's high half with its low half, or T's slot 0
                // with a multiple of the limb kernel (slots 0, 2, 3).
                let scale = if copy {
                    (K::ONE + w[d - 1] + w[d - 2] * w[d - 1]).inv()
                } else {
                    w[d - 1]
                };
                let mut rows = vec![0; 64 * size];
                for (lane, factor) in lanes.into_iter().zip(mix) {
                    assert!(if copy { t_lane_masked(lane) } else { w_lane_masked(lane) });
                    let mut delta = vec![K::ZERO; size];
                    for (x, v) in data.into_iter().enumerate() {
                        let value = factor * v;
                        if copy {
                            delta[x] = value + value * scale;
                            delta[2 * run + x] = value * scale;
                            delta[3 * run + x] = value * scale;
                        } else {
                            delta[run + x] = value;
                            delta[x] = value * scale;
                        }
                    }
                    // Zero in every lane implies identical claim and all
                    // partial lane evaluations, including the six rounds.
                    assert_eq!(multilinear_eval(&delta, &point)?, E::ZERO);
                    for (row, v) in rows.as_chunks_mut::<64>().0.iter_mut().zip(delta) {
                        row[lane] = v.limb();
                    }
                }
                for row in rows.as_chunks::<64>().0 {
                    assert_eq!(lanes.iter().map(|&i| weights[i] * K(row[i])).sum::<E>(), E::ZERO);
                }
                encode_rows(&mut rows, 64, d, coset);
                assert!(rows[..64 * config.queries[0]].iter().all(|&v| v == 0));
                assert!(rows[64 * run..].iter().any(|&v| v != 0));
            }
        }
        Ok(())
    }

    #[test]
    fn c2_kernel_is_nonzero_on_every_encoding_coset() {
        for d in 14..=22 {
            let space = Subspace::new(d);
            // Both normalized polynomials vanish on the low d-2 bits,
            // so their values are constant throughout each such coset.
            for rate in [1, 2, 4] {
                for coset in 0..1_u64 << (rate + 2) {
                    let w = space.at(K(coset << (d - 2)));
                    let (lo, hi) = (w[d - 2], w[d - 1]);
                    assert_ne!(K::ONE + hi + lo * hi, K::ZERO, "d={d} rate={rate} coset={coset}");
                    if coset == 1 {
                        // Swapping the limb bits would kill this coset.
                        assert_eq!(K::ONE + lo + lo * hi, K::ZERO);
                    }
                }
            }
        }
    }

    #[test]
    fn unopened_block_has_nine_free_words() {
        // The stage-2 polynomial ∏(x+q) vanishes on every opened row.
        // In W put it in h=0, in T multiply it by the slot kernel κ.
        // Neither move changes the claim's in-lane evaluation. The other
        // masked lanes must still be able to cancel the folded polynomial.
        let coins: Vec<_> = (1..=6).map(|i| E::new(i, i * i + 3, 71 * i)).collect();
        let weights = eq_kernel(&coins);
        for masked in [w_lane_masked, t_lane_masked] {
            let other = (9..64).filter(|&i| masked(i)).map(|i| weights[i]).collect();
            assert_eq!(rank(conjugates(other)), 3);
        }
        let query_count = 345;
        let unopened = K(0x2def);
        assert!(query_count < 1 << R);
        let shift = (0..query_count).fold(K::ONE, |a, q| a * (unopened + K(q)));
        assert_ne!(shift, K::ZERO);
    }
}
