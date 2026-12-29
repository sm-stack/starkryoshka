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
        for d in 14..=22 {
            let w = Subspace::new(d).at(unopened);
            // κ=1+Y+Y³, with Y² the low limb bit.
            let kappa = K::ONE + w[d - 1] + w[d - 2] * w[d - 1];
            assert_ne!(kappa * shift, K::ZERO);
        }
    }
}
