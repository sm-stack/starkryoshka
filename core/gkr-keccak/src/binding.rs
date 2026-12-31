//! Sparse equations for M. Independent Z entries alternate with M in
//! each of the three limb blocks and blind the combined sumcheck.
use super::{E, eq_kernel, shift};
use alloc::{vec, vec::Vec};
use starkryoshka_leanpcs::{Duplex, HashSuite, PcsClaim, PcsError};

pub(crate) const SIZE: usize = 2048;
const PRODUCT_ROUNDS: usize = 8;
const SIZE_LARGE: usize = 2640;
const fn active_masks(log_batch: usize) -> usize {
    (product_offset(log_batch) + 3 * PRODUCT_ROUNDS).next_multiple_of(32)
}
const _: () = {
    // First large batch uses the half-share layout, with 4B words per limb.
    assert!(active_masks(crate::MAX_LOG_BATCH) <= 4 * (2 << crate::STANDARD_LOG_BATCH));
    assert!(active_masks(crate::MAX_LOG_BATCH) <= 1 << 12);
};

pub(crate) const fn product_offset(log_batch: usize) -> usize {
    if log_batch > crate::STANDARD_LOG_BATCH {
        SIZE_LARGE
    } else {
        SIZE
    }
}
/// Map a physical block to a witness piece (0..4), limb (4..7) or padding.
#[cfg(feature = "prover")]
pub(super) fn block_index(half: bool, q: usize) -> usize {
    if half {
        [0, 4, 5, 1, 6, 2, 3, 7][q]
    } else {
        [0, 4, 5, 6][q]
    }
}
pub(super) const DIGEST: usize = 265;
pub(super) const WIRE: usize = DIGEST + 1;
const SQUARE: usize = WIRE + 30;
const MUX: usize = SQUARE + 30;
const DUMMY: usize = MUX + 8;
pub(super) const FIRST_COEFF: usize = DUMMY + 3;

pub(crate) fn chi_triples() -> Vec<[usize; 3]> {
    let mut triples = Vec::with_capacity(158);
    for r in 0..24 {
        let base = r * 10;
        for i in 0..5 {
            triples.push([base + shift(i, 1), base + shift(i, 2), base + 5 + i]);
        }
    }
    triples
}
pub(crate) fn triples() -> Vec<[usize; 3]> {
    let mut triples = chi_triples();
    for i in 0..30 {
        triples.push([WIRE + i, WIRE + i, SQUARE + i]);
    }
    for i in 0..8 {
        triples.push([WIRE + 25, WIRE + i, MUX + i]);
    }
    triples
}
#[derive(Default, Clone)]
pub(super) struct Form(pub Vec<(usize, E)>);
impl Form {
    pub fn block(offset: usize, w: &[E]) -> Self {
        Self(
            w.iter()
                .enumerate()
                .map(|(i, &a)| (offset + i, a))
                .collect(),
        )
    }
    pub fn add(&mut self, f: &Self, scale: E) {
        self.0.extend(f.0.iter().map(|&(i, w)| (i, w * scale)));
    }
    pub fn eval(&self, data: &[E]) -> E {
        if data.is_empty() {
            return E::ZERO;
        }
        self.0.iter().map(|&(i, w)| data[i] * w).sum()
    }
    pub fn wire(v: &[E; 30], w: &[E; 33], mix: &[E]) -> Self {
        let mut f = Self::block(WIRE, &w[..30]);
        for (i, &a) in mix[..30].iter().enumerate() {
            f.0.push((SQUARE + i, a * w[32]));
            f.0.push((WIRE + i, a * w[32]));
        }
        for i in 0..4 {
            let a = mix[61 + i] * w[32];
            f.0.push((WIRE + 25, a * (v[i] + v[i + 4])));
            f.0.push((WIRE + i, a * v[25]));
            f.0.push((WIRE + i + 4, a * v[25]));
            f.0.push((MUX + i, a));
            f.0.push((MUX + 4 + i, a));
        }
        f
    }
}
#[derive(Default)]
pub(super) struct Ledger {
    pub offset: usize,
    pub first_rounds: usize,
    pub pending: Form,
    pub equations: Vec<(Form, E)>,
    pub finalizing: bool,
    pub indexed: bool,
    pub masks: Vec<(usize, usize, usize, E, Vec<E>)>,
}
impl Ledger {
    pub fn record_mask(&mut self, point: &[E], rho: E, degree: usize) {
        if self.indexed {
            // Defer the suffix scan until the equation batching coin is known.
            // This folds the coin into rho just once per sumcheck.
            let suffix: E = point.iter().copied().product();
            for (_, a) in &mut self.pending.0 {
                *a *= suffix;
            }
            self.masks.push((
                self.equations.len(),
                self.offset,
                degree,
                rho,
                point.to_vec(),
            ));
            self.offset += degree * point.len();
            return;
        }
        // Apply the suffix products once, after all coordinates are known.
        let form = &mut self.pending.0;
        let old = form.len();
        let mut suffix = E::ONE;
        for (i, &r) in point.iter().enumerate().rev() {
            let weight = rho * suffix;
            let offset = self.offset + i * degree;
            form.push((offset, weight));
            form.push((offset + 1, weight * (r * r + r)));
            if degree == 3 {
                form.push((offset + 2, weight * (r * r * r + r)));
            }
            suffix *= r;
        }
        for (_, a) in &mut form[..old] {
            *a *= suffix;
        }
        self.offset += point.len() * degree;
    }
    pub fn finish(&mut self, end: E, extra: Form) {
        self.pending.0.extend(extra.0);
        self.equations
            .push((core::mem::take(&mut self.pending), end));
    }
    pub fn batch(&self, beta: E, size: usize) -> (Vec<E>, E) {
        let mut weights = vec![E::ZERO; size];
        let mut target = E::ZERO;
        let mut power = E::ONE;
        let mut masks = self.masks.iter().peekable();
        for (j, (form, value)) in self.equations.iter().enumerate() {
            while let Some(&(_, offset, degree, rho, ref point)) = masks.next_if(|m| m.0 == j) {
                let mut w = power * rho;
                for (i, &r) in point.iter().enumerate().rev() {
                    let start = offset + i * degree;
                    weights[start] += w;
                    w *= r;
                    let square = w * r;
                    weights[start + 1] += square + w;
                    if degree == 3 {
                        weights[start + 2] += square * r + w;
                    }
                }
            }
            for &(i, a) in &form.0 {
                weights[i] += power * a;
            }
            target += power * *value;
            power *= beta;
        }
        (weights, target)
    }
}

use super::reduction::{Channel, Game, Result, check, dot, nonzero, sample};
impl<C: Channel, S: Duplex> Game<'_, C, S> {
    // A free row at index 255 blinds all three terminal projections.
    // Its selector is zero throughout the Boolean constraint sum.
    pub fn products(&mut self, indices: &[[usize; 3]]) -> Result<()> {
        #[cfg(all(test, feature = "prover"))]
        if let Some(rec) = self.io.reconstruction() {
            for &[a, b, c] in indices {
                rec.data[c] = rec.data[a] * rec.data[b];
            }
        }
        let mut selector = eq_kernel(&self.draw(PRODUCT_ROUNDS));
        selector[indices.len()..].fill(E::ZERO);
        let mut rows = Vec::<[E; 4]>::new();
        if !self.io.masks().is_empty() {
            let data = self.io.masks();
            rows.resize(256, [E::ZERO; 4]);
            for (k, &[a, b, c]) in indices.iter().enumerate() {
                rows[k] = [data[a], data[b], data[c], selector[k]];
            }
            rows[255][..3].copy_from_slice(&data[DUMMY..DUMMY + 3]);
        }
        let (p, end, row) = self.sumcheck(E::ZERO, PRODUCT_ROUNDS, true, rows, |v| {
            v[3] * (v[0] * v[1] + v[2])
        })?;
        let v = self.send([row[0], row[1], row[2]])?;
        let e = eq_kernel(&p);
        check(nonzero(e[255]), PcsError::ZeroChallenge)?;
        #[cfg(all(test, feature = "prover"))]
        if let Some(rec) = self.io.reconstruction() {
            for i in 0..3 {
                rec.data[DUMMY + i] += (v[i] + row[i]) * e[255].inv();
            }
        }
        self.ledger.finish(
            end + dot(&selector, &e) * (v[0] * v[1] + v[2]),
            Form::default(),
        );
        for i in 0..3 {
            let mut form = Form(vec![(DUMMY + i, e[255])]);
            for (k, ids) in indices.iter().enumerate() {
                form.0.push((ids[i], e[k]));
            }
            self.ledger.equations.push((form, v[i]));
        }
        Ok(())
    }

    #[allow(
        clippy::too_many_lines,
        reason = "keep the two layouts on a single transcript"
    )]
    pub fn bind<H: HashSuite>(
        &mut self,
        root: H::Root,
        p: &[E],
        slices: &[E; 64],
    ) -> Result<PcsClaim<H>> {
        let coins = core::array::from_fn(|_| sample(&mut self.sponge));
        let (target, weight) =
            starkryoshka_leanvm_verifier::ring_switch_challenges(p.to_vec(), slices, &coins);
        let half = crate::half_share(p.len());
        let selectors = if half { 3 } else { 2 };
        #[cfg(feature = "prover")]
        let stride = 2 << selectors;
        let size = 1 << (p.len() - if half { 3 } else { 1 });
        // Round the active prefix to whole 32-word equality-kernel chunks.
        // The first cubic sumcheck has log_batch + 9 rounds.
        let active = if self.ledger.indexed {
            size.min(active_masks(self.ledger.first_rounds - 9))
        } else {
            size
        };
        let (m, v) = self.ledger.batch(sample(&mut self.sponge), active);
        let beta = sample(&mut self.sponge);
        // The last constant mask coefficient of the first cubic sumcheck
        // has weight rho (empty suffix, batching power one). It occurs
        // nowhere else, so this coordinate certifies a nonzero vector.
        let first_rounds = self.ledger.first_rounds;
        check(
            nonzero(beta) && nonzero(m[FIRST_COEFF + 3 * (first_rounds - 1)]),
            PcsError::ZeroChallenge,
        )?;
        #[cfg(all(test, feature = "prover"))]
        self.io.simulate_final(&m, v);
        let y = E::new(0, 1, 0);
        let basis = [E::ZERO, E::ONE, y, y * y];
        // Fold instance parity (M/Z selector), block selectors, then x.
        #[cfg(not(feature = "prover"))]
        let rows = Vec::<[E; 2]>::new();
        #[cfg(feature = "prover")]
        let mut rows = Vec::<[E; 2]>::new();
        #[cfg(feature = "prover")]
        if !self.io.masks().is_empty() {
            use super::prover::kernels::mul;
            use rayon::prelude::*;
            let a = super::prover::kernels::ring_weights(p, &coins);
            let data = self.io.masks();
            let packed = self.io.packed();
            rows = (0..stride * size)
                .into_par_iter()
                .with_min_len(1024)
                .map(|i| {
                    let (x, q, h) = (i / stride, i / 2 % (stride / 2), i % 2);
                    let block = block_index(half, q);
                    if block < 4 {
                        let k = 2 * (x + size * block) + h;
                        [E::new(packed[k], 0, 0), a[k]]
                    } else if block == 7 {
                        [E::ZERO; 2]
                    } else {
                        let q = block - 3;
                        [
                            E::new(data[x + h * size].limbs()[q - 1], 0, 0),
                            if h == 0 {
                                mul(beta, mul(basis[q], m.get(x).copied().unwrap_or_default()))
                            } else {
                                E::ZERO
                            },
                        ]
                    }
                })
                .collect();
        }
        #[cfg(feature = "prover")]
        let weights: Vec<_> = {
            use rayon::prelude::*;
            rows.par_iter().with_min_len(1024).map(|v| v[1]).collect()
        };
        #[cfg(all(test, feature = "prover"))]
        if let Some(rec) = self.io.reconstruction() {
            rec.finalizing = true;
        }
        self.ledger.finalizing = true;
        let (r, end, row) = self.sumcheck(
            target + beta * v,
            p.len() + if half { 1 } else { 2 },
            false,
            rows,
            |v| {
                #[cfg(feature = "prover")]
                {
                    super::prover::kernels::mul(v[0], v[1])
                }
                #[cfg(not(feature = "prover"))]
                {
                    v[0] * v[1]
                }
            },
        )?;
        #[cfg(feature = "prover")]
        if !weights.is_empty() {
            #[cfg(test)]
            if let Some(rec) = self.io.reconstruction() {
                rec.fit_z(weights.clone(), &r);
            }
            check(
                super::prover::blind_rank(weights, &r, half),
                PcsError::MaskRank,
            )?;
        }
        let q = eq_kernel(&r[1..=selectors]);
        let mut point = vec![r[0]];
        point.extend_from_slice(&r[1 + selectors..]);
        // Factor the mask equality kernel into two short vectors.
        let low = eq_kernel(&r[1 + selectors..6 + selectors]);
        let split = if self.ledger.indexed {
            r.len().min(13 + selectors)
        } else {
            r.len()
        };
        let high = eq_kernel(&r[6 + selectors..split]);
        let pad: E = r[split..].iter().map(|&v| E::ONE + v).product();
        let mask: E = m
            .chunks_exact(low.len())
            .zip(high)
            .map(|(row, e)| dot(row, &low) * e)
            .sum();
        let mask = mask * pad;
        let a = if half {
            let mut w = E::ZERO;
            for (i, j) in [0, 3, 5, 6].into_iter().enumerate() {
                point.extend([E::new((i & 1) as u64, 0, 0), E::new((i >> 1) as u64, 0, 0)]);
                w += q[j] * weight(&point)?;
                point.truncate(point.len() - 2);
            }
            let mix = dot(&basis[1..], &[q[1], q[2], q[4]]);
            w + beta * (E::ONE + r[0]) * mix * mask
        } else {
            // The pinned graph orders product inputs by creation time.
            // Allocate the parity factor before evaluating the basis dot product.
            q[0] * weight(&point)? + beta * (E::ONE + r[0]) * dot(&basis, &q) * mask
        };
        #[cfg(feature = "witness")]
        let inverse =
            starkryoshka_leanpcs::witness::checked_inverse(a).ok_or(PcsError::ZeroChallenge)?;
        #[cfg(not(feature = "witness"))]
        let inverse = {
            check(nonzero(a), PcsError::ZeroChallenge)?;
            a.inv()
        };
        point.extend_from_slice(&r[1..=selectors]);
        let split = point.len() - 5;
        point.insert(split, E::ONE);
        point.insert(split + 1, E::ZERO);
        let value = end * inverse;
        #[cfg(all(test, feature = "prover"))]
        if self.io.reconstruction().is_some() {
            return Ok(PcsClaim { root, point, value });
        }
        check(
            self.io.masks().is_empty() || value == row[0],
            PcsError::TableSumcheckTerminal,
        )?;
        Ok(PcsClaim { root, point, value })
    }
}
