//! Certify a full-row-rank minor of the linear response map on private masks.
//! Masks are independent base-field elements, so rank is taken over `Fp`. An
//! extension response contributes one row per coefficient.
//! Restricting columns is conservative. Failure causes an abort, never a retry.
use super::{Ef, Error, Fp, LinearClaim, Result, WhirParams};
use rayon::prelude::*;

#[derive(Clone, Copy)]
pub(super) struct Column {
    index: usize,
    even: Ef,
    odd: Ef,
}
pub(super) struct Rank {
    columns: Vec<Column>,
    paired: bool,
    rows: Vec<Vec<Fp>>,
    remaining: u32,
}
// Coordinates spanning the base-field span of a set of extension elements.
// A sum of base multiples of these values is fixed by those coordinates.
fn support(values: impl Iterator<Item = Ef>) -> Vec<usize> {
    let mut basis: Vec<(usize, Ef)> = Vec::new();
    for mut v in values {
        for &(j, b) in &basis {
            v -= b * v.0[j];
        }
        if let Some(j) = v.0.iter().position(|&x| x != Fp::ZERO)
            && let Some(inv) = v.0[j].inv()
        {
            basis.push((j, v * inv));
            if basis.len() == 3 {
                break;
            }
        }
    }
    basis.into_iter().map(|(j, _)| j).collect()
}
impl Rank {
    fn push(&mut self, row: &[Ef], coordinates: &[usize]) {
        for &j in coordinates {
            self.rows.push(row.iter().map(|v| v.0[j]).collect());
        }
    }
    pub fn new(params: WhirParams, weights: &[Ef], linear: Option<LinearClaim>) -> Self {
        let remaining = params
            .folding_factors
            .iter()
            .map(|&k| u32::from(k))
            .sum::<u32>();
        let group = 1usize << (remaining - 1);
        let buckets = 1usize << (params.n() - remaining);
        let count = (params.min_zk_blinding_dof as usize + 64).min(group * buckets);
        // Cycle through all final slots. Both strides are odd, so within
        // each power-of-two group the cycle visits every mask exactly once.
        let mut indices: Vec<_> = (0..count)
            .map(|i| {
                let bucket = i % buckets;
                bucket * group + ((bucket * 37 + (i / buckets) * 113) % group)
            })
            .collect();
        // Include entire initial blocks for sparse claims. A Boolean
        // point may depend on just one of the N logical entries.
        let block = 1usize << (params.k(0) - 1);
        for (j, _) in weights
            .chunks(2 * block)
            .enumerate()
            .filter(|(_, chunk)| chunk.iter().any(|&w| w != Ef::ZERO))
            .take(4)
        {
            indices.extend(j * block..(j + 1) * block);
        }
        // Dense equality tensors can hide the sparse support from the scan
        // above. Include every intersecting block for GKR-sized claims.
        // Bound wider inputs by sampling blocks, still requiring full rank.
        if let Some(l) = linear {
            let first = l.offset / block;
            let end = (l.offset + l.weights.len()).div_ceil(block);
            let step = (end - first).div_ceil(1024 / block);
            for j in (first..end).step_by(step) {
                indices.extend(j * block..(j + 1) * block);
            }
        }
        indices.sort_unstable();
        indices.dedup();
        let columns = indices
            .into_iter()
            .map(|j| Column {
                index: 2 * j,
                even: Ef::BASE_GENERATOR.pow_u64(j as u64),
                odd: Ef::ONE,
            })
            .collect();
        Self {
            columns,
            paired: true,
            rows: Vec::new(),
            remaining,
        }
    }
    pub fn snapshot(&self) -> Vec<Column> {
        self.columns.clone()
    }
    pub fn fold(&mut self, weights: &[Ef], coin: Ef) -> Result<()> {
        if coin == Ef::ZERO || coin == Ef::ONE {
            return Err(Error::MaskRank);
        }
        self.remaining -= 1;
        let mut zero = Vec::new();
        let mut two = Vec::new();
        for col in &mut self.columns {
            let j = col.index & !1;
            let (lo, hi) = if self.paired || col.index == j {
                (col.even, col.odd)
            } else {
                (Ef::ZERO, col.even)
            };
            zero.push(lo * weights[j]);
            two.push((hi.double() - lo) * (weights[j + 1].double() - weights[j]));
            col.even = super::interpolate(lo, hi, coin);
            col.odd = Ef::ZERO;
            col.index /= 2;
        }
        // The initial table is base valued. Its messages stay in the base
        // span of the weights, so any other coordinate is already public.
        let pairs = weights.as_chunks::<2>().0;
        let (low, high) = if self.paired {
            (
                support(pairs.iter().map(|w| w[0])),
                support(pairs.iter().map(|w| w[1].double() - w[0])),
            )
        } else {
            (vec![0, 1, 2], vec![0, 1, 2])
        };
        self.paired = false;
        // If either weight slice vanishes, h(0) is zero or the running
        // claim. For proportional nonzero slices h(0), h(1) fix h(2).
        let pivot = pairs.iter().find(|pair| pair[0] != Ef::ZERO);
        let both = pivot.is_some() && pairs.iter().any(|pair| pair[1] != Ef::ZERO);
        if both {
            self.push(&zero, &low);
        }
        let proportional =
            both && pivot.is_some_and(|&[a, b]| pairs.iter().all(|&[x, y]| a * y == b * x));
        // The terminal inner product uniquely determines the final h(2).
        if self.remaining != 0 && !proportional {
            self.push(&two, &high);
        }
        Ok(())
    }
    pub fn ood(&mut self, point: Ef) {
        let row: Vec<_> = self
            .columns
            .iter()
            .map(|c| c.even * point.pow_u64(c.index as u64))
            .collect();
        self.push(&row, &[0, 1, 2]);
    }
    pub fn terminal(&mut self, len: usize) {
        for j in 0..len {
            let row: Vec<_> = self
                .columns
                .iter()
                .map(|c| if c.index == j { c.even } else { Ef::ZERO })
                .collect();
            self.push(&row, &[0, 1, 2]);
        }
    }
    pub fn coset(&mut self, cols: &[Column], x: Fp, width: usize, last: bool) {
        // Inverse coset NTT basis. On the last oracle the final polynomial
        // determines residue width-1 since every fold coin is nonzero.
        let point = x.pow_u64(width as u64);
        let mut rows = vec![vec![Ef::ZERO; cols.len()]; width];
        for (j, c) in cols.iter().enumerate() {
            let scale = point.pow_u64((c.index / width) as u64);
            rows[c.index % width][j] = c.even * scale;
            if c.odd != Ef::ZERO {
                rows[c.index % width + 1][j] = c.odd * scale;
            }
        }
        // Only the initial oracle opens base-field leaves.
        let coordinates: &[usize] = if cols.iter().any(|c| c.odd != Ef::ZERO) {
            &[0]
        } else {
            &[0, 1, 2]
        };
        for row in rows.iter().take(width - usize::from(last)) {
            self.push(row, coordinates);
        }
    }
    pub fn verify(mut self) -> Result<()> {
        let mut rank = 0;
        for col in 0..self.columns.len() {
            let Some(pivot) = (rank..self.rows.len()).find(|&j| self.rows[j][col] != Fp::ZERO)
            else {
                continue;
            };
            self.rows.swap(rank, pivot);
            let (done, rest) = self.rows.split_at_mut(rank + 1);
            let row = &mut done[rank][col..];
            let inv = row[0].inv().ok_or(Error::MaskRank)?;
            for v in &mut *row {
                *v *= inv;
            }
            rest.par_iter_mut().with_min_len(16).for_each(|other| {
                let factor = other[col];
                if factor != Fp::ZERO {
                    for (v, &a) in other[col..].iter_mut().zip(row.iter()) {
                        *v -= factor * a;
                    }
                }
            });
            rank += 1;
            if rank == self.rows.len() {
                return Ok(());
            }
        }
        Err(Error::MaskRank)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn base_span_of_weights() {
        let e = |a, b, c| Ef([a, b, c].map(Fp::from_u64));
        assert_eq!(support([Ef::ZERO; 3].into_iter()), []);
        assert_eq!(support([e(0, 2, 5), e(0, 4, 10)].into_iter()), [1]);
        let full = [e(1, 1, 0), e(2, 2, 0), e(0, 1, 0), e(3, 5, 7)];
        assert_eq!(support(full.into_iter()), [0, 1, 2]);
    }

    // Independent over Ef, but one base mask cannot hide three coordinates.
    #[test]
    fn extension_response_needs_three_base_masks() {
        let mut check = Rank {
            columns: vec![],
            paired: false,
            remaining: 0,
            rows: vec![],
        };
        check.push(&[Ef([Fp::ONE, Fp::TWO, Fp::ONE])], &[0, 1, 2]);
        assert_eq!(check.verify(), Err(Error::MaskRank));
    }

    #[test]
    fn dependent_rows_abort() {
        let check = Rank {
            columns: vec![
                Column {
                    index: 0,
                    even: Ef::ONE,
                    odd: Ef::ONE
                };
                2
            ],
            paired: false,
            remaining: 0,
            rows: vec![vec![Fp::ONE, Fp::TWO], vec![Fp::TWO, Fp::from_u64(4)]],
        };
        assert_eq!(check.verify(), Err(Error::MaskRank));
    }
}
