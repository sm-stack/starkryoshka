//! Certify a full-row-rank minor of the linear response map on private masks.
//! Restricting columns is conservative. Failure causes an abort, never a retry.
use super::{Error, Fp, LinearClaim, Result, WhirParams};

#[derive(Clone, Copy)]
pub(super) struct Column {
    index: usize,
    even: Fp,
    odd: Fp,
}
pub(super) struct Rank {
    columns: Vec<Column>,
    paired: bool,
    rows: Vec<Vec<Fp>>,
    remaining: u32,
}
impl Rank {
    pub fn new(params: WhirParams, weights: &[Fp], linear: Option<LinearClaim>) -> Self {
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
            .filter(|(_, chunk)| chunk.iter().any(|&w| w != Fp::ZERO))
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
                even: Fp::PRIMITIVE_ROOT.pow_u64(j as u64),
                odd: Fp::ONE,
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
    pub fn fold(&mut self, weights: &[Fp], coin: Fp) -> Result<()> {
        if coin == Fp::ZERO || coin == Fp::ONE {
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
                (Fp::ZERO, col.even)
            };
            zero.push(lo * weights[j]);
            two.push((hi.double() - lo) * (weights[j + 1].double() - weights[j]));
            col.even = super::interpolate(lo, hi, coin);
            col.odd = Fp::ZERO;
            col.index /= 2;
        }
        self.paired = false;
        // If either weight slice vanishes, h(0) is zero or the running
        // claim. For proportional nonzero slices h(0), h(1) fix h(2).
        let pairs = weights.as_chunks::<2>().0;
        let pivot = pairs.iter().find(|pair| pair[0] != Fp::ZERO);
        let both = pivot.is_some() && pairs.iter().any(|pair| pair[1] != Fp::ZERO);
        if both {
            self.rows.push(zero);
        }
        let proportional =
            both && pivot.is_some_and(|&[a, b]| pairs.iter().all(|&[x, y]| a * y == b * x));
        // The terminal inner product uniquely determines the final h(2).
        if self.remaining != 0 && !proportional {
            self.rows.push(two);
        }
        Ok(())
    }
    pub fn ood(&mut self, point: Fp) {
        self.rows.push(
            self.columns
                .iter()
                .map(|c| c.even * point.pow_u64(c.index as u64))
                .collect(),
        );
    }
    pub fn terminal(&mut self, len: usize) {
        for j in 0..len {
            self.rows.push(
                self.columns
                    .iter()
                    .map(|c| if c.index == j { c.even } else { Fp::ZERO })
                    .collect(),
            );
        }
    }
    pub fn coset(&mut self, cols: &[Column], x: Fp, width: usize, last: bool) {
        // Inverse coset NTT basis. On the last oracle the final polynomial
        // determines residue width-1 since every fold coin is nonzero.
        let point = x.pow_u64(width as u64);
        let mut rows = vec![vec![Fp::ZERO; cols.len()]; width];
        for (j, c) in cols.iter().enumerate() {
            let scale = point.pow_u64((c.index / width) as u64);
            rows[c.index % width][j] = c.even * scale;
            if c.odd != Fp::ZERO {
                rows[c.index % width + 1][j] = c.odd * scale;
            }
        }
        self.rows
            .extend(rows.into_iter().take(width - usize::from(last)));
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
            for other in rest {
                let factor = other[col];
                if factor != Fp::ZERO {
                    for (v, &a) in other[col..].iter_mut().zip(row.iter()) {
                        *v -= factor * a;
                    }
                }
            }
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
    fn dependent_rows_abort() {
        let check = Rank {
            columns: vec![
                Column {
                    index: 0,
                    even: Fp::ONE,
                    odd: Fp::ONE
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
