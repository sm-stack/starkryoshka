//! Host-side WHIR commitments and compact proof writer.
use super::{
    Backend, Claim, Coins, Ef, Error, Fp, LinearClaim, Proof, Queries, Result, SETUP, Statement,
    WhirParams, base_point, horner, interpolate, ood, rank::Rank, root, round, sample_zk_mask,
    sumcheck, tree_id,
};
use super::{
    StageA,
    accelerator::{ACCELERATOR, Dense, Resident, Table},
    verifier::Coset,
};
use rayon::prelude::*;
use starkryoshka_transcript::poseidon2::Digest as StageDigest;
use std::{borrow::Cow, sync::Arc};

/// Below this many elements, threads cost more than they save.
const SERIAL: usize = 1 << 13;

fn fold(table: &mut Vec<Ef>, coin: Ef) {
    if starkryoshka_field::packed::ENABLED && table.len() > 2 * SERIAL {
        debug_assert_eq!(table.len() % 8, 0);
        *table = table
            .as_chunks::<8>()
            .0
            .par_iter()
            .with_min_len(SERIAL / 8)
            .map(|v| starkryoshka_field::packed::fold4(v, coin))
            .collect::<Vec<_>>()
            .into_flattened();
        return;
    }
    if table.len() > 2 * SERIAL {
        *table = table
            .par_chunks_exact(2)
            .with_min_len(SERIAL / 2)
            .map(|v| interpolate(v[0], v[1], coin))
            .collect();
        return;
    }
    starkryoshka_field::packed::fold_in_place(table, coin);
    table.truncate(table.len() / 2);
}

/// Evaluate a Boolean table with the low variable first.
///
/// # Errors
/// Fails for an inconsistent dimension.
pub fn evaluate<T: Copy + Into<Ef>>(table: &[T], point: &[Ef]) -> Result<Ef> {
    if !table.len().is_power_of_two() || table.len().trailing_zeros() as usize != point.len() {
        return Err(Error::Claim);
    }
    let mut values = table.iter().copied().map(Into::into).collect();
    for &coin in point {
        fold(&mut values, coin);
    }
    Ok(values[0])
}

// Each column is a complete NTT on a different shift. Natural domain
// index j lies in column j % rate, row j / rate.
// Four consecutive columns form a binary subtree in every row. For
// large single-tree commitments, hash those two levels before transposing.
/// Independent tasks that keep all threads busy.
const TASKS: usize = 64;
/// Largest number of cosets that replace one.
const MAX_PARTS: usize = 16;

/// Coefficients of `table` modulo `X^len - power`, for `len = out.len()`.
fn reduce<T: Scalar>(table: &[T], out: &mut [T], power: Fp) {
    const BLOCK: usize = 1 << 11;
    let len = out.len();
    let (rest, high) = table.split_at(table.len() - len);
    for (b, out) in out.chunks_mut(BLOCK).enumerate() {
        out.copy_from_slice(&high[b * BLOCK..b * BLOCK + out.len()]);
        for part in rest.rchunks_exact(len) {
            T::horner_step(out, &part[b * BLOCK..b * BLOCK + out.len()], power);
        }
    }
}

trait Scalar: starkryoshka_field::Coefficient + Sync + Send + core::ops::Add<Output = Self> {
    fn coefficients_table(table: &[Self]) -> Table<'_>;
    // Each output coefficient has an independent Horner accumulator.
    fn horner_step(out: &mut [Self], part: &[Self], power: Fp);
}

#[inline]
fn scalar_step<T: Scalar>(out: &mut [T], part: &[T], power: Fp) {
    for (dst, &v) in out.iter_mut().zip(part) {
        *dst = *dst * power + v;
    }
}

impl Scalar for Fp {
    fn coefficients_table(table: &[Self]) -> Table<'_> {
        Table::Base(table)
    }
    #[inline]
    fn horner_step(out: &mut [Self], part: &[Self], power: Fp) {
        use starkryoshka_field::packed::{ENABLED, Packed};
        debug_assert_eq!(out.len(), part.len());
        if !ENABLED || !out.len().is_multiple_of(4) {
            return scalar_step(out, part, power);
        }
        let p = Packed::splat(power);
        for (dst, &v) in out
            .as_chunks_mut::<4>()
            .0
            .iter_mut()
            .zip(part.as_chunks::<4>().0)
        {
            *dst = (Packed::new(*dst) * p + Packed::new(v)).unpack();
        }
    }
}

impl Scalar for Ef {
    fn coefficients_table(table: &[Self]) -> Table<'_> {
        Table::Extension(table)
    }
    #[inline]
    fn horner_step(out: &mut [Self], part: &[Self], power: Fp) {
        scalar_step(out, part, power);
    }
}

#[test]
fn base_horner_matches_scalar_across_blocks() {
    for width in [1, 2, 4, 16, 2048, 4096] {
        let table: Vec<_> = (0..16 * width)
            .map(|i| match i % 7 {
                0 => Fp::ZERO,
                1 => Fp::ONE,
                2 => Fp::MINUS_ONE,
                _ => Fp::from_u64((i as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15)),
            })
            .collect();
        for power in [Fp::ZERO, Fp::ONE, Fp::MINUS_ONE, Fp::COSET_SHIFT] {
            let mut actual = vec![Fp::ZERO; width];
            let mut expected = actual.clone();
            reduce(&table, &mut actual, power);
            for v in table.rchunks_exact(width) {
                scalar_step(&mut expected, v, power);
            }
            assert_eq!(actual, expected);
        }
    }
}

// A quarter-turn of the evaluation point at the residue level keeps
// x^(4L) fixed. Reduce once to 4L, then split into the four residues at
// x^L * (1, i, -1, -i). Each tile owns only its coefficient positions.
#[allow(
    clippy::many_single_char_names,
    reason = "Four residue lanes and their butterfly intermediates"
)]
fn residue_four<T: Scalar>(
    table: &[T],
    len: usize,
    start: usize,
    power: Fp,
    imag: Fp,
    [a, b, c, d]: [&mut [T]; 4],
) {
    let stride = 4 * len;
    let fourth = power.pow_u64(4);
    for (j, buf) in [&mut *a, &mut *b, &mut *c, &mut *d].into_iter().enumerate() {
        let pos = start + j * len;
        let mut chunks = table.rchunks_exact(stride);
        if let Some(high) = chunks.next() {
            buf.copy_from_slice(&high[pos..pos + buf.len()]);
        }
        for chunk in chunks {
            T::horner_step(buf, &chunk[pos..pos + buf.len()], fourth);
        }
    }
    let square = power * power;
    let odd = power * imag;
    for j in 0..a.len() {
        let u = c[j] * square;
        let v = d[j] * square;
        let e = a[j] + u;
        let f = a[j] - u;
        let g = (b[j] + v) * power;
        let h = (b[j] - v) * odd;
        a[j] = e + g;
        b[j] = f + h;
        c[j] = e - g;
        d[j] = f - h;
    }
}

// Work in bounded waves of eight columns. This puts an explicit upper
// bound on live NTT and sibling storage even when Rayon steals leaf jobs.
#[allow(
    clippy::many_single_char_names,
    clippy::too_many_lines,
    reason = "Four simultaneous residue buffers share one bounded transform and hash workspace"
)]
fn grouped_commit<H: Backend, T: Scalar, const COLUMNS: usize>(
    p: WhirParams,
    i: usize,
    id: u8,
    table: &[T],
    len: usize,
) -> Result<H::Tree> {
    const TILE: usize = 2048;
    let width = 1usize << p.k(i);
    let rows = len / width;
    let rate = (1usize << p.domain(i)) / len;
    let groups = rate / COLUMNS;
    let quarter = groups / 4;
    let omega = root(p.domain(i))?;
    let imag = root(2)?;
    let plan = starkryoshka_field::DifPlan::new(len.trailing_zeros()).map_err(|_| Error::Params)?;
    let rev: Vec<_> = (0..width)
        .map(|j| j.reverse_bits() >> (usize::BITS - p.k(i)))
        .collect();
    let mut columns = vec![H::Digest::default(); rows * groups];
    let mut values = vec![T::default(); len * 8];
    let mut pending = vec![[H::Digest::default(); 3]; if COLUMNS == 4 { 8 * rows } else { 0 }];
    let group = |j: usize| j / 4 + j % 4 * quarter;
    for (wave, dst) in columns.chunks_exact_mut(8 * rows).enumerate() {
        for offset in 0..COLUMNS {
            let shift = |slot: usize| {
                Fp::COSET_SHIFT * omega.pow_u64((group(8 * wave + slot) * COLUMNS + offset) as u64)
            };
            values
                .par_chunks_exact_mut(4 * len)
                .enumerate()
                .for_each(|(j, work)| {
                    let power = shift(4 * j).pow_u64(len as u64);
                    let (a, rest) = work.split_at_mut(len);
                    let (b, rest) = rest.split_at_mut(len);
                    let (c, d) = rest.split_at_mut(len);
                    (
                        a.par_chunks_mut(TILE),
                        b.par_chunks_mut(TILE),
                        c.par_chunks_mut(TILE),
                        d.par_chunks_mut(TILE),
                    )
                        .into_par_iter()
                        .enumerate()
                        .for_each(|(k, (a, b, c, d))| {
                            residue_four(table, len, k * TILE, power, imag, [a, b, c, d]);
                        });
                });
            values
                .par_chunks_exact_mut(len)
                .enumerate()
                .try_for_each(|(slot, values)| {
                    plan.coset_transform_bit_reversed(values, shift(slot))
                        .map_err(|_| Error::Params)
                })?;
            // The algebraic leaf hash ignores the index. Keep everything in
            // DIF order until the one final transpose into natural order.
            let hash = |block: &[T]| {
                let mut payloads = [[T::default(); super::MAX_BLOCK]; 4];
                for (dst, src) in payloads.iter_mut().zip(block.chunks_exact(width)) {
                    for (out, &j) in dst.iter_mut().zip(&rev) {
                        *out = src[j];
                    }
                }
                H::leaf_x4(id, [0; 4], payloads.each_ref().map(|v| &v[..width]))
            };
            let batches = values.par_chunks_exact(4 * width).with_min_len(64);
            if COLUMNS == 1 {
                batches.zip(dst.par_chunks_exact_mut(4)).try_for_each(
                    |(block, out)| -> Result<()> {
                        out.copy_from_slice(&hash(block)?);
                        Ok(())
                    },
                )?;
            } else {
                batches
                    .zip(pending.par_chunks_exact_mut(4))
                    .zip(dst.par_chunks_exact_mut(4))
                    .try_for_each(|((block, t), out)| -> Result<()> {
                        let leaves = hash(block)?;
                        if offset == 3 {
                            let nodes =
                                core::array::from_fn(|j| [t[j][0], t[j][1], t[j][2], leaves[j]]);
                            out.copy_from_slice(&H::parent4_x4(nodes)?);
                        } else {
                            for (row, digest) in t.iter_mut().zip(leaves) {
                                row[offset] = digest;
                            }
                        }
                        Ok(())
                    })?;
            }
        }
    }
    drop((values, pending, plan));
    let roots = (0..columns.len())
        .into_par_iter()
        .map(|j| {
            let g = j % groups;
            let slot = 4 * (g % quarter) + g / quarter;
            columns[slot * rows
                + ((j / groups).reverse_bits() >> (usize::BITS - rows.trailing_zeros()))]
        })
        .collect();
    drop(columns);
    H::build(id, roots)
}

#[expect(
    clippy::too_many_lines,
    reason = "Batched coset NTT and grouped leaf/parent hashing share per-thread buffers"
)]
fn commit<H: Backend, T: Scalar, const COLUMNS: usize>(
    p: WhirParams,
    i: usize,
    id: u8,
    table: &[T],
) -> Result<H::Tree> {
    let size = 1usize.checked_shl(p.domain(i)).ok_or(Error::Params)?;
    let k = p.k(i);
    let width = 1usize << k;
    // Split the domain into cosets of `len` points. The table is first reduced
    // modulo `X^len - shift^len`, which costs one product per coefficient, so
    // `parts` stays small. More cosets give every thread work at low rates,
    // and each of them needs a smaller buffer.
    let mut len = table.len();
    // At the first extension round of n26 both base trees are still
    // live. Limit its NTT buffer to 12 MiB per worker.
    let max_len = if T::DEGREE == 3 { 1 << 19 } else { usize::MAX };
    while (size / len < 4 * TASKS || len > max_len)
        && table.len() / len < MAX_PARTS
        && len > 64 * width
    {
        len /= 2;
    }
    let rate = size / len;
    let rows = len / width;
    let groups = rate / COLUMNS;
    if H::ALGEBRAIC
        && T::DEGREE == 1
        && k == 4
        && groups.is_multiple_of(8)
        && table.len() == 16 * len
        && len >= 2048
    {
        return grouped_commit::<H, T, COLUMNS>(p, i, id, table, len);
    }
    let log_n = len.trailing_zeros();
    let row_bits = log_n - k;
    let omega = root(p.domain(i))?;
    let plan = starkryoshka_field::DifPlan::new(log_n).map_err(|_| Error::Params)?;
    let mut rev_width = [0usize; super::MAX_BLOCK];
    for (l, slot) in rev_width.iter_mut().take(width).enumerate() {
        *slot = if k == 0 {
            0
        } else {
            l.reverse_bits() >> (usize::BITS - k)
        };
    }
    let mut columns = vec![H::Digest::default(); rows * groups];
    let algebraic_group = COLUMNS == 4 && H::ALGEBRAIC;
    let binary_group = COLUMNS == 4 && !H::ALGEBRAIC;
    // Keep the per-job scratch alive across adjacent groups. At n26 a
    // group uses a 32 MiB NTT buffer and 24 MiB of pending children.
    let batches = columns.par_chunks_mut(rows).enumerate();
    batches.try_for_each_init(
        || {
            (
                vec![T::default(); len],
                vec![H::Digest::default(); if binary_group { rows } else { 0 }],
                vec![[H::Digest::default(); 3]; if algebraic_group { rows } else { 0 }],
            )
        },
        |(values, left, children), (group, roots)| -> Result<()> {
            let mut payloads = [[T::default(); super::MAX_BLOCK]; 4];
            let mut col_shift = Fp::COSET_SHIFT * omega.pow_u64((group * COLUMNS) as u64);
            let row_of = |chunk_idx: usize| {
                if row_bits == 0 {
                    0
                } else {
                    chunk_idx.reverse_bits() >> (usize::BITS - row_bits)
                }
            };
            for offset in 0..COLUMNS {
                let col = group * COLUMNS + offset;
                if len == table.len() {
                    plan.coset_scale_and_transform_bit_reversed(table, values, col_shift)
                } else {
                    reduce(table, values, col_shift.pow_u64(len as u64));
                    plan.coset_transform_bit_reversed(values, col_shift)
                }
                .map_err(|_| Error::Params)?;
                col_shift *= omega;
                // In bit-reversed DIF output, natural index `row + l * rows` sits
                // at `bitrev(row) * width + bitrev(l)`, so each leaf is contiguous.
                if rows >= 4 {
                    for (batch_idx, batch) in values.chunks_exact(4 * width).enumerate() {
                        let base_chunk = 4 * batch_idx;
                        let r = [
                            row_of(base_chunk),
                            row_of(base_chunk + 1),
                            row_of(base_chunk + 2),
                            row_of(base_chunk + 3),
                        ];
                        for lane in 0..4 {
                            let chunk = &batch[lane * width..(lane + 1) * width];
                            for l in 0..width {
                                payloads[lane][l] = chunk[rev_width[l]];
                            }
                        }
                        let indices = [
                            (r[0] * rate + col) as u64,
                            (r[1] * rate + col) as u64,
                            (r[2] * rate + col) as u64,
                            (r[3] * rate + col) as u64,
                        ];
                        let digests = H::leaf_x4(
                            id,
                            indices,
                            [
                                &payloads[0][..width],
                                &payloads[1][..width],
                                &payloads[2][..width],
                                &payloads[3][..width],
                            ],
                        )?;
                        if COLUMNS == 1 {
                            for lane in 0..4 {
                                roots[r[lane]] = digests[lane];
                            }
                        } else if algebraic_group {
                            // Keep children in DIF order. On the last column
                            // compress immediately, then scatter only parents.
                            let pending = &mut children[base_chunk..base_chunk + 4];
                            if offset == 3 {
                                let nodes = core::array::from_fn(|lane| {
                                    let [first, second, third] = pending[lane];
                                    [first, second, third, digests[lane]]
                                });
                                let parents = H::parent4_x4(nodes)?;
                                for lane in 0..4 {
                                    roots[r[lane]] = parents[lane];
                                }
                            } else {
                                for lane in 0..4 {
                                    pending[lane][offset] = digests[lane];
                                }
                            }
                        } else if offset % 2 == 0 {
                            for lane in 0..4 {
                                left[r[lane]] = digests[lane];
                            }
                        } else {
                            let depth = p.height(i) - 1;
                            let pairs = H::parent_x4(
                                id,
                                depth,
                                [
                                    (left[r[0]], digests[0]),
                                    (left[r[1]], digests[1]),
                                    (left[r[2]], digests[2]),
                                    (left[r[3]], digests[3]),
                                ],
                            )?;
                            if offset == 1 {
                                for lane in 0..4 {
                                    roots[r[lane]] = pairs[lane];
                                }
                            } else {
                                let grand = H::parent_x4(
                                    id,
                                    depth - 1,
                                    [
                                        (roots[r[0]], pairs[0]),
                                        (roots[r[1]], pairs[1]),
                                        (roots[r[2]], pairs[2]),
                                        (roots[r[3]], pairs[3]),
                                    ],
                                )?;
                                for lane in 0..4 {
                                    roots[r[lane]] = grand[lane];
                                }
                            }
                        }
                    }
                } else {
                    for (chunk_idx, chunk) in values.chunks_exact(width).enumerate() {
                        let row = row_of(chunk_idx);
                        for l in 0..width {
                            payloads[0][l] = chunk[rev_width[l]];
                        }
                        let leaf = H::leaf(id, (row * rate + col) as u64, &payloads[0][..width])?;
                        if COLUMNS == 1 {
                            roots[row] = leaf;
                        } else if algebraic_group {
                            if offset == 3 {
                                let [first, second, third] = children[row];
                                roots[row] = H::parent4([first, second, third, leaf])?;
                            } else {
                                children[row][offset] = leaf;
                            }
                        } else if offset % 2 == 0 {
                            left[row] = leaf;
                        } else {
                            let depth = p.height(i) - 1;
                            let pair = H::parent(id, depth, left[row], leaf)?;
                            roots[row] = if offset == 1 {
                                pair
                            } else {
                                H::parent(id, depth - 1, roots[row], pair)?
                            };
                        }
                    }
                }
            }
            Ok(())
        },
    )?;
    let roots = (0..columns.len())
        .into_par_iter()
        .map(|j| columns[(j % groups) * rows + j / groups])
        .collect();
    drop(columns);
    H::build(id, roots)
}

// Reduce modulo X^width - x^width, then evaluate on the tiny coset.
// This takes one coefficient scan per row instead of width Horner scans.
fn row_at<T: Scalar>(
    table: &[T],
    p: WhirParams,
    i: usize,
    index: u64,
    row: &mut [T],
) -> Result<()> {
    let x = base_point(p, i, index)?;
    let jump = x.pow_u64(row.len() as u64);
    reduce(table, row, jump);
    starkryoshka_field::coset_ntt_in_place(row, x).map_err(|_| Error::Params)
}

#[derive(Clone, Copy)]
enum Storage {
    Full,
    Pruned,
    Pruned4,
    #[cfg(test)]
    Dense,
}

// Recover all queried leaves and pruned siblings together. A row at x
// depends only on f mod (X^L - x^L), where L=N/16. For 4x LDE this
// leaves just 64 classes. Tile over coefficients, never over witnesses.
#[allow(
    clippy::many_single_char_names,
    reason = "Four simultaneous residue buffers"
)]
fn grouped_rows<T: Scalar>(
    table: &[T],
    p: WhirParams,
    i: usize,
    indices: &[u64],
) -> Result<Vec<Vec<T>>> {
    const TILE: usize = 8192;
    let len = table.len() / 16;
    let width = 1usize << p.k(i);
    let rate = (1usize << p.domain(i)) / len;
    let mut classes = vec![Vec::new(); rate];
    let mut points = Vec::with_capacity(indices.len());
    for (j, &index) in indices.iter().enumerate() {
        let x = base_point(p, i, index)?;
        classes[usize::try_from(index % rate as u64).map_err(|_| Error::Params)?]
            .push((j, x.pow_u64(width as u64)));
        points.push(x);
    }
    let imag = root(2)?;
    let powers = (0..rate / 4)
        .map(|j| Ok(base_point(p, i, j as u64)?.pow_u64(len as u64)))
        .collect::<Result<Vec<_>>>()?;
    let zeros = || vec![T::default(); indices.len() * width];
    let values = (0..len / TILE)
        .into_par_iter()
        .fold(
            || {
                (
                    zeros(),
                    vec![T::default(); 4 * TILE],
                    vec![T::default(); width],
                )
            },
            |(mut sums, mut scratch, mut tmp), tile| {
                let start = tile * TILE;
                for (j, &power) in powers.iter().enumerate() {
                    let (a, rest) = scratch.split_at_mut(TILE);
                    let (b, rest) = rest.split_at_mut(TILE);
                    let (c, d) = rest.split_at_mut(TILE);
                    residue_four(table, len, start, power, imag, [a, b, c, d]);
                    for (k, block) in scratch.as_chunks::<TILE>().0.iter().enumerate() {
                        for &(index, jump) in &classes[j + k * rate / 4] {
                            reduce(block, &mut tmp, jump);
                            let shift = points[index].pow_u64(start as u64);
                            for (sum, &v) in sums[index * width..].iter_mut().zip(&tmp) {
                                *sum += v * shift;
                            }
                        }
                    }
                }
                (sums, scratch, tmp)
            },
        )
        .map(|(s, _, _)| s)
        .reduce(zeros, |mut a, b| {
            for (x, y) in a.iter_mut().zip(b) {
                *x += y;
            }
            a
        });
    values
        .chunks_exact(width)
        .zip(points)
        .map(|(residue, x)| {
            let mut row = residue.to_vec();
            starkryoshka_field::coset_ntt_in_place(&mut row, x).map_err(|_| Error::Params)?;
            Ok(row)
        })
        .collect()
}

/// Rows at several leaves.
fn rows_at<T: Scalar>(
    table: &[T],
    p: WhirParams,
    i: usize,
    indices: &[u64],
) -> Result<Vec<Vec<T>>> {
    const BATCH: usize = 4;
    if table.len() >= 16 * 8192
        && p.k(i) <= 13
        && indices.len() >= 64
        && (1usize << p.domain(i)) == 4 * table.len()
    {
        return grouped_rows(table, p, i, indices);
    }
    // Scan a large coefficient table once per four requested rows. Keep
    // these accumulators local and emit rows in the original query order.
    let width = 1 << p.k(i);
    let mut out = vec![vec![T::default(); width]; indices.len()];
    let (rest, high) = table.split_at(table.len() - width);
    out.par_chunks_mut(BATCH)
        .zip(indices.par_chunks(BATCH))
        .try_for_each(|(rows, ids)| -> Result<()> {
            let mut points = [Fp::ZERO; BATCH];
            let mut jumps = [Fp::ZERO; BATCH];
            for (lane, (&index, row)) in ids.iter().zip(&mut *rows).enumerate() {
                points[lane] = base_point(p, i, index)?;
                jumps[lane] = points[lane].pow_u64(width as u64);
                row.copy_from_slice(high);
            }
            for chunk in rest.rchunks_exact(width) {
                for (row, &jump) in rows.iter_mut().zip(&jumps) {
                    T::horner_step(row, chunk, jump);
                }
            }
            for (row, x) in rows.iter_mut().zip(points) {
                starkryoshka_field::coset_ntt_in_place(row, x).map_err(|_| Error::Params)?;
            }
            Ok(())
        })?;
    Ok(out)
}

#[derive(Clone)]
enum Backing<T, D> {
    Host(T),
    Resident(D, Arc<dyn Resident>),
}

type StageTree = Backing<<StageA as Backend>::Tree, StageDigest>;
impl StageTree {
    fn spill(&mut self) -> Result<()> {
        if let Self::Host(tree) = self {
            tree.spill()?;
        }
        Ok(())
    }
}

struct Oracle<'t, H: Backend, T: Scalar> {
    table: Cow<'t, [T]>,
    tree: Backing<H::Tree, H::Digest>,
    storage: Storage,
}
impl<'t, H: Backend, T: Scalar> Oracle<'t, H, T> {
    fn new(
        p: WhirParams,
        i: usize,
        id: u8,
        table: impl Into<Cow<'t, [T]>>,
        storage: Storage,
    ) -> Result<Self> {
        let table = table.into();
        if H::ALGEBRAIC
            && p.k(i) == 4
            && p.frontier_depth == 0
            && let Some(a) = ACCELERATOR.get()
            && let Some(handle) = a.commit(T::coefficients_table(&table), p.domain(i))?
        {
            let tree = Backing::Resident(H::stage_digest(handle.root())?, handle);
            return Ok(Self {
                table,
                tree,
                storage,
            });
        }
        let tree = match storage {
            Storage::Full => commit::<H, T, 1>(p, i, id, &table)?,
            Storage::Pruned | Storage::Pruned4 => commit::<H, T, 4>(p, i, id, &table)?,
            #[cfg(test)]
            Storage::Dense => dense::<H, T>(p, i, &table)?,
        };
        Ok(Self {
            table,
            tree: Backing::Host(tree),
            storage,
        })
    }
    fn root(&self) -> H::Digest {
        match &self.tree {
            Backing::Host(tree) => H::root(tree),
            Backing::Resident(root, _) => *root,
        }
    }
    fn open(
        &self,
        p: WhirParams,
        i: usize,
        indices: &[u64],
        stop: u32,
        out: &mut Proof,
    ) -> Result<()> {
        let tree = match &self.tree {
            Backing::Host(tree) => tree,
            Backing::Resident(_, handle) => {
                let (rows, siblings) = handle.open(indices)?;
                if rows.len() != indices.len() * 16 * T::DEGREE || stop != 0 {
                    return Err(Error::Encoding);
                }
                for x in rows {
                    out.0.extend(x.to_be_bytes());
                }
                for digest in siblings {
                    H::write_root(out, H::stage_digest(digest)?);
                }
                return Ok(());
            }
        };
        let id = tree_id(i);
        let mut all = indices.to_vec();
        let mut parents = Vec::<u64>::new();
        if matches!(self.storage, Storage::Pruned4) {
            parents.extend(indices.iter().map(|j| j / 4));
            parents.dedup();
            all.extend(
                parents
                    .iter()
                    .flat_map(|j| 4 * j..4 * j + 4)
                    .filter(|j| indices.binary_search(j).is_err()),
            );
        }
        let rows = rows_at(&self.table, p, i, &all)?;
        for row in &rows[..indices.len()] {
            for v in row {
                for x in v.coefficients() {
                    out.0.extend(x.to_be_bytes());
                }
            }
        }
        if matches!(self.storage, Storage::Pruned4) {
            for (&j, row) in all[indices.len()..].iter().zip(&rows[indices.len()..]) {
                H::write_root(out, H::leaf(id, j, row)?);
            }
            return H::open(tree, &parents, stop, out);
        }
        if !matches!(self.storage, Storage::Pruned) {
            return H::open(tree, indices, stop, out);
        }
        let mut buf = [T::default(); super::MAX_BLOCK];
        let row = &mut buf[..1 << p.k(i)];
        let mut leaf = |index| {
            row_at(&self.table, p, i, index, row)?;
            H::leaf(id, index, row)
        };
        let mut active = indices.to_vec();
        for level in 0..2 {
            for &j in &active {
                let sibling = j ^ 1;
                if active.binary_search(&sibling).is_err() {
                    let digest = if level == 0 {
                        leaf(sibling)?
                    } else {
                        H::parent(
                            id,
                            p.height(i) - 1,
                            leaf(2 * sibling)?,
                            leaf(2 * sibling + 1)?,
                        )?
                    };
                    H::write_root(out, digest);
                }
            }
            for j in &mut active {
                *j >>= 1;
            }
            active.dedup();
        }
        H::open(tree, &active, stop, out)
    }
}

#[cfg(test)]
fn dense<H: Backend, T: Scalar>(p: WhirParams, i: usize, table: &[T]) -> Result<H::Tree> {
    let mut values = table.to_vec();
    values.resize(1 << p.domain(i), T::default());
    starkryoshka_field::coset_ntt_in_place(&mut values, Fp::COSET_SHIFT)
        .map_err(|_| Error::Params)?;
    let n = values.len() >> p.k(i);
    let leaves = (0..n)
        .map(|j| {
            let row: Vec<_> = values[j..].iter().step_by(n).copied().collect();
            H::leaf(tree_id(i), j as u64, &row)
        })
        .collect::<Result<_>>()?;
    H::build(tree_id(i), leaves)
}
/// A single-use commitment. Consuming it prevents reusing masks across openings.
pub struct Committed<'a, H: Backend> {
    params: WhirParams<'a>,
    witness: Oracle<'a, H, Fp>,
    setup: Option<Oracle<'a, H, Fp>>,
}

/// First committed base table of a two-round dual commitment (`batch_size == 2`, `NonZk`).
///
/// Allows committing the main table in round 1, deriving Fiat-Shamir challenges from its root,
/// and attaching the auxiliary table in round 2 without re-committing the first table.
pub struct StagedSetup<'a, H: Backend> {
    params: WhirParams<'a>,
    setup: Oracle<'a, H, Fp>,
}

impl<'a, H: Backend> StagedSetup<'a, H> {
    /// Merkle root of the committed first (`setup`) table.
    #[must_use]
    pub fn root(&self) -> H::Digest {
        self.setup.root()
    }

    /// Commit the second (`witness`) table and combine both into a dual [`Committed`] handle.
    ///
    /// # Errors
    /// Rejects invalid dimensions or tree construction failures.
    pub fn attach_witness(self, witness: &'a [Fp]) -> Result<Committed<'a, H>> {
        if witness.len() != 1 << self.params.log_degree {
            return Err(Error::Params);
        }
        let witness = Oracle::new(self.params, 0, 0, witness, self.setup.storage)?;
        Ok(Committed {
            params: self.params,
            witness,
            setup: Some(self.setup),
        })
    }
}

/// Reusable public Stage A wiring. The coefficients and their authentication
/// levels are immutable. Witness tables and opening transcripts are never shared.
pub struct SharedSetup {
    params: WhirParams<'static>,
    table: Arc<Vec<Fp>>,
    tree: StageTree,
    storage: Storage,
}

impl SharedSetup {
    /// Commit a public, unmasked setup table, optionally spilling its levels once.
    ///
    /// # Errors
    /// Rejects invalid schedules, table dimensions and scratch I/O failures.
    pub fn new(params: WhirParams<'static>, table: Arc<Vec<Fp>>, spill: bool) -> Result<Self> {
        let staged = Committed::<StageA>::commit_setup(params, &table)?;
        let Oracle {
            mut tree, storage, ..
        } = staged.setup;
        if spill {
            tree.spill()?;
        }
        Ok(Self {
            params,
            table,
            tree,
            storage,
        })
    }

    /// Schedule bound to these coefficients.
    #[must_use]
    pub fn params(&self) -> WhirParams<'static> {
        self.params
    }

    /// Original coefficients for comparison with the witness compiler's output.
    #[must_use]
    pub fn table(&self) -> &Arc<Vec<Fp>> {
        &self.table
    }

    /// Borrow the registered coefficients for one fresh dual commitment.
    #[must_use]
    pub fn staged(&self) -> StagedSetup<'_, StageA> {
        StagedSetup {
            params: self.params,
            setup: Oracle {
                table: Cow::Borrowed(&self.table),
                tree: self.tree.clone(),
                storage: self.storage,
            },
        }
    }

    /// [`Self::staged`] for an opening under `params`. They may differ from
    /// [`Self::params`] in the work per round alone. No commitment depends on
    /// it, so one registration serves both schedules.
    ///
    /// # Errors
    /// Rejects an invalid schedule and any other difference.
    pub fn staged_for(&self, params: WhirParams<'static>) -> Result<StagedSetup<'_, StageA>> {
        params.validate_suite(true)?;
        let registered = WhirParams {
            grinding_bits_queries: params.grinding_bits_queries,
            ..self.params
        };
        if params != registered {
            return Err(Error::Params);
        }
        Ok(StagedSetup {
            params,
            ..self.staged()
        })
    }
}

// A zero table has just one distinct digest per level. Avoid retaining
// or recomputing any coefficients for its authentication paths.
struct ZeroTree {
    levels: Vec<StageDigest>,
    root: StageDigest,
}
impl Resident for ZeroTree {
    fn root(&self) -> StageDigest {
        self.root
    }
    fn open(&self, indices: &[u64]) -> Result<(Vec<Fp>, Vec<StageDigest>)> {
        let mut active = indices.to_vec();
        let mut siblings = Vec::new();
        for &digest in &self.levels {
            let children = active.len();
            for id in &mut active {
                *id /= 4;
            }
            active.dedup();
            siblings.extend(std::iter::repeat_n(digest, 4 * active.len() - children));
        }
        Ok((vec![Fp::ZERO; 16 * indices.len()], siblings))
    }
}

impl<'a> StagedSetup<'a, StageA> {
    /// Get the resident input for a subsequent prover operation.
    #[must_use]
    pub fn resident(&self) -> Option<&dyn Resident> {
        match &self.setup.tree {
            Backing::Resident(_, h) => Some(h.as_ref()),
            Backing::Host(_) => None,
        }
    }

    /// Import a device-generated base commitment for tensor openings only.
    /// # Errors
    /// Rejects schedules outside the resident dual profile.
    pub fn from_resident(params: WhirParams<'a>, tree: Arc<dyn Resident>) -> Result<Self> {
        params.validate_suite(true)?;
        if params.batch_size != 2 || params.zk() || params.k(0) != 4 || params.frontier_depth != 0 {
            return Err(Error::Params);
        }
        Ok(Self {
            params,
            setup: Oracle {
                table: Cow::Borrowed(&[]),
                storage: Storage::Full,
                tree: Backing::Resident(tree.root(), tree),
            },
        })
    }

    /// Attach a device-generated base commitment for tensor openings only.
    /// # Errors
    /// Rejects incompatible schedules or missing setup handles.
    pub fn attach_resident(self, tree: Arc<dyn Resident>) -> Result<Committed<'a, StageA>> {
        if self.resident().is_none() {
            return Err(Error::Params);
        }
        let witness = Self::from_resident(self.params, tree)?.setup;
        Ok(Committed {
            params: self.params,
            setup: Some(self.setup),
            witness,
        })
    }

    /// Attach a Stage A witness. Only this backend hashes the payload
    /// independently of the index, so an all-zero transform can repeat a leaf.
    ///
    /// # Errors
    /// Rejects invalid dimensions and tree construction failures.
    pub fn attach_stage_a(self, witness: &'a [Fp]) -> Result<Committed<'a, StageA>> {
        if witness.len() != 1 << self.params.log_degree
            || !matches!(self.setup.storage, Storage::Pruned4)
            || !witness.iter().all(|&v| v == Fp::ZERO)
        {
            return self.attach_witness(witness);
        }
        let width = 1 << self.params.k(0);
        let leaf = StageA::leaf(0, 0, &witness[..width])?;
        let tree = if width == 16 && ACCELERATOR.get().is_some() {
            let mut levels = Vec::new();
            let mut root = leaf;
            for _ in 0..self.params.height(0) / 2 {
                levels.push(root);
                root = StageA::parent4([root; 4])?;
            }
            Backing::Resident(root, Arc::new(ZeroTree { levels, root }))
        } else {
            let count = (1usize << self.params.domain(0)) / width / 4;
            Backing::Host(StageA::build(0, vec![StageA::parent4([leaf; 4])?; count])?)
        };
        let witness = Oracle {
            table: Cow::Borrowed(witness),
            tree,
            storage: self.setup.storage,
        };
        Ok(Committed {
            params: self.params,
            witness,
            setup: Some(self.setup),
        })
    }

    /// As [`Self::attach_witness`], spilling each tree before building the next.
    /// Both tables remain borrowed for sumcheck and recomputation of queried rows.
    ///
    /// # Errors
    /// Rejects malformed commitments and propagates temporary file failures.
    pub fn attach_spilled(mut self, witness: &'a [Fp]) -> Result<Committed<'a, super::StageA>> {
        self.setup.tree.spill()?;
        let mut pair = self.attach_stage_a(witness)?;
        pair.witness.tree.spill()?;
        Ok(pair)
    }
}

fn weights<D: Copy>(p: WhirParams, s: Statement<D>, beta: Ef) -> Vec<Ef> {
    let mut weights = vec![Ef::ZERO; 1 << p.log_degree];
    if let Some(l) = s.linear {
        weights[l.offset..l.offset + l.weights.len()].copy_from_slice(l.weights);
    }
    for claim in s.claims.iter().rev() {
        let mut eq = vec![Ef::ONE];
        for &z in claim.point {
            let len = eq.len();
            for j in 0..len {
                let high = eq[j] * z;
                eq[j] -= high;
                eq.push(high);
            }
        }
        for (w, e) in weights.iter_mut().zip(eq) {
            *w = *w * beta + e;
        }
    }
    if p.zk() {
        // Lift once, using the absolute logical index even for sparse terms.
        let mut factor = Ef::ONE;
        return weights
            .into_iter()
            .flat_map(|e| {
                let pair = [e, -factor * e];
                factor *= Ef::BASE_GENERATOR;
                pair
            })
            .collect();
    }
    weights
}

fn messages(table: &[Ef], weights: &[Ef]) -> [Ef; 2] {
    let part = |(table, weights): (&[Ef], &[Ef])| {
        let mut result = [Ef::ZERO; 2];
        for (a, b) in table
            .as_chunks::<2>()
            .0
            .iter()
            .zip(weights.as_chunks::<2>().0.iter())
        {
            result[0] += a[0] * b[0];
            result[1] += (a[1].double() - a[0]) * (b[1].double() - b[0]);
        }
        result
    };
    table
        .par_chunks(SERIAL)
        .zip(weights.par_chunks(SERIAL))
        .map(part)
        .reduce(|| [Ef::ZERO; 2], |a, b| [a[0] + b[0], a[1] + b[1]])
}

/// One product term of a linear functional: the weight of the coefficient at
/// `row + rows.len() * col` is `rows[row] * cols[col]`.
#[derive(Clone, Debug)]
pub struct Tensor<'a> {
    /// Weights of the low index bits.
    pub rows: Cow<'a, [Ef]>,
    /// Weights of the high index bits. Missing entries are zero.
    pub cols: Vec<Ef>,
}

struct Block(Vec<Box<dyn Dense>>);
impl Block {
    fn start(
        lazy: Option<&Lazy<'_>>,
        table: &[Ef],
        weight: &[Ef],
        folds: usize,
    ) -> Result<Option<Self>> {
        let Some(a) = ACCELERATOR.get() else {
            return Ok(None);
        };
        if let Some(state) = lazy {
            let mut sessions = Vec::new();
            for (sum, term) in state.sums.iter().zip(&state.terms) {
                let Some(session) = a.dense(sum, &term.rows, folds)? else {
                    return Ok(None);
                };
                sessions.push(session);
            }
            Ok(Some(Self(sessions)))
        } else {
            Ok(a.dense(table, weight, folds)?.map(|s| Self(vec![s])))
        }
    }
    fn project(
        pair: [Option<&dyn Resident>; 2],
        alpha: Ef,
        rows: usize,
        terms: &[Tensor],
        claim: Ef,
    ) -> Result<Option<Self>> {
        let [Some(setup), Some(witness)] = pair else {
            return Ok(None);
        };
        let mut total = Ef::ZERO;
        let mut sessions = Vec::new();
        for term in terms {
            let Some((dot, session)) = witness.project(setup, alpha, rows, term)? else {
                return Ok(None);
            };
            total += dot;
            sessions.push(session);
        }
        if total != claim {
            return Err(Error::Claim);
        }
        Ok(Some(Self(sessions)))
    }
    fn messages(&mut self) -> Result<[Ef; 2]> {
        let mut out = [Ef::ZERO; 2];
        for session in &mut self.0 {
            let [a, b] = session.messages()?;
            out[0] += a;
            out[1] += b;
        }
        Ok(out)
    }
    fn read(
        mut self,
        lazy: Option<&mut Lazy<'_>>,
        table: &mut Vec<Ef>,
        weight: &mut Vec<Ef>,
        coins: &[Ef],
    ) -> Result<()> {
        if let Some(state) = lazy {
            state.coins.extend_from_slice(coins);
            for (session, term) in self.0.into_iter().zip(&mut state.terms) {
                let mut rows = vec![Ef::ZERO; state.rows >> coins.len()];
                session.read(None, &mut rows)?;
                term.rows = rows.into();
            }
        } else {
            table.truncate(table.len() >> coins.len());
            weight.truncate(table.len());
            self.0
                .pop()
                .ok_or(Error::Relation)?
                .read(Some(table), weight)?;
        }
        Ok(())
    }
}

/// The opening of both tables before the first folds, without dense weights.
struct Lazy<'t> {
    tables: [Cow<'t, [Fp]>; 2],
    alpha: Ef,
    /// Rows per column before any fold.
    rows: usize,
    /// Row weights of every term, folded along.
    terms: Vec<Tensor<'t>>,
    /// The tables summed over the columns of every term, folded along.
    sums: Vec<Vec<Ef>>,
    coins: Vec<Ef>,
}

impl<'t> Lazy<'t> {
    fn new(tables: [Cow<'t, [Fp]>; 2], alpha: Ef, terms: Vec<Tensor<'t>>) -> Self {
        let sums = terms
            .par_iter()
            .map(|t| {
                let mut sum = vec![Ef::ZERO; t.rows.len()];
                sum.par_chunks_mut(SERIAL)
                    .enumerate()
                    .for_each(|(part, sum)| {
                        for (c, &w) in t.cols.iter().enumerate().filter(|c| *c.1 != Ef::ZERO) {
                            let at = c * t.rows.len() + part * SERIAL;
                            for (table, w) in tables.iter().zip([w, alpha * w]) {
                                for (s, &v) in sum.iter_mut().zip(&table[at..]) {
                                    *s += w * v;
                                }
                            }
                        }
                    });
                sum
            })
            .collect();
        Self {
            tables,
            alpha,
            rows: terms[0].rows.len(),
            terms,
            sums,
            coins: Vec::new(),
        }
    }
    fn claim(&self) -> Ef {
        let term = |(sum, t): (&Vec<Ef>, &Tensor)| -> Ef {
            sum.par_iter()
                .zip(&*t.rows)
                .with_min_len(SERIAL)
                .map(|(&x, &y)| x * y)
                .sum()
        };
        self.sums.iter().zip(&self.terms).map(term).sum()
    }
    fn messages(&self) -> [Ef; 2] {
        let mut out = [Ef::ZERO; 2];
        for (sum, t) in self.sums.iter().zip(&self.terms) {
            let [a, b] = messages(sum, &t.rows);
            out = [out[0] + a, out[1] + b];
        }
        out
    }
    fn fold(&mut self, coin: Ef) {
        for (sum, t) in self.sums.iter_mut().zip(&mut self.terms) {
            fold(sum, coin);
            fold(t.rows.to_mut(), coin);
        }
        self.coins.push(coin);
    }
    /// The folded combination of both tables and its dense weights.
    fn finish(
        self,
        pair: Option<(&dyn Resident, &dyn Resident, u32)>,
        next: &mut Option<Arc<dyn Resident>>,
        continuation: &mut Option<Box<dyn Dense>>,
    ) -> Result<[Vec<Ef>; 2]> {
        let mut eq = vec![Ef::ONE];
        for &x in &self.coins {
            let high: Vec<Ef> = eq.iter().map(|&v| v * x).collect();
            for (low, &h) in eq.iter_mut().zip(&high) {
                *low -= h;
            }
            eq.extend(high);
        }
        let scaled: Vec<Ef> = eq.iter().map(|&e| self.alpha * e).collect();
        let [witness, setup] = &self.tables;
        let mut table = Vec::new();
        if let Some((w, s, log)) = pair {
            if let Some(session) = w.expand(s, [&eq, &scaled], &self.terms)? {
                *next = Some(session.commit(log)?.ok_or(Error::Relation)?);
                *continuation = Some(session);
                return Ok([Vec::new(), Vec::new()]);
            }
            if witness.is_empty() || setup.is_empty() {
                return Err(Error::Relation);
            }
            table.resize(witness.len() / eq.len(), Ef::ZERO);
            *next = w.fold_pair(s, [&eq, &scaled], log, &mut table)?;
        }
        if next.is_none() {
            if witness.is_empty() || setup.is_empty() {
                return Err(Error::Relation);
            }
            table = witness
                .par_chunks_exact(eq.len())
                .zip(setup.par_chunks_exact(eq.len()))
                .with_min_len(SERIAL / eq.len())
                .map(|(w, s)| {
                    let mut v = Ef::ZERO;
                    for (((&e, &a), &w), &s) in eq.iter().zip(&scaled).zip(w).zip(s) {
                        v += e * w + a * s;
                    }
                    v
                })
                .collect();
        }
        let mut weight = vec![Ef::ZERO; table.len()];
        for t in &self.terms {
            weight
                .par_chunks_mut(t.rows.len())
                .zip(&t.cols)
                .for_each(|(out, &c)| {
                    for (w, &r) in out.iter_mut().zip(&*t.rows) {
                        *w += c * r;
                    }
                });
        }
        Ok([table, weight])
    }
}

/// Weights of the caller's functional.
#[derive(Clone, Copy)]
enum Functional<'w> {
    Dense(&'w [Ef]),
    Tensor(&'w [Tensor<'w>]),
}

impl<'a, H: Backend> Committed<'a, H> {
    /// Commit to the logical witness and optional fixed setup. Private mode
    /// independently samples every odd coordinate from the OS.
    ///
    /// # Errors
    /// Rejects invalid dimensions, entropy failures or tree construction errors.
    pub fn new(params: WhirParams<'a>, witness: &[Fp], setup: Option<&[Fp]>) -> Result<Self> {
        params.validate_suite(H::ALGEBRAIC)?;
        if witness.len() != 1 << params.log_degree
            || setup.is_some() != (params.batch_size == 2)
            || setup.is_some_and(|s| s.len() != witness.len())
        {
            return Err(Error::Params);
        }
        let table = if params.zk() {
            let mut expanded = Vec::with_capacity(2 * witness.len());
            let mut factor = Fp::ONE;
            for &v in witness {
                let mask = sample_zk_mask().map_err(|_| Error::Entropy)?;
                expanded.extend([v + factor * mask, mask]);
                factor *= Fp::PRIMITIVE_ROOT;
            }
            expanded
        } else {
            witness.to_vec()
        };
        // For algebraic commitments, each quaternary parent folds four columns at once
        // without changing the expansion across rounds.
        let storage = if H::ALGEBRAIC
            && params.log_inv_rate >= 2
            && !(params.log_degree == 22 && params.log_inv_rate == 4)
        {
            Storage::Pruned4
        } else if !H::ALGEBRAIC
            && params.batch_size == 1
            && params.domain(0) >= 24
            && params.log_inv_rate >= 2
        {
            Storage::Pruned
        } else {
            Storage::Full
        };
        let witness = Oracle::new(params, 0, 0, table, storage)?;
        let setup_storage = if H::ALGEBRAIC
            && params.log_inv_rate >= 2
            && !(params.log_degree == 22 && params.log_inv_rate == 4)
        {
            Storage::Pruned4
        } else {
            Storage::Full
        };
        let setup = setup
            .map(|s| {
                let table = if params.zk() {
                    s.iter().flat_map(|&v| [v, Fp::ZERO]).collect()
                } else {
                    s.to_vec()
                };
                Oracle::new(params, 0, SETUP, table, setup_storage)
            })
            .transpose()?;
        Ok(Self {
            params,
            witness,
            setup,
        })
    }

    /// Commit only the first (`setup`) base table of a two-round `NonZk` dual commitment.
    ///
    /// # Errors
    /// Rejects non-dual or private parameters, mismatched lengths, or tree construction errors.
    pub fn commit_setup(params: WhirParams<'a>, setup: &'a [Fp]) -> Result<StagedSetup<'a, H>> {
        params.validate_suite(H::ALGEBRAIC)?;
        if params.batch_size != 2 || params.zk() || setup.len() != 1 << params.log_degree {
            return Err(Error::Params);
        }
        let storage = if H::ALGEBRAIC
            && params.log_inv_rate >= 2
            && !(params.log_degree == 22 && params.log_inv_rate == 4)
        {
            Storage::Pruned4
        } else {
            Storage::Full
        };
        let oracle = Oracle::new(params, 0, SETUP, setup, storage)?;
        Ok(StagedSetup {
            params,
            setup: oracle,
        })
    }
    /// Backend handles in coefficient order (setup then witness). These
    /// borrow the exact commitments used by this opening, even when setup
    /// came from a shared registration.
    #[must_use]
    pub fn residents(&self) -> [Option<&dyn Resident>; 2] {
        [self.setup.as_ref(), Some(&self.witness)].map(|o| match &o?.tree {
            Backing::Resident(_, h) => Some(h.as_ref()),
            Backing::Host(_) => None,
        })
    }

    /// Public witness and setup roots, respectively.
    #[must_use]
    pub fn roots(&self) -> (H::Digest, H::Digest) {
        (
            self.witness.root(),
            self.setup
                .as_ref()
                .map_or_else(Default::default, Oracle::root),
        )
    }
    /// Extract the setup frontier for deployment or replay.
    ///
    /// # Errors
    /// Fails if the requested level cannot be copied.
    pub fn frontier(&self) -> Result<Option<Vec<H::Digest>>> {
        if self.params.frontier_depth == 0 {
            return Ok(None);
        }
        let Backing::Host(tree) = &self.setup.as_ref().ok_or(Error::Params)?.tree else {
            return Err(Error::Params);
        };
        Ok(Some(H::get_frontier(tree)?))
    }
    /// Prove the evaluation batch and check private response rank before release.
    ///
    /// # Errors
    /// Rejects inconsistent claims, failed openings or deficient mask rank.
    pub fn prove(self, context: H::Digest, claims: &[Claim]) -> Result<Proof> {
        self.prove_batch(context, claims, None)
    }

    fn combined_table(&self, alpha: Ef) -> Vec<Ef> {
        let mut table: Vec<_> = self
            .witness
            .table
            .iter()
            .copied()
            .map(Ef::from_base)
            .collect();
        if let Some(setup) = &self.setup {
            for (v, &fixed) in table.iter_mut().zip(setup.table.iter()) {
                *v += alpha * fixed;
            }
        }
        table
    }

    fn setup_inner(&self, linear: Option<LinearClaim>) -> Result<Option<Ef>> {
        let (Some(l), Some(setup)) = (linear, &self.setup) else {
            return Ok(None);
        };
        let stride = 1 << usize::from(self.params.zk());
        let end = l.offset.checked_add(l.weights.len()).ok_or(Error::Claim)?;
        if end > 1 << self.params.log_degree {
            return Err(Error::Claim);
        }
        Ok(Some(
            setup.table[stride * l.offset..stride * end]
                .iter()
                .step_by(stride)
                .zip(l.weights)
                .map(|(&x, &w)| w * x)
                .sum(),
        ))
    }

    /// Open point claims and an optional logical witness slice in one proof.
    ///
    /// # Errors
    /// Rejects invalid claims, failed openings or deficient private rank.
    pub fn prove_batch(
        self,
        context: H::Digest,
        claims: &[Claim],
        linear: Option<LinearClaim>,
    ) -> Result<Proof> {
        self.open_batch(context, claims, linear, None).map(|x| x.0)
    }

    /// Open a context-derived full linear functional and the constant in slot zero.
    /// The verifier must independently derive the functional from the context.
    /// # Errors
    /// Rejects mismatched dimensions, false relations and private or dual profiles.
    pub fn prove_direct(self, context: H::Digest, weights: &[Ef], value: Ef) -> Result<Proof> {
        self.prove_direct_prefix(context, weights, Ef::ONE, value, None)
    }

    /// Encode only a verifier-fixed prefix of the terminal polynomial.
    /// Absorb the full coefficient vector, including the omitted zeros.
    /// `first` is the verifier-known value of slot zero.
    /// # Errors
    /// Rejects nonzero omitted coefficients, bad lengths and invalid direct claims.
    pub fn prove_direct_prefix(
        self,
        context: H::Digest,
        weights: &[Ef],
        first: Ef,
        value: Ef,
        prefix: Option<usize>,
    ) -> Result<Proof> {
        let point = [Ef::ZERO; super::MAX_N];
        if weights.len() != self.witness.table.len() {
            return Err(Error::Claim);
        }
        let claims = [Claim {
            point: &point[..self.params.log_degree as usize],
            value: first,
            setup: Ef::ZERO,
        }];
        self.open_batch(
            context,
            &claims,
            None,
            Some((Functional::Dense(weights), value, Ef::ZERO, prefix)),
        )
        .map(|x| x.0)
    }

    /// Open a shared context-derived linear functional simultaneously on both committed
    /// base tables (`witness` and `setup`, `batch_size == 2`, `NonZk`) in one WHIR proof.
    /// The functional is a sum of products over the row and column bits, with at least as
    /// many row bits as the first round folds. The prover never expands it.
    ///
    /// # Errors
    /// Rejects non-dual/private parameters, mismatched lengths, or false inner-product claims.
    pub fn prove_direct_dual(
        self,
        context: H::Digest,
        terms: &[Tensor],
        first_witness: Ef,
        first_setup: Ef,
        value_witness: Ef,
        value_setup: Ef,
    ) -> Result<Proof> {
        self.prove_direct_dual_state(
            context,
            terms,
            first_witness,
            first_setup,
            value_witness,
            value_setup,
        )
        .map(|x| x.0)
    }

    /// As [`Self::prove_direct_dual`], returning the final transcript state
    /// for the next prover without replaying the opening.
    ///
    /// # Errors
    /// Rejects mismatched dimensions or false claims.
    pub fn prove_direct_dual_state(
        self,
        context: H::Digest,
        terms: &[Tensor],
        first_witness: Ef,
        first_setup: Ef,
        value_witness: Ef,
        value_setup: Ef,
    ) -> Result<(Proof, H::Digest)> {
        let point = [Ef::ZERO; super::MAX_N];
        let size = 1usize << self.params.log_degree;
        let fits = |t: &Tensor| {
            t.rows.len().is_power_of_two()
                && t.rows.len() >= 1 << self.params.k(0)
                && t.rows.len() == terms[0].rows.len()
                && t.rows.len().saturating_mul(t.cols.len()) <= size
        };
        if self.params.batch_size != 2 || terms.is_empty() || !terms.iter().all(fits) {
            return Err(Error::Claim);
        }
        let claims = [Claim {
            point: &point[..self.params.log_degree as usize],
            value: first_witness,
            setup: first_setup,
        }];
        self.open_batch(
            context,
            &claims,
            None,
            Some((Functional::Tensor(terms), value_witness, value_setup, None)),
        )
    }
    #[expect(
        clippy::too_many_lines,
        reason = "keep transcript state transitions in wire order"
    )]
    fn open_batch(
        mut self,
        context: H::Digest,
        claims: &[Claim],
        linear: Option<LinearClaim>,
        direct: Option<(Functional, Ef, Ef, Option<usize>)>,
    ) -> Result<(Proof, H::Digest)> {
        let p = self.params;
        let device_only = self.witness.table.is_empty()
            || self.setup.as_ref().is_some_and(|s| s.table.is_empty());
        if device_only && !matches!(direct, Some((Functional::Tensor(_), ..))) {
            return Err(Error::Params);
        }
        let (witness_root, setup_root) = self.roots();
        let statement = Statement {
            context,
            setup_root,
            witness_root,
            claims,
            linear,
        };
        let fixed = self.setup_inner(linear)?;
        let mut st =
            super::initialize::<H>(p, statement, fixed, direct.map(|(_, vw, vs, _)| (vw, vs)))?;
        let storage = self.witness.storage;
        let (mut table, mut weight) = (Vec::new(), Vec::new());
        let mut lazy = None;
        let mut projected = None;
        let mut continuation: Option<Box<dyn Dense>> = None;
        if let Some((Functional::Tensor(terms), ..)) = direct {
            let setup = self.setup.as_ref().ok_or(Error::Params)?;
            let rows = terms[0].rows.len();
            // The point claim is the coefficient in slot zero. Its other row
            // weights are zero and materialized only for the host.
            let mut all = vec![Tensor {
                rows: vec![Ef::ONE].into(),
                cols: vec![Ef::ONE],
            }];
            all.extend(terms.iter().map(|t| Tensor {
                rows: Cow::Borrowed(&*t.rows),
                cols: t.cols.iter().map(|&c| st.beta * c).collect(),
            }));
            // Staged commitments borrow their tables, so this copies none.
            let tables = [self.witness.table.clone(), setup.table.clone()];
            let timer = starkryoshka_transcript::phase("whir_lazy");
            projected = Block::project(self.residents(), st.alpha, rows, &all, st.claim)?;
            let state = if projected.is_some() {
                Lazy {
                    tables,
                    alpha: st.alpha,
                    rows,
                    terms: all,
                    sums: Vec::new(),
                    coins: Vec::new(),
                }
            } else {
                if device_only {
                    return Err(Error::Relation);
                }
                all[0].rows.to_mut().resize(rows, Ef::ZERO);
                let state = Lazy::new(tables, st.alpha, all);
                if state.claim() != st.claim {
                    return Err(Error::Claim);
                }
                state
            };
            drop(timer);
            lazy = Some(state);
        } else {
            table = self.combined_table(st.alpha);
            weight = weights(p, statement, st.beta);
            if let Some((Functional::Dense(w), ..)) = direct {
                for (dst, &v) in weight.iter_mut().zip(w) {
                    *dst += st.beta * v;
                }
            }
            let inner = table.par_iter().zip(&weight).map(|(&x, &y)| x * y);
            if inner.reduce(|| Ef::ZERO, |x, y| x + y) != st.claim {
                return Err(Error::Claim);
            }
        }
        let mut first = Some(self.witness);
        let mut oracle: Option<Oracle<'static, H, Ef>> = None;
        let mut out = Proof(Vec::new());
        if let Some(value) = fixed {
            out.field(value);
        }
        let mut used = 0;
        let mut rank = p.zk().then(|| Rank::new(p, &weight, linear));
        for i in 0..p.rounds() {
            let last = i + 1 == p.rounds();
            let before = rank.as_ref().map(Rank::snapshot);
            let mut coins = [Ef::ZERO; super::MAX_BLOCK.ilog2() as usize];
            let coins = &mut coins[..p.k(i) as usize];
            // A private rank certificate reads individual weights every fold.
            let resuming = continuation.is_some();
            let mut block = if let Some(session) = continuation.take() {
                Some(Block(vec![session]))
            } else if projected.is_some() {
                projected.take()
            } else if rank.is_none() {
                Block::start(lazy.as_ref(), &table, &weight, coins.len())?
            } else {
                None
            };
            let timer = starkryoshka_transcript::phase("whir_rounds");
            for slot in &mut *coins {
                let msg = if let Some(device) = &mut block {
                    device.messages()?
                } else {
                    lazy.as_ref()
                        .map_or_else(|| messages(&table, &weight), Lazy::messages)
                };
                for value in msg {
                    out.field(value);
                }
                let coin = sumcheck(&mut st.t, used, msg, &mut st.claim, p.zk())?;
                *slot = coin;
                used += 1;
                if let Some(check) = &mut rank {
                    check.fold(&weight, coin)?;
                }
                if let Some(device) = &mut block {
                    for session in &mut device.0 {
                        session.fold(coin)?;
                    }
                } else if let Some(state) = &mut lazy {
                    state.fold(coin);
                } else {
                    fold(&mut table, coin);
                    fold(&mut weight, coin);
                }
            }
            drop(timer);
            let domain = (!last && H::ALGEBRAIC && p.k(i + 1) == 4 && p.frontier_depth == 0)
                .then(|| p.domain(i + 1));
            let mut folded = None;
            if let Some(device) = block {
                if lazy.is_none()
                    && let Some(log) = domain
                {
                    let _timer = starkryoshka_transcript::phase("whir_commit");
                    folded = device.0[0].commit(log)?;
                }
                if resuming && folded.is_some() {
                    continuation = device.0.into_iter().next();
                } else {
                    if resuming {
                        let n = 1usize << (p.n() - used);
                        table.resize(n << coins.len(), Ef::ZERO);
                        weight.resize(table.len(), Ef::ZERO);
                    }
                    device.read(lazy.as_mut(), &mut table, &mut weight, coins)?;
                }
            }
            if let Some(state) = lazy.take() {
                let timer = starkryoshka_transcript::phase("whir_finish");
                let pair = match (
                    domain,
                    &first.as_ref().ok_or(Error::Params)?.tree,
                    self.setup.as_ref().map(|o| &o.tree),
                ) {
                    (Some(log), Backing::Resident(_, w), Some(Backing::Resident(_, s))) => {
                        Some((w.as_ref(), s.as_ref(), log))
                    }
                    _ => None,
                };
                [table, weight] = state.finish(pair, &mut folded, &mut continuation)?;
                drop(timer);
            }
            let mut constraints = Vec::new();
            let mut next = None;
            if last {
                let len = direct.and_then(|d| d.3).unwrap_or(table.len());
                if len == 0 || len > table.len() || table[len..].iter().any(|&v| v != Ef::ZERO) {
                    return Err(Error::Claim);
                }
                for &value in &table[..len] {
                    out.field(value);
                }
                st.t.absorb_fields(b"closing", round(i), &table)?;
                if let Some(check) = &mut rank {
                    check.terminal(table.len());
                }
            } else {
                // Borrow while building the next tree. Defer the copy
                // needed for the next opening until both previous trees
                // have been released (96 MiB of overlap at n26).
                let timer = starkryoshka_transcript::phase("whir_commit");
                let committed = if let Some(handle) = folded {
                    Oracle::<H, Ef> {
                        table: Cow::Borrowed(&table),
                        storage,
                        tree: Backing::Resident(H::stage_digest(handle.root())?, handle),
                    }
                } else {
                    Oracle::<H, Ef>::new(p, i + 1, tree_id(i + 1), table.as_slice(), storage)?
                };
                drop(timer);
                let digest = committed.root();
                H::write_root(&mut out, digest);
                st.t.absorb_digest(b"root", round(i + 1), &digest)?;
                next = Some(committed.tree);
                let point = ood(&mut st.t, round(i + 1), p.n() - used, p.domain(i + 1))?;
                let timer = starkryoshka_transcript::phase("whir_ood");
                let answer = if let Some(session) = &mut continuation {
                    session.evaluate(point)?
                } else {
                    parallel_horner(&table, point)
                };
                drop(timer);
                if let Some(check) = &mut rank {
                    check.ood(point);
                }
                constraints.push((point, answer));
                out.field(answer);
                st.t.absorb_field(b"answer", round(i + 1), answer)?;
            }
            let mut timer = starkryoshka_transcript::phase("whir_grind");
            let nonce = st.t.grind(round(i), p.grinding_bits_queries[i].into())?;
            timer.next("whir_open");
            out.0.extend(nonce.to_be_bytes());
            let queries = Queries::sample(&mut st.t, p, i)?;
            let start = out.0.len();
            if i == 0 {
                first
                    .take()
                    .ok_or(Error::Params)?
                    .open(p, i, queries.indices(), 0, &mut out)?;
            } else {
                oracle
                    .take()
                    .ok_or(Error::Params)?
                    .open(p, i, queries.indices(), 0, &mut out)?;
            }
            let fixed_start = out.0.len();
            if i == 0
                && let Some(setup) = self.setup.take()
            {
                setup.open(p, i, queries.indices(), p.frontier_depth.into(), &mut out)?;
            }
            drop(timer);
            if let (Some(check), Some(snapshot)) = (&mut rank, before) {
                for &index in queries.indices() {
                    check.coset(&snapshot, base_point(p, i, index)?, 1 << p.k(i), last);
                }
            }
            if let Some(tree) = next {
                oracle = Some(Oracle {
                    table: if matches!(tree, Backing::Resident(..)) {
                        Cow::Borrowed(&[])
                    } else {
                        Cow::Owned(table.clone())
                    },
                    tree,
                    storage,
                });
            } else if !H::ALGEBRAIC {
                continue;
            }
            let shifts = if H::ALGEBRAIC && ACCELERATOR.get().is_some() {
                // The emitted rows are the exact evaluations needed for the
                // shift constraints, including repeated draws and dual tables.
                let coset = Coset::new(p, i)?;
                let bytes = (1 << p.k(i)) * if i == 0 { 8 } else { 24 };
                (0..queries.count)
                    .map(|j| {
                        let pos = queries.position(j)? * bytes;
                        let row = |at: usize| &out.0[at + pos..at + pos + bytes];
                        let setup = (i == 0 && p.batch_size == 2).then(|| row(fixed_start));
                        let (x, inv) = coset.pair(queries.draws[j], p.height(i));
                        let value = coset.read_fold(row(start), setup, st.alpha, inv, coins)?;
                        Ok((Ef::from_base(x.pow_u64(1 << p.k(i))), value))
                    })
                    .collect::<Result<Vec<_>>>()?
            } else {
                queries.draws[..queries.count]
                    .par_iter()
                    .map(|&index| {
                        let x = base_point(p, i, index)?.pow_u64(1 << p.k(i));
                        let value = table.iter().rev().fold(Ef::ZERO, |v, &c| v * x + c);
                        Ok((Ef::from_base(x), value))
                    })
                    .collect::<Result<Vec<_>>>()?
            };
            let answers: Vec<Ef> = shifts.iter().map(|s| s.1).collect();
            constraints.extend(shifts);
            st.t.absorb_fields(b"shift", round(i), &answers)?;
            let gamma = st.t.challenge_field(b"gamma", round(i))?;
            let timer = starkryoshka_transcript::phase("whir_combine");
            combine(
                &mut st.claim,
                &mut weight,
                gamma,
                constraints,
                continuation.as_deref_mut(),
            )?;
            // Return small pairs before the next block would underfill a reduction.
            let len = 1usize << (p.n() - used);
            if !last
                && len <= 4096
                && let Some(session) = continuation.take()
            {
                table.resize(len, Ef::ZERO);
                weight.resize(len, Ef::ZERO);
                session.read(Some(&mut table), &mut weight)?;
            }
            drop(timer);
            if last {
                // Only public data remain. Reduce the final evaluations and
                // the residual inner product together, with no new oracle.
                finish(&mut st, &mut out, used, &mut table, &mut weight)?;
            }
        }
        if let Some(check) = rank {
            check.verify()?;
        }
        Ok((out, st.t.state()))
    }
}

// Each chunk is in increasing degree order. Reduce chunk values in
// reverse order at x^SERIAL, including the final short chunk.
fn parallel_horner(table: &[Ef], x: Ef) -> Ef {
    if table.len() <= SERIAL {
        return horner(table, x);
    }
    let chunks: Vec<_> = table.par_chunks(SERIAL).map(|v| horner(v, x)).collect();
    horner(&chunks, x.pow(SERIAL as u64))
}

fn combine(
    claim: &mut Ef,
    weight: &mut [Ef],
    gamma: Ef,
    constraints: Vec<(Ef, Ef)>,
    session: Option<&mut (dyn Dense + 'static)>,
) -> Result<()> {
    let mut power = Ef::ONE;
    let mut terms = Vec::with_capacity(constraints.len());
    for (point, value) in constraints {
        power *= gamma;
        *claim += power * value;
        terms.push((point, power));
    }
    if let Some(session) = session {
        return session.combine(&terms);
    }
    weight
        .par_chunks_mut(SERIAL)
        .enumerate()
        .for_each(|(part, weight)| {
            for &(point, power) in &terms {
                let mut scale = power * point.pow((part * SERIAL) as u64);
                if let [x, Fp::ZERO, Fp::ZERO] = point.0 {
                    for w in &mut *weight {
                        *w += scale;
                        scale *= x;
                    }
                } else {
                    for w in &mut *weight {
                        *w += scale;
                        scale *= point;
                    }
                }
            }
        });
    Ok(())
}

fn finish<H: Backend>(
    st: &mut super::Start<H>,
    out: &mut Proof,
    mut used: u32,
    table: &mut Vec<Ef>,
    weight: &mut Vec<Ef>,
) -> Result<()> {
    while table.len() > 1 {
        let msg = messages(table, weight);
        for v in msg {
            out.field(v);
        }
        let x = sumcheck(&mut st.t, used, msg, &mut st.claim, false)?;
        fold(table, x);
        fold(weight, x);
        used += 1;
    }
    if table[0] * weight[0] != st.claim {
        return Err(Error::Relation);
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn streaming_matches_dense_ntt() -> Result<()> {
    use starkryoshka_transcript::Keccak256Hasher as K;
    let params = WhirParams {
        log_degree: 12,
        log_inv_rate: 2,
        folding_factors: &[4, 5],
        domain_shrink: &[1, 1],
        num_queries: &[18, 15],
        grinding_bits_queries: &[4, 3],
        num_ood_samples: &[1],
        batch_size: 1,
        constraint_degree: 3,
        hash_size_bits: 256,
        wrap_mode: super::WrapMode::NonZk,
        frontier_depth: 0,
        min_zk_blinding_dof: 0,
    };
    let table: Vec<_> = (1..=4096).map(Fp::from_u64).collect();
    let point = [Ef::from_u64(7); 12];
    let claims = [Claim {
        point: &point,
        value: evaluate(&table, &point)?,
        setup: Ef::ZERO,
    }];
    let run = |storage| -> Result<_> {
        let witness = Oracle::<K, Fp>::new(params, 0, 0, table.clone(), storage)?;
        let mut siblings = Proof(Vec::new());
        witness.open(
            params,
            0,
            &[0, 1, 2, 3, 4, 6, 30, 31, 1023],
            0,
            &mut siblings,
        )?;
        let oracle = Committed {
            params,
            witness,
            setup: None,
        };
        Ok((
            oracle.roots(),
            siblings.encode(),
            oracle.prove([9; 32], &claims)?.encode(),
        ))
    };
    let reference = run(Storage::Dense)?;
    assert_eq!(reference, run(Storage::Full)?);
    assert_eq!(reference, run(Storage::Pruned)?);
    let ids = [0, 5, 27, 31, 37, 100, 1023];
    for (index, actual) in ids.into_iter().zip(rows_at(&table, params, 0, &ids)?) {
        let mut expected = [Fp::ZERO; 16];
        row_at(&table, params, 0, index, &mut expected)?;
        assert_eq!(actual, expected);
    }
    let x = base_point(params, 0, 37)?;
    let step = root(4)?;
    let mut row = [Fp::ZERO; 16];
    row_at(&table, params, 0, 37, &mut row)?;
    for (j, y) in row.into_iter().enumerate() {
        let x = x * step.pow(j as u64);
        assert_eq!(y, table.iter().rev().fold(Fp::ZERO, |a, &v| a * x + v));
    }
    Ok(())
}

#[cfg(test)]
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "end-to-end dual-tree roundtrip and tamper test"
)]
fn stage_a_dual_tree_direct_roundtrip_and_tamper() -> Result<()> {
    use super::{StageA, WhirVerifier};
    let params = WhirParams {
        log_degree: 12,
        log_inv_rate: 4,
        folding_factors: &[4, 4],
        domain_shrink: &[2, 1],
        num_queries: &[6, 4],
        grinding_bits_queries: &[4, 4],
        num_ood_samples: &[1],
        batch_size: 2,
        constraint_degree: 3,
        hash_size_bits: 256,
        wrap_mode: super::WrapMode::NonZk,
        frontier_depth: 0,
        min_zk_blinding_dof: 0,
    };
    let n = 1usize << params.log_degree;
    let main_table: Vec<Fp> = (0..n).map(|i| Fp::from_u64((i as u64) * 3 + 7)).collect();
    let aux_table: Vec<Fp> = (0..n).map(|i| Fp::from_u64((i as u64) * 5 + 11)).collect();

    // A zero witness is constant under the NTT. One nonzero coefficient
    // at the very end must disable the repeated-leaf shortcut.
    let mut zero = vec![Fp::ZERO; n];
    for last in [Fp::ZERO, Fp::ONE] {
        zero[n - 1] = last;
        let pair = Committed::<StageA>::commit_setup(params, &main_table)?.attach_stage_a(&zero)?;
        let reference = dense::<StageA, _>(params, 0, &zero)?;
        assert_eq!(pair.roots().0, reference.root());
    }

    // Two-round staged commit: main first, then aux.
    let staged = Committed::<StageA>::commit_setup(params, &main_table)?;
    let root_main = staged.root();
    let dual = staged.attach_witness(&aux_table)?;
    let (root_aux, root_main_check) = dual.roots();
    assert_eq!(root_main, root_main_check);

    // Context-derived shared linear functional: eq(point, .) over all 12 bits.
    let point: Vec<Ef> = (0..12)
        .map(|i| {
            Ef([
                Fp::from_u64(i + 2),
                Fp::from_u64(i + 17),
                Fp::from_u64(i + 31),
            ])
        })
        .collect();
    let eq = |point: &[Ef]| {
        let mut weights = vec![Ef::ONE];
        for &r in point {
            let len = weights.len();
            for j in 0..len {
                let hi = weights[j] * r;
                weights[j] -= hi;
                weights.push(hi);
            }
        }
        weights
    };
    let weights = eq(&point);
    let val_main: Ef = main_table.iter().zip(&weights).map(|(&x, &w)| w * x).sum();
    let val_aux: Ef = aux_table.iter().zip(&weights).map(|(&x, &w)| w * x).sum();
    let first_main = Ef::from_base(main_table[0]);
    let first_aux = Ef::from_base(aux_table[0]);

    let context = [
        Fp::from_u64(1),
        Fp::from_u64(2),
        Fp::from_u64(3),
        Fp::from_u64(4),
    ];
    let tensor = Tensor {
        rows: eq(&point[..7]).into(),
        cols: eq(&point[7..]),
    };
    let proof = dual
        .prove_direct_dual(context, &[tensor], first_aux, first_main, val_aux, val_main)?
        .encode();

    let project = |coins: &[Ef], poly: &[Ef]| -> Result<Ef> {
        let mut inner = Ef::ONE;
        for (&r, &c) in point.iter().zip(coins) {
            inner *= (Ef::ONE - r) * (Ef::ONE - c) + r * c;
        }
        Ok(inner * poly[0])
    };

    let check = |rm, rw, fm, fw, vm, vw, bytes: &[u8]| {
        WhirVerifier::<StageA>::verify_direct_dual(
            params, context, rw, rm, fw, fm, vw, vm, bytes, project,
        )
    };
    check(
        root_main, root_aux, first_main, first_aux, val_main, val_aux, &proof,
    )?;

    let mut bad_rm = root_main;
    bad_rm[0] += Fp::ONE;
    assert!(
        check(
            bad_rm, root_aux, first_main, first_aux, val_main, val_aux, &proof
        )
        .is_err()
    );
    assert!(
        check(
            root_main,
            root_aux,
            first_main,
            first_aux,
            val_main + Ef::ONE,
            val_aux,
            &proof
        )
        .is_err()
    );
    assert!(
        check(
            root_main,
            root_aux,
            first_main,
            first_aux,
            val_main,
            val_aux + Ef::ONE,
            &proof
        )
        .is_err()
    );
    assert!(
        check(
            root_main,
            root_aux,
            first_main + Ef::ONE,
            first_aux,
            val_main,
            val_aux,
            &proof
        )
        .is_err()
    );
    let mut bad_proof = proof;
    let last = bad_proof.len() - 1;
    bad_proof[last] ^= 1;
    assert!(
        check(
            root_main, root_aux, first_main, first_aux, val_main, val_aux, &bad_proof
        )
        .is_err()
    );
    Ok(())
}

#[test]
fn grouped_residues_preserve_row_order_and_roots() -> Result<()> {
    let params = WhirParams {
        log_degree: 18,
        ..super::DUAL_N22
    };
    let table: Vec<_> = (0..1u64 << 18)
        .map(|x| Fp::from_u64(x.wrapping_mul(0x93f2_857a_6bb1_3005)))
        .collect();
    let ids: Vec<_> = (0..128)
        .rev()
        .map(|i| i * 509 % 65536)
        .chain([0, 1, 0, 65535])
        .collect();
    for (&index, row) in ids.iter().zip(rows_at(&table, params, 0, &ids)?) {
        let mut expected = [Fp::ZERO; 16];
        row_at(&table, params, 0, index, &mut expected)?;
        assert_eq!(row, expected);
    }
    let expected = dense::<StageA, Fp>(params, 0, &table)?;
    let full = commit::<StageA, Fp, 1>(params, 0, 0, &table)?;
    let pruned = commit::<StageA, Fp, 4>(params, 0, 0, &table)?;
    assert_eq!(StageA::root(&expected), StageA::root(&full));
    assert_eq!(StageA::root(&expected), StageA::root(&pruned));
    Ok(())
}

/// More work changes no commitment, so a registration serves every amount of
/// it. Each other field of the schedule needs a registration of its own.
#[cfg(test)]
#[test]
fn one_registration_serves_every_amount_of_work() -> Result<()> {
    let params = WhirParams {
        log_degree: 12,
        log_inv_rate: 4,
        folding_factors: &[4, 4],
        domain_shrink: &[2, 1],
        num_queries: &[6, 4],
        grinding_bits_queries: &[4, 4],
        num_ood_samples: &[1],
        ..super::DUAL_N26
    };
    let table = Arc::new((0..1 << 12).map(Fp::from_u64).collect::<Vec<_>>());
    let shared = SharedSetup::new(params, table.clone(), false)?;
    for bits in [&[4, 4], &[7, 5], &[0, 9]] {
        let other = WhirParams {
            grinding_bits_queries: bits,
            ..params
        };
        let staged = shared.staged_for(other)?;
        let fresh = SharedSetup::new(other, table.clone(), false)?;
        assert_eq!(staged.root(), fresh.staged().root());
        assert_eq!((staged.params, shared.params()), (other, params));
    }
    // Each of these is a schedule too, and differs in one other field.
    for other in [
        WhirParams {
            log_degree: 14,
            ..params
        },
        WhirParams {
            log_inv_rate: 6,
            ..params
        },
        WhirParams {
            folding_factors: &[4, 2],
            ..params
        },
        WhirParams {
            domain_shrink: &[2, 2],
            ..params
        },
        WhirParams {
            num_queries: &[7, 4],
            ..params
        },
        WhirParams {
            batch_size: 1,
            ..params
        },
    ] {
        other.validate_suite(true)?;
        assert_eq!(shared.staged_for(other).err(), Some(Error::Params));
    }
    // More work, but no schedule.
    for bits in [&[4][..], &[4, 64]] {
        let other = WhirParams {
            grinding_bits_queries: bits,
            ..params
        };
        assert!(other.validate_suite(true).is_err());
        assert_eq!(shared.staged_for(other).err(), Some(Error::Params));
    }
    Ok(())
}
