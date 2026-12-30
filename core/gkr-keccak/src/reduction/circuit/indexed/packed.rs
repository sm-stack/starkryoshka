//! First four address rounds. Each product reads at most eight bits per
//! index word. Up to sixteen consecutive words therefore fit in a u128
//! after projection. Aggregate the equality weights of matching patterns
//! before multiplying their affine factors.
use super::{COLS, Channel, Duplex, E, Factors, GROUPS, Game, Layout, Result, selector, sum};
use crate::prover::kernels::{kernel, mul, xor};
use alloc::vec::Vec;
use core::array::from_fn;
use rayon::prelude::*;
use std::collections::HashMap;

const LOW: usize = 4;

fn interpolate<const SAMPLES: usize>(a: E, b: E) -> [E; SAMPLES] {
    let d = xor(a, b);
    let twice = crate::prover::kernels::double;
    let mut out = [a; SAMPLES];
    let jump = [d, xor(d, twice(d)), xor(d, twice(xor(d, twice(d))))];
    const {
        assert!(SAMPLES == 8 || SAMPLES == 9);
    }
    for i in 1..7 {
        out[i] = xor(
            if i == 1 { b } else { out[i - 1] },
            jump[(i + 1).trailing_zeros() as usize],
        );
    }
    out[7] = xor(a, twice(twice(twice(d))));
    if SAMPLES == 9 {
        out[8] = xor(out[7], d);
    }
    out
}

fn group_range(layout: Layout, j: usize) -> (usize, usize, usize) {
    match j {
        13 => (layout.dst - 2, layout.dst, 21),
        14 => (layout.kind - 2, layout.kind, 22),
        _ => (layout.ranges()[j].0, layout.ranges()[j].1, j),
    }
}

// Reconstruct a folded row in LSB-first order without a scratch table.
fn fold_chunk(words: &[u64], point: &[E], expand: &impl Fn(u64) -> [E; GROUPS]) -> [E; GROUPS] {
    let Some((&r, lower)) = point.split_last() else {
        return expand(words[0]);
    };
    let (a, b) = words.split_at(words.len() / 2);
    let left = fold_chunk(a, lower, expand);
    if a == b {
        return left;
    }
    let right = fold_chunk(b, lower, expand);
    from_fn(|j| {
        let delta = xor(left[j], right[j]);
        if delta == E::ZERO {
            left[j]
        } else {
            xor(left[j], mul(r, delta))
        }
    })
}

impl Factors {
    // Each group reads at most eight bits, so all products on Boolean
    // addresses can be tabulated once per proof.
    pub(super) fn incidence_prefix<const D: usize>(
        &self,
        game: &mut Game<'_, impl Channel, impl Duplex>,
        words: &[u64],
        mut claim: E,
    ) -> Result<(Vec<E>, E, Vec<[E; GROUPS]>)> {
        if words.is_empty() {
            return Ok((Vec::new(), claim, Vec::new()));
        }
        let tables: Vec<_> = (0..15)
            .map(|j| {
                let (start, end, group) = group_range(self.layout, j);
                let shift = self.layout.bit(start);
                let table: Vec<_> = (0..1usize << (end - start))
                    .map(|x| {
                        self.affine[start..end]
                            .iter()
                            .enumerate()
                            .fold(E::ONE, |v, (i, &(a, b))| {
                                mul(v, if x >> i & 1 == 0 { a } else { b })
                            })
                    })
                    .collect();
                (group, shift, table)
            })
            .collect();
        let bytes = self.bytes(E::ONE);
        let expand = |w: u64| {
            let mut row = [E::ZERO; GROUPS];
            for (group, shift, table) in &tables {
                row[*group] = table[((w >> shift & 255) as usize) & (table.len() - 1)];
            }
            if w != 0 {
                let flags = w >> self.layout.kind;
                if self.layout.factored() {
                    row[13 + flags.trailing_zeros() as usize] = E::ONE;
                    row[16 + (flags >> 3).trailing_zeros() as usize] = E::ONE;
                } else {
                    let i = flags.trailing_zeros() as usize;
                    row[13 + selector(i)] = self.coeff[i];
                }
            }
            row[20] = bytes[(w >> self.layout.src & 255) as usize];
            row
        };
        // Stream the first rounds from packed words until the expanded
        // table fits in 2^20 rows, plus half that for folding.
        // Padding has no active selector, but its affine factors still
        // participate in every fold.
        let mut point = Vec::new();
        let mut width = 1;
        loop {
            let values = words
                .par_chunks_exact(2 * width)
                .with_min_len(64)
                .map(|chunk| {
                    if chunk.iter().all(|&word| word == 0) {
                        return [E::ZERO; D];
                    }
                    let (a, b) = chunk.split_at(width);
                    sum::samples(
                        &fold_chunk(a, &point, &expand),
                        &fold_chunk(b, &point, &expand),
                        |v| self.incidence::<sum::Fast>(v),
                    )
                })
                .reduce(|| [E::ZERO; D], |a, b| from_fn(|j| xor(a[j], b[j])));
            let coefficients = sum::coefficients(values, claim);
            point.push(sum::advance(game, &mut claim, coefficients)?);
            width *= 2;
            if words.len() / width <= 1 << 20 {
                break;
            }
        }
        let rows = words
            .par_chunks_exact(width)
            .with_min_len(64)
            .map(|chunk| fold_chunk(chunk, &point, &expand))
            .collect();
        Ok((point, claim, rows))
    }
    fn bytes(&self, scale: E) -> [E; 256] {
        from_fn(|i| {
            let value = (0..8)
                .filter(|j| i >> j & 1 != 0)
                .fold(E::ZERO, |x, j| xor(x, self.byte[j]));
            mul(value, scale)
        })
    }
    // Apply the linear selectors and byte functional before folding.
    fn linear_terms(&self, words: &[u64], scales: &[E; GROUPS]) -> Vec<E> {
        let flags: [E; 12] = from_fn(|i| mul(self.coeff[i], scales[13 + selector(i)]));
        let bytes = self.bytes(scales[20]);
        words
            .par_iter()
            .map(|&w| {
                if w == 0 {
                    E::ZERO
                } else {
                    let bits = w >> self.layout.kind;
                    let i = bits.trailing_zeros() as usize;
                    let value = if self.layout.factored() {
                        xor(
                            scales[13 + i],
                            scales[16 + (bits >> 3).trailing_zeros() as usize],
                        )
                    } else {
                        flags[i]
                    };
                    xor(value, bytes[(w >> self.layout.src & 255) as usize])
                }
            })
            .collect()
    }

    fn grouped<const SAMPLES: usize>(
        &self,
        words: &[u64],
        low: &[E],
        high: &[E],
        start: usize,
        end: usize,
    ) -> [E; SAMPLES] {
        let shift = self.layout.bit(start);
        let mask = (1 << (end - start)) - 1;
        let mut groups = HashMap::<u128, E>::new();
        for (chunk, &weight) in words.chunks_exact(2 * low.len()).zip(high) {
            let key = chunk.iter().rev().fold(0u128, |acc, &word| {
                (acc << 8) | u128::from((word >> shift) & mask)
            });
            let e = groups.entry(key).or_default();
            *e = xor(*e, weight);
        }
        let mut sums = [E::ZERO; SAMPLES];
        for (key, weight) in groups {
            let mut term = [weight; SAMPLES];
            for (j, &(a, b)) in self.affine[start..end].iter().enumerate() {
                let eval = |offset| {
                    low.iter().enumerate().fold(E::ZERO, |v, (i, &e)| {
                        if key >> (8 * (offset + i) + j) & 1 == 0 {
                            v
                        } else {
                            xor(v, e)
                        }
                    })
                };
                let at = |offset| xor(a, mul(xor(a, b), eval(offset)));
                for (v, t) in term
                    .iter_mut()
                    .zip(interpolate::<SAMPLES>(at(0), at(low.len())))
                {
                    *v = mul(*v, t);
                }
            }
            for (x, v) in sums.iter_mut().zip(term) {
                *x = xor(*x, v);
            }
        }
        sums
    }

    pub(super) fn prefix<const SAMPLES: usize>(
        &self,
        game: &mut Game<'_, impl Channel, impl Duplex>,
        words: &[u64],
        r: &[E],
        scales: &[E; GROUPS],
        mut claim: E,
    ) -> Result<(Vec<E>, E, Vec<[E; COLS]>)> {
        if words.is_empty() {
            return Ok((Vec::new(), claim, Vec::new()));
        }
        let linear = self.linear_terms(words, scales);
        let mut point = Vec::with_capacity(LOW);
        let mut prefix = E::ONE;
        for i in 0..LOW {
            let low = kernel(&point);
            let high = kernel(&r[i + 1..]);
            let mut values = (0..15usize)
                .into_par_iter()
                .map(|j| {
                    let (start, end, group) = group_range(self.layout, j);
                    self.grouped::<SAMPLES>(words, &low, &high, start, end)
                        .map(|v| mul(v, scales[group]))
                })
                .reduce(|| [E::ZERO; SAMPLES], |a, b| from_fn(|j| xor(a[j], b[j])));
            let [left, right] = linear
                .par_chunks_exact(2 * low.len())
                .zip(&high)
                .map(|(chunk, &weight)| {
                    from_fn(|j| {
                        mul(
                            weight,
                            low.iter()
                                .zip(&chunk[j * low.len()..])
                                .fold(E::ZERO, |v, (&e, &a)| xor(v, mul(e, a))),
                        )
                    })
                })
                .reduce(|| [E::ZERO; 2], |a, b| from_fn(|j| xor(a[j], b[j])));
            let selector = interpolate::<SAMPLES>(xor(E::ONE, r[i]), r[i]);
            let add = interpolate::<SAMPLES>(left, right);
            for j in 0..SAMPLES {
                values[j] = mul(mul(prefix, selector[j]), xor(values[j], add[j]));
            }
            let v = sum::coefficients(values, claim);
            let x = sum::advance(game, &mut claim, v)?;
            point.push(x);
            prefix = mul(prefix, xor(xor(E::ONE, r[i]), x));
        }
        drop(linear);
        let low = kernel(&point);
        let rows = words
            .par_chunks_exact(low.len())
            .zip(kernel(&r[LOW..]))
            .map(|(chunk, e)| {
                let mut bits = [E::ZERO; 64];
                for (&word, &weight) in chunk.iter().zip(&low) {
                    let mut w = word;
                    while w != 0 {
                        let i = w.trailing_zeros() as usize;
                        bits[i] = xor(bits[i], weight);
                        w &= w - 1;
                    }
                }
                self.terminal(&bits, mul(prefix, e))
            })
            .collect();
        Ok((point, claim, rows))
    }
}

#[test]
fn streamed_rows_match_dense_evaluation() {
    let point = [E::new(5, 2, 1), E::new(7, 1, 0), E::new(1, 4, 6)];
    let words = [7, 3, 7, 3, 1, 0, 0, 0];
    let expand = |w| from_fn(|i| E::new(w, w * w, i as u64 + 1));
    let weights = kernel(&point);
    let dense = from_fn(|i| {
        words
            .iter()
            .zip(&weights)
            .map(|(&w, &e)| expand(w)[i] * e)
            .sum::<E>()
    });
    assert_eq!(fold_chunk(&words, &point, &expand), dense);
}
