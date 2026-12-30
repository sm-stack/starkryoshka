// Adapted from leanVM (https://github.com/leanEthereum/leanVM), branch PCS-openings-aggregation, commit 651453c6,
// file crates/flock/src/quotient/domain.rs and leanEthereum/leanPCS 67e63be3. MIT OR Apache-2.0.
//! The Cantor basis of `GF(2^64)`, its subspaces, and the additive transform between a polynomial's novel-basis
//! coefficients and its values on a coset.

use std::ops::{Add, Mul};
use std::sync::OnceLock;

use crate::{E, K};

pub const EXT_BASIS: usize = 36;

/// `S(x) = x^2 + x`.
pub fn s(x: K) -> K {
    x.square() + x
}

pub fn beta_ext() -> &'static [K; EXT_BASIS] {
    static BETA: OnceLock<[K; EXT_BASIS]> = OnceLock::new();
    BETA.get_or_init(|| {
        // `S` is linear over GF(2): reduce its matrix once, keeping what each pivot was made of.
        let mut pivots = [(0u64, 0u64); 64];
        for j in 0..64 {
            let (mut image, mut source) = (s(K(1 << j)).limb(), 1u64 << j);
            while image != 0 {
                let top = 63 - image.leading_zeros() as usize;
                if pivots[top].0 == 0 {
                    pivots[top] = (image, source);
                    break;
                }
                image ^= pivots[top].0;
                source ^= pivots[top].1;
            }
        }
        let solve = |target: K| {
            let (mut image, mut source) = (target.limb(), 0u64);
            while image != 0 {
                let top = 63 - image.leading_zeros() as usize;
                assert!(pivots[top].0 != 0, "outside the image of S");
                image ^= pivots[top].0;
                source ^= pivots[top].1;
            }
            K(source & !1)
        };
        let mut beta = [K::ONE; EXT_BASIS];
        for k in 1..EXT_BASIS {
            beta[k] = solve(beta[k - 1]);
        }
        beta
    })
}

/// `B(i)`: the point of index `i`, the sum of `beta[k]` over its bits.
pub fn point(index: usize) -> K {
    static TABLES: OnceLock<Vec<[K; 256]>> = OnceLock::new();
    let tables = TABLES.get_or_init(|| {
        (0..EXT_BASIS.div_ceil(8))
            .map(|byte| {
                std::array::from_fn(|low| {
                    (0..8)
                        .filter(|bit| (low >> bit) & 1 == 1 && 8 * byte + bit < EXT_BASIS)
                        .fold(K::ZERO, |acc, bit| acc + beta_ext()[8 * byte + bit])
                })
            })
            .collect()
    });
    debug_assert_eq!(index >> EXT_BASIS, 0);
    tables
        .iter()
        .enumerate()
        .fold(K::ZERO, |acc, (byte, table)| acc + table[(index >> (8 * byte)) & 0xff])
}

/// `w_k(x)` for `k < count`: `w_0 = x`, `w_{k+1} = S(w_k)`, in `K` or in `E`.
pub fn chain<T: Copy + Add<Output = T> + Mul<Output = T>>(x: T, count: usize) -> Vec<T> {
    std::iter::successors(Some(x), |&w| Some(w * w + w))
        .take(count)
        .collect()
}

/// What the transform moves: the field, or its extension.
pub trait Module: Copy + Send + Sync + Add<Output = Self> {
    #[must_use]
    fn scale(self, by: K) -> Self;
}

impl Module for K {
    fn scale(self, by: K) -> Self {
        self * by
    }
}

impl Module for E {
    fn scale(self, by: K) -> Self {
        self * by
    }
}

fn forward_layer<M: Module>(lo: &mut [M], hi: &mut [M], lambda: K) {
    for (a, b) in lo.iter_mut().zip(hi) {
        *a = *a + b.scale(lambda);
        *b = *b + *a;
    }
}

fn inverse_layer<M: Module>(lo: &mut [M], hi: &mut [M], lambda: K) {
    for (a, b) in lo.iter_mut().zip(hi) {
        *b = *b + *a;
        *a = *a + b.scale(lambda);
    }
}

/// The layers `layers` (in the order given) of the transform on `data`, block `first` of its layer onwards.
fn layers<M: Module>(data: &mut [M], first: usize, offsets: &[K], order: &[usize], forward: bool) {
    for &k in order {
        let block = 2 << k;
        for (j, chunk) in data.chunks_exact_mut(block).enumerate() {
            // `w_k` is constant on a block's low half.
            let lambda = offsets[k] + point(2 * (first / block + j));
            let (lo, hi) = chunk.split_at_mut(block / 2);
            if forward {
                forward_layer(lo, hi, lambda);
            } else {
                inverse_layer(lo, hi, lambda);
            }
        }
    }
}

pub fn transform<M: Module>(data: &mut [M], offset: K, forward: bool) {
    let h = data.len().ilog2() as usize;
    let offsets = chain(offset, h);
    let mut order: Vec<_> = (0..h).collect();
    if forward {
        order.reverse();
    }
    layers(data, 0, &offsets, &order, forward);
}

pub fn evaluate(coeffs: &[K], first: usize, step: usize, digits: &[E]) -> E {
    let len = 1 << digits.len();
    let at = |i: usize| coeffs[first + step * i];
    let Some((&low, rest)) = digits.split_first() else {
        return E::from(at(0));
    };
    let mut folded: Vec<E> = (0..len / 2).map(|i| E::from(at(2 * i)) + low * at(2 * i + 1)).collect();
    for &digit in rest {
        let half = folded.len() / 2;
        for i in 0..half {
            folded[i] = folded[2 * i] + digit * folded[2 * i + 1];
        }
        folded.truncate(half);
    }
    folded[0]
}
