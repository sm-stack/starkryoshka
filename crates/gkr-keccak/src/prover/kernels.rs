//! Arithmetic on untracked prover rows. Keep verifier arithmetic and its
//! witness/counter hooks out of these inner loops.
use super::super::{E, shift};
use alloc::vec::Vec;
use core::array::from_fn;
use rayon::prelude::*;
use starkryoshka_leanpcs::K;
use starkryoshka_prover_isa::products;

fn scalar([a, b, c]: [u64; 3]) -> E {
    E::new(a, b, c)
}

#[inline]
pub(crate) fn xor(a: E, b: E) -> E {
    let [x, y, z] = a.limbs();
    let [u, v, w] = b.limbs();
    E::new(x ^ u, y ^ v, z ^ w)
}

#[inline]
fn double(a: E) -> E {
    scalar(
        a.limbs()
            .map(|x| (x << 1) ^ (0x1b & 0u64.wrapping_sub(x >> 63))),
    )
}

// Reduce modulo x^64 + x^4 + x^3 + x + 1, including the four overflow bits.
#[allow(
    clippy::cast_possible_truncation,
    reason = "low half of carry-less product"
)]
fn reduce(p: u128) -> u64 {
    let hi = (p >> 64) as u64;
    let v = hi ^ (hi >> 63) ^ (hi >> 61) ^ (hi >> 60);
    p as u64 ^ v ^ (v << 1) ^ (v << 3) ^ (v << 4)
}

#[inline]
pub(crate) fn mul(a: E, b: E) -> E {
    let extend = |[x, y, z]: [u64; 3]| [x, y, z, x ^ y, x ^ z, y ^ z];
    let Some([p, q, r, s, t, u]) = products(extend(a.limbs()), extend(b.limbs())) else {
        return a * b;
    };
    // Karatsuba followed by Y^3 = Y + 1.
    E::new(reduce(p ^ u ^ q ^ r), reduce(s ^ p ^ u), reduce(t ^ p ^ q))
}

#[inline]
pub(crate) fn base(a: E, b: u64) -> E {
    match b {
        0 => E::ZERO,
        1 => a,
        2 => double(a),
        3 => xor(a, double(a)),
        _ => products(a.limbs(), [b; 3]).map_or_else(|| a * K(b), |p| scalar(p.map(reduce))),
    }
}

pub(crate) fn chi(w: &[E], v: &[E; 27], first: bool) -> E {
    let sum = if first {
        // At X=0,2,3 every interpolated bit is a two-bit polynomial.
        // Compute (1+b)c carrylessly, then collect the three bit planes.
        let bits: [u64; 27] = from_fn(|i| v[i].limbs()[0]);
        let mut planes = [E::ZERO; 3];
        for i in 0..25 {
            let b = 1 ^ bits[shift(i, 1)];
            let c = bits[shift(i, 2)];
            let x = bits[i] ^ ((b & 1) * c) ^ ((b & 2) * c) ^ if i == 0 { bits[26] } else { 0 };
            for (j, acc) in planes.iter_mut().enumerate() {
                let mask = 0u64.wrapping_sub((x >> j) & 1);
                *acc = xor(*acc, scalar(w[i].limbs().map(|v| v & mask)));
            }
        }
        xor(planes[0], double(xor(planes[1], double(planes[2]))))
    } else {
        (0..25).fold(mul(w[0], v[26]), |sum, i| {
            let bc = mul(xor(E::ONE, v[shift(i, 1)]), v[shift(i, 2)]);
            xor(sum, mul(w[i], xor(v[i], bc)))
        })
    };
    mul(sum, v[25])
}

pub(crate) fn kernel(point: &[E]) -> Vec<E> {
    let mut out = alloc::vec![E::ZERO; 1 << point.len()];
    out[0] = E::ONE;
    for (i, &r) in point.iter().enumerate() {
        let (a, b) = out[..2 << i].split_at_mut(1 << i);
        for (v, x) in a.iter_mut().zip(b) {
            *x = mul(*v, r);
            *v = xor(*v, *x);
        }
    }
    out
}

pub(crate) fn dot(a: &[E], b: &[E]) -> E {
    a.iter()
        .zip(b)
        .fold(E::ZERO, |s, (&x, &y)| xor(s, mul(x, y)))
}

pub(crate) fn wiring(v: &[E; 65], mix: &[E; 73], first: bool) -> E {
    let product = |a: E, b: E| {
        if first {
            base(a, b.limbs()[0])
        } else {
            mul(a, b)
        }
    };
    let mut linear = E::ZERO;
    let mut boolean = E::ZERO;
    for i in 0..30 {
        linear = xor(linear, product(v[32 + i], v[i]));
        boolean = xor(boolean, product(product(mix[i], v[i]), xor(v[i], E::ONE)));
    }
    let mux = (0..4).fold(E::ZERO, |a, i| {
        xor(a, product(mix[61 + i], xor(v[i], v[i + 4])))
    });
    xor(linear, mul(v[64], xor(boolean, product(mux, v[25]))))
}

pub(crate) fn sums<const N: usize>(
    rows: &[[E; N]],
    cubic: bool,
    f: impl Fn(&[E; N]) -> E + Sync,
) -> [E; 3] {
    let contribution = |[a, c]: &[[E; N]; 2]| {
        let d: [E; N] = from_fn(|i| xor(a[i], c[i]));
        let b = from_fn(|i| xor(a[i], double(d[i])));
        [
            f(a),
            f(&b),
            if cubic {
                f(&from_fn(|i| xor(b[i], d[i])))
            } else {
                E::ZERO
            },
        ]
    };
    let add = |a: [E; 3], b: [E; 3]| from_fn(|i| xor(a[i], b[i]));
    let pairs = rows.as_chunks::<2>().0;
    if pairs.len() >= 128 {
        pairs
            .par_iter()
            .with_min_len(16)
            .map(contribution)
            .reduce(|| [E::ZERO; 3], add)
    } else {
        pairs.iter().map(contribution).fold([E::ZERO; 3], add)
    }
}

pub(crate) fn fold<const N: usize>(
    rows: &mut Vec<[E; N]>,
    scratch: &mut Vec<[E; N]>,
    r: E,
    first: bool,
) {
    let fold_pair = |[a, b]: &[[E; N]; 2]| {
        from_fn(|i| {
            let d = xor(a[i], b[i]);
            let scaled = if first && let [k, 0, 0] = d.limbs() {
                base(r, k)
            } else {
                mul(r, d)
            };
            xor(a[i], scaled)
        })
    };
    if rows.len() >= 512 {
        rows.as_chunks::<2>()
            .0
            .par_iter()
            .with_min_len(32)
            .map(fold_pair)
            .collect_into_vec(scratch);
        core::mem::swap(rows, scratch);
    } else {
        for k in 0..rows.len() / 2 {
            rows[k] = fold_pair(&rows.as_chunks::<2>().0[k]);
        }
        rows.truncate(rows.len() / 2);
    }
}

#[test]
fn products_match_scalar_field() {
    use rand_chacha::{
        ChaCha12Rng,
        rand_core::{RngCore, SeedableRng},
    };
    let mut rng = ChaCha12Rng::from_seed([13; 32]);
    let mut sample = || E::new(rng.next_u64(), rng.next_u64(), rng.next_u64());
    for _ in 0..256 {
        let a = sample();
        let b = sample();
        assert_eq!(xor(a, b), a + b);
        assert_eq!(mul(a, b), a * b);
        assert_eq!(double(a), a * K(2));
        for k in [0, 1, 2, 3, u64::MAX, b.limbs()[0]] {
            assert_eq!(base(a, k), a * K(k));
        }
    }
}
