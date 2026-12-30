//! Shared Poseidon2 and extension-field operations for the machine and outer AIR.
use crate::fixed::Scalar;
use starkryoshka_field::{
    Ef, Fp,
    poseidon2_keys::{DIAG_16, KEYS_16},
};

/// Extension basis element `u`.
pub const U: Ef = Ef([Fp::ZERO, Fp::ONE, Fp::ZERO]);
/// Its square.
pub const U2: Ef = Ef([Fp::ZERO, Fp::ZERO, Fp::ONE]);

/// Recompose three base lanes in the `u` basis.
#[must_use]
pub fn triple<V: Scalar>(v: &[V]) -> V {
    v[0] + V::from(U) * v[1] + V::from(U2) * v[2]
}

/// External Poseidon2 layer.
pub fn external<V: Scalar>(state: &mut [V; 16]) {
    for block in state.as_chunks_mut::<4>().0 {
        let [a, b, c, d] = *block;
        let ab = a + b;
        let cd = c + d;
        let sum = ab + cd;
        *block = [sum + b + ab, sum + b + c + c, sum + d + cd, sum + d + a + a];
    }
    for j in 0..4 {
        let sum = state[j + 4..]
            .iter()
            .step_by(4)
            .fold(state[j], |x, &y| x + y);
        for x in state[j..].iter_mut().step_by(4) {
            *x += sum;
        }
    }
}
/// Internal Poseidon2 layer.
pub fn internal<V: Scalar>(state: &mut [V; 16]) {
    let sum = state.iter().copied().fold(V::from(Ef::ZERO), |a, b| a + b);
    for (x, &d) in state.iter_mut().zip(&DIAG_16) {
        *x = sum + *x * d;
    }
}
/// Seventh power.
#[must_use]
pub fn sbox<V: Scalar>(x: V) -> V {
    let x2 = x * x;
    let x3 = x2 * x;
    x3 * x3 * x
}
/// Key of full round `r` in `0..8` and lane `l`.
#[must_use]
pub fn full_key(r: usize, l: usize) -> Fp {
    KEYS_16[if r < 4 {
        16 * r + l
    } else {
        86 + 16 * (r - 4) + l
    }]
}
/// Key of partial round `j`.
#[must_use]
pub fn partial_key(j: usize) -> Fp {
    KEYS_16[64 + j]
}
/// One full round on post-linear states.
#[must_use]
pub fn full<V: Scalar>(state: &[V], r: usize) -> [V; 16] {
    let mut s: [V; 16] = core::array::from_fn(|l| sbox(state[l] + V::from(full_key(r, l).into())));
    external(&mut s);
    s
}

/// Inverse powers of the primitive `2^k`-th root, for `j < 2^(k-1)`.
#[must_use]
pub fn twiddle(k: usize, j: usize) -> Fp {
    Fp::inv_two_adic_root_of_unity(u32::try_from(k).unwrap_or(u32::MAX))
        .unwrap_or(Fp::ZERO)
        .pow(j as u64)
}
