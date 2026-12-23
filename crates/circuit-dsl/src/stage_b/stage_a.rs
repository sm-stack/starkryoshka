//! Stage A identities evaluated directly from public challenges.
#![allow(
    clippy::many_single_char_names,
    clippy::needless_range_loop,
    reason = "protocol notation indexes lanes and coordinates"
)]
use super::{Publics, layout::Shape};
use crate::{BLOCK, MASK, WIRES};
use starkryoshka_field::{Ef, Fp};
use starkryoshka_whir::{Claim, LinearClaim, WhirParams};

/// Mask slots of one private degree-eight, twelve-variable reduction.
pub const MASK_SLOTS: usize = 13 * 32;

fn eq(a: &[Ef], b: &[Ef]) -> Ef {
    a.iter()
        .zip(b)
        .map(|(&x, &y)| x * y + (Ef::ONE - x) * (Ef::ONE - y))
        .product()
}

/// Expected terminal of the Stage A zerocheck: `eq(row, z) * gates(values)`.
#[must_use]
pub fn zerocheck(p: &Publics) -> Ef {
    let mut gates = Ef::ZERO;
    let mut power = Ef::ONE;
    for g in 0..4 {
        let x = p.values[2 * g];
        let x3 = x.square() * x;
        gates += power * (x3.square() * x - p.values[2 * g + 1]);
        power *= p.gate;
    }
    eq(&p.row, &p.z) * gates
}

/// Private mask functional of the zerocheck, before the `u` expansion.
fn mask(p: &Publics, out: &mut [Ef; MASK_SLOTS]) {
    let half = Ef::from_u64(1 << 11);
    let b = p.eta;
    let mut put = |slot: usize, w: Ef| {
        let mut w = w;
        for dst in &mut out[slot..slot + 3] {
            *dst = w;
            let [x, y, z] = w.0;
            w = Ef([z, x + z, y]);
        }
    };
    put(12 * 32, half.double() + b);
    for (j, &x) in p.z.iter().enumerate() {
        let mut v = b;
        for t in 0..8 {
            v *= x;
            put(32 * j + 4 * t, half + v);
        }
    }
}

/// Public part of the wiring value and the coefficient of the terminal value
/// `v` in the Stage A WHIR identity.
#[must_use]
#[expect(clippy::large_stack_arrays, reason = "fixed Stage A functional")]
pub fn whir(params: WhirParams, shape: &Shape, words: &[Fp; 8], p: &Publics) -> (Ef, Ef) {
    let mut weights = [Ef::ZERO; BLOCK + WIRES];
    let input = core::array::from_fn(|i| words[i]);
    let output = core::array::from_fn(|i| words[4 + i]);
    let mut wires = [Ef::ZERO; WIRES];
    let [constants, public] = crate::wiring(input, output, p.wire, &mut wires);
    weights[BLOCK..].copy_from_slice(&wires);
    if shape.zk {
        let mut m = [Ef::ZERO; MASK_SLOTS];
        mask(p, &mut m);
        weights[..MASK_SLOTS].copy_from_slice(&m);
    }
    let skip = if shape.zk { 0 } else { BLOCK };
    let mut points = [[Ef::ZERO; 16]; 8];
    for (i, point) in points.iter_mut().enumerate() {
        point[..9].copy_from_slice(&p.z[..9]);
        for (j, x) in point[9..12].iter_mut().enumerate() {
            *x = Ef::from_u64((i >> j & 1) as u64);
        }
        point[12..15].copy_from_slice(&p.z[9..]);
        point[15] = Ef::ONE;
    }
    let claims: [Claim; 8] = core::array::from_fn(|i| Claim {
        point: &points[i],
        value: p.values[i],
        setup: Ef::ZERO,
    });
    let linear = LinearClaim {
        offset: MASK + skip,
        weights: &weights[skip..],
        value: Ef::ZERO,
    };
    let inner = starkryoshka_whir::algebraic_inner(
        params,
        &claims,
        Some(linear),
        p.beta,
        &p.coins[..shape.n],
        Ef::ONE,
    );
    (public + constants, inner)
}

/// `prod_t (1 + c_t (x^(2^(t-start)) - 1))` over `t` in `start..n`.
#[must_use]
pub fn term(coins: &[Ef], start: usize, point: Ef) -> Ef {
    let mut x = point;
    let mut w = Ef::ONE;
    for &c in &coins[start..] {
        w *= Ef::ONE + c * (x - Ef::ONE);
        x = x.square();
    }
    w
}
