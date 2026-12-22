//! Width-four Goldilocks Poseidon2 mini-circuit. The parameters are for
//! demonstrating the wrapper and are not a standardized hash suite.
#![cfg_attr(not(feature = "prover"), no_std)]
use starkryoshka_field::Fp;
use starkryoshka_gkr::zerocheck::{ONE, Term};
use starkryoshka_transcript::{Hasher, Keccak256Hasher as K};

pub mod stage_b;
#[cfg(feature = "prover")]
mod trace;
#[cfg(feature = "prover")]
pub use trace::Trace;

/// Goldilocks modulus.
pub const GL: u64 = 0xffff_ffff_0000_0001;
/// `LogUp` table and GKR row count.
pub const ROWS: usize = 4096;
/// Logical witness capacity.
pub const SIZE: usize = 16 * ROWS;
/// A virtual column is periodic on the low eight bits.
pub const LANES: usize = 256;
/// Gate terminals including the fixed product selector.
pub const WIDTH: usize = 28;
/// Wiring spans A, B, quotient, remainder, linear quotient and constants.
pub const WIRES: usize = 6 * LANES;
/// First slot of the packed lookup queries.
pub const QUERY: usize = 2 * ROWS;
/// First slot of the committed multiplicity column.
pub const MULT: usize = 3 * ROWS;
/// Ordered monomials in the zerocheck description.
pub const TERMS: usize = 50;
const BOXES: usize = 54;
const PRODUCTS: usize = BOXES * 4;
const EXT: [[u64; 4]; 4] = [[5, 7, 1, 3], [4, 6, 1, 1], [1, 3, 5, 7], [1, 1, 4, 6]];

// Layer 0 is the initial diffusion. Layers 1..=30 follow the S-boxes.
fn matrix(layer: usize, i: usize, j: usize) -> u64 {
    if (5..=26).contains(&layer) {
        1 + if i == j { [1, 2, 3, 4][i] } else { 0 }
    } else {
        EXT[i][j]
    }
}
fn index(round: usize, lane: usize) -> Option<usize> {
    match round {
        0..=3 => Some(round * 4 + lane),
        4..=25 if lane == 0 => Some(round + 12),
        26..=29 => Some(38 + (round - 26) * 4 + lane),
        _ => None,
    }
}
fn constant(i: usize) -> u64 {
    if i >= BOXES {
        return 0;
    }
    let mut h = K::default();
    h.update(b"starkryoshka/poseidon2/gl4/v1");
    h.update(&[i.to_le_bytes()[0]]);
    h.finalize().as_chunks::<8>().0.iter().fold(0, |v, &word| {
        reduce((u128::from(v) << 64) | u128::from(u64::from_be_bytes(word)))
    })
}
fn reduce(x: u128) -> u64 {
    u64::try_from(x % u128::from(GL)).unwrap_or_default()
}
/// Native Goldilocks product.
#[must_use]
pub fn mul(a: u64, b: u64) -> u64 {
    reduce(u128::from(a) * u128::from(b))
}

/// Native Poseidon2 with eight external and 22 partial rounds.
#[must_use]
pub fn permute(mut state: [u64; 4]) -> [u64; 4] {
    for layer in 0..=30 {
        state = core::array::from_fn(|i| {
            reduce(
                (0..4)
                    .map(|j| u128::from(state[j]) * u128::from(matrix(layer, i, j)))
                    .sum(),
            )
        });
        for (lane, v) in state.iter_mut().enumerate() {
            if let Some(id) = index(layer, lane) {
                let x = reduce(u128::from(*v) + u128::from(constant(id)));
                let square = mul(x, x);
                *v = mul(mul(square, square), mul(square, x));
            }
        }
    }
    state
}

/// Encode four big-endian canonical words.
#[must_use]
pub fn encode(x: [u64; 4]) -> [u8; 32] {
    let mut out = [0; 32];
    for (dst, v) in out.as_chunks_mut::<8>().0.iter_mut().zip(x) {
        dst.copy_from_slice(&v.to_be_bytes());
    }
    out
}
/// Decode a canonical public input or output.
#[must_use]
pub fn decode(bytes: [u8; 32]) -> Option<[u64; 4]> {
    let x = bytes
        .as_chunks::<8>()
        .0
        .first_chunk::<4>()?
        .map(u64::from_be_bytes);
    x.iter().all(|&v| v < GL).then_some(x)
}

/// Evaluate the identity table at a low-bit-first point.
pub fn identity(point: &[Fp]) -> Fp {
    point.iter().rev().fold(Fp::ZERO, |v, &r| v.double() + r)
}
/// Closed-form MLEs of the active product selector and round constants.
pub fn fixed(point: &[Fp]) -> [Fp; 2] {
    let mut active = Fp::ZERO;
    let mut rc = Fp::ZERO;
    for i in 0..PRODUCTS {
        let e: Fp = point
            .iter()
            .take(8)
            .enumerate()
            .map(|(j, &r)| if i >> j & 1 == 0 { Fp::ONE - r } else { r })
            .product();
        active += e;
        if i < BOXES {
            rc += e * Fp::from_u64(constant(i));
        }
    }
    [active, rc]
}

/// Constraints on query limbs, products, canonical remainders and S-box inputs.
#[must_use]
pub fn terms() -> [Term; TERMS] {
    let mut out = [Term {
        gate: 0,
        left: 0,
        right: 0,
        coefficient: Fp::ZERO,
    }; TERMS];
    let mut pos = 0;
    let mut push = |gate, left, right, coefficient| {
        out[pos] = Term {
            gate,
            left,
            right,
            coefficient,
        };
        pos += 1;
    };
    let f = Fp::from_u64;
    for k in 0..2u8 {
        let base = 7 * k;
        let value = 18 + k;
        let aux = 22 + 2 * k;
        let exc = aux + 1;
        let check = 15 - k;
        let g = 4 * k;
        push(g, value, ONE, Fp::ONE);
        for j in 0..6u8 {
            push(g, base + j, ONE, -f(1 << (12 * j)));
        }
        push(g + 1, base + 6, ONE, Fp::ONE);
        push(g + 1, base + 5, ONE, -f(256));
        // On the exceptional high 28 bits, limb 2 must be < 3840
        // unless the integer is exactly p-1. Product quotients are
        // already < p by the integer identity with canonical operands.
        push(g + 2, check, ONE, Fp::ONE);
        push(g + 2, base + 2, ONE, -Fp::ONE);
        push(g + 2, ONE, ONE, -f(256));
        push(g + 2, exc, ONE, Fp::ONE);
        push(g + 2, aux, ONE, f((1 << 28) - 1));
        for j in 0..3u8 {
            push(g + 2, aux, base + 3 + j, -f(1 << (12 * j)));
        }
        if k == 0 {
            push(g + 2, 27, check, -Fp::ONE);
            push(g + 2, 27, base + 2, Fp::ONE);
            push(g + 2, 27, ONE, f(256));
        }
        push(g + 3, exc, value, Fp::ONE);
        push(g + 3, exc, ONE, -f(GL - 1));
    }
    push(8, 16, 17, Fp::ONE);
    push(8, 26, ONE, -Fp::ONE);
    push(9, 27, 26, Fp::ONE);
    push(9, 27, 18, -f(GL));
    push(9, 27, 19, -Fp::ONE);
    push(10, 20, ONE, Fp::ONE);
    push(10, 15, ONE, -Fp::ONE);
    // Product quotients need no exceptional-case witnesses.
    push(11, 27, 22, Fp::ONE);
    push(12, 27, 23, Fp::ONE);
    out
}

/// Build the linear combination of 688 copy, MDS, padding and boundary equations.
/// Walk diffusion layers backwards, propagating coefficients through their
/// transposes. The caller supplies the post-commitment batching challenge.
pub fn wiring(input: [u64; 4], output: [u64; 4], coin: Fp, w: &mut [Fp; WIRES]) -> Fp {
    wiring_over(
        input,
        output,
        coin,
        w,
        Fp::ZERO,
        Fp::ONE,
        core::convert::identity,
    )
}

fn wiring_over<T>(
    input: [u64; 4],
    output: [u64; 4],
    coin: T,
    w: &mut [T; WIRES],
    zero: T,
    one: T,
    mut checkpoint: impl FnMut(T) -> T,
) -> T
where
    T: Copy
        + core::ops::MulAssign
        + core::ops::Mul<Fp, Output = T>
        + core::ops::AddAssign
        + core::ops::SubAssign
        + core::ops::Add<Output = T>,
{
    w.fill(zero);
    let mut power = one;
    let mut next = || {
        power *= coin;
        power
    };
    let mut adj = output.map(|_| next());
    let mut rhs = adj
        .iter()
        .zip(output)
        .map(|(&a, x)| a * Fp::from_u64(x))
        .fold(zero, |a, b| a + b);
    for layer in (0..=30).rev() {
        for (i, &a) in adj.iter().enumerate() {
            w[4 * LANES + 4 * layer + i] -= a * Fp::from_u64(GL);
        }
        adj = core::array::from_fn(|j| {
            (0..4)
                .map(|i| adj[i] * Fp::from_u64(matrix(layer, i, j)))
                .fold(zero, |a, b| a + b)
        });
        // A native wrapper may materialize the three inactive lanes.
        // This keeps repeated partial-round matrix powers out of its map.
        if (5..=26).contains(&layer) {
            for a in &mut adj[1..] {
                *a = checkpoint(*a);
            }
        }
        if layer == 0 {
            break;
        }
        for (i, a) in adj.iter_mut().enumerate() {
            if let Some(id) = index(layer - 1, i) {
                let r = 3 * LANES + 4 * id;
                let x = (2 + id % 2) * LANES + PRODUCTS + id / 2;
                w[r + 3] += *a;
                *a = next();
                w[5 * LANES + id] += *a;
                w[x] -= *a;
                for (j, (left, right)) in [(x, x), (r, r), (r, x), (r + 1, r + 2)]
                    .into_iter()
                    .enumerate()
                {
                    for (col, src) in [left, right].into_iter().enumerate() {
                        let c = next();
                        w[col * LANES + 4 * id + j] += c;
                        w[src] -= c;
                    }
                }
            }
        }
    }
    for (a, v) in adj.into_iter().zip(input) {
        rhs -= a * Fp::from_u64(v);
    }
    // Unused operand, decomposition and diffusion slots. The last
    // 40 entries of block 20 instead carry canonicality checks.
    for (block, from, end) in [
        (0, PRODUCTS, LANES),
        (1, PRODUCTS, LANES),
        (2, PRODUCTS + BOXES / 2, LANES),
        (3, PRODUCTS + BOXES / 2, LANES),
        (4, 31 * 4, PRODUCTS),
    ] {
        for slot in &mut w[block * LANES + from..block * LANES + end] {
            *slot = next();
        }
    }
    rhs
}
