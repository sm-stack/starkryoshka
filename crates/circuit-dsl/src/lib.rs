//! Native Goldilocks Poseidon2 mini-circuit. One width-twelve permutation
//! maps a four-word input, padded with zeros, to its first four output words.
//! Every wire is a base-field element. There are no limbs and no lookups.
#![cfg_attr(not(feature = "prover"), no_std)]
use starkryoshka_field::{
    Ef, Fp,
    poseidon2_keys::{DIAG_12, KEYS_12},
};
use starkryoshka_gkr::zerocheck::{ONE, POWER7, Term};
use starkryoshka_transcript::poseidon2::Poseidon2;
pub use starkryoshka_transcript::poseidon2::{decode, encode};

pub mod leanvm;
pub mod stage_b;
#[cfg(feature = "prover")]
mod trace;
#[cfg(feature = "prover")]
pub use trace::Trace;

/// Logarithm of the gate rows.
pub const ROW_LOG: u8 = 12;
/// Rows of each gate column.
pub const ROWS: usize = 1 << ROW_LOG;
/// Logical witness capacity.
pub const SIZE: usize = 1 << 16;
/// S-box inputs and outputs of four parallel lanes, alternating.
pub const WIDTH: usize = 8;
/// Consecutive slots of one column. Four low bits select the state lane
/// and five bits select the round.
pub const BLOCK: usize = 512;
/// First gated slot. The lower half of the witness is outside every gate.
pub const GATED: usize = SIZE / 2;
/// The block before the gates holds the zerocheck mask coefficients.
pub const MASK: usize = GATED - BLOCK;
/// Wiring touches the first input block and the adjacent output block.
pub const WIRES: usize = 2 * BLOCK;
/// Full and partial rounds.
pub const ROUNDS: usize = 30;
/// Permutation width.
pub const LANES: usize = 12;
const M4: [[u64; 4]; 4] = [[2, 3, 1, 1], [1, 2, 3, 1], [1, 1, 2, 3], [3, 1, 1, 2]];

/// Whether only lane zero passes through the S-box.
#[must_use]
pub const fn partial(round: usize) -> bool {
    4 <= round && round < 26
}
/// Constant added before an S-box, zero for inactive lanes and rounds.
#[must_use]
pub fn key(round: usize, lane: usize) -> Fp {
    let i = match round {
        0..=3 => 12 * round + lane,
        4..=25 if lane == 0 => 44 + round,
        26..=29 => 70 + 12 * (round - 26) + lane,
        _ => return Fp::ZERO,
    };
    KEYS_12[i]
}
/// Entry of the diffusion following a round. The initial layer is external.
pub(crate) fn matrix(internal: bool, i: usize, j: usize) -> Fp {
    if internal {
        Fp::ONE + if i == j { DIAG_12[i] } else { Fp::ZERO }
    } else {
        Fp::from_u64(M4[i % 4][j % 4] << u32::from(i / 4 == j / 4))
    }
}
/// Slot of a gate column at a row. Column bits sit between the nine low row
/// bits and the three instance bits.
#[must_use]
pub const fn slot(column: usize, row: usize) -> usize {
    GATED + (row / BLOCK) * WIDTH * BLOCK + column * BLOCK + row % BLOCK
}

/// Stage A statement framing, shared by the native and in-circuit verifiers.
pub const STAGE_A_VERSION: &[u8] =
    b"goldilocks-t12-d7-rf8-rp22/x7/12x8/p2-t16-d7-rf8-rp22/4ary/v4/overwrite";

/// Hash four words with one permutation.
#[must_use]
pub fn hash(input: [Fp; 4]) -> [Fp; 4] {
    let mut state = [Fp::ZERO; LANES];
    state[..4].copy_from_slice(&input);
    Poseidon2::permute12(&mut state);
    [state[0], state[1], state[2], state[3]]
}

/// The relation $Y=X^7$ on each pair of columns. Zero rows satisfy it.
#[must_use]
pub fn terms() -> [Term; WIDTH] {
    core::array::from_fn(|i| {
        let column = i.to_le_bytes()[0];
        let (right, coefficient) = if i % 2 == 0 {
            (POWER7, Ef::ONE)
        } else {
            (ONE, Ef::MINUS_ONE)
        };
        Term {
            gate: column / 2,
            left: column,
            right,
            coefficient,
        }
    })
}

/// Evaluate the round constants, placed on the first input column.
#[must_use]
pub fn fixed(point: &[Ef; ROW_LOG as usize]) -> Ef {
    let (low, high) = point.split_at(9);
    let (lane, round) = low.split_at(4);
    let eq = |i: usize, r: &[Ef]| -> Ef {
        r.iter()
            .enumerate()
            .map(|(j, &x)| if i >> j & 1 == 0 { Ef::ONE - x } else { x })
            .product()
    };
    let sum: Ef = (0..ROUNDS)
        .map(|t| {
            let row: Ef = (0..LANES).map(|l| eq(l, lane) * key(t, l)).sum();
            eq(t, round) * row
        })
        .sum();
    sum * eq(0, high)
}

/// Batch every state transition and both boundaries. Transition `t` at lane
/// `l` has weight `a^(t+1) b^l`, with the final four output equations at
/// `t=31`. No equation has unit weight, which separates the mask claim.
/// Returns the contribution of the round constants and of the public words.
pub fn wiring(input: [Fp; 4], output: [Fp; 4], [a, b]: [Ef; 2], w: &mut [Ef; WIRES]) -> [Ef; 2] {
    w.fill(Ef::ZERO);
    let mut lanes = [Ef::ONE; LANES];
    for l in 1..LANES {
        lanes[l] = lanes[l - 1] * b;
    }
    let [external, internal] = [false, true].map(|kind| -> [Ef; LANES] {
        core::array::from_fn(|j| (0..LANES).map(|i| lanes[i] * matrix(kind, i, j)).sum())
    });
    let mut public: Ef = external.iter().zip(input).map(|(&c, x)| c * x).sum();
    public *= a;
    let mut constants = Ef::ZERO;
    let mut power = a;
    for t in 0..=ROUNDS {
        for (l, &c) in lanes.iter().enumerate() {
            w[16 * t + l] += power * c;
            constants += power * c * key(t, l);
        }
        power *= a;
        if t == ROUNDS {
            break;
        }
        for (l, &c) in if partial(t) { &internal } else { &external }
            .iter()
            .enumerate()
        {
            // Inactive lanes bypass the S-box.
            let start = if partial(t) && l != 0 { 0 } else { BLOCK };
            w[start + 16 * t + l] -= power * c;
        }
    }
    for (l, y) in output.into_iter().enumerate() {
        w[16 * ROUNDS + l] += power * lanes[l];
        public += power * lanes[l] * y;
    }
    [constants, public]
}
