//! Hashcaster 2 Keccak-f\[1600\] RMFE GKR verifier and prover mirroring
//! `leanEthereum/leanVM` (`521e2b2`) `crates/verifier/src/keccak.rs`.
//!
//! Reduces a batched claim on `2^log_steps` Ethereum Keccak-f\[1600\] permutations
//! across `depth` rounds per segment (`24 / depth` segments) down to 64 bit-slice
//! claims on the committed `q_keccak` states, recording every binary-field op in
//! [`LeanVmTrace`].

use alloc::vec;
use alloc::vec::Vec;

use crate::VerifierError;
use crate::field::{E, K};
use crate::multilinear::{eq_kernel, log2_ceil, multilinear_eval};
use crate::trace::LeanVmTrace;
use crate::transcript::{ProverTranscript, Transcript, sumcheck, traced_poly_eval};

/// Number of 64-bit lanes in a Keccak-f\[1600\] state.
pub const STATE_LANES: usize = 25;
/// Total rounds in Keccak-f\[1600\].
pub const ROUNDS: usize = 24;
/// Number of consecutive steps packed into one RMFE embedding (`2^4 = 16`).
pub const PACK_BITS: usize = 4;
/// Pack size (`16`).
pub const PACK: usize = 1 << PACK_BITS;
/// RMFE embedding polynomial degree + 1 (`24`).
pub const EMBED_BITS: usize = 24;
/// RMFE product polynomial length (`2 * 24 - 1 = 47`).
pub const PRODUCT_BITS: usize = 2 * EMBED_BITS - 1;
/// Bits in one Keccak-f\[1600\] state (`25 * 64 = 1600`).
pub const BITS: usize = 64 * STATE_LANES;
/// Hypercube dimension for local bit position (`2^11 = 2048 >= 1600`).
pub const LOCAL_BITS: usize = 11;
/// Lane index bits (`2^5 = 32 >= 25`).
pub const LANE_BITS: usize = 5;

/// Standard Ethereum Keccak-f\[1600\] round constants.
pub const KECCAK_RC: [u64; ROUNDS] = [
    0x0000_0000_0000_0001,
    0x0000_0000_0000_8082,
    0x8000_0000_0000_808A,
    0x8000_0000_8000_8000,
    0x0000_0000_0000_808B,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8009,
    0x0000_0000_0000_008A,
    0x0000_0000_0000_0088,
    0x0000_0000_8000_8009,
    0x0000_0000_8000_000A,
    0x0000_0000_8000_808B,
    0x8000_0000_0000_008B,
    0x8000_0000_0000_8089,
    0x8000_0000_0000_8003,
    0x8000_0000_0000_8002,
    0x8000_0000_0000_0080,
    0x0000_0000_0000_800A,
    0x8000_0000_8000_000A,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8080,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8008,
];

/// Keccak-f\[1600\] lane rotation offsets.
pub const KECCAK_RHO: [u32; STATE_LANES] = [
    0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14,
];

/// Keccak-f\[1600\] pi lane permutation.
pub const KECCAK_PI: [usize; STATE_LANES] = {
    let mut pi = [0; STATE_LANES];
    let mut i = 0;
    while i < STATE_LANES {
        pi[i] = i / 5 + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5);
        i += 1;
    }
    pi
};

/// RMFE unit-vector embeddings (16 bits → degree ≤ 23 binary polynomials).
pub const RMFE_EMBED: [u32; PACK] = [
    0x0040_c50b,
    0x007f_79f2,
    0x004b_4e0a,
    0x0072_740c,
    0x0053_57da,
    0x001d_1c9e,
    0x0004_be6e,
    0x0078_5246,
    0x0009_7cdc,
    0x0010_9e7e,
    0x001f_1454,
    0x0021_3cfc,
    0x004c_fcc8,
    0x0077_5770,
    0x0018_7386,
    0x0081_8a16,
];

/// RMFE product projection masks (47-bit product → 16-bit componentwise AND).
pub const RMFE_PROJECT: [u64; PACK] = [
    0x1,
    0x7fff_ffff_ffff,
    0x274e_9d3a_74e9,
    0x1d3a_74e9_d3a7,
    0x65cb_972e_5cb9,
    0x5cb9_72e5_cb97,
    0x6690_aec7_cd21,
    0x5d8f_9a42_bb1f,
    0x7348_5763_e690,
    0x3750_967c_6ea1,
    0x12cf_8dd4_259f,
    0x1ba8_4b3e_3750,
    0x0ad0_c9f7_15a1,
    0x064f_b8ad_0c9f,
    0x4568_64fb_8ad0,
    0x4000_0000_0000,
];

/// `x^61`, first power of `x` with absolute trace 1 in `GF(2^64)`.
pub const POINT_OFFSET: E = E::new(1 << 61, 0, 0);
/// `1 / y = 1 + y^2` in `E = K[y]/(y^3 + y + 1)`.
pub const Y_INV: E = E::new(1, 0, 1);

/// Apply the linear half (`theta`, `rho`, `pi`) of one Keccak-f\[1600\] round.
#[must_use]
pub fn keccak_linear(input: &[u64; STATE_LANES]) -> [u64; STATE_LANES] {
    let mut state = *input;
    let col_xor: [u64; 5] = core::array::from_fn(|x| {
        state[x] ^ state[x + 5] ^ state[x + 10] ^ state[x + 15] ^ state[x + 20]
    });
    let theta_d: [u64; 5] =
        core::array::from_fn(|x| col_xor[(x + 4) % 5] ^ col_xor[(x + 1) % 5].rotate_left(1));
    for row in state.as_chunks_mut::<5>().0 {
        for (lane, dv) in row.iter_mut().zip(theta_d) {
            *lane ^= dv;
        }
    }
    let mut permuted = [0u64; STATE_LANES];
    for i in 0..STATE_LANES {
        permuted[KECCAK_PI[i]] = state[i].rotate_left(KECCAK_RHO[i]);
    }
    permuted
}

/// Apply one complete Keccak-f\[1600\] round (`theta`, `rho`, `pi`, `chi`, `iota`).
#[must_use]
pub fn keccak_round(a: &[u64; STATE_LANES], round_idx: usize) -> [u64; STATE_LANES] {
    let b = keccak_linear(a);
    let mut out = [0u64; STATE_LANES];
    for (row, brow) in out
        .as_chunks_mut::<5>()
        .0
        .iter_mut()
        .zip(b.as_chunks::<5>().0)
    {
        *row = core::array::from_fn(|x| brow[x] ^ ((!brow[(x + 1) % 5]) & brow[(x + 2) % 5]));
    }
    out[0] ^= KECCAK_RC[round_idx];
    out
}

/// Apply the full 24-round Ethereum Keccak-f\[1600\] permutation in place.
pub fn keccak_f(state: &mut [u64; STATE_LANES]) {
    for r in 0..ROUNDS {
        *state = keccak_round(state, r);
    }
}

/// Shape of a Keccak GKR batch (`2^log_steps` permutations, committed every `depth` rounds).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KeccakShape {
    /// Log2 of the number of Keccak permutations (`>= 4`).
    pub log_steps: usize,
    /// Rounds per GKR segment (must divide `24`).
    pub depth: usize,
}

impl KeccakShape {
    /// Number of committed intermediate state segments (`24 / depth`).
    #[must_use]
    pub const fn segments(&self) -> usize {
        ROUNDS / self.depth
    }

    /// Log2 number of 16-step packs (`log_steps - 4`).
    #[must_use]
    pub const fn pack_bits(&self) -> usize {
        self.log_steps - PACK_BITS
    }

    /// Log2 number of `q_keccak` slots (`ceil(log2(25 * segments))`).
    #[must_use]
    pub const fn slot_bits(&self) -> usize {
        log2_ceil((STATE_LANES * self.segments()) as u64)
    }
}

/// Position `k` columns along from bit `j`, in the same row and z-slice.
#[inline]
#[must_use]
pub const fn along(j: usize, k: usize) -> usize {
    let (lane, z) = (j / 64, j % 64);
    64 * ((lane % 5 + k) % 5 + 5 * (lane / 5)) + z
}

/// Transpose of `theta + rho + pi` on a 1,600-element weight vector (traced).
pub fn linear_transpose_traced(w: &[E], trace: &mut LeanVmTrace) -> Vec<E> {
    let mut g = vec![E::ZERO; BITS];
    for lane in 0..STATE_LANES {
        let pi_lane = KECCAK_PI[lane];
        let rho = KECCAK_RHO[lane] as usize;
        for z in 0..64 {
            g[64 * lane + z] = w[64 * pi_lane + (z + rho) % 64];
        }
    }
    let mut columns = [E::ZERO; 5 * 64];
    for (j, &weight) in g.iter().enumerate() {
        let idx = 64 * ((j / 64) % 5) + (j % 64);
        columns[idx] = trace.add_e(columns[idx], weight);
    }
    (0..BITS)
        .map(|j| {
            let (x, z) = ((j / 64) % 5, j % 64);
            let s1 = trace.add_e(g[j], columns[64 * ((x + 1) % 5) + z]);
            trace.add_e(s1, columns[64 * ((x + 4) % 5) + (z + 1) % 64])
        })
        .collect()
}

/// Map a challenge `t` to a guaranteed generator `s = (t^2 + t + POINT_OFFSET) / y` of `E` (traced).
pub fn layer_point_traced(t: E, trace: &mut LeanVmTrace) -> E {
    let sq = trace.mul_e(t, t);
    let s1 = trace.add_e(sq, t);
    let s2 = trace.add_e(s1, POINT_OFFSET);
    trace.mul_e(s2, Y_INV)
}

/// Evaluate each RMFE unit-vector embedding at `s` (traced).
fn instance_weights_traced(s: E, trace: &mut LeanVmTrace) -> [E; PACK] {
    let mut powers = [E::ONE; EMBED_BITS];
    for b in 1..EMBED_BITS {
        powers[b] = trace.mul_e(powers[b - 1], s);
    }
    core::array::from_fn(|i| {
        let e = RMFE_EMBED[i];
        let mut acc = E::ZERO;
        for (b, &pw) in powers.iter().enumerate() {
            if ((e >> b) & 1) == 1 {
                acc = trace.add_e(acc, pw);
            }
        }
        acc
    })
}

/// Build the 1,600 bit weights corresponding to a linear combination of the 25 output lanes
/// (`weight_lane * x^z` on bit `z` of `lane`), traced.
pub fn lane_output_weights(lane_weights: &[E], trace: &mut LeanVmTrace) -> Vec<E> {
    let mut weights = vec![E::ZERO; BITS];
    for (lane, &w) in lane_weights.iter().enumerate().take(STATE_LANES) {
        for z in 0..64 {
            weights[64 * lane + z] = trace.mul_e(w, E::from(K(1u64 << z)));
        }
    }
    weights
}

struct GkrClaim {
    value: E,
    mu: Vec<E>,
    point: Vec<E>,
    weights: Vec<E>,
}

fn traced_eq_kernel(point: &[E], trace: &mut LeanVmTrace) -> Vec<E> {
    let mut out = vec![E::ZERO; 1usize << point.len()];
    out[0] = E::ONE;
    for (k, &r) in point.iter().enumerate() {
        let (low, high) = out[..2usize << k].split_at_mut(1usize << k);
        for (v, h) in low.iter_mut().zip(high) {
            *h = trace.mul_e(*v, r);
            *v = trace.add_e(*v, *h);
        }
    }
    out
}

fn traced_dot(left: &[E], right: &[E], trace: &mut LeanVmTrace) -> E {
    let mut acc = E::ZERO;
    for (&a, &b) in left.iter().zip(right) {
        let p = trace.mul_e(a, b);
        acc = trace.add_e(acc, p);
    }
    acc
}

fn traced_eq_eval(left: &[E], right: &[E], trace: &mut LeanVmTrace) -> E {
    let mut acc = E::ONE;
    for (&x, &y) in left.iter().zip(right) {
        let s1 = trace.add_e(E::ONE, x);
        let f = trace.add_e(s1, y);
        acc = trace.mul_e(acc, f);
    }
    acc
}

fn traced_multilinear_eval(
    mle: &[E],
    point: &[E],
    trace: &mut LeanVmTrace,
) -> Result<E, VerifierError> {
    if point.len() >= usize::BITS as usize || mle.len() != 1usize << point.len() {
        return Err(VerifierError::MultilinearSize);
    }
    let mut cur = mle.to_vec();
    for &r in point {
        let half = cur.len() / 2;
        for i in 0..half {
            let diff = trace.add_e(cur[2 * i], cur[2 * i + 1]);
            let prod = trace.mul_e(r, diff);
            cur[i] = trace.add_e(cur[2 * i], prod);
        }
        cur.truncate(half);
    }
    Ok(cur[0])
}

fn verify_layer(
    transcript: &mut Transcript<'_, '_>,
    shape: KeccakShape,
    step: usize,
    claim: &GkrClaim,
) -> Result<GkrClaim, VerifierError> {
    // 1. Read the 47-coefficient RMFE product polynomial and verify its projection + iota.
    let product = transcript.next_scalars(PRODUCT_BITS)?;
    if transcript.checked() {
        let mut projected = E::ZERO;
        for (c, &prod_c) in product.iter().enumerate() {
            let mut functional = E::ZERO;
            for (i, &mask) in RMFE_PROJECT.iter().enumerate() {
                if ((mask >> c) & 1) == 1 {
                    functional = transcript.trace().add_e(functional, claim.mu[i]);
                }
            }
            let term = transcript.trace().mul_e(functional, prod_c);
            projected = transcript.trace().add_e(projected, term);
        }

        let segments = traced_eq_kernel(&claim.point[shape.pack_bits()..], transcript.trace());
        let mut iota = E::ZERO;
        for (segment, &weight) in segments.iter().enumerate().take(shape.segments()) {
            let constant = KECCAK_RC[shape.depth * (segment + 1) - step - 1];
            let mut bit_sum = E::ZERO;
            for z in 0..64 {
                if ((constant >> z) & 1) == 1 {
                    bit_sum = transcript.trace().add_e(bit_sum, claim.weights[z]);
                }
            }
            let term = transcript.trace().mul_e(weight, bit_sum);
            iota = transcript.trace().add_e(iota, term);
        }
        let mut mu_sum = E::ZERO;
        for &m in &claim.mu {
            mu_sum = transcript.trace().add_e(mu_sum, m);
        }
        let iota_scaled = transcript.trace().mul_e(iota, mu_sum);
        let lhs = transcript.trace().add_e(projected, iota_scaled);
        if lhs != claim.value {
            return Err(VerifierError::KeccakProduct);
        }
    }

    // 2. Sample evaluation point `s`, derive RMFE weights `mu` and `kappa`, evaluate `product(s)`.
    let challenge = transcript.sample();
    let s = layer_point_traced(challenge, transcript.trace());
    let mu = instance_weights_traced(s, transcript.trace());
    let mut kappa = E::ZERO;
    for &m in &mu {
        kappa = transcript.trace().add_e(kappa, m);
    }
    let value = traced_poly_eval(&product, s, transcript.trace());

    // 3. Outer sumcheck over `(pack, segment)` with eq-factor `claim.point` (quadratic -> count 3).
    let equalities: Vec<_> = claim.point.iter().copied().map(Some).collect();
    let (point, value) = sumcheck(transcript, value, 3, &equalities)?;

    // 4. Inner sumcheck over `LOCAL_BITS = 11` (cubic -> count 4), then read `t[0..3]`.
    let (local, value) = sumcheck(transcript, value, 4, &[None; LOCAL_BITS])?;
    let t = transcript.next_scalars(3)?;
    let eq_z = traced_eq_kernel(&local[..6], transcript.trace());
    let eq_lane = traced_eq_kernel(&local[6..], transcript.trace());
    if transcript.checked() {
        let mut at_local = E::ZERO;
        for (lane, &el) in claim.weights.chunks(64).zip(&eq_lane) {
            let d = traced_dot(&eq_z, lane, transcript.trace());
            let term = transcript.trace().mul_e(el, d);
            at_local = transcript.trace().add_e(at_local, term);
        }
        let p0 = transcript.trace().mul_e(kappa, t[0]);
        let kt1 = transcript.trace().add_e(kappa, t[1]);
        let p1 = transcript.trace().mul_e(kt1, t[2]);
        let chi_val = transcript.trace().add_e(p0, p1);
        let expected = transcript.trace().mul_e(at_local, chi_val);
        if expected != value {
            return Err(VerifierError::KeccakLayer);
        }
    }

    // 5. Batch `t[0..3]` by `beta` and pull back through `linear_transpose`.
    let beta = transcript.sample();
    let mut lane_weights = [E::ZERO; STATE_LANES];
    for (lane, dst) in lane_weights.iter_mut().enumerate() {
        let s4 = eq_lane[along(64 * lane, 4) / 64];
        let s3 = eq_lane[along(64 * lane, 3) / 64];
        let b_s3 = transcript.trace().mul_e(beta, s3);
        let inner = transcript.trace().add_e(s4, b_s3);
        let b_inner = transcript.trace().mul_e(beta, inner);
        *dst = transcript.trace().add_e(eq_lane[lane], b_inner);
    }
    let mut weights = Vec::with_capacity(BITS);
    for j in 0..BITS {
        weights.push(transcript.trace().mul_e(lane_weights[j / 64], eq_z[j % 64]));
    }
    let bt2 = transcript.trace().mul_e(beta, t[2]);
    let t1_bt2 = transcript.trace().add_e(t[1], bt2);
    let b_t1_bt2 = transcript.trace().mul_e(beta, t1_bt2);
    let next_val = transcript.trace().add_e(t[0], b_t1_bt2);
    let pulled = linear_transpose_traced(&weights, transcript.trace());

    Ok(GkrClaim {
        value: next_val,
        mu: mu.to_vec(),
        point,
        weights: pulled,
    })
}

fn slot_row_traced(
    shape: KeccakShape,
    claim: &GkrClaim,
    first: usize,
    count: usize,
    slots: &[E],
    trace: &mut LeanVmTrace,
) -> [E; 64] {
    let segments = traced_eq_kernel(&claim.point[shape.pack_bits()..], trace);
    let mut row = [E::ZERO; 64];
    for (segment, &seg_w) in segments.iter().enumerate().take(count) {
        for (lane, weights) in claim.weights.chunks(64).enumerate() {
            let scale = trace.mul_e(seg_w, slots[STATE_LANES * (first + segment) + lane]);
            for (out, &w) in row.iter_mut().zip(weights) {
                let term = trace.mul_e(scale, w);
                *out = trace.add_e(*out, term);
            }
        }
    }
    row
}

/// Verify a Hashcaster 2 Keccak GKR reduction from a claim on output bits down to
/// `(opening_point, 64_bit_slices)` on `q_keccak`, recording every op in `trace`.
///
/// # Errors
/// Rejects malformed shapes, failed RMFE product projections, failed layer sumchecks,
/// or failed opening identity.
pub fn verify_keccak(
    transcript: &mut Transcript<'_, '_>,
    shape: KeccakShape,
    instance: &[E],
    output_weights: &[E],
    output_value: E,
) -> Result<(Vec<E>, Vec<E>), VerifierError> {
    if instance.len() != shape.log_steps
        || output_weights.len() != BITS
        || shape.log_steps < PACK_BITS
        || shape.depth == 0
        || !ROUNDS.is_multiple_of(shape.depth)
    {
        return Err(VerifierError::WhirShape);
    }

    let segment_bits = log2_ceil(shape.segments() as u64);
    let segment = transcript.samples(segment_bits);
    let mut point = Vec::with_capacity(shape.pack_bits() + segment_bits);
    point.extend_from_slice(&instance[PACK_BITS..]);
    point.extend_from_slice(&segment);

    let committed = transcript.next_scalar()?;
    let seg_eq = traced_eq_kernel(&segment, transcript.trace());
    let last_seg = transcript
        .trace()
        .mul_e(seg_eq[shape.segments() - 1], output_value);
    let first_val = transcript.trace().add_e(committed, last_seg);
    let first_mu = traced_eq_kernel(&instance[..PACK_BITS], transcript.trace());
    let first = GkrClaim {
        value: first_val,
        mu: first_mu,
        point,
        weights: output_weights.to_vec(),
    };

    let mut claim = verify_layer(transcript, shape, 0, &first)?;
    for step in 1..shape.depth {
        claim = verify_layer(transcript, shape, step, &claim)?;
    }

    // Batch input claim and committed intermediate outputs claim by `gamma`.
    let gamma = transcript.sample();
    let g_committed = transcript.trace().mul_e(gamma, committed);
    let batched_val = transcript.trace().add_e(claim.value, g_committed);

    let open_vars = shape.log_steps + shape.slot_bits();
    let (at, value) = sumcheck(transcript, batched_val, 3, &vec![None; open_vars])?;
    let slices = transcript.next_scalars(64)?;
    if transcript.checked() {
        let (step_pt, slot_pt) = at.split_at(shape.log_steps);
        let slots = traced_eq_kernel(slot_pt, transcript.trace());
        let (low, pack) = step_pt.split_at(PACK_BITS);
        let mu_eval = traced_multilinear_eval(&claim.mu, low, transcript.trace())?;
        let pack_eq = traced_eq_eval(&claim.point[..shape.pack_bits()], pack, transcript.trace());
        let on_inputs = transcript.trace().mul_e(mu_eval, pack_eq);
        let on_instance = traced_eq_eval(instance, step_pt, transcript.trace());
        let on_inst_gamma = transcript.trace().mul_e(on_instance, gamma);

        let inputs_row = slot_row_traced(
            shape,
            &claim,
            0,
            shape.segments(),
            &slots,
            transcript.trace(),
        );
        let committed_row = slot_row_traced(
            shape,
            &first,
            1,
            shape.segments() - 1,
            &slots,
            transcript.trace(),
        );

        let mut weights = [E::ZERO; 64];
        for z in 0..64 {
            let t0 = transcript.trace().mul_e(on_inputs, inputs_row[z]);
            let t1 = transcript.trace().mul_e(on_inst_gamma, committed_row[z]);
            weights[z] = transcript.trace().add_e(t0, t1);
        }
        let check = traced_dot(&weights, &slices, transcript.trace());
        if check != value {
            return Err(VerifierError::KeccakOpening);
        }
    }
    Ok((at, slices))
}

/// Output of [`prove_keccak`]: `(q_keccak, opening_point, bit_slices)`.
pub type KeccakProofOutput = (Vec<K>, Vec<E>, Vec<E>);

/// Pure-Rust Case A Hashcaster 2 Keccak GKR prover.
///
/// Given `2^log_steps` Keccak-f\[1600\] input states, builds the committed `q_keccak` table,
/// runs all `depth` RMFE GKR layers and the final opening sumcheck, and returns
/// `(q_keccak, opening_point, slices)`.
///
/// # Errors
/// Fails on invalid `shape` or mismatched `inputs.len()`.
#[allow(clippy::too_many_lines)]
pub fn prove_keccak(
    pt: &mut ProverTranscript,
    shape: KeccakShape,
    inputs: &[[u64; STATE_LANES]],
    instance: &[E],
    output_weights: &[E],
    output_value: E,
) -> Result<KeccakProofOutput, VerifierError> {
    let n_steps = 1usize << shape.log_steps;
    if inputs.len() != n_steps
        || instance.len() != shape.log_steps
        || output_weights.len() != BITS
        || shape.log_steps < PACK_BITS
        || shape.depth == 0
        || !ROUNDS.is_multiple_of(shape.depth)
    {
        return Err(VerifierError::WhirShape);
    }

    let segments = shape.segments();
    let segment_bits = log2_ceil(segments as u64);
    let n_packs = 1usize << shape.pack_bits();
    let outer_len = 1usize << (shape.pack_bits() + segment_bits);

    // Precompute every round's input state (`states[r][s]`, `r = 0..=24`).
    let mut states = Vec::with_capacity(ROUNDS + 1);
    states.push(inputs.to_vec());
    for r in 0..ROUNDS {
        let prev = &states[r];
        let next: Vec<[u64; STATE_LANES]> = prev.iter().map(|s| keccak_round(s, r)).collect();
        states.push(next);
    }

    // Build `q_keccak`: lane `l` of segment `m`'s input state (`states[m * depth][s][l]`)
    // sits at `s + ((25 * m + l) << log_steps)`.
    let n_slots = 1usize << shape.slot_bits();
    let mut q_keccak = vec![K::ZERO; n_steps * n_slots];
    for m in 0..segments {
        let seg_states = &states[m * shape.depth];
        for (s, st) in seg_states.iter().enumerate() {
            for (lane, &word) in st.iter().enumerate() {
                q_keccak[s + ((STATE_LANES * m + lane) << shape.log_steps)] = K(word);
            }
        }
    }

    let segment = pt.samples(segment_bits);
    let seg_eq = eq_kernel(&segment);
    let inst_eq = eq_kernel(instance);

    // Compute `committed` = weighted sum of intermediate segment outputs (`m = 0..segments-1`),
    // which equal segment `m + 1`'s committed input states (`states[(m + 1) * depth]`).
    let mut committed = E::ZERO;
    for (m, &sw) in seg_eq.iter().enumerate().take(segments - 1) {
        let seg_out = &states[(m + 1) * shape.depth];
        let mut seg_acc = E::ZERO;
        for (s, st) in seg_out.iter().enumerate() {
            let mut bit_acc = E::ZERO;
            for (lane, &word) in st.iter().enumerate() {
                let mut w = word;
                while w != 0 {
                    let z = w.trailing_zeros() as usize;
                    bit_acc += output_weights[64 * lane + z];
                    w &= w - 1;
                }
            }
            seg_acc += inst_eq[s] * bit_acc;
        }
        committed += sw * seg_acc;
    }
    pt.add_scalar(committed);

    let mut point = Vec::with_capacity(shape.pack_bits() + segment_bits);
    point.extend_from_slice(&instance[PACK_BITS..]);
    point.extend_from_slice(&segment);

    let first_claim = GkrClaim {
        value: committed + seg_eq[segments - 1] * output_value,
        mu: eq_kernel(&instance[..PACK_BITS]),
        point,
        weights: output_weights.to_vec(),
    };

    let mut claim = prove_layer(pt, shape, 0, &first_claim, &states, n_packs, outer_len);
    for step in 1..shape.depth {
        claim = prove_layer(pt, shape, step, &claim, &states, n_packs, outer_len);
    }

    // Final opening sumcheck over `log_steps + slot_bits` vars (quadratic -> count 3, eq_factor = None).
    let gamma = pt.sample();
    let open_vars = shape.log_steps + shape.slot_bits();
    let open_len = 1usize << open_vars;

    // Build per-bit-slice tables `S_z[idx]` (length `open_len`) and combined weight table `W_z[idx]`.
    let claim_seg_eq = eq_kernel(&claim.point[shape.pack_bits()..]);
    let claim_pack_eq = eq_kernel(&claim.point[..shape.pack_bits()]);
    let first_seg_eq = eq_kernel(&first_claim.point[shape.pack_bits()..]);

    // Step weights: `on_inputs[s] = claim.mu[s & 15] * claim_pack_eq[s >> 4]`, `on_inst_g[s] = gamma * inst_eq[s]`.
    let on_inputs: Vec<E> = (0..n_steps)
        .map(|s| claim.mu[s & (PACK - 1)] * claim_pack_eq[s >> PACK_BITS])
        .collect();
    let on_inst_g: Vec<E> = inst_eq.iter().map(|&e| gamma * e).collect();

    // Per-slot, per-bit weights for inputs (`first=0, count=segments`) and committed (`first=1, count=segments-1`).
    let mut slot_in = vec![[E::ZERO; 64]; n_slots];
    for (m, &sw) in claim_seg_eq.iter().enumerate().take(segments) {
        for lane in 0..STATE_LANES {
            let slot_idx = STATE_LANES * m + lane;
            for (z, dst) in slot_in[slot_idx].iter_mut().enumerate() {
                *dst = sw * claim.weights[64 * lane + z];
            }
        }
    }
    let mut slot_com = vec![[E::ZERO; 64]; n_slots];
    for (m, &sw) in first_seg_eq.iter().enumerate().take(segments - 1) {
        for lane in 0..STATE_LANES {
            let slot_idx = STATE_LANES * (1 + m) + lane;
            for (z, dst) in slot_com[slot_idx].iter_mut().enumerate() {
                *dst = sw * first_claim.weights[64 * lane + z];
            }
        }
    }

    // Maintain 64 slice tables and 64 weight tables, folding LSB-first across `open_vars` rounds.
    let mut s_tabs: Vec<Vec<E>> = (0..64)
        .map(|z| {
            q_keccak
                .iter()
                .map(|w| {
                    if ((w.0 >> z) & 1) == 1 {
                        E::ONE
                    } else {
                        E::ZERO
                    }
                })
                .collect()
        })
        .collect();
    let mut w_tabs: Vec<Vec<E>> = (0..64)
        .map(|z| {
            let mut tbl = vec![E::ZERO; open_len];
            for slot in 0..n_slots {
                let win = slot_in[slot][z];
                let wcom = slot_com[slot][z];
                if win == E::ZERO && wcom == E::ZERO {
                    continue;
                }
                let base = slot << shape.log_steps;
                for s in 0..n_steps {
                    tbl[base + s] = on_inputs[s] * win + on_inst_g[s] * wcom;
                }
            }
            tbl
        })
        .collect();

    let mut at = Vec::with_capacity(open_vars);
    for _ in 0..open_vars {
        let half = s_tabs[0].len() / 2;
        let mut c0 = E::ZERO;
        let mut c2 = E::ZERO;
        for z in 0..64 {
            let st = &s_tabs[z];
            let wt = &w_tabs[z];
            for i in 0..half {
                let s0 = st[2 * i];
                let ds = s0 + st[2 * i + 1];
                let w0 = wt[2 * i];
                let dw = w0 + wt[2 * i + 1];
                c0 += w0 * s0;
                c2 += dw * ds;
            }
        }
        pt.add_scalar(c0);
        pt.add_scalar(c2);
        let r = pt.sample();
        at.push(r);
        for z in 0..64 {
            fold_in_place(&mut s_tabs[z], r);
            fold_in_place(&mut w_tabs[z], r);
        }
    }

    let slices: Vec<E> = s_tabs.iter().map(|t| t[0]).collect();
    for &sl in &slices {
        pt.add_scalar(sl);
    }
    Ok((q_keccak, at, slices))
}

#[inline]
fn fold_in_place(table: &mut Vec<E>, r: E) {
    let half = table.len() / 2;
    for i in 0..half {
        table[i] = table[2 * i] + r * (table[2 * i] + table[2 * i + 1]);
    }
    table.truncate(half);
}

#[inline]
fn embed16(bits: u16) -> u64 {
    let mut acc = 0u64;
    for (i, &emb) in RMFE_EMBED.iter().enumerate() {
        if ((bits >> i) & 1) == 1 {
            acc ^= u64::from(emb);
        }
    }
    acc
}

#[inline]
fn clmul_u24(a: u64, b: u64) -> u64 {
    let mut acc = 0u64;
    let mut m = b;
    while m != 0 {
        let shift = m.trailing_zeros();
        acc ^= a << shift;
        m &= m - 1;
    }
    acc
}

#[allow(clippy::too_many_lines)]
fn prove_layer(
    pt: &mut ProverTranscript,
    shape: KeccakShape,
    step: usize,
    claim: &GkrClaim,
    states: &[Vec<[u64; STATE_LANES]>],
    n_packs: usize,
    outer_len: usize,
) -> GkrClaim {
    let segments = shape.segments();
    let k1_emb = embed16(0xffff);

    // Precompute pre-chi (`theta + rho + pi`) states for every segment `m` at this layer.
    let before_chi: Vec<Vec<[u64; STATE_LANES]>> = (0..segments)
        .map(|m| {
            let round_idx = shape.depth * (m + 1) - step - 1;
            states[round_idx].iter().map(keccak_linear).collect()
        })
        .collect();

    // 1. Compute the 47-coefficient RMFE product polynomial.
    let eq_point = eq_kernel(&claim.point);
    let mut product = [E::ZERO; PRODUCT_BITS];
    for m in 0..segments {
        for y in 0..n_packs {
            let eq_ym = eq_point[y | (m << shape.pack_bits())];
            let pack_states = &before_chi[m][y * PACK..(y + 1) * PACK];
            for j in 0..BITS {
                let w = eq_ym * claim.weights[j];
                if w == E::ZERO {
                    continue;
                }
                let j1 = along(j, 1);
                let j2 = along(j, 2);
                let (l0, z0) = (j / 64, j % 64);
                let (l1, z1) = (j1 / 64, j1 % 64);
                let (l2, z2) = (j2 / 64, j2 % 64);
                let mut b0 = 0u16;
                let mut b1 = 0u16;
                let mut b2 = 0u16;
                for (i, st) in pack_states.iter().enumerate() {
                    b0 |= (((st[l0] >> z0) & 1) as u16) << i;
                    b1 |= (((st[l1] >> z1) & 1) as u16) << i;
                    b2 |= (((st[l2] >> z2) & 1) as u16) << i;
                }
                let u0 = embed16(b0);
                let u1 = embed16(b1);
                let u2 = embed16(b2);
                let mut poly47 = clmul_u24(k1_emb, u0) ^ clmul_u24(k1_emb ^ u1, u2);
                while poly47 != 0 {
                    let c = poly47.trailing_zeros() as usize;
                    product[c] += w;
                    poly47 &= poly47 - 1;
                }
            }
        }
    }
    for &c in &product {
        pt.add_scalar(c);
    }

    // 2. Sample `s`, derive `mu` and `kappa`, build `T[idx][j]`.
    let mut noop = LeanVmTrace::counts_only();
    let s = layer_point_traced(pt.sample(), &mut noop);
    let mu = instance_weights_traced(s, &mut noop);
    let kappa: E = mu.iter().copied().sum();

    let mut t_grid = vec![vec![E::ZERO; BITS]; outer_len];
    for (m, seg_states) in before_chi.iter().enumerate() {
        for y in 0..n_packs {
            let idx = y | (m << shape.pack_bits());
            let pack_states = &seg_states[y * PACK..(y + 1) * PACK];
            let row = &mut t_grid[idx];
            for (i, st) in pack_states.iter().enumerate() {
                let mi = mu[i];
                for (lane, &word) in st.iter().enumerate() {
                    let mut w = word;
                    while w != 0 {
                        let z = w.trailing_zeros() as usize;
                        row[64 * lane + z] += mi;
                        w &= w - 1;
                    }
                }
            }
        }
    }

    // 3. Outer sumcheck over `claim.point.len()` vars (eq-factored quadratic -> send [c1, c2]).
    let n_outer = claim.point.len();
    let mut outer_pt = Vec::with_capacity(n_outer);
    for v in 0..n_outer {
        let half = t_grid.len() / 2;
        let eq_hi = eq_kernel(&claim.point[v + 1..]);
        let mut c1 = E::ZERO;
        let mut c2 = E::ZERO;
        for (i, &ew) in eq_hi.iter().enumerate().take(half) {
            let r0 = &t_grid[2 * i];
            let r1 = &t_grid[2 * i + 1];
            let mut sum_c1 = E::ZERO;
            let mut sum_c2 = E::ZERO;
            for j in 0..BITS {
                let w = claim.weights[j];
                if w == E::ZERO {
                    continue;
                }
                let j1 = along(j, 1);
                let j2 = along(j, 2);
                let (a0, a1, a2) = (r0[j], r0[j1], r0[j2]);
                let (d0, d1, d2) = (a0 + r1[j], a1 + r1[j1], a2 + r1[j2]);
                let p1 = kappa * d0 + (kappa + a1) * d2 + d1 * a2;
                let p2 = d1 * d2;
                sum_c1 += w * p1;
                sum_c2 += w * p2;
            }
            c1 += ew * sum_c1;
            c2 += ew * sum_c2;
        }
        pt.add_scalar(c1);
        pt.add_scalar(c2);
        let r = pt.sample();
        outer_pt.push(r);
        for i in 0..half {
            let mut folded = vec![E::ZERO; BITS];
            for (dst, (&lo, &hi)) in folded
                .iter_mut()
                .zip(t_grid[2 * i].iter().zip(&t_grid[2 * i + 1]))
            {
                *dst = lo + r * (lo + hi);
            }
            t_grid[i] = folded;
        }
        t_grid.truncate(half);
    }

    // 4. Inner sumcheck over `LOCAL_BITS = 11` vars (cubic -> send [c0, c2, c3]).
    let local_len = 1usize << LOCAL_BITS;
    let mut w_tab = vec![E::ZERO; local_len];
    let mut t0_tab = vec![E::ZERO; local_len];
    let mut t1_tab = vec![E::ZERO; local_len];
    let mut t2_tab = vec![E::ZERO; local_len];
    let t_row = &t_grid[0];
    for j in 0..BITS {
        w_tab[j] = claim.weights[j];
        t0_tab[j] = t_row[j];
        t1_tab[j] = t_row[along(j, 1)];
        t2_tab[j] = t_row[along(j, 2)];
    }

    let mut local_pt = Vec::with_capacity(LOCAL_BITS);
    for _ in 0..LOCAL_BITS {
        let half = w_tab.len() / 2;
        let mut c0 = E::ZERO;
        let mut c2 = E::ZERO;
        let mut c3 = E::ZERO;
        for i in 0..half {
            let w0 = w_tab[2 * i];
            let dw = w0 + w_tab[2 * i + 1];
            let a0 = t0_tab[2 * i];
            let d0 = a0 + t0_tab[2 * i + 1];
            let a1 = t1_tab[2 * i];
            let d1 = a1 + t1_tab[2 * i + 1];
            let a2 = t2_tab[2 * i];
            let d2 = a2 + t2_tab[2 * i + 1];
            let p0 = kappa * a0 + (kappa + a1) * a2;
            let p1 = kappa * d0 + (kappa + a1) * d2 + d1 * a2;
            let p2 = d1 * d2;
            c0 += w0 * p0;
            c2 += w0 * p2 + dw * p1;
            c3 += dw * p2;
        }
        pt.add_scalar(c0);
        pt.add_scalar(c2);
        pt.add_scalar(c3);
        let r = pt.sample();
        local_pt.push(r);
        fold_in_place(&mut w_tab, r);
        fold_in_place(&mut t0_tab, r);
        fold_in_place(&mut t1_tab, r);
        fold_in_place(&mut t2_tab, r);
    }

    let t = [t0_tab[0], t1_tab[0], t2_tab[0]];
    for &tv in &t {
        pt.add_scalar(tv);
    }

    // 5. Batch `t[0..3]` by `beta` and pull back via `linear_transpose`.
    let beta = pt.sample();
    let eq_z = eq_kernel(&local_pt[..6]);
    let eq_lane = eq_kernel(&local_pt[6..]);
    let lane_weights: [E; STATE_LANES] = core::array::from_fn(|lane| {
        let s4 = eq_lane[along(64 * lane, 4) / 64];
        let s3 = eq_lane[along(64 * lane, 3) / 64];
        eq_lane[lane] + beta * (s4 + beta * s3)
    });
    let weights: Vec<E> = (0..BITS)
        .map(|j| lane_weights[j / 64] * eq_z[j % 64])
        .collect();
    let pulled = linear_transpose_traced(&weights, &mut noop);

    GkrClaim {
        value: t[0] + beta * (t[1] + beta * t[2]),
        mu: mu.to_vec(),
        point: outer_pt,
        weights: pulled,
    }
}

/// Evaluate the claimed weighted output sum for `inputs` at `instance` and `lane_weights`.
#[must_use]
pub fn compute_keccak_output_claim(
    inputs: &[[u64; STATE_LANES]],
    instance: &[E],
    lane_weights: &[E],
) -> E {
    let inst_eq = eq_kernel(instance);
    let mut total = E::ZERO;
    for (s, inp) in inputs.iter().enumerate() {
        let mut st = *inp;
        keccak_f(&mut st);
        let mut lane_acc = E::ZERO;
        for (lane, &w) in lane_weights.iter().enumerate().take(STATE_LANES) {
            lane_acc += w * E::from(K(st[lane]));
        }
        total += inst_eq[s] * lane_acc;
    }
    total
}

/// Verify `multilinear_eval` of a 64-slice claim directly against `q_keccak` (test helper).
///
/// # Errors
/// Propagates multilinear evaluation errors.
pub fn eval_q_keccak_slices(q_keccak: &[K], point: &[E]) -> Result<Vec<E>, VerifierError> {
    let mut out = Vec::with_capacity(64);
    for z in 0..64 {
        let slice: Vec<K> = q_keccak.iter().map(|w| K((w.0 >> z) & 1)).collect();
        out.push(multilinear_eval(&slice, point)?);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::poseidon2::Digest;
    use starkryoshka_field::Fp;

    fn lcg(state: &mut u64) -> u64 {
        *state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        *state
    }

    #[test]
    fn keccak_f_matches_ethereum_empty_hash() {
        let mut state = [0u64; STATE_LANES];
        // Keccak-256("") padding: byte 0 = 0x01, byte 135 = 0x80 (lane 16 high byte).
        state[0] ^= 0x01;
        state[16] ^= 0x80u64 << 56;
        keccak_f(&mut state);
        let mut digest = [0u8; 32];
        for (dst, &lane) in digest.as_chunks_mut::<8>().0.iter_mut().zip(&state) {
            *dst = lane.to_le_bytes();
        }
        // Keccak-256("") = c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470
        let expected: [u8; 32] = [
            0xc5, 0xd2, 0x46, 0x01, 0x86, 0xf7, 0x23, 0x3c, 0x92, 0x7e, 0x7d, 0xb2, 0xdc, 0xc7,
            0x03, 0xc0, 0xe5, 0x00, 0xb6, 0x53, 0xca, 0x82, 0x27, 0x3b, 0x7b, 0xfa, 0xd8, 0x04,
            0x5d, 0x85, 0xa4, 0x70,
        ];
        assert_eq!(digest, expected);
    }

    #[test]
    fn hashcaster_keccak_gkr_roundtrip_12_layers_and_tamper() {
        let mut seed = 0x1234_5678_9ABC_DEF0;
        let shape = KeccakShape {
            log_steps: 4, // 16 real Keccak-f[1600] permutations
            depth: 12,    // 2 segments x 12 rounds = full 24-round Keccak-f[1600]
        };
        let inputs: Vec<[u64; STATE_LANES]> = (0..(1usize << shape.log_steps))
            .map(|_| core::array::from_fn(|_| lcg(&mut seed)))
            .collect();

        let iv: Digest = [
            Fp::from_u64(10),
            Fp::from_u64(20),
            Fp::from_u64(30),
            Fp::from_u64(40),
        ];
        let pub_in: Digest = [
            Fp::from_u64(50),
            Fp::from_u64(60),
            Fp::from_u64(70),
            Fp::from_u64(80),
        ];

        let mut pt = ProverTranscript::new(iv, pub_in);
        let instance = pt.samples(shape.log_steps);
        let lane_eq = eq_kernel(&pt.samples(LANE_BITS));
        let lane_w = &lane_eq[..STATE_LANES];
        let mut noop = LeanVmTrace::counts_only();
        let out_w = lane_output_weights(lane_w, &mut noop);
        let out_val = compute_keccak_output_claim(&inputs, &instance, lane_w);
        pt.add_scalar(out_val);

        let proved = prove_keccak(&mut pt, shape, &inputs, &instance, &out_w, out_val);
        assert!(proved.is_ok());
        let Ok((q_keccak, p_at, p_slices)) = proved else {
            return;
        };
        let proof = pt.into_proof();

        // Slices match actual bit-slice multilinear evaluation of q_keccak.
        assert_eq!(
            eval_q_keccak_slices(&q_keccak, &p_at).ok(),
            Some(p_slices.clone())
        );

        // Verify with full trace recording.
        let mut trace = LeanVmTrace::counts_only();
        let mut vt = Transcript::new(&proof, iv, pub_in, &mut trace, true);
        let v_inst = vt.samples(shape.log_steps);
        let v_lane_eq = eq_kernel(&vt.samples(LANE_BITS));
        let v_out_w = lane_output_weights(&v_lane_eq[..STATE_LANES], vt.trace());
        let v_out_val = vt.next_scalar().unwrap_or(E::ZERO);
        let verified = verify_keccak(&mut vt, shape, &v_inst, &v_out_w, v_out_val);
        assert_eq!(verified, Ok((p_at, p_slices)));
        assert!(vt.finish().is_ok());
        assert!(trace.stats.e_muls > 10_000);

        // Flip a byte in the proof -> must fail!
        let mut bad = proof;
        let mid = bad.len() / 2;
        bad[mid] ^= 1;
        let mut bad_trace = LeanVmTrace::counts_only();
        let mut bvt = Transcript::new(&bad, iv, pub_in, &mut bad_trace, true);
        let bi = bvt.samples(shape.log_steps);
        let ble = eq_kernel(&bvt.samples(LANE_BITS));
        let bow = lane_output_weights(&ble[..STATE_LANES], bvt.trace());
        let bov = bvt.next_scalar().unwrap_or(E::ZERO);
        assert!(verify_keccak(&mut bvt, shape, &bi, &bow, bov).is_err());
    }
}
