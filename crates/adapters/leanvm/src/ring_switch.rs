//! Ring switching mirroring `leanEthereum/leanVM` (`521e2b2`):
//! folds 64 bit-slice claims `s[0..64]` into a single dense `K`-column claim
//! `sum_u W(u) * q_keccak(u) = target`, recording every binary-field op in [`LeanVmTrace`].

use alloc::vec::Vec;

use crate::field::E;
use crate::trace::LeanVmTrace;
use crate::transcript::{ProverTranscript, Transcript, traced_poly_eval};

/// Number of bits in `K = GF(2^64)`.
pub const K_BITS: usize = 64;
/// Width of each stage of `Phi` (`8` outer `f_p` + `8` inner `g_b` challenges).
pub const RING_MAP_WIDTH: usize = 8;

/// Compute `value^(2^(8 * p))` in `E`, recording every squaring in `trace`.
fn frobenius_8_traced(mut value: E, p: usize, trace: &mut LeanVmTrace) -> E {
    for _ in 0..RING_MAP_WIDTH * p {
        value = trace.mul_e(value, value);
    }
    value
}

/// Untraced `value^(2^(8 * p))` for prover / test helpers.
#[must_use]
fn frobenius_8(mut value: E, p: usize) -> E {
    for _ in 0..RING_MAP_WIDTH * p {
        value = value.square();
    }
    value
}

/// Inner stage `Psi(v) = sum_b g_b * v^(2^b)` (traced).
fn ring_psi_traced(value: E, g: &[E], trace: &mut LeanVmTrace) -> E {
    let mut psi = E::ZERO;
    let mut power = value;
    for (idx, &g_b) in g.iter().enumerate() {
        let term = trace.mul_e(g_b, power);
        psi = trace.add_e(psi, term);
        if idx + 1 < g.len() {
            power = trace.mul_e(power, power);
        }
    }
    psi
}

/// `T = sum_i x^i Phi(s_i) = sum_p f_p (sum_i z_p^i Psi(s_i))^(2^(8p))`, traced.
fn ring_target_traced(s: &[E], f: &[E], g: &[E], trace: &mut LeanVmTrace) -> E {
    let images: Vec<E> = s
        .iter()
        .map(|&value| ring_psi_traced(value, g, trace))
        .collect();
    let mut target = E::ZERO;
    let mut z = E::GEN;
    for p in (0..RING_MAP_WIDTH).rev() {
        z = frobenius_8_traced(z, 1, trace);
        let eval = traced_poly_eval(&images, z, trace);
        let frob = frobenius_8_traced(eval, p, trace);
        let term = trace.mul_e(f[p], frob);
        target = trace.add_e(target, term);
    }
    target
}

/// Expand `Phi(v) = sum_k c_k v^(2^k)` (`c_{8p + b} = f_p * g_b^(2^(8p))`), traced.
fn ring_coefficients_traced(f: &[E], g: &[E], trace: &mut LeanVmTrace) -> Vec<E> {
    let mut coefficients = Vec::with_capacity(K_BITS);
    let mut powers = g.to_vec();
    for (p, &f_p) in f.iter().enumerate() {
        for &g_b in &powers {
            coefficients.push(trace.mul_e(f_p, g_b));
        }
        if p + 1 < f.len() {
            for g_b in &mut powers {
                *g_b = frobenius_8_traced(*g_b, 1, trace);
            }
        }
    }
    coefficients
}

/// Expand `Phi(v) = sum_k c_k v^(2^k)` (untraced, for prover weights).
#[must_use]
pub fn ring_coefficients(f: &[E], g: &[E]) -> Vec<E> {
    let mut coefficients = Vec::with_capacity(K_BITS);
    let mut powers = g.to_vec();
    for &f_p in f {
        coefficients.extend(powers.iter().map(|&g_b| f_p * g_b));
        for g_b in &mut powers {
            *g_b = frobenius_8(*g_b, 1);
        }
    }
    coefficients
}

/// Evaluate `W(r_prime) = Phi(eq(r, r_prime)) = sum_k c_k prod_n (1 + r_n^(2^k) + r'_n)`, traced.
pub fn ring_weight_traced(
    r: &[E],
    r_prime: &[E],
    coefficients: &[E],
    trace: &mut LeanVmTrace,
) -> E {
    let mut total = E::ZERO;
    let mut frobenius = r.to_vec();
    for (k, &c) in coefficients.iter().enumerate() {
        let mut product = c;
        for (value, &challenge) in frobenius.iter_mut().zip(r_prime) {
            let sum1 = trace.add_e(E::ONE, *value);
            let factor = trace.add_e(sum1, challenge);
            product = trace.mul_e(product, factor);
            if k + 1 < coefficients.len() {
                *value = trace.mul_e(*value, *value);
            }
        }
        total = trace.add_e(total, product);
    }
    total
}

/// Compute the dense prover weight vector `W(u) = Phi(eq(point, u))` for all `u < 2^point.len()`.
#[must_use]
pub fn ring_weight_table(point: &[E], f: &[E], g: &[E]) -> Vec<E> {
    let eq = crate::multilinear::eq_kernel(point);
    let coeffs = ring_coefficients(f, g);
    eq.into_iter()
        .map(|v| {
            let mut acc = E::ZERO;
            let mut power = v;
            for &c in &coeffs {
                acc += c * power;
                power = power.square();
            }
            acc
        })
        .collect()
}

/// Prover-side ring switch: samples `(f, g)` from `ProverTranscript` and returns `(target, weights)`.
#[must_use]
pub fn prove_ring_switch(point: &[E], slices: &[E], pt: &mut ProverTranscript) -> (E, Vec<E>) {
    let challenges = pt.samples(2 * RING_MAP_WIDTH);
    let (f, g) = challenges.split_at(RING_MAP_WIDTH);
    let mut noop = LeanVmTrace::counts_only();
    let target = ring_target_traced(slices, f, g, &mut noop);
    let weights = ring_weight_table(point, f, g);
    (target, weights)
}

/// Verifier-side ring switch (traced): samples `(f, g)` from `transcript`, computes the
/// dense target `T = sum_i x^i Phi(s_i)` and returns `(target, point, coefficients)` so the
/// caller can evaluate `ring_weight_traced(&point, r_prime, &coefficients, trace)` during WHIR.
#[must_use]
pub fn verify_ring_switch(
    point: Vec<E>,
    slices: &[E],
    transcript: &mut Transcript<'_, '_>,
) -> (E, Vec<E>, Vec<E>) {
    let challenges = transcript.samples(2 * RING_MAP_WIDTH);
    let (f, g) = challenges.split_at(RING_MAP_WIDTH);
    let coefficients = ring_coefficients_traced(f, g, transcript.trace());
    let target = ring_target_traced(slices, f, g, transcript.trace());
    (target, point, coefficients)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::K;
    use crate::multilinear::{dot, multilinear_eval, poly_eval};
    use crate::poseidon2::Digest;
    use crate::transcript::ProverTranscript;
    use starkryoshka_field::Fp;

    fn lcg(state: &mut u64) -> u64 {
        *state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        *state
    }

    fn rand_e(state: &mut u64) -> E {
        E::new(lcg(state), lcg(state), lcg(state))
    }

    #[test]
    fn target_and_coefficients_expand_the_map() {
        let mut seed = 0x9E37_79B9_7F4A_7C15;
        let challenges: Vec<E> = (0..2 * RING_MAP_WIDTH).map(|_| rand_e(&mut seed)).collect();
        let (f, g) = challenges.split_at(RING_MAP_WIDTH);
        let mut trace = LeanVmTrace::counts_only();
        let coefficients = ring_coefficients_traced(f, g, &mut trace);
        assert_eq!(coefficients, ring_coefficients(f, g));

        let s: Vec<E> = (0..K_BITS).map(|_| rand_e(&mut seed)).collect();
        let mut expanded = Vec::with_capacity(K_BITS);
        for &value in &s {
            let mut power = value;
            let mut image = E::ZERO;
            for &c in &coefficients {
                image += c * power;
                power = power.square();
            }
            expanded.push(image);
        }
        assert_eq!(
            ring_target_traced(&s, f, g, &mut trace),
            poly_eval(&expanded, E::GEN)
        );
    }

    #[test]
    fn ring_switch_dense_claim_matches_slices() {
        let mut seed = 0xDEAD_BEEF_CAFE_BABE;
        let vars = 6;
        let n = 1usize << vars;
        let col: Vec<K> = (0..n).map(|_| K(lcg(&mut seed))).collect();
        let point: Vec<E> = (0..vars).map(|_| rand_e(&mut seed)).collect();
        let r_prime: Vec<E> = (0..vars).map(|_| rand_e(&mut seed)).collect();

        // Compute the 64 bit-slice evaluations at `point`.
        let slices: Vec<E> = (0..K_BITS)
            .map(|bit| {
                let slice_vals: Vec<K> = col.iter().map(|w| K((w.0 >> bit) & 1)).collect();
                multilinear_eval(&slice_vals, &point).unwrap_or(E::ZERO)
            })
            .collect();

        let iv: Digest = [
            Fp::from_u64(1),
            Fp::from_u64(2),
            Fp::from_u64(3),
            Fp::from_u64(4),
        ];
        let pub_in: Digest = [
            Fp::from_u64(5),
            Fp::from_u64(6),
            Fp::from_u64(7),
            Fp::from_u64(8),
        ];
        let mut pt = ProverTranscript::new(iv, pub_in);
        let (p_target, p_weights) = prove_ring_switch(&point, &slices, &mut pt);

        // Dense inner product `<W, col>` equals `p_target`!
        let col_e: Vec<E> = col.iter().map(|&k| E::from(k)).collect();
        assert_eq!(dot(&p_weights, &col_e), p_target);

        // Verifier replays identically and `ring_weight_traced` matches `multilinear_eval(&p_weights, &r_prime)`.
        let proof = pt.into_proof();
        let mut trace = LeanVmTrace::counts_only();
        let mut vt = Transcript::new(&proof, iv, pub_in, &mut trace, true);
        let (v_target, v_point, v_coeffs) = verify_ring_switch(point, &slices, &mut vt);
        assert_eq!(v_target, p_target);

        let w_at_rp = ring_weight_traced(&v_point, &r_prime, &v_coeffs, vt.trace());
        let expected = multilinear_eval(&p_weights, &r_prime).unwrap_or(E::ZERO);
        assert_eq!(w_at_rp, expected);
        assert!(vt.finish().is_ok());
        assert!(trace.stats.e_muls > 0);
    }
}
