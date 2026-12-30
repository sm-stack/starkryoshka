//! Prover-only acceleration. No pointer arguments or caller-side feature contracts.
#![deny(unsafe_op_in_unsafe_fn, missing_docs)]

/// Whether this processor supports carry-less multiplication.
#[inline]
pub fn has_products() -> bool {
    #[cfg(target_arch = "aarch64")]
    {
        std::arch::is_aarch64_feature_detected!("aes")
            && std::arch::is_aarch64_feature_detected!("pmull")
    }
    #[cfg(target_arch = "x86_64")]
    {
        std::arch::is_x86_feature_detected!("pclmulqdq")
    }
    #[cfg(not(any(target_arch = "aarch64", target_arch = "x86_64")))]
    {
        false
    }
}

/// Return the unreduced 64-by-64 binary products, or `None` on a scalar CPU.
#[inline]
pub fn products<const N: usize>(a: [u64; N], b: [u64; N]) -> Option<[u128; N]> {
    #[cfg(target_arch = "aarch64")]
    if has_products() {
        // SAFETY: PMULL and PMULL2 are both available.
        return Some(unsafe { arm_products(a, b) });
    }
    #[cfg(target_arch = "x86_64")]
    if has_products() {
        // SAFETY: PCLMULQDQ was detected and SSE2 is baseline on x86-64.
        return Some(unsafe { x86_products(a, b) });
    }
    let _ = (a, b);
    None
}

#[cfg(target_arch = "aarch64")]
#[inline]
#[target_feature(enable = "aes")]
fn arm_products<const N: usize>(a: [u64; N], b: [u64; N]) -> [u128; N] {
    use std::arch::aarch64::{vdupq_n_u64, vmull_high_p64, vmull_p64, vsetq_lane_u64};
    let mut out = [0; N];
    let pair = |v: &[u64; N], i: usize| {
        std::arch::aarch64::vreinterpretq_p64_u64(vsetq_lane_u64::<1>(v[i + 1], vdupq_n_u64(v[i])))
    };
    for i in (0..N / 2 * 2).step_by(2) {
        out[i] = vmull_p64(a[i], b[i]);
        out[i + 1] = vmull_high_p64(pair(&a, i), pair(&b, i));
    }
    if N % 2 == 1 {
        out[N - 1] = vmull_p64(a[N - 1], b[N - 1]);
    }
    out
}

#[cfg(target_arch = "x86_64")]
#[inline]
#[target_feature(enable = "pclmulqdq")]
fn x86_products<const N: usize>(a: [u64; N], b: [u64; N]) -> [u128; N] {
    use std::arch::x86_64::{
        _mm_clmulepi64_si128, _mm_cvtsi64_si128, _mm_cvtsi128_si64, _mm_srli_si128,
    };
    core::array::from_fn(|i| {
        let v = _mm_clmulepi64_si128::<0>(
            _mm_cvtsi64_si128(a[i] as i64),
            _mm_cvtsi64_si128(b[i] as i64),
        );
        let lo = _mm_cvtsi128_si64(v) as u64;
        let hi = _mm_cvtsi128_si64(_mm_srli_si128::<8>(v)) as u64;
        u128::from(lo) | u128::from(hi) << 64
    })
}

/// Apply `lo ^= hi * twist; hi ^= lo` over GF(2^64) to a whole butterfly.
/// Returns false without writing on unsupported CPUs or mismatched/odd lengths.
#[inline]
pub fn butterfly_pmull(lo: &mut [u64], hi: &mut [u64], twist: u64) -> bool {
    if lo.len() != hi.len() || !lo.len().is_multiple_of(2) {
        return false;
    }
    #[cfg(any(target_arch = "aarch64", target_arch = "x86_64"))]
    if has_products() {
        // SAFETY: has_products checks the required instruction set. The
        // two exclusive slices have equal lengths and hold complete pairs.
        unsafe { butterfly(lo, hi, twist) };
        return true;
    }
    let _ = twist;
    false
}

// The high half wraps by 1 + X + X^3 + X^4. Its four overflow bits
// wrap once more. Fold both at once, using (1 + X)(1 + X^3).
#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "aes")]
fn butterfly(lo: &mut [u64], hi: &mut [u64], twist: u64) {
    use std::arch::aarch64::*;
    let twists = vreinterpretq_p64_u64(vdupq_n_u64(twist));
    for (a, b) in lo
        .as_chunks_mut::<2>()
        .0
        .iter_mut()
        .zip(hi.as_chunks_mut::<2>().0)
    {
        // SAFETY: each array contains exactly two accessible u64 lanes.
        let (x, y) = unsafe { (vld1q_u64(a.as_ptr()), vld1q_u64(b.as_ptr())) };
        let even = vreinterpretq_u64_p128(vmull_p64(vgetq_lane_u64::<0>(y), twist));
        let odd = vreinterpretq_u64_p128(vmull_high_p64(vreinterpretq_p64_u64(y), twists));
        let l = vuzp1q_u64(even, odd);
        let h = vuzp2q_u64(even, odd);
        let spill = veorq_u64(
            vshrq_n_u64::<63>(h),
            veorq_u64(vshrq_n_u64::<61>(h), vshrq_n_u64::<60>(h)),
        );
        let v = veorq_u64(h, spill);
        let t = veorq_u64(v, vshlq_n_u64::<1>(v));
        let out = veorq_u64(veorq_u64(x, l), veorq_u64(t, vshlq_n_u64::<3>(t)));
        // SAFETY: both arrays are exclusive and each store writes two lanes.
        unsafe {
            vst1q_u64(a.as_mut_ptr(), out);
            vst1q_u64(b.as_mut_ptr(), veorq_u64(y, out));
        }
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "pclmulqdq")]
fn butterfly(lo: &mut [u64], hi: &mut [u64], twist: u64) {
    use std::arch::x86_64::*;
    let multiplier = _mm_cvtsi64_si128(twist as i64);
    for (a, b) in lo
        .as_chunks_mut::<2>()
        .0
        .iter_mut()
        .zip(hi.as_chunks_mut::<2>().0)
    {
        // SAFETY: unaligned loads of 16 bytes from two-element arrays.
        let (x, y) = unsafe {
            (
                _mm_loadu_si128(a.as_ptr().cast()),
                _mm_loadu_si128(b.as_ptr().cast()),
            )
        };
        let even = _mm_clmulepi64_si128::<0>(y, multiplier);
        let odd = _mm_clmulepi64_si128::<1>(y, multiplier);
        let l = _mm_unpacklo_epi64(even, odd);
        let h = _mm_unpackhi_epi64(even, odd);
        let spill = _mm_xor_si128(
            _mm_srli_epi64::<63>(h),
            _mm_xor_si128(_mm_srli_epi64::<61>(h), _mm_srli_epi64::<60>(h)),
        );
        let v = _mm_xor_si128(h, spill);
        let t = _mm_xor_si128(v, _mm_slli_epi64::<1>(v));
        let out = _mm_xor_si128(
            _mm_xor_si128(x, l),
            _mm_xor_si128(t, _mm_slli_epi64::<3>(t)),
        );
        // SAFETY: both exclusive arrays have 16 writable bytes.
        unsafe {
            _mm_storeu_si128(a.as_mut_ptr().cast(), out);
            _mm_storeu_si128(b.as_mut_ptr().cast(), _mm_xor_si128(y, out));
        }
    }
}

#[test]
fn butterfly_matches_polynomial_multiplication() {
    let mut state = 0x91b4_fd31_5fac_0913u64;
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    let edges = [0, 1, u64::MAX, 1 << 63];
    let twists: [u64; 128] = core::array::from_fn(|_| next());
    for twist in edges.into_iter().chain(twists) {
        let mut a: [u64; 96] = core::array::from_fn(|_| next());
        let mut b: [u64; 96] = core::array::from_fn(|_| next());
        b[..4].copy_from_slice(&edges);
        let (mut x, mut y) = (a, b);
        let used = butterfly_pmull(&mut a, &mut b, twist);
        assert_eq!(used, has_products());
        if used {
            for (lo, hi) in x.iter_mut().zip(&mut y) {
                let mut t = twist;
                for bit in 0..64 {
                    if *hi >> bit & 1 == 1 {
                        *lo ^= t;
                    }
                    t = (t << 1) ^ ((t >> 63) * 0x1b);
                }
                *hi ^= *lo;
            }
        }
        assert_eq!((a, b), (x, y));
    }
    let mut a = [1, 2, 3];
    let mut b = [4, 5, 6];
    assert!(!butterfly_pmull(&mut a, &mut b, 1));
    assert!(!butterfly_pmull(&mut a[..2], &mut b, 1));
    assert_eq!((a, b), ([1, 2, 3], [4, 5, 6]));
}

/// Apply two independent Keccak-f permutations. Returns false and leaves the
/// states untouched if the caller needs to run the portable implementation.
#[inline]
pub fn keccak_pair(states: &mut [[u64; 25]; 2], round_constants: &[u64; 24]) -> bool {
    #[cfg(target_arch = "aarch64")]
    if std::arch::is_aarch64_feature_detected!("sha3") {
        // SAFETY: all SHA3 vector instructions are covered by this feature.
        unsafe { paired(states, round_constants) };
        return true;
    }
    let _ = (states, round_constants);
    false
}

// Keep the Rho and Pi rotations visible as immediates to the compiler.
#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "sha3")]
fn paired([a, b]: &mut [[u64; 25]; 2], rc: &[u64; 24]) {
    use std::arch::aarch64::*;
    let mut s: [uint64x2_t; 25] =
        core::array::from_fn(|i| vsetq_lane_u64::<1>(b[i], vdupq_n_u64(a[i])));
    let chi1 = |a, b, c| vbcaxq_u64(a, c, b);
    let mut a00 = s[0];
    let mut a01 = s[1];
    let mut a02 = s[2];
    let mut a03 = s[3];
    let mut a04 = s[4];
    let mut a05 = s[5];
    let mut a06 = s[6];
    let mut a07 = s[7];
    let mut a08 = s[8];
    let mut a09 = s[9];
    let mut a10 = s[10];
    let mut a11 = s[11];
    let mut a12 = s[12];
    let mut a13 = s[13];
    let mut a14 = s[14];
    let mut a15 = s[15];
    let mut a16 = s[16];
    let mut a17 = s[17];
    let mut a18 = s[18];
    let mut a19 = s[19];
    let mut a20 = s[20];
    let mut a21 = s[21];
    let mut a22 = s[22];
    let mut a23 = s[23];
    let mut a24 = s[24];

    for &rc in rc {
        let c0 = veor3q_u64(veor3q_u64(a00, a05, a10), a15, a20);
        let c1 = veor3q_u64(veor3q_u64(a01, a06, a11), a16, a21);
        let c2 = veor3q_u64(veor3q_u64(a02, a07, a12), a17, a22);
        let c3 = veor3q_u64(veor3q_u64(a03, a08, a13), a18, a23);
        let c4 = veor3q_u64(veor3q_u64(a04, a09, a14), a19, a24);

        let d0 = vrax1q_u64(c4, c1);
        let d1 = vrax1q_u64(c0, c2);
        let d2 = vrax1q_u64(c1, c3);
        let d3 = vrax1q_u64(c2, c4);
        let d4 = vrax1q_u64(c3, c0);

        let b00 = veorq_u64(a00, d0);
        let b10 = vxarq_u64::<63>(a01, d1);
        let b20 = vxarq_u64::<2>(a02, d2);
        let b05 = vxarq_u64::<36>(a03, d3);
        let b15 = vxarq_u64::<37>(a04, d4);

        let b16 = vxarq_u64::<28>(a05, d0);
        let b01 = vxarq_u64::<20>(a06, d1);
        let b11 = vxarq_u64::<58>(a07, d2);
        let b21 = vxarq_u64::<9>(a08, d3);
        let b06 = vxarq_u64::<44>(a09, d4);

        let b07 = vxarq_u64::<61>(a10, d0);
        let b17 = vxarq_u64::<54>(a11, d1);
        let b02 = vxarq_u64::<21>(a12, d2);
        let b12 = vxarq_u64::<39>(a13, d3);
        let b22 = vxarq_u64::<25>(a14, d4);

        let b23 = vxarq_u64::<23>(a15, d0);
        let b08 = vxarq_u64::<19>(a16, d1);
        let b18 = vxarq_u64::<49>(a17, d2);
        let b03 = vxarq_u64::<43>(a18, d3);
        let b13 = vxarq_u64::<56>(a19, d4);

        let b14 = vxarq_u64::<46>(a20, d0);
        let b24 = vxarq_u64::<62>(a21, d1);
        let b09 = vxarq_u64::<3>(a22, d2);
        let b19 = vxarq_u64::<8>(a23, d3);
        let b04 = vxarq_u64::<50>(a24, d4);

        a00 = veorq_u64(chi1(b00, b01, b02), vdupq_n_u64(rc));
        a01 = chi1(b01, b02, b03);
        a02 = chi1(b02, b03, b04);
        a03 = chi1(b03, b04, b00);
        a04 = chi1(b04, b00, b01);

        a05 = chi1(b05, b06, b07);
        a06 = chi1(b06, b07, b08);
        a07 = chi1(b07, b08, b09);
        a08 = chi1(b08, b09, b05);
        a09 = chi1(b09, b05, b06);

        a10 = chi1(b10, b11, b12);
        a11 = chi1(b11, b12, b13);
        a12 = chi1(b12, b13, b14);
        a13 = chi1(b13, b14, b10);
        a14 = chi1(b14, b10, b11);

        a15 = chi1(b15, b16, b17);
        a16 = chi1(b16, b17, b18);
        a17 = chi1(b17, b18, b19);
        a18 = chi1(b18, b19, b15);
        a19 = chi1(b19, b15, b16);

        a20 = chi1(b20, b21, b22);
        a21 = chi1(b21, b22, b23);
        a22 = chi1(b22, b23, b24);
        a23 = chi1(b23, b24, b20);
        a24 = chi1(b24, b20, b21);
    }

    s[0] = a00;
    s[1] = a01;
    s[2] = a02;
    s[3] = a03;
    s[4] = a04;
    s[5] = a05;
    s[6] = a06;
    s[7] = a07;
    s[8] = a08;
    s[9] = a09;
    s[10] = a10;
    s[11] = a11;
    s[12] = a12;
    s[13] = a13;
    s[14] = a14;
    s[15] = a15;
    s[16] = a16;
    s[17] = a17;
    s[18] = a18;
    s[19] = a19;
    s[20] = a20;
    s[21] = a21;
    s[22] = a22;
    s[23] = a23;
    s[24] = a24;
    for i in 0..25 {
        a[i] = vgetq_lane_u64::<0>(s[i]);
        b[i] = vgetq_lane_u64::<1>(s[i]);
    }
}

#[test]
fn carryless_products_match_shift_and_xor() {
    let a = std::hint::black_box([1 << 63, u64::MAX, 0x91b4_fd31_5fac_0913]);
    let b = [1 << 63, 3, 0xfee2_3064_5ad6_1234];
    let actual = products(a, b);
    #[cfg(all(target_arch = "x86_64", target_feature = "pclmulqdq"))]
    assert!(actual.is_some(), "PCLMULQDQ build took the scalar fallback");

    let expected = core::array::from_fn(|i| {
        (0..64)
            .filter(|&bit| b[i] >> bit & 1 != 0)
            .fold(0, |sum, bit| sum ^ (u128::from(a[i]) << bit))
    });
    assert_eq!(actual, has_products().then_some(expected));
}
