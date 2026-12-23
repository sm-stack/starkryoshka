//! Binary tower arithmetic matching `leanEthereum/leanVM` (`521e2b2`):
//! `K = GF(2)[x]/(x^64 + x^4 + x^3 + x + 1)` and `E = K[y]/(y^3 + y + 1)`.

use alloc::vec::Vec;
use core::iter::{self, Product, Sum};
use core::ops::{Add, AddAssign, Mul, MulAssign};

/// Low 64 bits of a 64×64 carry-less product using 4-bit-spaced integer multiplication.
const fn clmul_low(a: u64, b: u64) -> u64 {
    const M0: u64 = 0x1111_1111_1111_1111;
    const M1: u64 = M0 << 1;
    const M2: u64 = M0 << 2;
    const M3: u64 = M0 << 3;
    let (x0, x1, x2, x3) = (a & M0, a & M1, a & M2, a & M3);
    let (y0, y1, y2, y3) = (b & M0, b & M1, b & M2, b & M3);
    let z0 = x0.wrapping_mul(y0) ^ x1.wrapping_mul(y3) ^ x2.wrapping_mul(y2) ^ x3.wrapping_mul(y1);
    let z1 = x0.wrapping_mul(y1) ^ x1.wrapping_mul(y0) ^ x2.wrapping_mul(y3) ^ x3.wrapping_mul(y2);
    let z2 = x0.wrapping_mul(y2) ^ x1.wrapping_mul(y1) ^ x2.wrapping_mul(y0) ^ x3.wrapping_mul(y3);
    let z3 = x0.wrapping_mul(y3) ^ x1.wrapping_mul(y2) ^ x2.wrapping_mul(y1) ^ x3.wrapping_mul(y0);
    (z0 & M0) | (z1 & M1) | (z2 & M2) | (z3 & M3)
}

/// Full 128-bit carry-less product of two 64-bit binary polynomials.
#[must_use]
pub const fn clmul(a: u64, b: u64) -> u128 {
    let low = clmul_low(a, b);
    let high = clmul_low(a.reverse_bits(), b.reverse_bits()).reverse_bits() >> 1;
    ((high as u128) << 64) | (low as u128)
}

/// Carry-less square: spreads the 64 bits of `a` into the even bit positions of a `u128`.
#[allow(clippy::cast_lossless)]
const fn spread(a: u64) -> u128 {
    let mut x = a as u128;
    x = (x | (x << 32)) & 0x0000_0000_FFFF_FFFF_0000_0000_FFFF_FFFF;
    x = (x | (x << 16)) & 0x0000_FFFF_0000_FFFF_0000_FFFF_0000_FFFF;
    x = (x | (x << 8)) & 0x00FF_00FF_00FF_00FF_00FF_00FF_00FF_00FF;
    x = (x | (x << 4)) & 0x0F0F_0F0F_0F0F_0F0F_0F0F_0F0F_0F0F_0F0F;
    x = (x | (x << 2)) & 0x3333_3333_3333_3333_3333_3333_3333_3333;
    (x | (x << 1)) & 0x5555_5555_5555_5555_5555_5555_5555_5555
}

/// Reduce a 128-bit carry-less product modulo `x^64 + x^4 + x^3 + x + 1`.
#[must_use]
#[allow(clippy::cast_possible_truncation)]
pub const fn reduce(p: u128) -> u64 {
    let lo = p as u64;
    let hi = (p >> 64) as u64;
    let spill = (hi >> 63) ^ (hi >> 61) ^ (hi >> 60);
    let v = hi ^ spill;
    lo ^ v ^ (v << 1) ^ (v << 3) ^ (v << 4)
}

/// Multiply two elements of `K`.
#[must_use]
pub const fn base_mul(left: u64, right: u64) -> u64 {
    reduce(clmul(left, right))
}

/// Base binary field `K = GF(2)[x]/(x^64 + x^4 + x^3 + x + 1)`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct K(pub u64);

impl K {
    /// Additive identity.
    pub const ZERO: Self = Self(0);
    /// Multiplicative identity.
    pub const ONE: Self = Self(1);

    /// Little-endian 8-byte wire representation.
    #[must_use]
    pub const fn to_bytes(self) -> [u8; 8] {
        self.0.to_le_bytes()
    }

    /// Parse a little-endian 8-byte word.
    #[must_use]
    pub const fn from_bytes(bytes: [u8; 8]) -> Self {
        Self(u64::from_le_bytes(bytes))
    }

    /// Field square in `K`.
    #[must_use]
    pub const fn square(self) -> Self {
        Self(reduce(spread(self.0)))
    }

    /// Multiplicative inverse `self^(2^64 - 2)` via Itoh-Tsujii; maps zero to zero.
    #[must_use]
    pub fn inv(self) -> Self {
        let sq = |mut v: Self, n: u32| {
            for _ in 0..n {
                v = v.square();
            }
            v
        };
        let t1 = self;
        let t2 = sq(t1, 1) * t1;
        let t3 = sq(t2, 1) * t1;
        let t6 = sq(t3, 3) * t3;
        let t12 = sq(t6, 6) * t6;
        let t24 = sq(t12, 12) * t12;
        let t48 = sq(t24, 24) * t24;
        let t60 = sq(t48, 12) * t12;
        let t63 = sq(t60, 3) * t3;
        sq(t63, 1)
    }
}

impl Add for K {
    type Output = Self;
    #[allow(clippy::suspicious_arithmetic_impl)]
    fn add(self, rhs: Self) -> Self {
        Self(self.0 ^ rhs.0)
    }
}

impl AddAssign for K {
    #[allow(clippy::suspicious_op_assign_impl)]
    fn add_assign(&mut self, rhs: Self) {
        self.0 ^= rhs.0;
    }
}

impl Mul for K {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        Self(base_mul(self.0, rhs.0))
    }
}

impl MulAssign for K {
    fn mul_assign(&mut self, rhs: Self) {
        self.0 = base_mul(self.0, rhs.0);
    }
}

/// Cubic binary extension `E = K[y]/(y^3 + y + 1)` (192-bit challenge field).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct E {
    /// Constant limb in `K`.
    pub c0: u64,
    /// `y` limb in `K`.
    pub c1: u64,
    /// `y^2` limb in `K`.
    pub c2: u64,
}

impl E {
    /// Additive identity.
    pub const ZERO: Self = Self::new(0, 0, 0);
    /// Multiplicative identity.
    pub const ONE: Self = Self::new(1, 0, 0);
    /// Multiplicative generator `g = x` of `K*`.
    pub const GEN: Self = Self::new(2, 0, 0);

    /// Construct from three `K` limbs.
    #[must_use]
    pub const fn new(c0: u64, c1: u64, c2: u64) -> Self {
        Self { c0, c1, c2 }
    }

    /// Serialize as 24 little-endian bytes (`c0`, `c1`, `c2`).
    #[must_use]
    pub const fn to_bytes(self) -> [u8; 24] {
        let a = self.c0.to_le_bytes();
        let b = self.c1.to_le_bytes();
        let c = self.c2.to_le_bytes();
        [
            a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], b[0], b[1], b[2], b[3], b[4], b[5],
            b[6], b[7], c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7],
        ]
    }

    /// Deserialize from 24 little-endian bytes.
    #[must_use]
    pub const fn from_bytes(bytes: [u8; 24]) -> Self {
        let c0 = u64::from_le_bytes([
            bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
        ]);
        let c1 = u64::from_le_bytes([
            bytes[8], bytes[9], bytes[10], bytes[11], bytes[12], bytes[13], bytes[14], bytes[15],
        ]);
        let c2 = u64::from_le_bytes([
            bytes[16], bytes[17], bytes[18], bytes[19], bytes[20], bytes[21], bytes[22], bytes[23],
        ]);
        Self::new(c0, c1, c2)
    }

    /// Return the three `K` limbs as an array.
    #[must_use]
    pub const fn limbs(self) -> [u64; 3] {
        [self.c0, self.c1, self.c2]
    }

    /// Field square in `E` (`y^4 = y^2 + y`).
    #[must_use]
    pub const fn square(self) -> Self {
        let s0 = spread(self.c0);
        let s1 = spread(self.c1);
        let s2 = spread(self.c2);
        Self::new(reduce(s0), reduce(s2), reduce(s1 ^ s2))
    }

    /// Frobenius endomorphism `self^(2^64)`.
    #[must_use]
    pub const fn frobenius(self) -> Self {
        Self::new(self.c0, self.c2, self.c1 ^ self.c2)
    }

    /// Exponentiation by a `u64`.
    #[must_use]
    pub fn pow(self, mut exponent: u64) -> Self {
        let mut base = self;
        let mut out = Self::ONE;
        while exponent != 0 {
            if exponent & 1 == 1 {
                out *= base;
            }
            base = base.square();
            exponent >>= 1;
        }
        out
    }

    /// Multiplicative inverse in `E` via norm down to `K`; maps zero to zero.
    #[must_use]
    pub fn inv(self) -> Self {
        let conjugate = self.frobenius();
        let m = conjugate * conjugate.frobenius();
        let norm = self * m;
        m * Self::from(K(norm.c0).inv())
    }
}

impl From<K> for E {
    fn from(value: K) -> Self {
        Self::new(value.0, 0, 0)
    }
}

impl Add for E {
    type Output = Self;
    #[allow(clippy::suspicious_arithmetic_impl)]
    fn add(self, rhs: Self) -> Self {
        Self::new(self.c0 ^ rhs.c0, self.c1 ^ rhs.c1, self.c2 ^ rhs.c2)
    }
}

impl AddAssign for E {
    fn add_assign(&mut self, rhs: Self) {
        self.c0 ^= rhs.c0;
        self.c1 ^= rhs.c1;
        self.c2 ^= rhs.c2;
    }
}

impl Mul for E {
    type Output = Self;
    /// Karatsuba multiplication in `K[y]/(y^3 + y + 1)` using 6 `clmul` operations.
    fn mul(self, rhs: Self) -> Self {
        let (p0, p1, p2) = (
            clmul(self.c0, rhs.c0),
            clmul(self.c1, rhs.c1),
            clmul(self.c2, rhs.c2),
        );
        let e1 = clmul(self.c0 ^ self.c1, rhs.c0 ^ rhs.c1) ^ p0 ^ p1;
        let e2 = clmul(self.c0 ^ self.c2, rhs.c0 ^ rhs.c2) ^ p0 ^ p2 ^ p1;
        let e3 = clmul(self.c1 ^ self.c2, rhs.c1 ^ rhs.c2) ^ p1 ^ p2;
        Self::new(reduce(p0 ^ e3), reduce(e1 ^ e3 ^ p2), reduce(e2 ^ p2))
    }
}

impl Mul<K> for E {
    type Output = Self;
    fn mul(self, rhs: K) -> Self {
        Self::new(
            base_mul(self.c0, rhs.0),
            base_mul(self.c1, rhs.0),
            base_mul(self.c2, rhs.0),
        )
    }
}

impl MulAssign for E {
    fn mul_assign(&mut self, rhs: Self) {
        *self = *self * rhs;
    }
}

impl Sum for E {
    fn sum<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::ZERO, Add::add)
    }
}

impl<'a> Sum<&'a E> for E {
    fn sum<I: Iterator<Item = &'a E>>(iter: I) -> Self {
        iter.copied().sum()
    }
}

impl Product for E {
    fn product<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::ONE, Mul::mul)
    }
}

impl<'a> Product<&'a E> for E {
    fn product<I: Iterator<Item = &'a E>>(iter: I) -> Self {
        iter.copied().product()
    }
}

/// `[1, base, base^2, ...]`, `count` elements.
#[must_use]
pub fn powers(base: E, count: usize) -> Vec<E> {
    iter::successors(Some(E::ONE), |&power| Some(power * base))
        .take(count)
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    const K_VECTORS: [(u64, u64, u64); 3] = [
        (
            0x0109_0913_877e_d8ed,
            0x66ab_35ac_2768_468f,
            0x50c4_519d_c383_744a,
        ),
        (
            0xa771_5ae1_8f12_a3b5,
            0x0574_3059_f43f_a4f5,
            0xeb64_cd9c_d9cd_a6df,
        ),
        (
            0xbd3e_fb47_05e7_9ddd,
            0x3aff_6186_04de_4ae0,
            0xc3d7_a95f_a9cb_59bb,
        ),
    ];

    type RefVec = ([u64; 3], [u64; 3], [u64; 3], [u64; 3]);
    const E_VECTORS: [RefVec; 4] = [
        (
            [
                0x950e_87d7_f560_6615,
                0x2c61_275c_9e6b_6cf8,
                0x1f00_bca0_042d_b923,
            ],
            [
                0x6dbc_a290_a9ea_b706,
                0x4c10_a4fe_30cf_fdda,
                0xf26f_ff4c_c4fd_394d,
            ],
            [
                0x888a_0fc3_5aba_f5f6,
                0x68a8_4cbc_132b_0649,
                0x9fde_af61_3003_cabe,
            ],
            [
                0x8fba_131a_d5d4_6b8c,
                0x1c17_0457_f537_a805,
                0x3632_cc09_8ca1_5135,
            ],
        ),
        (
            [
                0x6814_a2bc_786a_6d2d,
                0xa26b_351e_6c80_42c5,
                0x5476_0e7f_bc05_1c6c,
            ],
            [
                0xd4c0_8880_a5a4_666d,
                0x2961_0ae0_eed8_f1e7,
                0xc34b_d8e2_fe52_13e5,
            ],
            [
                0x2ad3_22eb_f2f9_043b,
                0x8ac8_00aa_6715_4c80,
                0x6d0f_7665_1d3c_4d0c,
            ],
            [
                0xcf80_0ef2_b83b_b43a,
                0xefe1_c6cd_064d_d44c,
                0x57dc_5c7a_60e2_981b,
            ],
        ),
        (
            [
                0x6c50_afb6_e9fb_123d,
                0x6f28_d015_a2aa_0b9d,
                0x4e38_5994_ebac_94af,
            ],
            [
                0x194f_9545_adba_52ce,
                0xc675_ce05_588f_882f,
                0x57de_8c05_1d4b_7ef2,
            ],
            [
                0xea6b_9f9d_23d4_a1ff,
                0xd82a_a605_8c43_1457,
                0x5fd4_d8fd_a2f1_e74a,
            ],
            [
                0x8f30_fe43_aa05_b396,
                0xe359_3591_eccd_9efe,
                0x7c5a_1b12_8788_c51f,
            ],
        ),
        (
            [
                0xd998_efd8_2733_e933,
                0x6df2_16c3_3f8f_3201,
                0x11dc_6f3f_cb57_d5d8,
            ],
            [
                0x8860_a847_2202_5e05,
                0x3317_6469_aa6e_f630,
                0x6075_07eb_c5b8_64d7,
            ],
            [
                0xfa3a_0d66_cdfb_c1b3,
                0xbd47_bd33_43aa_d307,
                0xdaf5_0186_477f_6a77,
            ],
            [
                0x69c8_d8c2_4f41_6884,
                0x4b59_7d64_8a16_2147,
                0x9560_3a5d_95c9_512a,
            ],
        ),
    ];

    #[test]
    fn matches_upstream_leanvm_vectors() {
        for (a, b, c) in K_VECTORS {
            assert_eq!(K(a) * K(b), K(c));
            assert_eq!(K(a) * K(a).inv(), K::ONE);
        }
        assert_eq!(K::ZERO.inv(), K::ZERO);
        let e = |l: [u64; 3]| E::new(l[0], l[1], l[2]);
        for (a, b, c, s) in E_VECTORS {
            assert_eq!(e(a) * e(b), e(c));
            assert_eq!(e(a).square(), e(s));
            assert_eq!(e(a) * e(a).inv(), E::ONE);
            assert_eq!(E::from_bytes(e(a).to_bytes()), e(a));
        }
        assert_eq!(E::ZERO.inv(), E::ZERO);
    }
}
