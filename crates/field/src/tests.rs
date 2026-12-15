use super::*;
use alloc::{vec, vec::Vec};
use num_bigint::BigUint;

fn modulus() -> BigUint {
    (BigUint::from(3u8) << 189usize) + 1u8
}

fn word<const N: usize>(value: &BigUint) -> [u8; N] {
    let digits = value.to_bytes_be();
    let mut out = [0; N];
    out[N - digits.len()..].copy_from_slice(&digits);
    out
}

fn limbs<const N: usize>(value: &BigUint) -> [u64; N] {
    let digits = value.to_u64_digits();
    let mut output = [0; N];
    output[..digits.len()].copy_from_slice(&digits);
    output
}

fn canonical(a: Fp) -> BigUint {
    BigUint::from_bytes_be(&a.to_be_bytes())
}

fn boundaries(p: &BigUint) -> Vec<BigUint> {
    let power = |n: usize| BigUint::from(1u8) << n;
    vec![
        BigUint::ZERO,
        1u8.into(),
        2u8.into(),
        p - 1u8,
        p - 2u8,
        u64::MAX.into(),
        u128::MAX.into(),
        power(189),
        p.clone(),
        p + 1u8,
        power(191) - 1u8,
        power(192) - 1u8,
        power(256) - 1u8,
    ]
}

// Fixed xorshift64 stream for reproducible test inputs only.
struct Stream(u64);
impl Stream {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn digest(&mut self) -> [u8; 32] {
        let mut bytes = [0; 32];
        for chunk in bytes.as_chunks_mut::<8>().0 {
            *chunk = self.next().to_be_bytes();
        }
        bytes
    }

    fn elements(&mut self, n: usize) -> Vec<Fp> {
        (0..n)
            .map(|_| Fp::from_be_bytes_mod_order(&self.digest()))
            .collect()
    }
}

#[test]
fn constants_and_conversions() {
    let p = modulus();
    assert_eq!(MODULUS_LIMBS, limbs(&p));
    assert_eq!(MODULUS_BE_BYTES, word(&p));
    assert_eq!(R, limbs(&((BigUint::from(1u8) << 192usize) % &p)));
    assert_eq!(R2, limbs(&((BigUint::from(1u8) << 384usize) % &p)));
    assert_eq!(Fp::default(), Fp::ZERO);
    assert_eq!(Fp::from_u64(1), Fp::ONE);
    assert_eq!(Fp::from_u64(2), Fp::TWO);
    assert_eq!(Fp::from_u64(5), Fp::TWO_ADIC_GENERATOR);
    assert_eq!(Fp::from_u64(10), Fp::PRIMITIVE_ROOT);
    assert_eq!(canonical(Fp::MINUS_ONE), &p - 1u8);
    assert_eq!(canonical(Fp::from(u64::MAX)), u64::MAX.into());
    assert_eq!(canonical(Fp::from(u128::MAX)), u128::MAX.into());
    assert_eq!(Fp::ONE.0, R);
    assert_eq!(Fp::ZERO.inv(), None);
    assert_eq!(Fp::ZERO.pow_u64(0), Fp::ONE);
    assert_eq!(Fp::ZERO.pow_u64(1), Fp::ZERO);
    for value in boundaries(&p) {
        let reduced = Fp::from_be_bytes_mod_order(&word(&value));
        assert_eq!(canonical(reduced), &value % &p);
        if value.bits() <= 192 {
            let expected = (value < p).then_some(reduced);
            assert_eq!(Fp::from_be_bytes(&word(&value)), expected);
            assert_eq!(Fp::from_canonical_limbs(limbs(&value)), expected);
        }
    }
}

#[test]
fn transcript_masks_only_the_first_bit_and_ignores_the_tail() {
    let p = modulus();
    for value in boundaries(&p).into_iter().filter(|x| x.bits() <= 191) {
        let mut digest = [0; 32];
        digest[..24].copy_from_slice(&word::<24>(&value));
        let expected = (value < p).then_some(value);
        assert_eq!(Fp::from_transcript_sample(&digest).map(canonical), expected);
        digest[0] |= 0x80;
        digest[24..].fill(0xff);
        assert_eq!(Fp::from_transcript_sample(&digest).map(canonical), expected);
    }
    assert_eq!(Fp::from_transcript_sample(&[0xff; 32]), None);
}

fn check_pair(left: &[u8; 32], right: &[u8; 32], prime: &BigUint, inverse_exponent: &[u64; 3]) {
    let a = Fp::from_be_bytes_mod_order(left);
    let b = Fp::from_be_bytes_mod_order(right);
    let x = BigUint::from_bytes_be(left) % prime;
    let y = BigUint::from_bytes_be(right) % prime;
    assert_eq!(a.0, limbs(&((&x << 192usize) % prime)));
    assert_eq!(a.to_canonical_limbs(), limbs(&x));
    assert_eq!(a.to_be_bytes(), word(&x));
    assert_eq!(Fp::from_canonical_limbs(limbs(&x)), Some(a));
    assert_eq!(Fp::from_be_bytes(&word(&x)), Some(a));
    assert_eq!(canonical(b), y);
    assert_eq!(canonical(a + b), (&x + &y) % prime);
    assert_eq!(canonical(a - b), (&x + prime - &y) % prime);
    assert_eq!(canonical(-a), (prime - &x) % prime);
    assert_eq!(canonical(a.double()), (&x + &x) % prime);
    assert_eq!(canonical(a * b), (&x * &y) % prime);
    assert_eq!(canonical(a.square()), (&x * &x) % prime);
    assert_eq!(a.square(), a * a);
    let inv = a.inv();
    assert_eq!(inv.map(canonical), x.modinv(prime));
    if let Some(inverse) = inv {
        assert_eq!(a * inverse, Fp::ONE);
    }
    let exponent = limbs::<3>(&y);
    assert_eq!(canonical(a.pow_limbs(&exponent)), x.modpow(&y, prime));
    assert_eq!(
        canonical(a.pow_u64(exponent[0])),
        x.modpow(&exponent[0].into(), prime)
    );
    assert_eq!(a.pow_u64(POSEIDON2_SBOX_EXP).pow_limbs(inverse_exponent), a);
}

#[test]
fn bigint_boundaries_and_10000_pairs() -> Result<(), FieldError> {
    let p = modulus();
    let order = &p - 1u8;
    let five = BigUint::from(POSEIDON2_SBOX_EXP);
    let d = five.modinv(&order).ok_or(FieldError::ZeroInverse)?;
    assert_eq!((&five * &d) % &order, 1u8.into());
    let d = limbs(&d);
    let edges = boundaries(&p);
    for x in &edges {
        for y in &edges {
            check_pair(&word(x), &word(y), &p, &d);
        }
    }
    let mut stream = Stream(0x5eed_0191_cafe_0003);
    for _ in 0..10_000 {
        check_pair(&stream.digest(), &stream.digest(), &p, &d);
    }
    Ok(())
}

#[test]
fn redc_full_carry_chains() -> Result<(), FieldError> {
    let p = modulus();
    let radix = BigUint::from(1u8) << 192usize;
    let inverse = radix.modinv(&p).ok_or(FieldError::ZeroInverse)?;
    for high in [BigUint::ZERO, 1u8.into(), &p - 1u8, &p - 2u8] {
        for low in boundaries(&p).into_iter().filter(|x| x.bits() <= 192) {
            let input = &high * &radix + low;
            assert_eq!(
                arithmetic::reduce(limbs(&input)),
                limbs(&(input * &inverse % &p))
            );
        }
    }
    Ok(())
}

#[test]
fn generators_and_root_conventions() -> Result<(), FieldError> {
    let order = modulus() - 1u8;
    let half = limbs(&(&order / 2u8));
    let third = limbs(&(&order / 3u8));
    let quarter = limbs(&(&order / 4u8));
    let five = Fp::TWO_ADIC_GENERATOR;
    assert_eq!(
        five.pow_limbs(&limbs(&(BigUint::from(1u8) << 188usize))),
        Fp::MINUS_ONE
    );
    assert_eq!(five.pow_limbs(&third), Fp::ONE);
    assert_eq!(Fp::PRIMITIVE_ROOT.pow_limbs(&half), Fp::MINUS_ONE);
    assert_ne!(Fp::PRIMITIVE_ROOT.pow_limbs(&third), Fp::ONE);
    assert_eq!(Fp::COSET_SHIFT, Fp::TWO);
    assert_eq!(Fp::TWO.pow_limbs(&half), Fp::ONE);
    assert_eq!(Fp::TWO.pow_limbs(&quarter), Fp::MINUS_ONE);
    assert_ne!(Fp::TWO.pow_limbs(&third), Fp::ONE);

    let omega = Fp::two_adic_root_of_unity(32)?;
    // Phase 0 and soundcalc take 5^(2^157). Raising 5 to (p-1)/2^32
    // instead gives its cube, with the same order but different indexing.
    assert_eq!(
        omega.to_canonical_limbs(),
        [
            0x9de7_9165_5114_5354,
            0x4095_3a30_a7c6_1cea,
            0x34b4_5ced_50a7_b281
        ]
    );
    let cubed = five.pow_limbs(&limbs(&(order >> 32usize)));
    assert_eq!(cubed, omega.pow_u64(3));
    assert_eq!(
        cubed.to_canonical_limbs(),
        [
            0xd77c_485f_614d_cef9,
            0x50fd_b606_780e_24f7,
            0x3dfe_a3c8_4478_32cc
        ]
    );
    assert_eq!(cubed.pow_u64(1 << 31), Fp::MINUS_ONE);
    assert_eq!(cubed.pow_u64(1 << 32), Fp::ONE);
    Ok(())
}

#[test]
fn all_root_orders_and_shifts() -> Result<(), FieldError> {
    let mut root = Fp::TWO_ADIC_GENERATOR;
    for log in (0..=TWO_ADICITY).rev() {
        assert_eq!(Fp::two_adic_root_of_unity(log)?, root);
        assert_eq!(Fp::inv_two_adic_root_of_unity(log)? * root, Fp::ONE);
        root = root.square();
    }
    assert_eq!(Fp::two_adic_root_of_unity(0)?, Fp::ONE);
    assert_eq!(Fp::two_adic_root_of_unity(1)?, Fp::MINUS_ONE);
    for log in [190, u32::MAX] {
        assert_eq!(
            Fp::two_adic_root_of_unity(log),
            Err(FieldError::InvalidDomainSize)
        );
        assert_eq!(
            Fp::inv_two_adic_root_of_unity(log),
            Err(FieldError::InvalidDomainSize)
        );
    }
    let mut shift = Fp::TWO;
    for steps in 0..256 {
        assert_eq!(Fp::coset_shift_after_squarings(steps), shift);
        shift = shift.square();
    }
    assert_eq!(
        Fp::coset_shift_after_squarings(u32::MAX),
        Fp::coset_shift_after_squarings(189)
    );
    Ok(())
}

#[test]
fn iterators_and_assignments() {
    let mut v = Fp::MINUS_ONE;
    v += Fp::ONE;
    assert_eq!(v, Fp::ZERO);
    v -= Fp::TWO;
    v *= Fp::TWO;
    assert_eq!(v, -Fp::from_u64(4));
    let input = [Fp::ONE, Fp::TWO, Fp::from_u64(3)];
    assert_eq!(input.iter().sum::<Fp>(), Fp::from_u64(6));
    assert_eq!(input.iter().product::<Fp>(), Fp::from_u64(6));
    assert_eq!(core::iter::empty::<Fp>().sum::<Fp>(), Fp::ZERO);
    assert_eq!(core::iter::empty::<Fp>().product::<Fp>(), Fp::ONE);
}

#[test]
fn batch_inversion() -> Result<(), FieldError> {
    let mut stream = Stream(0x1920_3456_0123_abcd);
    for len in [0, 1, 2, 3, 64, 257] {
        let original = stream.elements(len);
        let mut scratch = vec![Fp::ZERO; len];
        let mut values = original.clone();
        Fp::batch_inv_in_place(&mut values, &mut scratch)?;
        for (&a, &inverse) in original.iter().zip(&values) {
            assert_eq!(a.inv(), Some(inverse));
        }
        #[cfg(feature = "alloc")]
        assert_eq!(Fp::batch_inv(&original)?, values);
    }
    let mut values = [Fp::ONE, Fp::TWO, Fp::MINUS_ONE];
    for len in [2, 4] {
        assert_eq!(
            Fp::batch_inv_in_place(&mut values, &mut vec![Fp::ZERO; len]),
            Err(FieldError::ScratchLengthMismatch)
        );
    }
    for index in 0..3 {
        let mut invalid = values;
        invalid[index] = Fp::ZERO;
        let original = invalid;
        assert_eq!(
            Fp::batch_inv_in_place(&mut invalid, &mut [Fp::ZERO; 3]),
            Err(FieldError::ZeroInverse)
        );
        assert_eq!(invalid, original);
        #[cfg(feature = "alloc")]
        assert_eq!(Fp::batch_inv(&invalid), Err(FieldError::ZeroInverse));
    }
    Ok(())
}

fn naive(coefficients: &[Fp], n: usize, shift: Fp) -> Result<Vec<Fp>, FieldError> {
    let omega = Fp::two_adic_root_of_unity(n.trailing_zeros())?;
    let mut point = shift;
    let mut result = Vec::with_capacity(n);
    for _ in 0..n {
        result.push(
            coefficients
                .iter()
                .rev()
                .fold(Fp::ZERO, |acc, &coeff| acc * point + coeff),
        );
        point *= omega;
    }
    Ok(result)
}

#[test]
fn transforms_match_direct_evaluation() -> Result<(), FieldError> {
    let mut stream = Stream(0xc0ef_f1c1_e175);
    for n in [1, 2, 4, 8, 16, 64, 256] {
        let coefficients = stream.elements(n);
        let mut values = coefficients.clone();
        ntt_in_place(&mut values)?;
        assert_eq!(values, naive(&coefficients, n, Fp::ONE)?);
        for shift in [Fp::COSET_SHIFT, Fp::PRIMITIVE_ROOT] {
            let mut shifted = coefficients.clone();
            coset_ntt_in_place(&mut shifted, shift)?;
            assert_eq!(shifted, naive(&coefficients, n, shift)?);
            coset_intt_in_place(&mut shifted, shift)?;
            assert_eq!(shifted, coefficients);
        }
    }
    Ok(())
}

#[test]
fn transform_roundtrips_through_4096() -> Result<(), FieldError> {
    let mut stream = Stream(0xbeef_0001);
    for log_n in 0..=12 {
        let original = stream.elements(1 << log_n);
        let mut values = original.clone();
        ntt_in_place(&mut values)?;
        intt_in_place(&mut values)?;
        assert_eq!(values, original);
        coset_ntt_in_place(&mut values, Fp::COSET_SHIFT)?;
        coset_intt_in_place(&mut values, Fp::COSET_SHIFT)?;
        assert_eq!(values, original);
    }
    Ok(())
}

#[test]
fn polynomial_product_via_ntt() -> Result<(), FieldError> {
    let mut stream = Stream(0xdec0_de01);
    let mut left = stream.elements(65);
    let mut right = stream.elements(89);
    let n = (left.len() + right.len() - 1).next_power_of_two();
    let mut expected = vec![Fp::ZERO; n];
    for (i, &a) in left.iter().enumerate() {
        for (j, &b) in right.iter().enumerate() {
            expected[i + j] += a * b;
        }
    }
    left.resize(n, Fp::ZERO);
    right.resize(n, Fp::ZERO);
    ntt_in_place(&mut left)?;
    ntt_in_place(&mut right)?;
    for (a, b) in left.iter_mut().zip(right) {
        *a *= b;
    }
    intt_in_place(&mut left)?;
    assert_eq!(left, expected);
    Ok(())
}

#[test]
fn invalid_transforms_leave_input_unchanged() {
    for n in [0, 3, 5, 12, 255] {
        let mut values = vec![Fp::TWO; n];
        let invalid = Err(FieldError::InvalidDomainSize);
        assert_eq!(ntt_in_place(&mut values), invalid);
        assert_eq!(intt_in_place(&mut values), invalid);
        assert_eq!(coset_ntt_in_place(&mut values, Fp::TWO), invalid);
        assert_eq!(coset_intt_in_place(&mut values, Fp::TWO), invalid);
        assert_eq!(values, vec![Fp::TWO; n]);
    }
    let mut values = [Fp::ONE; 4];
    let invalid = Err(FieldError::ZeroCosetShift);
    assert_eq!(coset_ntt_in_place(&mut values, Fp::ZERO), invalid);
    assert_eq!(coset_intt_in_place(&mut values, Fp::ZERO), invalid);
    assert_eq!(values, [Fp::ONE; 4]);
}

#[cfg(feature = "alloc")]
#[test]
fn low_degree_extension() -> Result<(), FieldError> {
    let mut stream = Stream(0x10de_0001);
    let coefficients = stream.elements(16);
    let mut evaluations = coefficients.clone();
    ntt_in_place(&mut evaluations)?;
    for blowup in [0, 1, 2, 4] {
        assert_eq!(
            coset_lde(&evaluations, blowup, Fp::TWO)?,
            naive(&coefficients, 16 << blowup, Fp::TWO)?
        );
    }
    for blowup in [usize::BITS - 4, u32::MAX] {
        assert_eq!(
            coset_lde(&evaluations, blowup, Fp::TWO),
            Err(FieldError::InvalidDomainSize)
        );
    }
    assert_eq!(
        coset_lde(&[], 0, Fp::ONE),
        Err(FieldError::InvalidDomainSize)
    );
    assert_eq!(
        coset_lde(&evaluations, 1, Fp::ZERO),
        Err(FieldError::ZeroCosetShift)
    );
    Ok(())
}

#[test]
fn full_width_public_exponents() {
    let base = Fp::from_u64(17);
    for exponent in [
        [0, 0, 0],
        [0, 1, 0],
        [0, 0, 1],
        [0, 0, 1 << 63],
        [u64::MAX; 3],
    ] {
        let big = exponent
            .iter()
            .rev()
            .fold(BigUint::ZERO, |acc, &limb| (acc << 64usize) + limb);
        assert_eq!(
            canonical(base.pow_limbs(&exponent)),
            BigUint::from(17u8).modpow(&big, &modulus())
        );
    }
}
