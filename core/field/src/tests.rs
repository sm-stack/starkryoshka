use super::*;
use num_bigint::BigUint;

fn random(seed: &mut u64) -> Fp {
    *seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
    Fp::from_u64(*seed)
}

#[cfg(feature = "alloc")]
#[test]
fn dif_rejects_invalid_lengths_before_scaling() -> Result<(), FieldError> {
    let plan = DifPlan::new(3)?;
    for len in [7, 9] {
        let mut values = [Fp::ONE; 9];
        let original = values;
        assert_eq!(
            plan.coset_transform_bit_reversed(&mut values[..len], Fp::COSET_SHIFT),
            Err(FieldError::InvalidDomainSize)
        );
        assert_eq!(values, original);
    }
    Ok(())
}

#[cfg(feature = "alloc")]
#[test]
fn dif_matches_natural_order() -> Result<(), FieldError> {
    fn check<T: Coefficient + Eq + core::fmt::Debug>(
        mut values: alloc::vec::Vec<T>,
    ) -> Result<(), FieldError> {
        let log = values.len().trailing_zeros();
        let plan = DifPlan::new(log)?;
        let mut reversed = values.clone();
        plan.coset_transform_bit_reversed(&mut reversed, Fp::COSET_SHIFT)?;
        coset_ntt_in_place(&mut values, Fp::COSET_SHIFT)?;
        for (i, value) in values.iter().enumerate() {
            assert_eq!(
                *value,
                reversed[i.reverse_bits().unbounded_shr(usize::BITS - log)]
            );
        }
        Ok(())
    }
    let mut seed = 17;
    for log in [0, 1, 2, 3, 6, 12, 13] {
        check((0..1 << log).map(|_| random(&mut seed)).collect())?;
        check(
            (0..1 << log)
                .map(|_| Ef(core::array::from_fn(|_| random(&mut seed))))
                .collect(),
        )?;
    }
    Ok(())
}
#[test]
fn bigint_oracle() {
    let prime = BigUint::from(MODULUS);
    let mut seed = 1;
    for x in [0, 1, MODULUS - 1, MODULUS, u64::MAX]
        .into_iter()
        .chain((0..2048).map(|_| random(&mut seed).as_u64()))
    {
        let a = Fp::from_u64(x);
        let b = Fp::from_u64(x.rotate_left(19));
        let l = BigUint::from(x);
        let r = BigUint::from(b.as_u64());
        for (actual, want) in [
            (a + b, &l + &r),
            (a - b, &l + &prime - &r),
            (a * b, &l * &r),
            (a.square(), &l * &l),
        ] {
            assert_eq!(BigUint::from(actual.as_u64()), want % &prime);
            assert_eq!(Fp::from_be_bytes(&actual.to_be_bytes()), Some(actual));
        }
    }
    for x in [0, u128::MAX, 1 << 96, 1 << 64, (1 << 96) - 1] {
        assert_eq!(
            BigUint::from(Fp::from_u128(x).as_u64()),
            BigUint::from(x) % &prime
        );
    }
    assert_eq!(Fp::from_be_bytes(&MODULUS.to_be_bytes()), None);
}
#[test]
fn cubic_products_match_karatsuba() {
    let mut seed = 11;
    let mut next = || match random(&mut seed).as_u64() % 6 {
        0 => Fp::MINUS_ONE,
        1 => Fp::ZERO,
        _ => random(&mut seed),
    };
    for _ in 0..4096 {
        let [a0, a1, a2, b0, b1, b2] = core::array::from_fn(|_| next());
        let (low, mid, high) = (a0 * b0, a1 * b1, a2 * b2);
        let linear = (a0 + a1) * (b0 + b1) - low - mid;
        let quadratic = (a0 + a2) * (b0 + b2) - low - high + mid;
        let cubic = (a1 + a2) * (b1 + b2) - mid - high;
        assert_eq!(
            Ef([a0, a1, a2]) * Ef([b0, b1, b2]),
            Ef([low + cubic, linear + cubic + high, quadratic + high])
        );
    }
    assert_eq!(
        Ef([Fp::MINUS_ONE; 3]).square(),
        Ef([3, 5, 4].map(Fp::from_u64))
    );
}
#[test]
fn cubic() {
    let u = Ef([Fp::ZERO, Fp::ONE, Fp::ZERO]);
    assert_eq!(u.pow(3), u + Fp::ONE);
    let v = u.pow(MODULUS);
    assert_ne!(v, u);
    assert_eq!(v.pow(MODULUS).pow(MODULUS), u);
    let mut seed = 42;
    for _ in 0..200 {
        let a = Ef(core::array::from_fn(|_| random(&mut seed)));
        let b = Ef(core::array::from_fn(|_| random(&mut seed)));
        let mut convolution = [Fp::ZERO; 5];
        for (i, x) in a.0.into_iter().enumerate() {
            for (j, y) in b.0.into_iter().enumerate() {
                convolution[i + j] += x * y;
            }
        }
        for i in [4, 3] {
            convolution[i - 3] += convolution[i];
            convolution[i - 2] += convolution[i];
        }
        assert_eq!((a * b).0, convolution[..3]);
        assert_eq!(a.pow(MODULUS), v.square() * a.0[2] + v * a.0[1] + a.0[0]);
        assert_eq!(a.inv().map(|x| a * x), Some(Ef::ONE));
        assert_eq!(Ef::from_be_bytes(&a.to_be_bytes()), Some(a));
    }
    for i in 0..3 {
        let mut bytes = [0; 24];
        bytes[8 * i..8 * i + 8].copy_from_slice(&MODULUS.to_be_bytes());
        assert_eq!(Ef::from_be_bytes(&bytes), None);
    }
}
#[test]
fn domains() -> Result<(), FieldError> {
    for k in 0..=32 {
        let w = Fp::two_adic_root_of_unity(k)?;
        assert_eq!(w.pow(1 << k), Fp::ONE);
        if k > 0 {
            assert_eq!(w.pow(1 << (k - 1)), Fp::MINUS_ONE);
        }
        assert_eq!(w * Fp::inv_two_adic_root_of_unity(k)?, Fp::ONE);
    }
    assert!(Fp::two_adic_root_of_unity(33).is_err());
    assert!(ntt_in_place(&mut [Fp::ONE; 3]).is_err());
    assert!(coset_ntt_in_place(&mut [Ef::ZERO; 4], Fp::ZERO).is_err());
    Ok(())
}
macro_rules! exercise {
    ($name:ident,$t:ty,$x:expr) => {
        #[test]
        fn $name() -> Result<(), FieldError> {
            let x = $x;
            let mut input = [x, x.square(), -x, <$t>::ONE];
            let mut scratch = [<$t>::ZERO; 4];
            let original = input;
            <$t>::batch_inv_in_place(&mut input, &mut scratch)?;
            for (a, b) in input.into_iter().zip(original) {
                assert_eq!(a * b, <$t>::ONE);
            }
            input[2] = <$t>::ZERO;
            let copy = input;
            assert_eq!(
                <$t>::batch_inv_in_place(&mut input, &mut scratch),
                Err(FieldError::ZeroInverse)
            );
            assert_eq!(input, copy);
            let mut a = [<$t>::ZERO; 64];
            a[..4].copy_from_slice(&original);
            let before = a;
            coset_ntt_in_place(&mut a, Fp::COSET_SHIFT)?;
            for (i, y) in a.iter().enumerate() {
                let z = Fp::COSET_SHIFT * Fp::two_adic_root_of_unity(6)?.pow(i as u64);
                assert_eq!(
                    *y,
                    original.iter().rev().fold(<$t>::ZERO, |s, &v| s * z + v)
                );
            }
            coset_intt_in_place(&mut a, Fp::COSET_SHIFT)?;
            assert_eq!(a, before);
            ntt_in_place(&mut a)?;
            #[cfg(feature = "alloc")]
            {
                let mut lde = coset_lde(&a, 1, Fp::COSET_SHIFT)?;
                coset_intt_in_place(&mut lde, Fp::COSET_SHIFT)?;
                assert_eq!(lde[..64], before);
            }
            a = a.map(<$t>::square);
            intt_in_place(&mut a)?;
            let mut want = [<$t>::ZERO; 64];
            for i in 0..4 {
                for j in 0..4 {
                    want[i + j] += original[i] * original[j];
                }
            }
            assert_eq!(a, want);
            Ok(())
        }
    };
}
exercise!(base, Fp, Fp::from_u64(23));
exercise!(extension, Ef, Ef([Fp::ONE, Fp::TWO, Fp::MINUS_ONE]));

#[test]
#[ignore = "manual release-mode timing"]
fn mul_sanity() {
    fn time<T: core::ops::MulAssign + Copy>(mut x: T) {
        let y = core::hint::black_box(x);
        let start = std::time::Instant::now();
        for _ in 0..1_000_000 {
            x *= y;
        }
        core::hint::black_box(x);
        std::println!(
            "{}: {:?} per million dependent products",
            core::any::type_name::<T>(),
            start.elapsed()
        );
    }
    time(Fp::from_u64(42));
    time(Ef([Fp::ONE, Fp::TWO, Fp::MINUS_ONE]));
}

#[test]
fn extension_shift() -> Result<(), FieldError> {
    let u = Ef([Fp::ZERO, Fp::ONE, Fp::ZERO]);
    let mut poly = [Ef::ONE, u, u.square(), -u];
    let original = poly;
    coset_ntt_in_place(&mut poly, u)?;
    assert_eq!(poly[0], Ef::ONE + u.square());
    coset_intt_in_place(&mut poly, u)?;
    assert_eq!(poly, original);
    Ok(())
}

#[test]
fn batch_boundaries() -> Result<(), FieldError> {
    assert_eq!(Ef::ZERO.inv(), None);
    assert_eq!(Fp::ZERO.inv(), None);
    Ef::batch_inv_in_place(&mut [], &mut [])?;
    assert_eq!(
        Fp::batch_inv_in_place(&mut [Fp::ONE], &mut []),
        Err(FieldError::ScratchLengthMismatch)
    );
    #[cfg(feature = "alloc")]
    {
        let values = [Ef::ONE, -Ef::ONE];
        assert_eq!(Ef::batch_inv(&values)?, values);
        assert_eq!(Fp::batch_inv(&[Fp::TWO])?, [Fp::HALF]);
        for log_n in [0u32, 2, 4, 8, 13] {
            let n = 1usize << log_n;
            let src: alloc::vec::Vec<Fp> = (0..n).map(|i| Fp::from_u64(i as u64 + 1)).collect();
            let shift = Fp::from_u64(17);
            let mut expected = src.clone();
            crate::coset_ntt_in_place(&mut expected, shift)?;
            let plan = crate::DifPlan::new(log_n)?;
            let mut got = alloc::vec![Fp::ZERO; n];
            plan.coset_scale_and_transform_bit_reversed(&src, &mut got, shift)?;
            for (i, &want) in expected.iter().enumerate() {
                let rev = if log_n == 0 {
                    0
                } else {
                    i.reverse_bits() >> (usize::BITS - log_n)
                };
                assert_eq!(got[rev], want);
            }
        }
    }
    Ok(())
}
