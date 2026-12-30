//! Arithmetic for the prover's zerocheck inner loop. Round zero starts
//! with base rows. Constants and many selectors stay in the base field
//! even after folding. Test the value, never infer its type from the round.
use crate::air::Arith;
use starkryoshka_field::{Ef, Fp};

pub(super) struct ProverArith;

#[expect(
    clippy::inline_always,
    reason = "Expose zero high limbs of AIR constants to the measured product fast path"
)]
#[inline(always)]
fn product(a: Ef, b: Ef) -> Ef {
    if a.0[1] == Fp::ZERO && a.0[2] == Fp::ZERO {
        if b.0[1] == Fp::ZERO && b.0[2] == Fp::ZERO {
            return Ef::from_base(a.0[0] * b.0[0]);
        }
        return b * a.0[0];
    }
    if b.0[1] == Fp::ZERO && b.0[2] == Fp::ZERO {
        return a * b.0[0];
    }
    a * b
}

impl Arith for ProverArith {
    type V = Ef;
    #[inline]
    fn constant(&mut self, c: Ef) -> Ef {
        c
    }
    #[inline]
    fn add(&mut self, a: Ef, b: Ef) -> Ef {
        a + b
    }
    #[inline]
    fn fma(&mut self, a: Ef, b: Ef, d: Ef) -> Ef {
        product(a, b) + d
    }
    #[inline]
    fn dot(&mut self, pairs: &[(Ef, Ef)], d: Ef) -> Ef {
        pairs.iter().fold(d, |v, &(a, b)| v + product(a, b))
    }
    #[inline]
    fn mul(&mut self, a: Ef, b: Ef) -> Ef {
        product(a, b)
    }
    #[inline]
    fn sum(&mut self, v: &[Ef]) -> Ef {
        v.iter().copied().sum()
    }
    #[inline]
    fn sub(&mut self, a: Ef, b: Ef) -> Ef {
        a - b
    }
    #[inline]
    fn linear<const N: usize>(&mut self, terms: [(Fp, Ef); N], d: Ef) -> Ef {
        terms.iter().fold(d, |s, &(c, x)| s + x * c)
    }
    #[inline]
    fn seventh(&mut self, x: Ef, k: Fp) -> Ef {
        if let [v, Fp::ZERO, Fp::ZERO] = x.0 {
            let a = v + k;
            let b = a.square();
            return Ef::from_base(b.square() * b * a);
        }
        crate::gadgets::sbox(x + k)
    }
    #[inline]
    fn absent(&self, v: Ef) -> bool {
        v == Ef::ZERO
    }
}

#[test]
fn base_and_extension_arithmetic_match_native() {
    use crate::air::Native;
    let mut seed = 0x0123_4567_89ab_cdefu64;
    let mut next = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        Fp::from_u64(seed)
    };
    for _ in 0..64 {
        let d = Ef([next(), next(), next()]);
        let values = [
            Ef::ZERO,
            Ef::ONE,
            Ef::from_base(Fp::MINUS_ONE),
            Ef::from_base(next()),
            Ef([next(), Fp::ZERO, next()]),
            Ef([next(), next(), Fp::ZERO]),
            d,
        ];
        for a in values {
            for b in values {
                let pairs = [(a, b), (b, d)];
                let terms = [(a.0[0], b), (b.0[0], d)];
                assert_eq!(ProverArith.mul(a, b), Native.mul(a, b));
                assert_eq!(ProverArith.sub(a, b), Native.sub(a, b));
                assert_eq!(ProverArith.fma(a, b, d), Native.fma(a, b, d));
                assert_eq!(ProverArith.dot(&pairs, d), Native.dot(&pairs, d));
                assert_eq!(ProverArith.linear(terms, d), Native.linear(terms, d));
            }
        }
        assert_eq!(ProverArith.sum(&values), Native.sum(&values));
    }
}
