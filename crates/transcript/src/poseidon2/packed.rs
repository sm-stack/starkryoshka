use super::{Fp, KEYS_16, PARTIAL, external};
use starkryoshka_field::packed::Packed;

// On AArch64 keep the linear layers packed, but cross from NEON to
// scalar registers only once per seventh power, not once per product.
#[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
#[inline]
fn seventh(x: Packed, key: Fp) -> Packed {
    use super::mul;
    // Both inputs are canonical. A carry leaves the low word below
    // 2^64 - 2*EPSILON, so folding the carry once cannot overflow.
    let base = x.unpack().map(|v| {
        let (lo, carry) = v.as_u64().overflowing_add(key.as_u64());
        lo.wrapping_add(u64::from(carry) * super::EPSILON)
    });
    let square = base.map(|v| mul(v, v));
    let fourth = square.map(|v| mul(v, v));
    let cube: [u64; 4] = core::array::from_fn(|i| mul(base[i], square[i]));
    Packed::new(core::array::from_fn(|i| {
        Fp::from_u64(mul(fourth[i], cube[i]))
    }))
}

#[cfg(not(all(target_arch = "aarch64", target_feature = "neon")))]
#[inline]
fn seventh(x: Packed, key: Fp) -> Packed {
    let x = x + Packed::splat(key);
    let square = x * x;
    (square * square) * (square * x)
}

#[inline]
fn internal(x: &mut [Packed; 16]) {
    let sum = Packed::sum16(x);
    let double = |a: Packed| a + a;
    let triple = |a: Packed| double(a) + a;
    let quad = |a: Packed| double(double(a));
    *x = [
        sum - double(x[0]),
        sum + x[1],
        sum + double(x[2]),
        sum + x[3].div_pow2::<1>(),
        sum + triple(x[4]),
        sum + quad(x[5]),
        sum - x[6].div_pow2::<1>(),
        sum - triple(x[7]),
        sum - quad(x[8]),
        sum + x[9].div_pow2::<3>(),
        sum + x[10].div_pow2::<4>(),
        sum + x[11].div_pow2::<5>(),
        sum - x[12].div_pow2::<3>(),
        sum - x[13].div_pow2::<4>(),
        sum - x[14].div_pow2::<5>(),
        sum + x[15].div_pow2::<32>(),
    ];
}

#[inline]
fn full(s: &mut [Packed; 16], keys: &[Fp]) {
    for round in keys.as_chunks::<16>().0 {
        for (x, &key) in s.iter_mut().zip(round) {
            *x = seventh(*x, key);
        }
        external(s);
    }
}

pub(super) fn permute<const INITIAL: bool>(states: &mut [[Fp; 4]; 16]) {
    let mut s = states.map(Packed::new);
    if INITIAL {
        external(&mut s);
    }
    full(&mut s, &KEYS_16[..64]);
    for &key in &KEYS_16[64..64 + PARTIAL] {
        s[0] = seventh(s[0], key);
        internal(&mut s);
    }
    full(&mut s, &KEYS_16[64 + PARTIAL..]);
    *states = s.map(Packed::unpack);
}

#[test]
fn seventh_matches_scalar_including_lazy_maximum() {
    let edges = [Fp::ZERO, Fp::ONE, Fp::MINUS_ONE, Fp::from_u64(u64::MAX)];
    let mut seed = 0x0123_4567_89ab_cdefu64;
    for key in edges.into_iter().chain(KEYS_16) {
        let random = core::array::from_fn(|_| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            Fp::from_u64(seed)
        });
        // For nonzero keys include a sum of exactly u64::MAX where possible.
        let boundary = Fp::from_u64(u64::MAX - key.as_u64());
        for lanes in [edges, random, [boundary; 4]] {
            assert_eq!(
                seventh(Packed::new(lanes), key).unpack(),
                lanes.map(|x| super::seventh(x, key))
            );
        }
    }
}
