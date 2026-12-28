use super::{Fp, KEYS_16, PARTIAL, external};
use starkryoshka_field::packed::Packed;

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
