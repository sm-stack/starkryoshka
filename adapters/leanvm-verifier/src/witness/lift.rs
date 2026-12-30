//! Signed integer lift, reducing y before x. Both quotient arrays and
//! the carry use low degree first within a y coefficient.
use super::Word;

pub const PRODUCTS: usize = 6;
pub const ADDENDS: usize = 16;
pub const BIAS: i32 = 4096;
pub const RANGE: usize = 8192;
pub const QUOTIENT: usize = 254 + 189;

pub struct Lift {
    pub quotient: [i32; QUOTIENT],
    pub carries: [i16; 192],
    pub output: Word,
}

// One convolution coefficient of a carry-less product, before taking parity.
fn convolution(a: u64, b: u64, out: &mut [i32; 127]) {
    let mut left = a;
    let bits: [i32; 64] = core::array::from_fn(|i| i32::from(b >> i & 1 != 0));
    while left != 0 {
        let offset = left.trailing_zeros() as usize;
        for (x, v) in out[offset..offset + 64].iter_mut().zip(bits) {
            *x += v;
        }
        left &= left - 1;
    }
}

/// Reduce one bounded node over the integers.
///
/// # Panics
/// If the caller exceeds either fan-in limit or a carry exceeds its range.
pub fn evaluate(products: &[(Word, Word)], addends: &[Word]) -> Lift {
    assert!(products.len() <= PRODUCTS && addends.len() <= ADDENDS);
    let mut terms = [[0i32; 127]; 5];
    for &(a, b) in products {
        for (i, &x) in a.iter().enumerate() {
            for (j, &y) in b.iter().enumerate() {
                if x != 0 && y != 0 {
                    convolution(x, y, &mut terms[i + j]);
                }
            }
        }
    }
    for word in addends {
        for (poly, &v) in terms.iter_mut().zip(word) {
            for (i, x) in poly[..64].iter_mut().enumerate() {
                *x += i32::from(v >> i & 1 != 0);
            }
        }
    }
    let mut quotient = [0; QUOTIENT];
    for j in (3..=4).rev() {
        for i in 0..127 {
            let c = terms[j][i];
            quotient[189 + 127 * (j - 3) + i] = c;
            terms[j - 2][i] -= c;
            terms[j - 3][i] -= c;
        }
    }
    let mut output = [0u64; 3];
    let mut carries = [0i16; 192];
    for (j, poly) in terms[..3].iter_mut().enumerate() {
        for i in (64..127).rev() {
            let c = poly[i];
            quotient[63 * j + i - 64] = c;
            for offset in [0, 1, 3, 4] {
                poly[i - 64 + offset] -= c;
            }
        }
        for (i, &c) in poly[..64].iter().enumerate() {
            output[j] |= u64::from(c & 1 != 0) << i;
            let carry = c >> 1;
            assert!((-BIAS..BIAS).contains(&carry));
            carries[64 * j + i] = i16::try_from(carry).unwrap_or_default();
        }
    }
    Lift {
        quotient,
        carries,
        output,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::E;
    // Total absolute multiplicity in the integer remainder of all pairs
    // of monomials. The two independent reductions give a tensor product.
    fn bound(degree: usize, low: &[usize]) -> u64 {
        let mut sums = std::vec![0;degree];
        for i in 0..degree {
            for j in 0..degree {
                let mut v = std::vec![0i32;2*degree];
                v[i + j] = 1;
                for k in (degree..2 * degree).rev() {
                    for &s in low {
                        v[k - degree + s] -= v[k];
                    }
                }
                for (sum, c) in sums.iter_mut().zip(v) {
                    *sum += u64::from(c.unsigned_abs());
                }
            }
        }
        *sums.iter().max().unwrap_or(&0)
    }

    #[test]
    fn no_wrap_at_full_fan_in() {
        let x = bound(64, &[0, 1, 3, 4]);
        let y = bound(3, &[0, 1]);
        assert_eq!((x, y), (257, 5));
        let height = (PRODUCTS as u64) * x * y + ADDENDS as u64 + 1;
        assert!(height < RANGE as u64);
        assert!(height + (RANGE as u64) < 0xffff_ffff_0000_0001);
        // The actual maximum by number of operands, plus the compiler cap.
        exercise::<14>();
        exercise::<ADDENDS>();
    }

    fn exercise<const LINEAR: usize>() {
        let word = [u64::MAX; 3];
        let other = [1, 0xcccc_3333_ffff_cccc, 0xaaaa_aaaa_aaaa_aaaa];
        let mut products = [(word, word); PRODUCTS];
        products[0].0 = other;
        let mut linear = [word; LINEAR];
        linear[0] = other;
        let lifted = evaluate(&products, &linear);
        let field = |[a, b, c]: Word| E::new(a, b, c);
        let expected =
            products.iter().map(|&(a, b)| field(a) * field(b)).sum::<E>() + linear.map(field).into_iter().sum::<E>();
        assert_eq!(field(lifted.output), expected);
        for (z, w) in [(1i128, 1i128), (-1, 2), (1, -2)] {
            let poly = |v: &[i32], width| {
                v.chunks(width).rev().fold(0i128, |a, row| {
                    a * w + row.iter().rev().fold(0i128, |b, &v| b * z + i128::from(v))
                })
            };
            let bits = |v: Word| {
                poly(
                    &core::array::from_fn::<_, 192, _>(|i| i32::from(v[i / 64] >> (i % 64) & 1 != 0)),
                    64,
                )
            };
            let lhs = products.iter().map(|&(a, b)| bits(a) * bits(b)).sum::<i128>()
                + linear.map(bits).into_iter().sum::<i128>();
            let rhs = bits(lifted.output)
                + 2 * poly(&lifted.carries.map(i32::from), 64)
                + (z.pow(64) + z.pow(4) + z.pow(3) + z + 1) * poly(&lifted.quotient[..189], 63)
                + (w.pow(3) + w + 1) * poly(&lifted.quotient[189..], 127);
            assert_eq!(lhs, rhs);
        }
    }
}
