//! Integer lifts of the `KoalaBear` equations. The physical tables interleave
//! the 36 state columns to fit the two twenty-column next-row openings.
use starkryoshka_field::Fp;
pub(crate) const P: i64 = 2_130_706_433;
pub(crate) const H: i64 = P / 2;
pub(crate) const B: i64 = 65536;
pub(crate) const MAX_HI: i64 = 32512;
pub(crate) const CONST: usize = 1;
pub(crate) const RANGE: usize = 2;
pub(crate) const ADD: usize = 3;
pub(crate) const SUB: usize = 4;
pub(crate) const MUL: usize = 5;
pub(crate) const QUARTIC: usize = 6;
pub(crate) const SELECT: usize = 7;
pub(crate) const PUBLIC: usize = 8;
pub(crate) const MIX: usize = 12;
pub(crate) const DIRECT: usize = 13;
pub(crate) const SECOND: usize = 14;
pub(crate) const END: usize = 15;
pub(crate) const PART: usize = 16;
pub(crate) const LAST: usize = 26;
pub(crate) const PERM_ROWS: usize = 27;
pub(crate) const M4: [[i64; 4]; 4] = [[2, 3, 1, 1], [1, 2, 3, 1], [1, 1, 2, 3], [3, 1, 1, 2]];
pub(crate) const fn full(op: usize) -> bool {
    (op >= MIX && op <= SECOND) || op == LAST
}
pub(crate) const fn limb(i: usize, external: bool) -> usize {
    if i < 43 {
        84 + i
    } else if external {
        16 + i - 43
    } else {
        36 + 3 * (8 + i - 43)
    }
}
pub(crate) const fn raw(i: usize) -> usize {
    if i < 20 { i } else { 64 + i - 20 }
}
pub(crate) const fn physical(i: usize) -> usize {
    match i {
        0..36 => raw(i),
        36..80 => i - 16,
        _ => i,
    }
}
pub(crate) const fn center(x: i64) -> i64 {
    (x + H).rem_euclid(P) - H
}
pub(crate) fn field(x: i64) -> Fp {
    let v = Fp::from_u64(x.unsigned_abs());
    if x < 0 { -v } else { v }
}
pub(crate) fn constant(i: usize) -> i64 {
    center(i64::from(u32::from_le_bytes(
        include_bytes!("constants.bin").as_chunks::<4>().0[i],
    )))
}
pub(crate) fn coefficient(initial: bool, out: usize, j: usize) -> i64 {
    constant(148 + usize::from(initial) * 676 + 26 * j + out)
}
// Each group of products contributes at most 4 H² before reduction.
// Repeated terms express the twist X^4=3.
pub(crate) const PRODUCTS: [&[(usize, usize)]; 8] = [
    &[(1, 3), (1, 3), (1, 3)],
    &[(2, 2), (2, 2), (2, 2)],
    &[(0, 0), (3, 1), (3, 1), (3, 1)],
    &[(0, 1), (2, 3), (2, 3), (2, 3)],
    &[(1, 0), (3, 2), (3, 2), (3, 2)],
    &[(0, 2), (1, 1), (2, 0)],
    &[(3, 3), (3, 3), (3, 3)],
    &[(0, 3), (1, 2), (2, 1), (3, 0)],
];
pub(crate) const LANES: [usize; 8] = [0, 0, 0, 1, 1, 2, 2, 3];

pub(crate) struct Row {
    pub(crate) op: usize,
    pub(crate) ids: [usize; 24],
    pub(crate) aux: [i64; 12],
    pub(crate) v: [i64; 128],
}
impl Row {
    pub(crate) fn new(op: usize) -> Self {
        Self {
            op,
            ids: [0; 24],
            aux: [0; 12],
            v: [0; 128],
        }
    }
    pub(crate) fn canonical(&mut self, i: usize, x: i64) {
        let offset = x + H;
        self.v[36 + 3 * i] = offset % B;
        self.v[37 + 3 * i] = offset / B;
    }
    pub(crate) fn signed(&mut self, i: usize, n: usize, x: i64) {
        let bound = 1_i64 << (16 * n - 1);
        assert!(
            (-bound..bound).contains(&x),
            "signed quotient or carry out of range"
        );
        let mut z = x + bound;
        for j in i..i + n {
            self.v[limb(j, full(self.op))] = z % B;
            z /= B;
        }
    }
    pub(crate) fn reduce(&mut self, k: usize, offset: usize, n: usize, x: i64) -> i64 {
        let y = center(x);
        self.canonical(k, y);
        self.signed(offset, n, (x - y) / P);
        y
    }
    pub(crate) fn quartic(&mut self, slot: usize, x: [i64; 4], y: [i64; 4]) -> [i64; 4] {
        let mut out = [0; 4];
        for (j, group) in PRODUCTS.iter().enumerate() {
            let lane = LANES[j];
            let sum = group
                .iter()
                .fold(out[lane], |acc, &(l, r)| acc + x[l] * y[r]);
            let k = slot * 8 + j;
            out[lane] = self.reduce(k, 2 * k, 2, sum);
        }
        out
    }
    fn square(&mut self, offset: usize, x: i64) {
        self.v[limb(offset, full(self.op))] = (x + H) % B;
        self.v[limb(offset + 1, full(self.op))] = (x + H) / B;
    }
    fn cube(&mut self, j: usize, offset: usize, x: i64) -> i64 {
        let square = center(x * x);
        self.square(offset, square);
        self.signed(offset + 2, 2, (x * x - square) / P);
        self.reduce(2 * j + 1, offset + 4, 2, square * x)
    }
    fn wide(&mut self, initial: bool, index: usize, k: usize, q: usize, rc: i64) -> i64 {
        // Split coefficients so neither integer relation wraps Goldilocks.
        let (mut lo, mut hi) = (rc, 0);
        for j in 0..26 {
            let c = coefficient(initial, index, j);
            lo += c.rem_euclid(B) * self.v[j];
            hi += c.div_euclid(B) * self.v[j];
        }
        // Divide the high part first so the unreduced 26-term dot
        // product never has to fit in a signed 64-bit accumulator.
        let residue = center(hi);
        let small = lo + residue * B;
        let y = center(small);
        let quotient = (small - y) / P + (hi - residue) / P * B;
        let low = quotient.rem_euclid(B);
        let carry = (lo - y - P * low) / B;
        self.canonical(k, y);
        self.v[limb(q, false)] = low;
        self.signed(q + 1, 2, quotient.div_euclid(B));
        self.signed(q + 3, 3, carry);
        y
    }
}
fn mix(s: &[i64; 36]) -> [i64; 16] {
    let w: [_; 16] = core::array::from_fn(|i| {
        (0..4)
            .map(|j| M4[i % 4][j] * s[4 * (i / 4) + j])
            .sum::<i64>()
    });
    core::array::from_fn(|i| w[i] + (0..4).map(|j| w[4 * j + i % 4]).sum::<i64>())
}
pub(crate) fn permute(input: [i64; 16], mut emit: impl FnMut(usize, Row)) -> [i64; 16] {
    let mut s = [0; 36];
    s[..16].copy_from_slice(&input);
    let mut index = 0;
    for round in 0..8 {
        if round == 4 {
            for group in 0..2 {
                for step in 0..5 {
                    let mut r = Row::new(PART + group * 5 + step);
                    if step == 0 {
                        s[16..].fill(0);
                    }
                    r.v[..36].copy_from_slice(&s);
                    if step < 3 {
                        for j in 0..if step == 2 { 2 } else { 4 } {
                            let ix = step * 4 + j;
                            let rc = constant(128 + group * 10 + ix);
                            r.aux[j] = rc;
                            let x = r.wide(group == 0, ix, 2 * j, 12 * j, rc);
                            let cube = r.cube(j, 12 * j + 6, x);
                            // The coefficient of this and every later cube
                            // is zero for the current input.
                            s[16 + ix] = cube;
                            r.v[16 + ix] = cube;
                        }
                    } else {
                        let offset = if step == 3 { 26 } else { 8 };
                        for j in 0..8 {
                            s[offset + j] =
                                r.wide(group == 0, 10 + (step - 3) * 8 + j, j, 6 * j, 0);
                        }
                        if step == 4 {
                            s.copy_within(26..34, 0);
                        }
                    }
                    emit(index, r);
                    index += 1;
                }
            }
        }
        for half in 0..2 {
            let op = match (round, half) {
                (7, 1) => LAST,
                (_, 1) => SECOND,
                (4, 0) => DIRECT,
                _ => MIX,
            };
            let mut r = Row::new(op);
            r.v[..16].copy_from_slice(&s[..16]);
            if op == MIX {
                let mixed = mix(&s);
                s[..16].copy_from_slice(&mixed);
            }
            for j in 0..8 {
                let i = 8 * half + j;
                r.aux[j] = constant(16 * round + i);
                let x = r.reduce(2 * j, 7 * j, 1, s[i] + r.aux[j]);
                s[i] = r.cube(j, 7 * j + 1, x);
            }
            emit(index, r);
            index += 1;
        }
    }
    let mut r = Row::new(END);
    r.v[16..32].copy_from_slice(&s[..16]);
    let mixed = mix(&s);
    let out = core::array::from_fn(|i| r.reduce(i, i, 1, mixed[i]));
    r.v[..16].copy_from_slice(&out);
    emit(index, r);
    out
}

#[cfg(test)]
mod tests {
    use super::{B, H, P, PART, QUARTIC, Row, coefficient, limb};

    fn signed(row: &Row, start: usize, n: usize) -> i128 {
        let mut value = 0;
        for i in (start..start + n).rev() {
            let digit = row.v[limb(i, false)];
            assert!((0..B).contains(&digit));
            value = value * i128::from(B) + i128::from(digit);
        }
        value - (1_i128 << (16 * n - 1))
    }

    #[test]
    fn split_matrix_matches_integer_products() {
        let p = i128::from(P);
        for first in [true, false] {
            for i in 0..26 {
                for sign in [-1, 1] {
                    let mut row = Row::new(PART);
                    let rc = sign * H;
                    let mut total = i128::from(rc);
                    for j in 0..26 {
                        let c = coefficient(first, i, j);
                        let x = c.signum() * sign * H;
                        row.v[j] = x;
                        total += i128::from(c) * i128::from(x);
                    }
                    let y = row.wide(first, i, 0, 0, rc);
                    assert!((-H..=H).contains(&y));
                    let quotient =
                        i128::from(row.v[limb(0, false)]) + i128::from(B) * signed(&row, 1, 2);
                    assert_eq!(total, quotient * p + i128::from(y));
                }
            }
        }
    }

    #[test]
    fn quartic_edges_match_convolution() {
        let p = i128::from(P);
        for mask in 0..256 {
            let value = |i: usize| if mask & (1 << i) == 0 { H } else { -H };
            let left = core::array::from_fn(value);
            let right = core::array::from_fn(|i| value(i + 4));
            let mut coefficients = [0_i128; 7];
            for (i, x) in left.iter().enumerate() {
                for (j, y) in right.iter().enumerate() {
                    coefficients[i + j] += i128::from(*x) * i128::from(*y);
                }
            }
            for k in 4..7 {
                coefficients[k - 4] += 3 * coefficients[k];
            }
            let actual = Row::new(QUARTIC).quartic(0, left, right);
            for (x, y) in actual.into_iter().zip(coefficients) {
                assert!((-H..=H).contains(&x));
                assert_eq!(i128::from(x).rem_euclid(p), y.rem_euclid(p));
            }
        }
    }
}
