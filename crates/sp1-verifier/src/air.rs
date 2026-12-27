//! Fixed Goldilocks circuit for SP1 shrink. All limbs and multiplicities
//! are committed before the second lookup challenge.
use super::row::{
    ADD, B, CONST, DIRECT, END, H, LANES, LAST, M4, MAX_HI, MIX, MUL, P, PART, PRODUCTS, PUBLIC,
    QUARTIC, RANGE, SECOND, SELECT, SUB, coefficient, field, limb, physical, raw,
};
use starkryoshka_adapter_common::ZkVmId;
use starkryoshka_field::{Ef, Fp};
use starkryoshka_rvm::{
    air::Arith,
    proof::late::{Air, N26, Openings, Relation, Schedule},
};

/// SP1 v6.10.0 shrink with its published verifying key.
#[derive(Clone, Copy)]
pub struct Shrink;

pub(crate) const GROUP: usize = 7;
pub(crate) const TERMS: usize = 125;

fn cubic<A: Arith>(a: &mut A, v: &[A::V]) -> A::V {
    let u = a.constant(Ef([Fp::ZERO, Fp::ONE, Fp::ZERO]));
    let square = a.constant(Ef([Fp::ZERO, Fp::ZERO, Fp::ONE]));
    a.dot(&[(u, v[1]), (square, v[2])], v[0])
}

struct Check<'a, A: Arith> {
    a: &'a mut A,
    v: [A::V; 128],
    late: &'a [A::V],
    next: [A::V; 36],
    k: [A::V; 16],
    fixed: &'a [A::V],
    relation: &'a Relation<A::V>,
    acc: A::V,
}
impl<A: Arith> Check<'_, A> {
    fn eq(&mut self, left: A::V, right: A::V) {
        let diff = self.a.sub(left, right);
        self.acc = self.a.fma(self.acc, self.relation.alpha, diff);
    }
    fn signed(&mut self, i: usize, n: usize, external: bool) -> A::V {
        let mut result = self.a.base(field(-(1_i64 << (16 * n - 1))));
        for j in 0..n {
            let coeff = self.a.base(field(1_i64 << (16 * j)));
            result = self.a.fma(coeff, self.v[limb(i + j, external)], result);
        }
        result
    }
    fn reduce(&mut self, x: A::V, k: usize, offset: usize, n: usize, external: bool) {
        let factor = self.signed(offset, n, external);
        let modulus = self.a.base(field(P));
        let rhs = self.a.fma(factor, modulus, self.k[k]);
        self.eq(x, rhs);
    }
    fn cube(&mut self, j: usize, offset: usize, external: bool) -> A::V {
        let x = self.k[2 * j];
        let low = self.v[limb(offset, external)];
        let high = self.v[limb(offset + 1, external)];
        let inverse = if j == 7 {
            self.v[35]
        } else {
            self.late[57 + j]
        };
        let top = self.a.base(field(MAX_HI));
        let delta = self.a.sub(high, top);
        let test = self.a.mul(delta, inverse);
        self.eq(test, low);
        let scale = self.a.base(field(B));
        let pair = self.a.fma(scale, high, low);
        let shift = self.a.base(field(H));
        let y = self.a.sub(pair, shift);
        let factor = self.signed(offset + 2, 2, external);
        let modulus = self.a.base(field(P));
        let rhs = self.a.fma(factor, modulus, y);
        let square = self.a.mul(x, x);
        self.eq(square, rhs);
        let third = self.a.mul(x, y);
        self.reduce(third, 2 * j + 1, offset + 4, 2, external);
        self.k[2 * j + 1]
    }
    fn wide(&mut self, initial: bool, index: usize, k: usize, q: usize, rc: A::V) {
        let mut lo = rc;
        let mut hi = self.a.zero();
        let end = if index < 10 { 16 + index } else { 26 };
        for j in 0..end {
            let c = coefficient(initial, index, j);
            let low = self.a.base(field(c.rem_euclid(B)));
            let high = self.a.base(field(c.div_euclid(B)));
            lo = self.a.fma(low, self.v[j], lo);
            hi = self.a.fma(high, self.v[j], hi);
        }
        let p = self.a.base(field(P));
        let radix = self.a.base(field(B));
        let carry = self.signed(q + 3, 3, false);
        let qhi = self.signed(q + 1, 2, false);
        let reduced = self.a.fma(self.v[limb(q, false)], p, self.k[k]);
        let low = self.a.fma(radix, carry, reduced);
        self.eq(lo, low);
        let high = self.a.sum(&[hi, carry]);
        let expected = self.a.mul(p, qhi);
        self.eq(high, expected);
    }
    fn partial(&mut self, op: usize) {
        let step = (op - PART) % 5;
        let initial = op < PART + 5;
        if step < 3 {
            let n = if step == 2 { 2 } else { 4 };
            for j in 0..n {
                let i = 4 * step + j;
                self.wide(initial, i, 2 * j, 12 * j, self.fixed[12 + j]);
                let z = self.cube(j, 12 * j + 6, false);
                self.eq(z, self.v[16 + i]);
            }
            for j in 0..16 + 4 * step + n {
                self.eq(self.v[j], self.next[j]);
            }
        } else {
            let zero = self.a.zero();
            for j in 0..8 {
                self.wide(initial, 10 + 8 * (step - 3) + j, j, 6 * j, zero);
                self.eq(self.k[j], self.next[if step == 3 { 26 + j } else { 8 + j }]);
            }
            if step == 3 {
                for j in 0..26 {
                    self.eq(self.v[j], self.next[j]);
                }
            } else {
                for j in 0..8 {
                    self.eq(self.v[26 + j], self.next[j]);
                }
            }
        }
    }
    fn mix(&mut self, start: usize) -> [A::V; 16] {
        let zero = self.a.zero();
        let w: [_; 16] = core::array::from_fn(|i| {
            self.a.linear::<4>(
                core::array::from_fn(|j| (field(M4[i % 4][j]), self.v[start + 4 * (i / 4) + j])),
                zero,
            )
        });
        let sums: [_; 4] =
            core::array::from_fn(|i| self.a.sum(&[w[i], w[i + 4], w[i + 8], w[i + 12]]));
        core::array::from_fn(|i| self.a.sum(&[sums[i % 4], w[i]]))
    }
    fn external(&mut self, op: usize) {
        let mut state = if op == MIX {
            self.mix(0)
        } else {
            core::array::from_fn(|i| self.v[i])
        };
        for j in 0..8 {
            let i = if op == SECOND || op == LAST { 8 + j } else { j };
            let shifted = self.a.sum(&[state[i], self.fixed[16 + j]]);
            self.reduce(shifted, 2 * j, 7 * j, 1, true);
            state[i] = self.cube(j, 7 * j + 1, true);
        }
        let offset = if op == LAST { 16 } else { 0 };
        for (j, x) in state.into_iter().enumerate() {
            self.eq(x, self.next[offset + j]);
        }
    }
    fn quartic(&mut self, start: usize, k: usize) {
        let mut out = [self.a.zero(); 4];
        for (j, group) in PRODUCTS.iter().enumerate() {
            let lane = LANES[j];
            let mut sum = out[lane];
            for &(l, r) in *group {
                sum = self.a.fma(self.v[start + l], self.v[start + 4 + r], sum);
            }
            self.reduce(sum, k + j, 2 * (k + j), 2, false);
            out[lane] = self.k[k + j];
        }
        for (j, x) in out.into_iter().enumerate() {
            self.eq(x, self.v[start + 8 + j]);
        }
    }
    fn public(&mut self, op: usize) {
        let radix = self.a.base(field(256));
        let mut word = self.a.zero();
        let one = self.a.one();
        for i in 0..8 {
            self.eq(self.v[i], self.v[84 + i]);
            let shifted = self.a.mul(radix, self.v[i]);
            self.eq(shifted, self.v[92 + i]);
            word = self.a.fma(word, radix, self.v[i]);
            if i == 3 {
                let max = self.a.base(Fp::from_u64(u64::from(u32::MAX)));
                let delta = self.a.sub(word, max);
                let check = self.a.mul(delta, self.v[8]);
                self.eq(check, one);
            }
        }
        self.eq(word, self.relation.public[5 + op - PUBLIC]);
    }
    fn instruction(&mut self, op: usize) {
        match op {
            CONST => {
                for i in 0..12 {
                    self.eq(self.v[i], self.fixed[12 + i]);
                }
            }
            RANGE => {
                for i in 0..16 {
                    self.eq(self.v[i], self.k[i]);
                }
            }
            ADD | SUB | MUL => {
                for i in 0..8 {
                    let left = self.v[i * 3];
                    let right = self.v[i * 3 + 1];
                    let raw = match op {
                        ADD => self.a.sum(&[left, right]),
                        SUB => self.a.sub(left, right),
                        _ => self.a.mul(left, right),
                    };
                    self.reduce(raw, i, 2 * i, 2, false);
                    self.eq(self.v[i * 3 + 2], self.k[i]);
                }
            }
            QUARTIC => {
                self.quartic(0, 0);
                self.quartic(12, 8);
            }
            SELECT => {
                for i in (0..20).step_by(5) {
                    let bit = self.v[i];
                    let square = self.a.mul(bit, bit);
                    self.eq(square, bit);
                    let delta = self.a.sub(self.v[i + 2], self.v[i + 1]);
                    let lo = self.a.fma(bit, delta, self.v[i + 1]);
                    self.eq(lo, self.v[i + 3]);
                    let sum = self.a.sum(&[self.v[i + 1], self.v[i + 2]]);
                    let hi = self.a.sub(sum, lo);
                    self.eq(hi, self.v[i + 4]);
                }
            }
            MIX | DIRECT | SECOND | LAST => self.external(op),
            END => {
                for (i, x) in self.mix(16).into_iter().enumerate() {
                    self.reduce(x, i, i, 1, false);
                    self.eq(self.v[i], self.k[i]);
                }
            }
            PART..LAST => self.partial(op),
            _ => self.public(op),
        }
    }
    fn lookups(&mut self, late: &[A::V]) {
        let f = self.fixed;
        let bus = &self.relation.bus;
        let one = self.a.one();
        let zero = self.a.zero();
        let wide = self.a.sum(&[f[48], f[49], f[53], f[54]]);
        let short = self.a.sum(&[wide, f[50], f[55]]);
        let part4 = self.a.mul(f[58], wide);
        let part2 = self.a.mul(f[58], short);
        let mut sum = cubic(self.a, late);
        let start = self.a.mul(sum, f[60]);
        self.eq(start, zero);
        for group in 0..TERMS.div_ceil(GROUP) {
            let mut den = one;
            let mut num = zero;
            for i in group * GROUP..TERMS.min((group + 1) * GROUP) {
                let (x, tag, mult) = match i {
                    0..24 => (self.v[i], f[i], f[24 + i]),
                    24..40 => (self.v[37 + 3 * (i - 24)], one, one),
                    40..56 => (self.v[36 + 3 * (i - 40)], zero, one),
                    56..99 => (self.v[84 + i - 56], zero, one),
                    99..112 => (self.v[16 + i - 99], zero, f[63]),
                    112..120 => (self.v[limb((i - 112) * 7 + 2, true)], one, f[63]),
                    120..124 => (
                        self.v[limb((i - 120) * 12 + 7, false)],
                        one,
                        if i < 122 { part2 } else { part4 },
                    ),
                    _ => (f[61], f[62], self.v[127]),
                };
                let pole = self
                    .a
                    .dot(&[(bus.powers[1], x), (bus.powers[2], tag)], bus.gamma);
                let term = self.a.mul(mult, den);
                num = self.a.fma(num, pole, term);
                den = self.a.mul(den, pole);
            }
            let value = cubic(self.a, &late[3 + 3 * group..]);
            let lhs = self.a.mul(value, den);
            self.eq(lhs, num);
            sum = self.a.sum(&[sum, value]);
        }
        let end = cubic(self.a, &late[64..]);
        self.eq(sum, end);
    }
}
impl Air for Shrink {
    type Shape = &'static [u8];
    fn zkvm_id(&self) -> ZkVmId {
        ZkVmId::Sp1
    }
    fn schedule(&self) -> Schedule {
        N26
    }
    fn shape(&self) -> Self::Shape {
        b"sp1/d83ed91f/v6.1.0/shrink/koalabear/v2"
    }
    fn evaluate<A: Arith>(
        &self,
        a: &mut A,
        rows: &Openings<A::V>,
        relation: &Relation<A::V>,
    ) -> A::V {
        let [fixed, main, first, late] = rows;
        let read = |i: usize, offset: usize| {
            if i < 64 {
                main[i + offset]
            } else {
                first[i - 64 + offset]
            }
        };
        let v = core::array::from_fn(|i| read(physical(i), 0));
        let next = core::array::from_fn(|i| read(raw(i), 64));
        let zero = a.zero();
        let mut check = Check {
            a,
            v,
            late,
            next,
            k: [zero; 16],
            fixed,
            relation,
            acc: zero,
        };
        let shift = check.a.base(field(H));
        let radix = check.a.base(field(B));
        let top = check.a.base(field(MAX_HI));
        for j in 0..16 {
            let index = 36 + 3 * j;
            let pair = check.a.fma(radix, v[index + 1], v[index]);
            check.k[j] = check.a.sub(pair, shift);
        }
        let mut acc = zero;
        for op in 1..=LAST {
            let flag = check.a.mul(fixed[48 + op % 8], fixed[56 + op / 8]);
            if !check.a.absent(flag) {
                check.acc = zero;
                check.instruction(op);
                acc = check.a.fma(flag, check.acc, acc);
            }
        }
        check.acc = acc;
        for j in 0..16 {
            let index = 36 + 3 * j;
            let delta = check.a.sub(v[index + 1], top);
            let low = check.a.mul(delta, v[index + 2]);
            check.eq(low, v[index]);
        }
        check.lookups(late);
        check.acc
    }
}
