//! leanVM verifier AIR. The fixed table is an instruction stream. Its
//! commitment belongs to the verification key. The same evaluator runs
//! natively and in the n22 circuit.
#![allow(
    clippy::many_single_char_names,
    clippy::similar_names,
    clippy::needless_range_loop,
    reason = "indexed AIR and polynomial notation"
)]
use crate::gadgets::{U, U2};
use crate::{
    air::{Arith, permutation_rows},
    proof::late::{Air, N25, Openings, Relation, Schedule},
};
use core::{
    cell::RefCell,
    ops::{Add, Mul, Sub},
};
use starkryoshka_adapter_common::ZkVmId;
#[cfg(feature = "leanvm")]
use starkryoshka_field::Ef;
use starkryoshka_field::Fp;

#[cfg(feature = "leanvm")]
pub(crate) mod build;
#[cfg(feature = "leanvm")]
pub use build::{Execution, Wiring};
#[cfg(all(feature = "leanvm", feature = "test-vectors", test))]
pub(crate) mod tests;

/// Registered leanVM shape. The key additionally binds the bytecode,
/// guest IV, fixed table and outer commitment schedule.
#[derive(Clone, Copy, Debug)]
pub struct LeanVm;

// Fixed columns 0..16 are bus addresses and 16..32 their signed counts.
// 32..40 hold instruction parameters, 40..64 selectors. Arithmetic and
// wiring instructions reuse unused ports for node and edge metadata.
const BITS: usize = 40;
pub(crate) const SOURCE: usize = 41;
pub(crate) const NODE: usize = 42;
pub(crate) const RANGE: usize = 43;
pub(crate) const WIRE: usize = 44;
const ADVANCE: usize = 45;
const END: usize = 46;
const START: usize = 47;
pub(crate) const P2: usize = 48;
pub(crate) const FIXED: usize = 51;
pub(crate) const PARITY: usize = 52;
pub(crate) const THETA: usize = 53;
pub(crate) const ROTATE: usize = 54;
pub(crate) const CHI: usize = 55;
const SUB: usize = 56;
pub(crate) const CANON: usize = 57;
pub(crate) const WORK: usize = 58;
pub(crate) const PACK: usize = 59;
pub(crate) const ADD: usize = 60;
pub(crate) const ROUTE: usize = 61;
pub(crate) const PUBLIC: usize = 62;
const FIRST: usize = 63;
pub(crate) const WEIGHT: u64 = 1 << 22;
const BIAS: u64 = 4096;

// Lightweight algebraic notation over the native field and the recursion
// circuit. The borrow ends at each primitive, including inside dot products.
struct X<'a, A: Arith>(&'a RefCell<&'a mut A>, A::V);
impl<A: Arith> Copy for X<'_, A> {}
impl<A: Arith> Clone for X<'_, A> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<A: Arith> Add for X<'_, A> {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        let mut a = self.0.borrow_mut();
        Self(self.0, a.add(self.1, rhs.1))
    }
}
impl<A: Arith> Sub for X<'_, A> {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        Self(self.0, self.0.borrow_mut().sub(self.1, rhs.1))
    }
}
impl<A: Arith> Mul for X<'_, A> {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        Self(self.0, self.0.borrow_mut().mul(self.1, rhs.1))
    }
}
impl<A: Arith> X<'_, A> {
    fn k(self, x: u64) -> Self {
        Self(self.0, self.0.borrow_mut().base(Fp::from_u64(x)))
    }
    fn active(self) -> bool {
        !self.0.borrow().absent(self.1)
    }
    fn mul_add(self, rhs: Self, bias: Self) -> Self {
        Self(self.0, self.0.borrow_mut().fma(self.1, rhs.1, bias.1))
    }
    fn triple(v: &[Self]) -> Self {
        let mut a = v[0].0.borrow_mut();
        let u = a.constant(U);
        let u2 = a.constant(U2);
        Self(v[0].0, a.dot(&[(u, v[1].1), (u2, v[2].1)], v[0].1))
    }
    fn dot<const N: usize>(self, terms: impl Fn(usize) -> (Self, Self)) -> Self {
        let pairs: [_; N] = core::array::from_fn(|i| {
            let (x, y) = terms(i);
            (x.1, y.1)
        });
        Self(self.0, self.0.borrow_mut().dot(&pairs, self.1))
    }
    fn binary(v: &[Self]) -> Self {
        let mut acc = v[0].k(0);
        for &x in v.iter().rev() {
            acc = acc.k(2).mul_add(acc, x);
        }
        acc
    }
    fn xor(self, b: Self) -> Self {
        let twice = self.k(2) * self;
        self + (b - twice * b)
    }
    fn pow2(self, n: usize) -> Self {
        (0..n).fold(self, |x, _| x * x)
    }
}

// One independent alpha batch per group. Mutually exclusive instructions
// can reuse the same powers. All group bounds are independent of the rows.
struct Checks<'a, A: Arith> {
    alpha: X<'a, A>,
    value: X<'a, A>,
    n: usize,
}
impl<'a, A: Arith> Checks<'a, A> {
    fn new(alpha: X<'a, A>) -> Self {
        Self {
            alpha,
            value: alpha.k(0),
            n: 0,
        }
    }
    fn push(&mut self, v: X<'a, A>) {
        self.value = self.alpha.mul_add(self.value, v);
        self.n += 1;
    }
    fn result(&self) -> X<'a, A> {
        debug_assert!(self.n <= 128);
        self.value
    }
}

type Values<'a, A> = [X<'a, A>; 84];
type Tuple<'a, A> = (X<'a, A>, X<'a, A>);

// Each pair uses one extension cell. Cross-multiply the two simple
// fractions. Both sums start at zero and have a zero next opening at
// the final row.
fn bus<'a, A: Arith, const N: usize>(
    alpha: X<'a, A>,
    terms: [Tuple<'a, A>; N],
    table: &Values<'a, A>,
    start: usize,
    enable: X<'a, A>,
    first: X<'a, A>,
) -> X<'a, A> {
    let mut checks = Checks::new(alpha);
    let before = X::triple(table);
    checks.push(first * before);
    let mut delta = alpha.k(0);
    for (j, &[(x, p), (y, q)]) in terms.as_chunks::<2>().0.iter().enumerate() {
        let v = X::triple(&table[start + 3 * j..]);
        checks.push(enable * (p * q * v - x * q - y * p));
        delta = delta + v;
    }
    checks.push(X::triple(&table[64..]) - before - enable * delta);
    checks.result()
}

fn main_terms<'a, A: Arith>(
    f: &Values<'a, A>,
    m: &Values<'a, A>,
    beta: X<'a, A>,
    address: X<'a, A>,
    gamma: X<'a, A>,
) -> [Tuple<'a, A>; 24] {
    let zero = beta.k(0);
    let normal = beta.k(1) - f[NODE];
    core::array::from_fn(|i| {
        let mut value = m[i];
        if i < 8 {
            let packed = X::binary(&m[8 * i..8 * i + 8]);
            value = f[BITS].mul_add(packed - m[i], value);
        }
        if i == 8 || i == 9 {
            value = f[SUB].mul_add(m[40 + i - 8] - m[i], value);
        }
        if i == 8 {
            value = f[CANON].mul_add(X::binary(&m[..64]) - m[i], value);
        }
        if i < 16 {
            value = f[P2 + 2].mul_add(m[36 + i] - m[i], value);
        }
        value = f[NODE].mul_add(m[24 + i] - m[i], value);
        let mut num = f[NODE];
        let mut addr = zero;
        if i < 16 {
            num = num + f[16 + i];
            addr = normal * f[i];
        }
        if i == 0 {
            value = f[RANGE].mul_add(f[32] - m[0], value);
            num = num - f[RANGE] * m[0];
        }
        (num, beta.mul_add(value, address.mul_add(addr, gamma)))
    })
}

fn check_bits<'a, A: Arith>(
    checks: &mut Checks<'a, A>,
    f: &Values<'a, A>,
    m: &Values<'a, A>,
    one: X<'a, A>,
) {
    let bits = f[BITS] + f[NODE];
    for i in 0..64 {
        let flag = if i < 24 { bits } else { f[BITS] };
        checks.push(flag * m[i] * (m[i] - one));
    }
    // A K node occupies three chunks, of which only 16 bits in the
    // final chunk are real. The other eight bits and carries are zero.
    for i in 16..24 {
        checks.push(f[NODE] * f[END] * f[34] * m[i]);
        checks.push(f[NODE] * f[END] * f[34] * (m[24 + i] - checks.alpha.k(BIAS)));
    }
}

fn chips<'a, A: Arith>(
    alpha: X<'a, A>,
    f: &Values<'a, A>,
    m: &Values<'a, A>,
    l: &Values<'a, A>,
    public: [X<'a, A>; 9],
) -> X<'a, A> {
    let mut checks = Checks::new(alpha);
    let zero = alpha.k(0);
    let one = alpha.k(1);
    check_bits(&mut checks, f, m, one);
    let result = checks.result();
    // These selectors are disjoint from each other, but some share a
    // row with bit checks, so give their residuals a separate alpha range.
    let mut total = zero;
    for op in [
        FIXED, PARITY, THETA, ROTATE, CHI, SUB, CANON, PACK, ADD, ROUTE, PUBLIC,
    ] {
        if !f[op].active() {
            continue;
        }
        let mut c = Checks::new(alpha);
        match op {
            FIXED => {
                for i in 0..8 {
                    c.push(m[i] - f[32 + i]);
                }
            }
            PARITY => {
                for i in 0..8 {
                    let x = (1..5).fold(m[i], |acc, j| acc.xor(m[8 * j + i]));
                    c.push(x - m[40 + i]);
                }
            }
            THETA => {
                for i in 0..8 {
                    let r = if i == 0 { m[31] } else { m[15 + i] };
                    c.push(m[i].xor(m[8 + i]).xor(r) - m[32 + i]);
                }
            }
            ROTATE => {
                for j in [0, 24] {
                    for i in 0..8 {
                        let v = zero.dot::<8>(|r| (f[32 + r], m[j + ((i + 16 - r) % 16)]));
                        let v = if j == 0 { v * f[8 + i] } else { v };
                        c.push(v - m[j + 16 + i]);
                    }
                }
            }
            CHI => {
                for j in [0, 32] {
                    for i in 0..8 {
                        let x = m[j + i].xor((one - m[j + 8 + i]) * m[j + 16 + i]);
                        let x = if j == 0 { x.xor(f[32 + i]) } else { x };
                        c.push(x - m[j + 24 + i]);
                    }
                }
            }
            SUB => {
                let mut borrow = m[24];
                c.push(borrow * (one - borrow));
                for i in 0..8 {
                    let diff = m[i] - m[8 + i] - borrow;
                    borrow = m[25 + i];
                    c.push(diff + alpha.k(2) * borrow - m[16 + i]);
                }
                c.push(m[24] - m[40]);
                c.push(m[32] - m[41]);
            }
            CANON => {
                let lo = X::binary(&m[..32]);
                let high = X::binary(&m[32..64]);
                let gap = alpha.k(0xffff_ffff) - high;
                c.push((one - gap * l[60]) * (lo + f[32] * (one - lo)));
                for &bit in &m[..17] {
                    c.push(f[WORK] * bit);
                }
            }
            PACK => {
                for j in [0, 7] {
                    let v = zero.dot::<6>(|i| (m[j + i], alpha.k(1 << (8 * i))));
                    c.push(v - m[j + 6]);
                }
            }
            ADD => {
                for i in 0..4 {
                    c.push(m[i] + m[4 + i] - m[8 + i]);
                }
            }
            ROUTE => {
                for &b in &m[16..24] {
                    c.push(b * (b - one));
                }
                c.push(X::binary(&m[16..24]) - m[12]);
                let direction = zero.dot::<8>(|i| (m[16 + i], f[32 + i]));
                for i in 0..4 {
                    c.push(m[i] + direction * (m[4 + i] - m[i]) - m[8 + i]);
                }
            }
            PUBLIC => {
                let v = zero.dot::<8>(|i| (m[7 - i], alpha.k(1 << (8 * i))));
                let lane = zero.dot::<4>(|i| (f[32 + i], public[5 + i]));
                c.push(v - lane);
            }
            _ => unreachable!(),
        }
        total = f[op].mul_add(c.result(), total);
    }
    alpha.pow2(7).mul_add(total, result)
}

// One row per source limb or 24-bit arithmetic chunk. Evaluate each
// eight-bit piece separately, including those that straddle a limb.
fn parts<'a, A: Arith>(
    f: &Values<'a, A>,
    m: &Values<'a, A>,
    z: X<'a, A>,
    w: X<'a, A>,
) -> [X<'a, A>; 2] {
    let zero = z.k(0);
    let one = z.k(1);
    let z8 = z.pow2(3);
    let mut zp = [one; 8];
    for i in 1..8 {
        zp[i] = zp[i - 1] * z8;
    }
    let yp = [one, w, w * w];
    let mut values = [zero; 2];
    for j in 0..3 {
        let mut scale = zero.dot::<8>(|k| {
            let i = 3 * k + j;
            (f[32 + k], zp[i % 8] * yp[i / 8])
        }) * f[NODE];
        if j == 0 {
            scale = scale + f[SOURCE] * zero.dot::<3>(|k| (f[32 + k], yp[k]));
        }
        let eval = |start: usize, bias: X<'a, A>| {
            m[start..start + 8]
                .iter()
                .rev()
                .fold(zero, |acc, &b| acc.mul_add(z, b - bias))
        };
        {
            let word = eval(8 * j, zero);
            values[0] = scale.mul_add(word, values[0]);
            let carry = eval(24 + 8 * j, z.k(BIAS));
            values[1] = (f[NODE] * scale).mul_add(carry, values[1]);
        }
    }
    let rest = m[8..64].iter().rev().fold(zero, |s, &v| s.mul_add(z, v));
    values[0] = values[0] + f[SOURCE] * zero.dot::<3>(|k| (f[32 + k], yp[k])) * z8 * rest;
    values
}

struct Node<'a, A: Arith> {
    output: X<'a, A>,
    carry: X<'a, A>,
    weight: X<'a, A>,
}
fn late_terms<'a, A: Arith>(
    f: &Values<'a, A>,
    l: &Values<'a, A>,
    node: &Node<'a, A>,
    beta: X<'a, A>,
    address: X<'a, A>,
    gamma: X<'a, A>,
) -> [Tuple<'a, A>; 14] {
    let den = |id, v| beta.mul_add(v, address.mul_add(id, gamma));
    core::array::from_fn(|i| match i {
        12 => (f[END] * f[13], den(f[12], node.output)),
        13 => (f[END] * f[14], den(f[12] + beta.k(WEIGHT), node.weight)),
        _ => (
            beta.k(0) - f[WIRE] * f[16 + i],
            den(f[i], X::triple(&l[15 + 3 * i..])),
        ),
    })
}

fn arithmetic<'a, A: Arith>(
    alpha: X<'a, A>,
    f: &Values<'a, A>,
    l: &Values<'a, A>,
    node: &Node<'a, A>,
    rho: X<'a, A>,
    quotient: X<'a, A>,
) -> X<'a, A> {
    let zero = alpha.k(0);
    let one = alpha.k(1);
    let mut check = Checks::new(alpha);
    let weight = node.weight;
    check.push(f[FIRST] * (weight - one));
    let advance = weight + f[END] * f[NODE] * (rho - one) * weight;
    check.push(f[ADVANCE] * (advance - X::triple(&l[70..])));
    for (col, value) in [(9, node.output), (12, node.carry)] {
        check.push(f[START] * X::triple(&l[col..]));
        check.push((f[SOURCE] + f[NODE] - f[END]) * (X::triple(&l[64 + col..]) - value));
    }
    let mut delta = zero;
    for i in 0..4 {
        let at = 15 + 9 * i;
        let [x, y, scale] = [at, at + 3, at + 6].map(|j| X::triple(&l[j..]));
        check.push(f[WIRE] * f[36 + i] * (x - y));
        check.push(f[WIRE] * f[32 + i] * (one - f[17 + 3 * i]) * (y - one));
        delta = delta + f[32 + i] * scale * x * y;
    }
    let sum = X::triple(&l[3..]);
    let out = node.output + alpha.k(2) * node.carry;
    let contribution = f[WIRE] * delta - f[END] * f[NODE] * weight * out;
    check.push(f[FIRST] * sum);
    check.push(X::triple(&l[67..]) - sum - contribution + f[FIRST] * quotient);
    check.result()
}

impl Air for LeanVm {
    type Shape = &'static [u8];
    fn zkvm_id(&self) -> ZkVmId {
        ZkVmId::LeanVm
    }
    fn schedule(&self) -> Schedule {
        N25
    }
    fn shape(&self) -> Self::Shape {
        // Key::vk hashes this exact shape tag. Keep its original wire spelling.
        b"CaseA/v2/18,69915,54276,20476,47896,1444,3662,4/xmss4/sphincs1/da1/bc23/56,32,23,18/66,38,26,21/work17/no-retries/24x4"
    }
    fn evaluate<A: Arith>(&self, a: &mut A, row: &Openings<A::V>, r: &Relation<A::V>) -> A::V {
        binary_verifier_evaluate(a, row, r)
    }
}
pub(crate) fn binary_verifier_evaluate<A: Arith>(
    a: &mut A,
    row: &Openings<A::V>,
    r: &Relation<A::V>,
) -> A::V {
    let perm = permutation_rows(
        a,
        &row[1],
        [row[0][P2], row[0][P2 + 1], row[0][P2 + 2]],
        r.alpha,
    );
    let context = RefCell::new(a);
    let x = |v| X(&context, v);
    let [f, m, l, t] = row.map(|row| row.map(x));
    let p = &r.point;
    let alpha = x(r.alpha);
    let early = &p.early.bus;
    let main = main_terms(
        &f,
        &m,
        x(early.powers[1]),
        x(early.powers[192]),
        x(early.gamma),
    );
    let first = bus(alpha, main, &l, 15, alpha.k(1) - f[WIRE], f[FIRST]);
    let [output, carry] = parts(&f, &m, x(p.z), x(p.w));
    let node = Node {
        output: output + X::triple(&l[9..]),
        carry: carry + X::triple(&l[12..]),
        weight: X::triple(&l[6..]),
    };
    let late = late_terms(
        &f,
        &l,
        &node,
        x(r.bus.powers[1]),
        x(r.bus.powers[192]),
        x(r.bus.gamma),
    );
    let second = bus(alpha, late, &t, 3, alpha.k(1), f[FIRST]);
    let arithmetic = arithmetic(alpha, &f, &l, &node, x(p.early.rho), x(p.quotient));
    let local = chips(alpha, &f, &m, &l, r.public.map(x));
    let stride = alpha.pow2(7);
    [arithmetic, second, first, x(perm)]
        .into_iter()
        .fold(local, |total, v| stride.mul_add(total, v))
        .1
}
