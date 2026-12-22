//! Mini-circuit reductions, deferred masks and wiring.
#![expect(
    clippy::many_single_char_names,
    reason = "match the algebraic notation for sumcheck points and terms"
)]
use super::{Channel, Engine, Fp, Invalid, Pair, Program, Reader, Result, W, WrapMode, lerp};
use crate::{TERMS, WIRES, constant, decode, terms, wiring_over};
use starkryoshka_transcript::{Hasher, Keccak256Hasher};

pub(super) const MASK: usize = 283;
type Point<'a> = [W<'a>; 12];
pub(super) struct Opening<'a> {
    pub context: Pair<'a>,
    pub z: Point<'a>,
    pub l: Point<'a>,
    pub pad: [W<'a>; 15],
    pub values: [W<'a>; 29],
    pub weights: [W<'a>; MASK + WIRES],
    pub value: W<'a>,
}
#[derive(Clone, Copy)]
struct Mask<'a> {
    point: Point<'a>,
    sum: W<'a>,
    value: W<'a>,
}
impl<'a> Mask<'a> {
    fn empty(e: &'a Engine<'a>) -> Self {
        Self {
            point: [e.zero(); 12],
            sum: e.zero(),
            value: e.zero(),
        }
    }
}
fn batch<'a>(t: &mut Channel<'a>, masks: &[Mask<'a>], weights: &mut [W<'a>]) -> Result<W<'a>> {
    let e = t.e;
    let eta = t.coin(b"mask-batch", 0)?;
    e.nonzero(eta);
    let mut a = e.one();
    let mut total = e.zero();
    let mut dst = weights.iter_mut();
    for (i, m) in masks.iter().enumerate() {
        let n = if masks.len() == 1 { 12 } else { i + 1 };
        let b = a * eta;
        total += a * m.sum + b * m.value;
        let half = a * Fp::from_u64(1 << (n - 1));
        *dst.next().ok_or(Invalid)? = half + half + b;
        for &x in &m.point[..n] {
            let mut l = e.layout.get();
            l.powers += 1;
            l.overflow |= l.powers > 90;
            e.layout.set(l);
            e.band(1792 + 4 * (l.powers - 1), 4);
            let mut v = b;
            for _ in 0..3 {
                v *= x;
                *dst.next().ok_or(Invalid)? = half + v;
            }
            e.resume();
        }
        a = b * eta;
    }
    if dst.next().is_some() {
        return Err(Invalid);
    }
    Ok(total)
}
fn rounds<'a, const N: usize>(
    t: &mut Channel<'a>,
    r: &mut Reader,
    n: usize,
    private: bool,
    mut claim: W<'a>,
) -> Result<(Mask<'a>, [W<'a>; N], W<'a>)> {
    let e = t.e;
    let mut m = Mask::empty(e);
    let mut rho = e.zero();
    if private && n != 0 {
        m.sum = r.field(e)?;
        t.fields(b"mask-sum", n, &[m.sum])?;
        rho = t.coin(b"rho", n)?;
        e.nonzero(rho);
        claim += rho * m.sum;
    }
    let sixth = Fp::from_canonical_limbs([1, 0, 0x5000_0000_0000_0000]).ok_or(Invalid)?;
    for j in 0..n {
        let mut l = e.layout.get();
        l.cubic += 1;
        l.overflow |= l.cubic > 90;
        e.layout.set(l);
        e.band(3072 + 8 * (l.cubic - 1), 8);
        let h = r.fields::<3>(e)?;
        t.fields(b"round", j, &h)?;
        let x = t.coin(b"coin", j)?;
        m.point[j] = x;
        let b = claim - h[0];
        let second = h[1] - b - b + h[0];
        let third = h[2] - h[1] - h[1] + b - second;
        claim = lerp(h[0], b, x)
            + x * (x - e.one()) * (second * Fp::HALF + (x - e.one() - e.one()) * third * sixth);
        e.resume();
    }
    if private && n != 0 {
        m.value = r.field(e)?;
        t.fields(b"mask-eval", n, &[m.value])?;
        claim -= rho * m.value;
    }
    let v = r.fields(e)?;
    t.fields(b"terminal", n, &v)?;
    Ok((m, v, claim))
}
fn equality<'a>(e: &'a Engine<'a>, a: &[W<'a>], b: &[W<'a>]) -> W<'a> {
    let end = e.layout.get().cubic;
    e.band(1536 + 2 * (end - a.len()), 2 * a.len());
    let value = a
        .iter()
        .zip(b)
        .fold(e.one(), |v, (&x, &y)| v * lerp(e.one() - x, x, y));
    e.resume();
    value
}
fn gate_eval<'a>(v: &[W<'a>; 28], beta: W<'a>) -> W<'a> {
    let e = beta.e;
    let get = |i: u8| if i == 255 { e.one() } else { v[usize::from(i)] };
    let mut gates = [e.zero(); 13];
    for a in terms() {
        gates[usize::from(a.gate)] += get(a.left) * get(a.right) * a.coefficient;
    }
    gates.into_iter().rev().fold(e.zero(), |x, y| x * beta + y)
}
fn term_digest() -> [u8; 32] {
    let mut h = Keccak256Hasher::default();
    let terms: [_; TERMS] = terms();
    for a in terms {
        h.update(&[a.gate, a.left, a.right]);
        h.update(&a.coefficient.to_be_bytes());
    }
    h.finalize()
}
fn fixed<'a>(x: &Point<'a>, v: &[W<'a>; 28]) {
    let e = x[0].e;
    let mut eq = [e.one(); 256];
    for (j, &r) in x[..8].iter().enumerate() {
        for i in 0..1 << j {
            let hi = eq[i] * r;
            eq[i] -= hi;
            eq[i + (1 << j)] = hi;
        }
    }
    let mut active = e.zero();
    let mut rc = e.zero();
    for (i, &a) in eq[..crate::PRODUCTS].iter().enumerate() {
        active += a;
        if i < crate::BOXES {
            rc += a * Fp::from_u64(constant(i));
        }
    }
    e.equal(active, v[27]);
    e.equal(rc, v[21]);
}
fn lookup<'a>(
    t: &mut Channel<'a>,
    r: &mut Reader,
    private: bool,
    weights: &mut [W<'a>],
) -> Result<(Point<'a>, Pair<'a>, W<'a>)> {
    let e = t.e;
    let gamma = t.coin(b"gamma", 0)?;
    let mut frac = r.fields::<2>(e)?;
    e.equal(frac[0], e.zero());
    e.nonzero(frac[1]);
    t.fields(b"root", 0, &frac)?;
    let mut lambda = t.coin(b"lambda", 0)?;
    let mut point = [e.zero(); 12];
    let mut masks = [Mask::empty(e); 12];
    for i in 0..=12 {
        let (m, [a, b, c, d], term) = rounds(t, r, i, private, frac[0] + lambda * frac[1])?;
        if i != 0 {
            masks[i - 1] = m;
        }
        e.equal(
            term,
            equality(e, &point[..i], &m.point) * (a * d + c * b + lambda * b * d),
        );
        if i == 12 {
            let _selector = t.coin(b"branch", i)?;
            e.equal(c, -e.one());
            let identity = m.point.iter().rev().fold(e.zero(), |x, &y| x + x + y);
            e.equal(identity, gamma - b);
            let value = if private {
                batch(t, &masks, weights)?
            } else {
                e.zero()
            };
            return Ok((m.point, [a, gamma - d], value));
        }
        let [u, next] = t.coins(b"branch-lambda", i)?;
        lambda = next;
        frac = [lerp(a, c, u), lerp(b, d, u)];
        point[0] = u;
        point[1..=i].copy_from_slice(&m.point[..i]);
    }
    Err(Invalid)
}
impl Program {
    fn config<'a>(self, e: &'a Engine<'a>, root: Pair<'a>) -> Result<Pair<'a>> {
        let p = self.params;
        if self.public[0] != 0 {
            return Err(Invalid);
        }
        let mut t = Channel::new(e, 0);
        t.bytes(
            b"mini/v3",
            0,
            b"gl4-rf8-rp22-m4-d1234/12x16/3813/p191-t8-rf8-rp57/4ary/v2",
        )?;
        t.bytes(
            b"policy",
            0,
            &[p.wrap_mode as u8, 0, u8::from(self.fast), self.public[0]],
        )?;
        t.bytes(b"folds", p.log_inv_rate, p.folding_factors)?;
        t.bytes(b"shrink", p.log_degree, p.domain_shrink)?;
        t.bytes(b"queries", p.min_zk_blinding_dof, p.num_queries)?;
        t.bytes(b"work", 0, p.grinding_bits_queries)?;
        t.bytes(b"key", 0, &self.public[1..33])?;
        t.bytes(b"output", 0, &self.public[33..])?;
        t.fields(b"witness", 0, &root)?;
        Ok(t.digest())
    }
    #[expect(
        clippy::large_stack_arrays,
        reason = "bounded wiring coefficients for the no-alloc verifier"
    )]
    pub(super) fn inner<'a>(
        self,
        e: &'a Engine<'a>,
        r: &mut Reader,
        root: Pair<'a>,
    ) -> Result<Opening<'a>> {
        let context = self.config(e, root)?;
        let mode = self.params.wrap_mode as u8;
        let private = self.params.wrap_mode == WrapMode::Zk;
        let mut weights = [e.zero(); MASK + WIRES];
        let mut t = Channel::session(e, mode, context, b"gkr/v2")?;
        t.bytes(b"shape", 0, &[2, 12, 28])?;
        t.bytes(b"terms", 0, &term_digest())?;
        let beta = t.coin(b"gate", 0)?;
        let row = t.coins::<12>(b"row", 0)?;
        let (m, v, term) = rounds(&mut t, r, 12, private, e.zero())?;
        e.equal(term, equality(e, &row, &m.point) * gate_eval(&v, beta));
        e.band(2561, 255);
        fixed(&m.point, &v);
        e.resume();
        let mut value = if private {
            batch(&mut t, &[m], &mut weights[..37])?
        } else {
            e.zero()
        };
        let z_digest = t.digest();
        let mut t = Channel::session(e, mode, context, b"gkr/v2")?;
        t.bytes(b"shape", 0, &[3, 12, 3])?;
        let (l, pair, lookup_value) = lookup(&mut t, r, private, &mut weights[37..MASK])?;
        let l_digest = t.digest();
        let mut values = [e.zero(); 29];
        values[..27].copy_from_slice(&v[..27]);
        values[27..].copy_from_slice(&pair);
        let mut t = Channel::session(e, mode, [e.zero(); 2], b"gkr/batch/v1")?;
        t.bytes(
            b"offset",
            0,
            &(if private { 3813u32 } else { 0 }).to_be_bytes(),
        )?;
        t.fields(b"reduction", 0, &z_digest)?;
        t.fields(b"reduction", 1, &l_digest)?;
        if private {
            let eta = t.coin(b"mask-merge", 0)?;
            e.nonzero(eta);
            e.band(2304, 256);
            for w in &mut weights[37..MASK] {
                *w *= eta;
            }
            e.resume();
            value += eta * lookup_value;
        }
        let mut t = Channel::session(e, mode, t.digest(), b"mini/wiring/v1")?;
        let coin = t.coin(b"wire", 0)?;
        e.nonzero(coin);
        let pad = t.coins(b"padding", 0)?;
        let public = |bytes: &[u8]| decode(bytes.try_into().ok()?);
        e.band(3840, 688);
        let mut lane = 0;
        value += wiring_over(
            public(&self.public[1..33]).ok_or(Invalid)?,
            public(&self.public[33..]).ok_or(Invalid)?,
            coin,
            weights.last_chunk_mut().ok_or(Invalid)?,
            e.zero(),
            e.one(),
            |x| {
                let restore = e.layout.get().band;
                e.band(6528 + (lane / 3) * 4 + lane % 3, 1);
                let y = x * e.one();
                lane += 1;
                let mut l = e.layout.get();
                l.band = restore;
                e.layout.set(l);
                y
            },
        );
        e.resume();
        Ok(Opening {
            context: t.digest(),
            z: m.point,
            l,
            pad,
            values,
            weights,
            value,
        })
    }
}
