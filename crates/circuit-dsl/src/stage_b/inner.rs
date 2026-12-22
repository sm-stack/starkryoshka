//! Stage A statement, Zerocheck reduction and the wiring challenge.
#![expect(
    clippy::many_single_char_names,
    reason = "match the algebraic notation of the verifier"
)]
use super::{
    Program, Result,
    channel::Channel,
    engine::{E, Engine, Reader, W},
};
use crate::{LANES, ROUNDS, key, matrix};
use starkryoshka_transcript::{Hasher, Keccak256Hasher};
use starkryoshka_whir::WrapMode;

/// Variables and gate columns of the Stage A mini-circuit.
pub(super) const N: usize = crate::ROW_LOG as usize;
const COLUMNS: usize = crate::WIDTH;
const DEGREE: usize = 8;

pub(super) struct Opening<'a> {
    pub context: [W<'a>; 4],
    pub z: [E<'a>; N],
    pub values: [E<'a>; COLUMNS],
    pub wire: [E<'a>; 2],
    pub eta: Option<E<'a>>,
    pub value: E<'a>,
}

fn term_digest() -> [u8; 32] {
    let mut h = Keccak256Hasher::default();
    for a in crate::terms() {
        h.update(&[a.gate, a.left, a.right]);
        h.update(&a.coefficient.to_be_bytes());
    }
    h.finalize()
}
fn seventh(x: E) -> E {
    let x2 = x.square();
    let x3 = x2 * x;
    x3.square() * x
}
// Gate g is X_g^7 - Y_g, batched by powers of beta.
fn gate_eval<'a>(v: &[E<'a>; COLUMNS], beta: E<'a>) -> E<'a> {
    let e = beta.e();
    let gates: Vec<_> = v.chunks(2).map(|p| seventh(p[0]) - p[1]).collect();
    gates
        .into_iter()
        .rev()
        .fold(E::zero(e), |acc, g| acc * beta + g)
}
pub(super) fn eq_eval<'a>(a: &[E<'a>], b: &[E<'a>]) -> E<'a> {
    let e = a[0].e();
    a.iter().zip(b).fold(E::one(e), |acc, (&x, &y)| {
        let xy = x * y;
        acc * (E::one(e) - x - y + xy.double())
    })
}

impl Program {
    pub(super) fn mode(self) -> u8 {
        self.params.wrap_mode as u8
    }
    pub(super) fn zk(self) -> bool {
        self.params.wrap_mode == WrapMode::Zk
    }
    fn config<'a>(self, e: &'a Engine<'a>, root: [W<'a>; 4]) -> Result<[W<'a>; 4]> {
        let p = self.params;
        let mut t = Channel::new(e, 0);
        t.absorb(b"mini/v4", 0, crate::STAGE_A_VERSION)?;
        // Direct evaluation and the ZisK adapter are both encoded as zero.
        t.absorb(b"policy", 0, &[self.mode(), 0, u8::from(self.fast), 0])?;
        t.absorb(b"folds", p.log_inv_rate, p.folding_factors)?;
        t.absorb(b"shrink", p.log_degree, p.domain_shrink)?;
        t.absorb(b"queries", p.min_zk_blinding_dof, p.num_queries)?;
        t.absorb(b"work", 0, p.grinding_bits_queries)?;
        let words: [W; 8] = core::array::from_fn(|j| e.public(j));
        t.absorb_base(b"public", 0, &words)?;
        t.absorb_digest(b"witness", 0, &root)?;
        Ok(t.state())
    }
    pub(super) fn inner<'a>(
        self,
        e: &'a Engine<'a>,
        r: &mut Reader,
        root: [W<'a>; 4],
    ) -> Result<Opening<'a>> {
        let context = self.config(e, root)?;
        let zk = self.zk();
        let zero = E::zero(e);
        let mut params = [0; 35];
        params[..3].copy_from_slice(&[2, crate::ROW_LOG, 8]);
        params[3..].copy_from_slice(&term_digest());
        let mut t = Channel::session(e, self.mode(), context, b"gkr/v3", &params)?;
        let beta = t.challenge(b"gate", 0)?;
        let mut row = [zero; N];
        t.challenges(b"row", 0, &mut row)?;
        let mut claim = zero;
        let mut sum = zero;
        let mut rho = zero;
        if zk {
            sum = r.ext(e)?;
            t.absorb_ext(b"mask-sum", N, &[sum])?;
            rho = t.challenge(b"rho", N)?;
            e.nonzero(rho.0[1]);
            claim = rho * sum;
        }
        let mut z = [zero; N];
        for (j, x) in z.iter_mut().enumerate() {
            let msg: [E; DEGREE] = r.exts(e)?;
            t.absorb_ext(b"round", j, &msg)?;
            *x = t.challenge(b"coin", j)?;
            let (&c0, high) = msg.split_first().ok_or(super::Invalid)?;
            let linear = high.iter().fold(claim - c0.double(), |acc, &c| acc - c);
            let tail = high.iter().rev().fold(zero, |v, &c| (v + c) * *x);
            claim = (tail + linear) * *x + c0;
        }
        let value = if zk { r.ext(e)? } else { zero };
        let values: [E; COLUMNS] = r.exts(e)?;
        if zk {
            t.absorb_ext(b"mask-eval", N, &[value])?;
        }
        t.absorb_ext(b"terminal", N, &values)?;
        let terminal = eq_eval(&row, &z) * gate_eval(&values, beta);
        e.equal_e(claim, terminal + rho * value);
        let mut eta = None;
        let mut total = zero;
        if zk {
            let x = t.challenge(b"mask-batch", 0)?;
            e.nonzero(x.0[1]);
            total = sum + x * value;
            eta = Some(x);
        }
        let context = t.state();
        let mut w = Channel::session(e, self.mode(), context, b"mini/wiring/v2", &[])?;
        let mut wire = [zero; 2];
        w.challenges(b"wire", 0, &mut wire)?;
        Ok(Opening {
            context: w.state(),
            z,
            values,
            wire,
            eta,
            value: total + Self::wiring_value(e, wire),
        })
    }
    // Round constants and public boundary terms of the batched wiring.
    fn wiring_value<'a>(e: &'a Engine<'a>, [a, b]: [E<'a>; 2]) -> E<'a> {
        let mut lanes = [E::one(e); LANES];
        for l in 1..LANES {
            lanes[l] = lanes[l - 1] * b;
        }
        let combine = |c: &dyn Fn(usize) -> starkryoshka_field::Fp| {
            lanes
                .iter()
                .enumerate()
                .fold(E::zero(e), |acc, (l, &x)| acc + x.scale(c(l)))
        };
        let mut constants = E::zero(e);
        for t in (0..=ROUNDS).rev() {
            constants = constants * a + combine(&|l| key(t, l));
        }
        let mut public = E::zero(e);
        for j in 0..4 {
            public += combine(&|l| matrix(false, l, j)).mul_w(e.public(j));
        }
        let mut a32 = a;
        for _ in 0..5 {
            a32 = a32.square();
        }
        // Public wires keep the row layout independent of the statement.
        let output = (0..4).fold(E::zero(e), |acc, l| acc + lanes[l].mul_w(e.public(4 + l)));
        (constants + public) * a + output * a32
    }
}
