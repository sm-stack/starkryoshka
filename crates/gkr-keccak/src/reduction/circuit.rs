//! Transpose word constraints onto the same 64 x 64 (slot, z) cube as GKR.
//! Each product column has a fixed pair of operands across all slots.
use super::{Channel, Claim, Game, Result, check, dot, powers, sample, shared};
use crate::{
    E,
    binding::Form,
    blueprint::{Blueprint, Constraint},
    eq_kernel,
};
use Constraint as C;
use alloc::{vec, vec::Vec};
use starkryoshka_leanpcs::{Duplex, HashSuite, PcsClaim};

const DOMAIN: u64 = 0x4c45_414e_0000_0007;
// Beyond the 1513 entries used by the shared coefficient schedule.
const ENDPOINT: usize = 1600;
const PRODUCT: usize = ENDPOINT + 32;
const PAIRS: usize = 32 + 12 + 3;
const WIDTH: usize = 32 + PAIRS;
const _: () = {
    assert!(crate::binding::FIRST_COEFF + 1176 <= ENDPOINT);
    assert!(PRODUCT + PAIRS <= crate::binding::SIZE);
    assert!(120 + PAIRS < 255);
};
const fn pair(i: usize) -> (usize, usize) {
    match i {
        0..32 => (i, i),
        32..44 => {
            let base = (i - 32) / 2 * 4;
            (base, base + 1 + i % 2)
        }
        44 => (0, 1),
        45 => (3, 0),
        _ => (3, 1),
    }
}
pub(crate) fn circuit_triples() -> Vec<[usize; 3]> {
    let mut triples = crate::binding::chi_triples();
    for i in 0..PAIRS {
        let (a, b) = pair(i);
        triples.push([ENDPOINT + a, ENDPOINT + b, PRODUCT + i]);
    }
    triples
}
pub(crate) fn reduce_blueprint<H: HashSuite>(
    bp: &Blueprint,
    public: &[u64],
    root: H::Root,
    io: &mut impl Channel,
) -> Result<PcsClaim<H>> {
    check(public.len() == bp.public_count)?;
    let mut sponge = H::tagged(DOMAIN, (1 << 32) | H::LOG_INV_RATE as u64)?;
    for &bytes in bp.verifying_key().as_chunks().0 {
        sponge.observe(E::new(u64::from_le_bytes(bytes), 0, 0));
    }
    sponge.observe(E::new(public.len() as u64, 16, 0));
    for &word in public {
        sponge.observe(E::new(word, 0, 0));
    }
    sponge.observe_root(root);
    shared::<H, _>(
        12,
        root,
        io,
        sponge,
        |game| wiring(game, bp, public),
        &circuit_triples(),
    )
}

// In addition to the ordinary z kernel we need its first/last coordinates
// and a one-bit shift to transpose the carry recurrence.
#[derive(Clone)]
struct Weights {
    ordinary: [E; WIDTH],
    zero: [E; 32],
    last: E,
    shift: E,
}
impl Weights {
    fn at(&self, z: E, zero: E, last: E, shift: E) -> [E; WIDTH] {
        let mut w = self.ordinary.map(|a| a * z);
        for (a, b) in w.iter_mut().zip(self.zero) {
            *a += b * zero;
        }
        w[4] += self.last * last + self.shift * shift;
        w
    }
}
fn project_word(mut bits: u64, z: &[E]) -> E {
    let mut value = E::ZERO;
    while bits != 0 {
        value += z[bits.trailing_zeros() as usize];
        bits &= bits - 1;
    }
    value
}
fn transpose(bp: &Blueprint, public: &[u64], z: &[E], alpha: E) -> (Vec<Weights>, E) {
    let mut rows = vec![
        Weights {
            ordinary: [E::ZERO; WIDTH],
            zero: [E::ZERO; 32],
            last: E::ZERO,
            shift: E::ZERO
        };
        64
    ];
    let mut power = E::ONE;
    let mut next = || {
        let p = power;
        power *= alpha;
        p
    };
    // Bitness on every cell, including otherwise unused columns.
    for row in &mut rows {
        for l in 0..32 {
            let k = next();
            row.ordinary[l] += k;
            row.ordinary[32 + l] += k;
        }
    }
    let mut target = E::ZERO;
    for constraint in &bp.constraints {
        let k = next();
        let mut linear = |i: usize| rows[i / 32].ordinary[i % 32] += k;

        match *constraint {
            C::Copy(a, b) => {
                linear(a);
                linear(b);
            }
            C::Xor(ids) => {
                for i in ids {
                    linear(i);
                }
            }
            C::ConstPin(i, value) => {
                linear(i);
                target += k * project_word(value, z);
            }
            C::PublicPin(i, index) => {
                linear(i);
                target += k * project_word(public[index], z);
            }
            C::Broadcast(i) => {
                linear(i);
                rows[i / 32].zero[i % 32] += k;
            }
            C::Mux(i) => {
                linear(i + 1);
                linear(i + 3);
                let p = 64 + (i % 32) / 2;
                rows[i / 32].ordinary[p] += k;
                rows[i / 32].ordinary[p + 1] += k;
            }
            C::Add64(i) => {
                // Columns (a,b,sum,cin,cout). Each identity gets its own power.
                let row = &mut rows[i / 32];
                for x in &mut row.ordinary[..4] {
                    *x += k;
                }
                let carry = next();
                row.ordinary[4] += carry;
                for x in &mut row.ordinary[76..] {
                    *x += carry;
                }
                // cin = cout << 1, including cin[0] = 0. Reject cout[63].
                let link = next();
                row.ordinary[3] += link;
                row.shift += link;
                row.last += next();
            }
        }
    }
    (rows, target)
}
fn evaluate(v: &[E], w: &[E]) -> E {
    let mut sum = dot(&v[..32], w);
    for i in 0..PAIRS {
        let (a, b) = pair(i);
        sum += w[32 + i] * (v[a] * v[b]);
    }
    sum
}
fn correction(v: &[E], w: &[E]) -> Form {
    // Expand f(v+M)+f(v). The M_a M_b terms are bound by products().
    let mut form = Form::block(ENDPOINT, &w[..32]);
    for i in 0..PAIRS {
        let (a, b) = pair(i);
        let k = w[32 + i];
        form.0.push((PRODUCT + i, k));
        if a != b {
            form.0.push((ENDPOINT + a, k * v[b]));
            form.0.push((ENDPOINT + b, k * v[a]));
        }
    }
    form
}
fn wiring<C: Channel, S: Duplex>(
    game: &mut Game<'_, C, S>,
    bp: &Blueprint,
    public: &[u64],
) -> Result<Claim> {
    let z = eq_kernel(&game.draw(6));
    let (weights, target) = transpose(bp, public, &z, sample(&mut game.sponge));
    #[cfg(not(feature = "prover"))]
    let rows = Vec::<[E; 32 + WIDTH]>::new();
    #[cfg(feature = "prover")]
    let mut rows = Vec::new();
    #[cfg(feature = "prover")]
    for (state, w) in game.io.table().iter().zip(&weights) {
        for i in 0..64 {
            let mut row = [E::ZERO; 32 + WIDTH];
            row[..32].copy_from_slice(&state.map(|x| crate::bit(x, i)));
            row[32..].copy_from_slice(&w.at(
                z[i],
                crate::bit(1, i),
                crate::bit(1 << 63, i),
                z.get(i + 1).copied().unwrap_or(E::ZERO),
            ));
            rows.push(row);
        }
    }
    let (point, end, row) = game.sumcheck(target, 12, true, rows, |r| evaluate(r, &r[32..]))?;
    let v: [E; 32] = game.masked(ENDPOINT, &row)?;
    let ez = eq_kernel(&point[..6]);
    let factor = dot(&ez, &z);
    let shift = dot(&ez, &z[1..]);
    let mut w = [E::ZERO; WIDTH];
    for (slot, t) in weights.iter().zip(eq_kernel(&point[6..])) {
        for (x, a) in w.iter_mut().zip(slot.at(factor, ez[0], ez[63], shift)) {
            *x += t * a;
        }
    }
    game.ledger
        .finish(end + evaluate(&v, &w), correction(&v, &w));
    let lanes = powers::<32>(sample(&mut game.sponge));
    Ok(Claim {
        point,
        lanes,
        value: dot(&lanes, &v),
        delta: Form::block(ENDPOINT, &lanes),
    })
}
