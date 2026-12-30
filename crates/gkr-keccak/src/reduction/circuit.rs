//! Transpose word constraints onto the same B x 64 (slot, z) cube as GKR.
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
// Reserve space for every χ, linear, wiring and witness coefficient.
// For B > 64 the product masks start at 2048 in a larger limb block.
const ENDPOINT: usize = 1968;
const PRODUCT: usize = ENDPOINT + 32;
const PAIRS: usize = 32 + 12 + 3;
const WIDTH: usize = 32 + PAIRS;
const _: () = {
    assert!(crate::binding::FIRST_COEFF + 24 * 3 * 21 + 12 + 54 + 34 <= ENDPOINT);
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
    sponge.observe(E::new(public.len() as u64, bp.committed_n() as u64, 0));
    for &word in public {
        sponge.observe(E::new(word, 0, 0));
    }
    sponge.observe_root(root);
    shared::<H, _>(
        bp.variables(),
        root,
        io,
        sponge,
        bp.extra.len() / 21,
        |game, output| wiring(game, bp, public, output),
        &circuit_triples(),
    )
}

// In addition to the ordinary z kernel we need its first/last coordinates
// and a one-bit shift to transpose the carry recurrence.
#[derive(Clone, Copy)]
struct Projection {
    lane: usize,
    src: usize,
    dst: usize,
    len: usize,
    weight: E,
}
#[derive(Clone)]
struct Weights {
    patches: Vec<Projection>,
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
            patches: Vec::new(),
            ordinary: [E::ZERO; WIDTH],
            zero: [E::ZERO; 32],
            last: E::ZERO,
            shift: E::ZERO
        };
        bp.batch_size()
    ];
    let mut power = E::ONE;
    let mut next = || {
        let p = power;
        power *= alpha;
        p
    };
    // Bitness on every cell, including otherwise unused columns.
    for row in &mut rows {
        for l in 0..bp.width() {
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
            C::Extract(i, j, bit) => {
                linear(i);
                rows[j / 32].patches.push(Projection {
                    lane: j % 32,
                    src: bit,
                    dst: 0,
                    len: 0,
                    weight: k,
                });
            }
            C::Pack(i, ref parts, literal) => {
                linear(i);
                target += k * project_word(literal, z);
                for &[j, s, d, n] in parts {
                    rows[j / 32].patches.push(Projection {
                        lane: j % 32,
                        src: s,
                        dst: d,
                        len: n,
                        weight: k,
                    });
                }
            }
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
    output: &Claim,
) -> Result<Claim> {
    let z = if bp.extra.is_empty() {
        eq_kernel(&game.draw(6))
    } else {
        eq_kernel(&output.point[..6])
    };
    let (mut weights, mut target) = transpose(bp, public, &z, sample(&mut game.sponge));
    if !bp.extra.is_empty() {
        // Route the entire output functional through this sumcheck. The
        // independent scale separates it from the ordinary wire equations.
        let scale = sample(&mut game.sponge);
        target += scale * output.value;
        game.ledger.pending.add(&output.delta, scale);
        for (j, e) in eq_kernel(&output.point[6..]).into_iter().enumerate() {
            let k = scale * e;
            for l in 0..4 {
                weights[j].ordinary[26 + l] += k * output.lanes[l];
            }
            if j < bp.extra.len() / 21 {
                for l in 0..21 {
                    let i = bp.extra[21 * j + l];
                    weights[i / 32].ordinary[i % 32] += k * output.lanes[l + 4];
                }
            }
        }
    }
    #[cfg(not(feature = "prover"))]
    let rows = Vec::<[E; 32 + WIDTH]>::new();
    #[cfg(feature = "prover")]
    let rows = prover_rows(game.io.table(), &weights, &z);
    let (point, end, row) = game.sumcheck(target, bp.variables(), true, rows, |r| {
        #[cfg(feature = "prover")]
        {
            use crate::prover::kernels::{base, mul, xor};
            let prod = |a: E, b: E| {
                if let [k, 0, 0] = b.limbs() {
                    base(a, k)
                } else {
                    mul(a, b)
                }
            };
            let mut sum = E::ZERO;
            for i in 0..32 {
                sum = xor(sum, prod(r[32 + i], r[i]));
            }
            for i in 0..PAIRS {
                let k = r[64 + i];
                if k != E::ZERO {
                    let (a, b) = pair(i);
                    sum = xor(sum, prod(k, prod(r[a], r[b])));
                }
            }
            sum
        }
        #[cfg(not(feature = "prover"))]
        evaluate(r, &r[32..])
    })?;
    let v: [E; 32] = game.masked(ENDPOINT, &row)?;
    let ez = eq_kernel(&point[..6]);
    let factor = dot(&ez, &z);
    let shift = dot(&ez, &z[1..]);
    let mut w = [E::ZERO; WIDTH];
    let mut projections = alloc::collections::BTreeMap::new();
    for (slot, t) in weights.iter().zip(eq_kernel(&point[6..])) {
        for &Projection {
            lane,
            src,
            dst,
            len,
            weight,
        } in &slot.patches
        {
            let a = projections.entry((src, dst, len)).or_insert_with(|| {
                if len == 0 {
                    ez[src]
                } else {
                    dot(&ez[src..src + len], &z[dst..dst + len])
                }
            });
            w[lane] += t * weight * *a;
        }
        // Scale the four shared kernels once instead of multiplying
        // every projected coefficient by the same row weight.
        for (x, a) in w
            .iter_mut()
            .zip(slot.at(t * factor, t * ez[0], t * ez[63], t * shift))
        {
            *x += a;
        }
    }
    game.ledger
        .finish(end + evaluate(&v, &w), correction(&v, &w));
    let mut lanes = powers::<32>(sample(&mut game.sponge));
    lanes[bp.width()..].fill(E::ZERO);
    Ok(Claim {
        point,
        lanes,
        value: dot(&lanes, &v),
        delta: Form::block(ENDPOINT, &lanes),
    })
}

#[cfg(feature = "prover")]
fn prover_rows(table: &[[u64; 32]], weights: &[Weights], z: &[E]) -> Vec<[E; 32 + WIDTH]> {
    use crate::prover::kernels::{mul, xor};
    use rayon::prelude::*;

    let mut rows = vec![[E::ZERO; 32 + WIDTH]; 64 * table.len()];
    rows.par_chunks_mut(64)
        .zip(table)
        .zip(weights)
        .for_each(|((block, state), w)| {
            for (i, row) in block.iter_mut().enumerate() {
                for (x, &word) in row.iter_mut().zip(state) {
                    *x = crate::bit(word, i);
                }
                for (x, &a) in row[32..].iter_mut().zip(&w.ordinary) {
                    if a != E::ZERO {
                        *x = mul(a, z[i]);
                    }
                }
                if i == 0 {
                    for (x, &a) in row[32..].iter_mut().zip(&w.zero) {
                        *x = xor(*x, a);
                    }
                }
                row[36] = xor(
                    row[36],
                    if i == 63 {
                        w.last
                    } else {
                        mul(w.shift, z[i + 1])
                    },
                );
            }
            for &Projection {
                lane,
                src,
                dst,
                len,
                weight,
            } in &w.patches
            {
                for i in 0..len.max(1) {
                    let x = &mut block[src + i][32 + lane];
                    *x = xor(
                        *x,
                        if len == 0 {
                            weight
                        } else {
                            mul(weight, z[dst + i])
                        },
                    );
                }
            }
        });
    rows
}
