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
use starkryoshka_leanpcs::{Duplex, HashSuite, PcsClaim, PcsError};

pub(crate) mod indexed;

const DOMAIN: u64 = 0x4c45_414e_0000_0007;
// Keep the original mask coordinates through B = 4096.
const fn endpoint_offset(log_batch: usize) -> usize {
    crate::binding::product_offset(log_batch) - 80
}
const PAIRS: usize = 32 + 12 + 3;
const WIDTH: usize = 32 + PAIRS;
const _: () = {
    let mut log = 6;
    while log <= crate::MAX_LOG_BATCH {
        let n = log + 6;
        let packed = if log < 8 { n } else { n - 1 };
        let end = crate::binding::FIRST_COEFF + 24 * 3 * (n + 3) + 12 + 3 * n + 2 * packed;
        // At B = 64 the product sumcheck immediately follows the witness.
        assert!(end + if log == 6 { 24 } else { 0 } <= endpoint_offset(log));
        assert!(endpoint_offset(log) + 32 + PAIRS <= crate::binding::product_offset(log));
        log += 1;
    }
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
pub(crate) fn circuit_triples(log_batch: usize) -> Vec<[usize; 3]> {
    let offset = endpoint_offset(log_batch);
    let mut triples = crate::binding::chi_triples();
    for i in 0..PAIRS {
        let (a, b) = pair(i);
        triples.push([offset + a, offset + b, offset + 32 + i]);
    }
    triples
}
pub(crate) fn reduce_blueprint<H: HashSuite>(
    bp: &Blueprint,
    public: &[u64],
    root: H::Root,
    io: &mut impl Channel,
) -> Result<PcsClaim<H>> {
    check(public.len() == bp.public_count, PcsError::PublicInputCount)?;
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
        false,
        |game, output, _| wiring(game, bp, public, output),
        &circuit_triples(bp.variables() - 6),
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
    fn empty() -> Self {
        Self {
            patches: Vec::new(),
            ordinary: [E::ZERO; WIDTH],
            zero: [E::ZERO; 32],
            last: E::ZERO,
            shift: E::ZERO,
        }
    }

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
#[allow(
    clippy::too_many_lines,
    reason = "keep the exhaustive wiring transpose together"
)]
fn transpose(
    bp: &Blueprint,
    public: &[u64],
    z: &[E],
    alpha: E,
    packed_pins: Option<E>,
) -> (Vec<Weights>, E) {
    let mut rows = vec![Weights::empty(); bp.batch_size()];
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
    let mut pin = packed_pins;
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
            C::PublicPin(i, _) if pin.is_some() => {
                // The extra 64 coefficients are the polynomial basis of K.
                let weight = pin.unwrap_or_default();
                rows[i / 32].patches.push(Projection {
                    lane: i % 32,
                    src: 0,
                    dst: 64,
                    len: 64,
                    weight,
                });
                pin = Some(weight * alpha);
            }
            C::PublicPin(i, index) => {
                linear(i);
                target += k * project_word(public[index], z);
            }
            C::Broadcast(i) => {
                linear(i);
                rows[i / 32].zero[i % 32] += k;
            }
            C::Delta(ids) => {
                for i in ids {
                    linear(i);
                }
            }
            C::Select(delta, a, out) => {
                // out + a + t*(a+b) = 0. Delta occupies lane 1 or 2
                // within the same four-lane block as its selector.
                linear(a);
                linear(out);
                let lane = delta % 32;
                let product = 64 + 2 * (lane / 4) + lane % 4 - 1;
                rows[delta / 32].ordinary[product] += k;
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
fn correction(offset: usize, v: &[E], w: &[E]) -> Form {
    // Expand f(v+M)+f(v). The M_a M_b terms are bound by products().
    let mut form = Form::block(offset, &w[..32]);
    for i in 0..PAIRS {
        let (a, b) = pair(i);
        let k = w[32 + i];
        form.0.push((offset + 32 + i, k));
        if a != b {
            form.0.push((offset + a, k * v[b]));
            form.0.push((offset + b, k * v[a]));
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
    let (mut weights, mut target) = transpose(bp, public, &z, sample(&mut game.sponge), None);
    if !bp.extra.is_empty() {
        // Route the entire output functional through this sumcheck. The
        // independent scale separates it from the ordinary wire equations.
        let scale = sample(&mut game.sponge);
        target += scale * output.value;
        game.ledger.pending.add(&output.delta, scale);
        add_outputs(bp, &mut weights, output, scale);
    }
    let (point, end, row) = wire_sum(game, target, bp.variables(), &weights, &z)?;
    let v: [E; 32] = game.masked(endpoint_offset(bp.variables() - 6), &row)?;
    let w = endpoint(&point, &weights, &z);
    Ok(finish(game, bp.width(), point, end, &v, &w))
}

fn endpoint(point: &[E], weights: &[Weights], z: &[E]) -> [E; WIDTH] {
    let ez = eq_kernel(&point[..6]);
    let factor = dot(&ez, z);
    let shift = dot(&ez, &z[1..64]);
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
    w
}

fn add_outputs(bp: &Blueprint, weights: &mut [Weights], output: &Claim, scale: E) {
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

fn wire_sum<C: Channel, S: Duplex>(
    game: &mut Game<'_, C, S>,
    target: E,
    n: usize,
    weights: &[Weights],
    z: &[E],
) -> Result<(Vec<E>, E, [E; 32 + WIDTH])> {
    #[cfg(not(feature = "prover"))]
    let _ = (weights, z);
    #[cfg(feature = "prover")]
    let mut packed = (!game.io.table().is_empty()).then(|| packed::Wiring {
        table: game.io.table().to_vec(),
        weights,
        z,
        linear: packed::contract(game.io.table(), weights),
    });
    game.sumcheck_rows::<{ 32 + WIDTH }>(
        target,
        n,
        true,
        [&mut Vec::new(), &mut Vec::new()],
        #[cfg(feature = "prover")]
        packed
            .as_mut()
            .map(|p| p as &mut dyn crate::prover::kernels::BitRounds<{ 32 + WIDTH }>),
        #[cfg(feature = "prover")]
        |r, _| packed::evaluate(r),
        #[cfg(not(feature = "prover"))]
        |r, _| evaluate(r, &r[32..]),
    )
}

fn finish<C: Channel, S: Duplex>(
    game: &mut Game<'_, C, S>,
    width: usize,
    point: Vec<E>,
    end: E,
    v: &[E; 32],
    w: &[E; WIDTH],
) -> Claim {
    let offset = endpoint_offset(point.len() - 6);
    game.ledger
        .finish(end + evaluate(v, w), correction(offset, v, w));
    let mut lanes = powers::<32>(sample(&mut game.sponge));
    lanes[width..].fill(E::ZERO);
    Claim {
        point,
        lanes,
        value: dot(&lanes, v),
        delta: Form::block(offset, &lanes),
    }
}

#[cfg(feature = "prover")]
mod packed {
    use super::{PAIRS, WIDTH, Weights, pair};
    use crate::{
        E,
        prover::kernels::{BitLookup, BitRounds, kernel, mul, xor},
    };
    use alloc::vec::Vec;
    use core::array::from_fn;
    use rayon::prelude::*;

    pub(super) fn evaluate(r: &[E; 32 + WIDTH]) -> E {
        let mut sum = E::ZERO;
        for i in 0..32 {
            sum = xor(sum, mul(r[32 + i], r[i]));
        }
        for i in 0..PAIRS {
            let k = r[64 + i];
            if k != E::ZERO {
                let (a, b) = pair(i);
                sum = xor(sum, mul(k, mul(r[a], r[b])));
            }
        }
        sum
    }

    pub(super) struct Wiring<'a> {
        pub table: Vec<[u64; 32]>,
        pub weights: &'a [Weights],
        pub z: &'a [E],
        pub linear: [[E; 2]; 64],
    }

    // Every ordinary linear term has the same z kernel. In characteristic
    // two squaring is additive, so the diagonal products can be contracted
    // the same way, with the square of the low-bit kernel.
    pub(super) fn contract(table: &[[u64; 32]], weights: &[Weights]) -> [[E; 2]; 64] {
        table
            .par_iter()
            .zip(weights)
            .fold(
                || [[E::ZERO; 2]; 64],
                |mut sums, (words, w)| {
                    for (i, &word) in words.iter().enumerate() {
                        let mut bits = word;
                        while bits != 0 {
                            let v = &mut sums[bits.trailing_zeros() as usize];
                            v[0] = xor(v[0], w.ordinary[i]);
                            v[1] = xor(v[1], w.ordinary[32 + i]);
                            bits &= bits - 1;
                        }
                    }
                    sums
                },
            )
            .reduce(
                || [[E::ZERO; 2]; 64],
                |a, b| from_fn(|i| from_fn(|j| xor(a[i][j], b[i][j]))),
            )
    }

    struct Sample {
        eq: Vec<E>,
        lut: BitLookup,
        z: Vec<E>,
        shift: Vec<E>,
    }
    impl Sample {
        fn new(point: &[E], x: E, z: &[E]) -> Self {
            let mut p = point.to_vec();
            p.push(x);
            let eq = kernel(&p);
            let project = |offset: usize| {
                (0..64 / eq.len())
                    .map(|i| {
                        eq.iter()
                            .zip(&z[i * eq.len() + offset..])
                            .fold(E::ZERO, |a, (&u, &v)| xor(a, mul(u, v)))
                    })
                    .collect()
            };
            Self {
                z: project(0),
                shift: project(1),
                eq,
                lut: BitLookup::new(&p),
            }
        }
        fn word(&self, word: u64, i: usize) -> E {
            let n = self.eq.len();
            self.lut.eval((word >> (n * i)) & (u64::MAX >> (64 - n)))
        }
        fn sparse(&self, row: &[u64; 32], w: &Weights, z: &[E]) -> E {
            let mut sum = E::ZERO;
            let n = self.eq.len();
            for i in 32..PAIRS {
                let k = w.ordinary[32 + i];
                if k == E::ZERO {
                    continue;
                }
                let (a, b) = pair(i);
                let mut v = E::ZERO;
                for (j, &e) in self.z.iter().enumerate() {
                    let product = mul(self.word(row[a], j), self.word(row[b], j));
                    v = xor(v, mul(e, product));
                }
                sum = xor(sum, mul(k, v));
            }
            for (&word, &a) in row.iter().zip(&w.zero) {
                if a != E::ZERO {
                    sum = xor(sum, mul(a, mul(self.eq[0], self.word(word, 0))));
                }
            }
            if w.shift != E::ZERO || w.last != E::ZERO {
                let mut v = E::ZERO;
                for (i, &e) in self.shift.iter().enumerate() {
                    v = xor(v, mul(e, self.word(row[4], i)));
                }
                let last = mul(self.eq[n - 1], self.word(row[4], 64 / n - 1));
                sum = xor(sum, xor(mul(w.shift, v), mul(w.last, last)));
            }
            for p in &w.patches {
                let mut v = E::ZERO;
                for i in 0..p.len.max(1) {
                    let k = p.src + i;
                    let e = self.eq[k % n];
                    let coeff = if p.len == 0 { e } else { mul(e, z[p.dst + i]) };
                    v = xor(v, mul(coeff, self.word(row[p.lane], k / n)));
                }
                sum = xor(sum, mul(p.weight, v));
            }
            sum
        }
    }

    impl BitRounds<{ 32 + WIDTH }> for Wiring<'_> {
        fn sums(&mut self, point: &[E]) -> [E; 3] {
            let samples = [E::ZERO, E::GEN, xor(E::GEN, E::ONE)]
                .map(|x| Sample::new(point, x, &self.z[..64]));
            let sparse: [E; 3] = self
                .table
                .par_iter()
                .zip(self.weights)
                .with_min_len(16)
                .map(|(row, w)| from_fn(|i| samples[i].sparse(row, w, self.z)))
                .reduce(|| [E::ZERO; 3], |a, b| from_fn(|i| xor(a[i], b[i])));
            from_fn(|i| {
                let s = &samples[i];
                let mut sum = sparse[i];
                for (chunk, &e) in self.linear.chunks_exact(s.eq.len()).zip(&s.z) {
                    for (&[a, b], &q) in chunk.iter().zip(&s.eq) {
                        sum = xor(sum, mul(e, mul(q, xor(a, mul(q, b)))));
                    }
                }
                sum
            })
        }

        fn finish(&self, point: &[E], rows: &mut Vec<[E; 32 + WIDTH]>) {
            let eq = kernel(point);
            let lut = BitLookup::new(point);
            let factor = super::dot(&eq, self.z);
            let shift = super::dot(&eq, &self.z[1..64]);
            self.table
                .par_iter()
                .zip(self.weights)
                .map(|(words, w)| {
                    let mut row = [E::ZERO; 32 + WIDTH];
                    for (v, &word) in row.iter_mut().zip(words) {
                        *v = lut.eval(word);
                    }
                    for (v, &a) in row[32..].iter_mut().zip(&w.ordinary) {
                        if a != E::ZERO {
                            *v = mul(a, factor);
                        }
                    }
                    for (v, &a) in row[32..].iter_mut().zip(&w.zero) {
                        if a != E::ZERO {
                            *v = xor(*v, mul(a, eq[0]));
                        }
                    }
                    row[36] = xor(row[36], xor(mul(w.last, eq[63]), mul(w.shift, shift)));
                    for p in &w.patches {
                        let e = if p.len == 0 {
                            eq[p.src]
                        } else {
                            super::dot(&eq[p.src..p.src + p.len], &self.z[p.dst..])
                        };
                        row[32 + p.lane] = xor(row[32 + p.lane], mul(p.weight, e));
                    }
                    row
                })
                .collect_into_vec(rows);
        }
    }
}
