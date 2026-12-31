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
    // Only the prover of an indexed program packs its pins. Its challenges
    // are never recorded.
    #[cfg(feature = "prover")]
    let packed = packed_pins.map(|_| packed::bitness(bp.batch_size(), bp.width(), alpha));
    #[cfg(not(feature = "prover"))]
    let packed = None::<(Vec<Weights>, E)>;
    let bitness = packed.is_none();
    let (mut rows, mut power) =
        packed.unwrap_or_else(|| (vec![Weights::empty(); bp.batch_size()], E::ONE));
    let mut next = || {
        let p = power;
        #[cfg(feature = "prover")]
        if !bitness {
            power = crate::prover::kernels::mul(power, alpha);
            return p;
        }
        power *= alpha;
        p
    };
    // Bitness on every cell, including otherwise unused columns.
    if bitness {
        for row in &mut rows {
            for l in 0..bp.width() {
                let k = next();
                row.ordinary[l] += k;
                row.ordinary[32 + l] += k;
            }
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
    let mut packed =
        (!game.io.table().is_empty()).then(|| packed::Wiring::new(game.io.table(), weights, z));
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
    use super::{PAIRS, Projection, WIDTH, Weights, pair};
    use crate::{
        E,
        prover::kernels::{
            BitLookup, BitRounds, Bytes, Limbs, Planes, add_limbs, differences, dot, double,
            is_zero, kernel, line_eval, marginals, mul, reduce, square, wide, xor,
        },
    };
    use alloc::{vec, vec::Vec};
    use core::array::from_fn;
    use rayon::prelude::*;
    use starkryoshka_prover_isa::Wide;

    // The leading geometric series of `transpose` and its next term.
    pub(super) fn bitness(count: usize, width: usize, alpha: E) -> (Vec<Weights>, E) {
        const ROWS: usize = 256;
        let mut rows = vec![Weights::empty(); count];
        rows.par_chunks_mut(ROWS).enumerate().for_each(|(i, rows)| {
            let mut power = alpha.pow((i * ROWS * width) as u64);
            for row in rows {
                for l in 0..width {
                    row.ordinary[l] = power;
                    row.ordinary[32 + l] = power;
                    power = mul(power, alpha);
                }
            }
        });
        (rows, alpha.pow((count * width) as u64))
    }

    pub(super) fn evaluate(r: &[E; 32 + WIDTH]) -> E {
        let mut sum = Wide::default();
        for i in 0..32 {
            // The first 32 products are squares.
            sum ^= wide(r[i], xor(r[32 + i], mul(r[64 + i], r[i])));
        }
        for i in 32..PAIRS {
            let k = r[64 + i];
            if !is_zero(k) {
                let (a, b) = pair(i);
                sum ^= wide(k, mul(r[a], r[b]));
            }
        }
        reduce(sum)
    }

    // Projections differ only in weight once (src, dst, len) is fixed, and
    // few such shapes occur.
    struct Shapes {
        index: Vec<u32>,
        list: Vec<[usize; 3]>,
    }
    impl Shapes {
        const fn key(src: usize, dst: usize, len: usize) -> usize {
            (src * 65 + dst) * 65 + len
        }

        fn new(weights: &[Weights]) -> Self {
            let mut index = vec![u32::MAX; 64 * 65 * 65];
            let mut list = Vec::new();
            for p in weights.iter().flat_map(|w| &w.patches) {
                let id = &mut index[Self::key(p.src, p.dst, p.len)];
                if *id == u32::MAX {
                    *id = u32::try_from(list.len()).unwrap_or(u32::MAX);
                    list.push([p.src, p.dst, p.len]);
                }
            }
            Self { index, list }
        }

        fn get(&self, p: &Projection) -> usize {
            self.index[Self::key(p.src, p.dst, p.len)] as usize
        }
    }

    // Weighted counts of the bits of a word through its nibbles. Shapes are
    // too many for byte tables.
    type Nibbles = [[Limbs; 16]; 16];
    fn count(table: &mut Nibbles, mut word: u64, e: E) {
        let e = e.limbs();
        for row in table {
            add_limbs(&mut row[(word & 15) as usize], &e);
            word >>= 4;
        }
    }

    // Terms linear in the word bits do not depend on the challenges except
    // through the folded kernels, so contract the slots once. Terms with a
    // fixed bit position k outside the common z kernel form a bilinear
    // table over (k, bit). Squares contract with squared kernels.
    pub(super) struct Wiring<'a> {
        table: Vec<[u64; 32]>,
        weights: &'a [Weights],
        z: Vec<E>,
        shapes: Shapes,
        bilinear: Vec<E>,
        kernel: Vec<E>,
        squares: Vec<E>,
        planes: Planes,
        products: Vec<([u64; 2], E)>,
    }

    struct Tables {
        linear: Bytes,
        squares: Bytes,
        shapes: Vec<Nibbles>,
    }

    // Weighted bit counts of the common linear terms, of the squares, and of
    // each shape followed by the zero, last and shift terms.
    type Counts = ([E; 64], [E; 64], Vec<[E; 64]>);
    fn contract(table: &[[u64; 32]], weights: &[Weights], shapes: &Shapes) -> Counts {
        let extra = shapes.list.len();
        // Every task holds 6 KiB per shape.
        let tasks = (8192 / (extra + 3)).clamp(1, 16);
        let chunk = table.len().div_ceil(tasks).max(64);
        table
            .par_chunks(chunk)
            .zip(weights.par_chunks(chunk))
            .map(|(table, weights)| {
                let mut c = Tables {
                    linear: Bytes::new(),
                    squares: Bytes::new(),
                    shapes: vec![[[[0; 3]; 16]; 16]; extra + 3],
                };
                for (words, w) in table.iter().zip(weights) {
                    for (i, &word) in words.iter().enumerate() {
                        if word == 0 {
                            continue;
                        }
                        for (bytes, k) in [
                            (&mut c.linear, w.ordinary[i]),
                            (&mut c.squares, w.ordinary[32 + i]),
                        ] {
                            if !is_zero(k) {
                                bytes.add(word, k);
                            }
                        }
                        if !is_zero(w.zero[i]) {
                            count(&mut c.shapes[extra], word, w.zero[i]);
                        }
                    }
                    for (i, k) in [w.last, w.shift].into_iter().enumerate() {
                        if !is_zero(k) {
                            count(&mut c.shapes[extra + 1 + i], words[4], k);
                        }
                    }
                    for p in &w.patches {
                        count(&mut c.shapes[shapes.get(p)], words[p.lane], p.weight);
                    }
                }
                let shapes: Vec<[E; 64]> = c
                    .shapes
                    .iter_mut()
                    .map(|table| {
                        let mut out = [E::ZERO; 64];
                        for (row, out) in table.iter_mut().zip(out.as_chunks_mut::<4>().0) {
                            marginals(row, out);
                        }
                        out
                    })
                    .collect();
                (c.linear.bits(), c.squares.bits(), shapes)
            })
            .reduce(
                || {
                    let zero = [E::ZERO; 64];
                    (zero, zero, vec![zero; extra + 3])
                },
                |a, b| {
                    let add = |a: [E; 64], b: [E; 64]| from_fn(|i| xor(a[i], b[i]));
                    let shapes = a.2.into_iter().zip(b.2).map(|(a, b)| add(a, b));
                    (add(a.0, b.0), add(a.1, b.1), shapes.collect())
                },
            )
    }

    impl<'a> Wiring<'a> {
        pub fn new(table: &[[u64; 32]], weights: &'a [Weights], z: &[E]) -> Self {
            let shapes = Shapes::new(weights);
            let extra = shapes.list.len();
            let (linear, squares, tables) = contract(table, weights, &shapes);
            let mut bilinear = vec![E::ZERO; 64 * 64];
            let mut add = |k: usize, scale: E, bits: &[E; 64]| {
                for (v, &x) in bilinear[64 * k..][..64].iter_mut().zip(bits) {
                    *v = xor(*v, mul(scale, x));
                }
            };
            for (&[src, dst, len], bits) in shapes.list.iter().zip(&tables) {
                if len == 0 {
                    add(src, E::ONE, bits);
                }
                for i in 0..len {
                    add(src + i, z[dst + i], bits);
                }
            }
            add(0, E::ONE, &tables[extra]);
            add(63, E::ONE, &tables[extra + 1]);
            for k in 0..63 {
                add(k, z[k + 1], &tables[extra + 2]);
            }
            let products = table
                .par_iter()
                .zip(weights)
                .with_min_len(256)
                .flat_map_iter(|(words, w)| {
                    (32..PAIRS).filter_map(|i| {
                        let k = w.ordinary[32 + i];
                        let (a, b) = pair(i);
                        (!is_zero(k)).then_some(([words[a], words[b]], k))
                    })
                })
                .collect();
            let mut planes = Planes::new();
            planes.values = linear;
            Self {
                table: table.to_vec(),
                weights,
                z: z.to_vec(),
                shapes,
                bilinear,
                kernel: z[..64].to_vec(),
                squares: squares.to_vec(),
                planes,
                products,
            }
        }

        fn fold(&mut self, r: E) {
            let s = xor(E::ONE, r);
            let [ss, rs, rr] = [square(s), mul(r, s), square(r)];
            let n = self.kernel.len() / 2;
            self.planes.fold(n, r);
            self.kernel = (0..n)
                .map(|i| dot(&[s, r], &self.kernel[2 * i..][..2]))
                .collect();
            self.squares = (0..n)
                .map(|i| dot(&[ss, rr], &self.squares[2 * i..][..2]))
                .collect();
            let old = &self.bilinear;
            self.bilinear = (0..n * n)
                .map(|i| {
                    let k = 4 * n * (i / n) + 2 * (i % n);
                    let cross = xor(old[k + 1], old[k + 2 * n]);
                    dot(&[ss, rs, rr], &[old[k], cross, old[k + 2 * n + 1]])
                })
                .collect();
        }
    }

    impl BitRounds<{ 32 + WIDTH }> for Wiring<'_> {
        fn sums(&mut self, point: &[E]) -> [E; 3] {
            if let Some(&r) = point.last() {
                self.fold(r);
            } else {
                // Values of all products at Boolean z.
                let mut bytes = Bytes::new();
                for &([a, b], k) in &self.products {
                    bytes.add(a & b, k);
                }
                for ((v, x), &y) in self
                    .planes
                    .values
                    .iter_mut()
                    .zip(bytes.bits())
                    .zip(&self.squares)
                {
                    *v = xor(*v, xor(x, y));
                }
            }
            let n = self.kernel.len();
            self.planes.quadratic = differences(&self.products, point);
            for (v, d) in self
                .planes
                .quadratic
                .iter_mut()
                .zip(self.squares.as_chunks::<2>().0)
            {
                *v = xor(*v, xor(d[0], d[1]));
            }
            let mut sums = [Wide::default(); 3];
            // (1+X)^2 a + X(1+X) b + X^2 c for the bilinear part.
            let mut form = [E::ZERO; 3];
            for z in 0..n / 2 {
                let k = line_eval(self.kernel[2 * z], self.kernel[2 * z + 1]);
                for ((sum, v), k) in sums.iter_mut().zip(self.planes.eval(z)).zip(k) {
                    *sum ^= wide(v, k);
                }
                let row = &self.bilinear[2 * z * n + 2 * z..];
                let [a, b, c] = form;
                form = [
                    xor(a, row[0]),
                    xor(b, xor(row[1], row[n])),
                    xor(c, row[n + 1]),
                ];
            }
            let [a, b, c] = form;
            let linear = double(b);
            let lead = xor(a, xor(b, c));
            let at = xor(a, xor(linear, double(double(lead))));
            let form = [a, at, xor(at, xor(b, lead))];
            from_fn(|i| xor(reduce(sums[i]), form[i]))
        }

        fn finish(&mut self, point: &[E], rows: &mut Vec<[E; 32 + WIDTH]>) {
            let eq = kernel(point);
            let lut = BitLookup::new(point);
            let factor = dot(&eq, &self.z);
            let shift = dot(&eq, &self.z[1..64]);
            let shapes: Vec<_> = self
                .shapes
                .list
                .iter()
                .map(|&[src, dst, len]| {
                    if len == 0 {
                        eq[src]
                    } else {
                        dot(&eq[src..src + len], &self.z[dst..])
                    }
                })
                .collect();
            self.table
                .par_iter()
                .zip(self.weights)
                .with_min_len(16)
                .map(|(words, w)| {
                    let mut row = [E::ZERO; 32 + WIDTH];
                    for (v, &word) in row.iter_mut().zip(words) {
                        *v = lut.eval(word);
                    }
                    let mut linear = [Wide::default(); 32];
                    for ((v, &a), &b) in linear.iter_mut().zip(&w.ordinary).zip(&w.zero) {
                        *v = wide(a, factor);
                        if !is_zero(b) {
                            *v ^= wide(b, eq[0]);
                        }
                    }
                    linear[4] ^= wide(w.last, eq[63]) ^ wide(w.shift, shift);
                    for p in &w.patches {
                        linear[p.lane] ^= wide(p.weight, shapes[self.shapes.get(p)]);
                    }
                    for (v, x) in row[32..].iter_mut().zip(linear) {
                        *v = reduce(x);
                    }
                    for (v, &a) in row[64..].iter_mut().zip(&w.ordinary[32..]) {
                        if !is_zero(a) {
                            *v = mul(a, factor);
                        }
                    }
                    row
                })
                .collect_into_vec(rows);
        }
    }

    #[test]
    fn contracted_rounds_match_dense_wiring() {
        use crate::prover::kernels::{fold, sums};
        let mut state = 0x2545_f491_4f6c_dd1du64;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        let table: Vec<[u64; 32]> = (0..8).map(|_| from_fn(|_| next())).collect();
        let mut field = || E::new(next(), next(), next());
        let z: Vec<_> = (0..128).map(|_| field()).collect();
        let weights: Vec<_> = (0..8usize)
            .map(|j| {
                let mut w = Weights::empty();
                w.ordinary = from_fn(|i| if (i + j) % 5 == 0 { E::ZERO } else { field() });
                w.zero[3 * j] = field();
                if j % 2 == 0 {
                    w.last = field();
                    w.shift = field();
                }
                w.patches = [
                    [8 * j, 0, 0],
                    [8 * j, 56 - 8 * j, 8],
                    [0, 64, 64],
                    [j, 5, 1],
                ]
                .into_iter()
                .enumerate()
                .map(|(i, [src, dst, len])| Projection {
                    lane: 7 * i + j,
                    src,
                    dst,
                    len,
                    weight: field(),
                })
                .collect();
                w
            })
            .collect();
        // One dense row per (slot, bit), straight from the definitions.
        let mut rows: Vec<[E; 32 + WIDTH]> = (0..8 * 64)
            .map(|k| {
                let (j, bit) = (k / 64, k % 64);
                let w = &weights[j];
                let one = |b: bool| if b { E::ONE } else { E::ZERO };
                let shift = if bit < 63 { z[bit + 1] } else { E::ZERO };
                let mut c = w.at(z[bit], one(bit == 0), one(bit == 63), shift);
                for p in &w.patches {
                    if (p.src..p.src + p.len.max(1)).contains(&bit) {
                        c[p.lane] += if p.len == 0 {
                            p.weight
                        } else {
                            p.weight * z[p.dst + bit - p.src]
                        };
                    }
                }
                from_fn(|i| {
                    if i < 32 {
                        crate::bit(table[j][i], bit)
                    } else {
                        c[i - 32]
                    }
                })
            })
            .collect();
        let mut wiring = Wiring::new(&table, &weights, &z);
        let mut point = Vec::new();
        for _ in 0..6 {
            assert_eq!(
                wiring.sums(&point),
                sums(&rows, true, |r| super::evaluate(r, &r[32..]))
            );
            let r = field();
            point.push(r);
            fold(&mut rows, &mut Vec::new(), r, false);
        }
        let mut packed = Vec::new();
        wiring.finish(&point, &mut packed);
        assert_eq!(packed, rows);
        for row in &rows {
            assert_eq!(evaluate(row), super::evaluate(row, &row[32..]));
        }
    }
}
