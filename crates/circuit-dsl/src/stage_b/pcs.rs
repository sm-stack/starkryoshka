//! WHIR verification with one fixed path per original draw. The host
//! expands the compact frontier only to supply hints for these paths.
#![expect(
    clippy::many_single_char_names,
    reason = "match the algebraic notation for sumcheck points and terms"
)]
use super::{
    Channel, Engine, Fp, Invalid, Pair, Program, Reader, Result, W, WrapMode,
    channel::permute,
    index,
    inner::{MASK, Opening},
    lerp,
};

fn pack<'a>(e: &'a Engine<'a>, bits: &[W<'a>]) -> W<'a> {
    bits.iter().rev().fold(e.zero(), |x, &b| x + x + b)
}
fn authenticate<'a>(
    root: Pair<'a>,
    id: u8,
    bits: &[W<'a>],
    values: &[W<'a>],
    mut sibling: impl FnMut() -> Result<W<'a>>,
) -> Result<()> {
    let e = root[0].e;
    let mut s = [e.zero(); 8];
    s[6] = e.k(Fp::from_u64(0x4c45_4146_0000_0000 ^ (u64::from(id) << 32))) + pack(e, bits);
    s[7] = e.k(Fp::from_u64(values.len() as u64));
    for part in values.chunks(6) {
        for (w, &v) in s.iter_mut().zip(part) {
            *w += v;
        }
        // With 11 levels, place the final partial leaf block in tile 11.
        if bits.len() == 22 && part.len() < 6 {
            let mut layout = e.layout.get();
            let (j, _) = layout.query.ok_or(Invalid)?;
            layout.path_tile = Some(layout.path_start + 12 * j + 11);
            layout.path_lane = 0;
            e.layout.set(layout);
        }
        permute(&mut s);
    }
    let mut digest = [s[0], s[1]];
    for (level, &[lo, hi]) in bits.as_chunks::<2>().0.iter().enumerate() {
        let depth = bits.len() / 2 - 1 - level;
        // Witness the full ordered group. Select the active child using
        // two constrained bits and link it to the preceding digest.
        let mut layout = e.layout.get();
        let (j, _) = layout.query.ok_or(Invalid)?;
        layout.query = Some((j, 32 + 16 * level));
        layout.path_tile = Some(layout.path_start + 12 * j + level);
        layout.path_lane = 0;
        e.layout.set(layout);
        for v in &mut s {
            *v = sibling()?;
        }
        for j in 0..2 {
            let left = lerp(s[j], s[j + 2], lo);
            let right = lerp(s[j + 4], s[j + 6], lo);
            e.equal(lerp(left, right, hi), digest[j]);
        }
        let first = [s[0], s[1]];
        s[7] += e.k(Fp::from_u64(
            0x4e4f_4400_0000_0000 | u64::from(id) << 32 | depth as u64,
        ));
        permute(&mut s);
        digest = [s[0] + first[0], s[1] + first[1]];
    }
    e.equal(digest[0], root[0]);
    e.equal(digest[1], root[1]);
    Ok(())
}

// Expand the canonical bottom-up stream. No hint, ordering choice or
// native hash computed here determines the circuit layout or a constant.
#[cfg(feature = "prover")]
fn expand(
    r: &mut Reader,
    id: u8,
    width: usize,
    draws: &[[W; 32]],
    height: usize,
) -> Result<Vec<Vec<Fp>>> {
    use starkryoshka_merkle::quaternary::{leaf, node};
    use starkryoshka_transcript::poseidon2::decode;
    use std::collections::BTreeMap;
    let mut indices: Vec<u64> = draws
        .iter()
        .map(|d| {
            d[..height]
                .iter()
                .rev()
                .fold(0, |x, b| 2 * x + b.v.to_canonical_limbs()[0])
        })
        .collect();
    let mut active: BTreeMap<_, _> = indices.iter().map(|&i| (i, [Fp::ZERO; 2])).collect();
    let mut leaves = BTreeMap::new();
    for (&i, d) in &mut active {
        let values = (0..width)
            .map(|_| Fp::from_be_bytes(&r.take()?).ok_or(Invalid))
            .collect::<Result<Vec<_>>>()?;
        *d = leaf(id, i, &values).map_err(|_| Invalid)?;
        leaves.insert(i, values);
    }
    let mut paths: Vec<_> = indices.iter().map(|i| leaves[i].clone()).collect();
    for depth in (0..height / 2).rev() {
        let mut next = BTreeMap::new();
        for i in active.keys().map(|i| i / 4) {
            if next.contains_key(&i) {
                continue;
            }
            let mut group = [[Fp::ZERO; 2]; 4];
            for (j, d) in (4 * i..).zip(&mut group) {
                *d = if let Some(&child) = active.get(&j) {
                    child
                } else {
                    decode(&r.take()?).ok_or(Invalid)?
                };
            }
            for (&pos, path) in indices.iter().zip(&mut paths) {
                if pos / 4 == i {
                    path.extend_from_slice(group.as_flattened());
                }
            }
            next.insert(i, node(id, index(depth), group));
        }
        for i in &mut indices {
            *i /= 4;
        }
        active = next;
    }
    Ok(paths)
}
fn fold<'a>(
    domain: u32,
    bits: &[W<'a>],
    coins: &[W<'a>],
    values: &mut [W<'a>],
) -> Result<Pair<'a>> {
    let e = coins[0].e;
    let mut omega = Fp::two_adic_root_of_unity(domain).map_err(|_| Invalid)?;
    let mut x = e.k(Fp::COSET_SHIFT);
    for &b in bits {
        x *= e.one() + b * (omega - Fp::ONE);
        omega = omega.square();
    }
    let mut inv = e.input(if e.projection.is_none() {
        x.v.inv().unwrap_or_default()
    } else {
        Fp::ZERO
    });
    e.row([e.zero(), x, inv, e.one()]);
    let mut step = Fp::inv_two_adic_root_of_unity(index(coins.len())).map_err(|_| Invalid)?;
    let mut half = values.len() / 2;
    for &r in coins {
        let left = (e.one() - r) * Fp::HALF;
        let right = r * inv * Fp::HALF;
        let mut twiddle = Fp::ONE;
        for j in 0..half {
            let a = values[j];
            let b = values[j + half];
            values[j] = left * (a + b) + right * (a - b) * twiddle;
            twiddle *= step;
        }
        half /= 2;
        x *= x;
        inv *= inv;
        step = step.square();
    }
    Ok([x, values[0]])
}
fn mle<'a>(p: &[W<'a>], r: &[W<'a>]) -> W<'a> {
    let Some((&x, low)) = r.split_last() else {
        return p[0];
    };
    let (a, b) = p.split_at(p.len() / 2);
    lerp(mle(a, low), mle(b, low), x)
}
fn linear<'a>(o: &Opening<'a>, low: &[W<'a>], lift: Option<W<'a>>) -> W<'a> {
    let e = o.value.e;
    let start = if lift.is_some() { 0 } else { MASK };
    let offset = 4096 - MASK + start;
    let mut factor = Fp::PRIMITIVE_ROOT.pow_u64(offset as u64);
    let (low, high) = low.split_at(8);
    e.band(2817, 255);
    let mut eq = [e.one(); 256];
    for (j, &x) in low.iter().enumerate() {
        for i in 0..1 << j {
            let v = eq[i] * x;
            eq[i] -= v;
            eq[i + (1 << j)] = v;
        }
    }
    e.resume();
    let mut total = e.zero();
    let mut block = e.zero();
    let width = 1 << low.len();
    for (i, &w) in (offset..).zip(&o.weights[start..]) {
        // Zk allocates an extra product for the lift. Anchor both layouts
        // at the same 512-slot boundaries as the equality tensor.
        let (slot, width_per_term) = if lift.is_some() {
            (2 * i, 2)
        } else {
            (i + 4096, 1)
        };
        e.band(slot, width_per_term);
        let mut v = w;
        if let Some(r) = lift {
            v *= e.one() - r * (Fp::ONE + factor);
            factor *= Fp::PRIMITIVE_ROOT;
        }
        block += v * eq[i % width];
        e.resume();
        if i % width == width - 1 {
            let mut weight = e.one();
            for (j, &x) in high.iter().enumerate() {
                weight *= if (i / width) >> j & 1 == 0 {
                    e.one() - x
                } else {
                    x
                };
            }
            total += block * weight;
            block = e.zero();
        }
    }
    total
}
// Evaluate all point functionals on the full fold vector. The 27 gate
// claims share a prefix, as do the two lookup claims and all padding
// subcubes. Boolean suffixes require no interpolation gates.
fn terminal<'a>(o: &Opening<'a>, beta: W<'a>, coins: &[W<'a>], private: bool) -> W<'a> {
    let e = beta.e;
    let low = &coins[usize::from(private)..];
    let mut total = linear(o, low, private.then_some(coins[0]));
    let mut scaled = [e.zero(); 16];
    let mut factor = Fp::PRIMITIVE_ROOT;
    for (out, &x) in scaled.iter_mut().zip(low) {
        *out = x * factor;
        factor = factor.square();
    }
    let mut group = |point: &[W<'a>], blocks: &[(usize, usize)]| {
        let mut prefix = [[e.one(); 2]; 17];
        for (j, &z) in point.iter().enumerate() {
            prefix[j + 1][0] = prefix[j][0] * lerp(e.one() - low[j], low[j], z);
            if private {
                prefix[j + 1][1] = prefix[j][1] * lerp(e.one() - low[j], scaled[j], z);
            }
        }
        for (slot, &(n, block)) in blocks.iter().rev().enumerate() {
            if blocks.len() == 27 {
                let width = if private { 32 } else { 16 };
                e.band(super::QUERY_BASE + 512 * slot + 416, width);
            }
            let [mut v, mut u] = prefix[n];
            for (j, &r) in low.iter().enumerate().skip(n) {
                let high = block >> (j - n) & 1 != 0;
                v *= if high { r } else { e.one() - r };
                if private {
                    u *= if high { scaled[j] } else { e.one() - r };
                }
            }
            total = total * beta + if private { lerp(v, -u, coins[0]) } else { v };
            e.resume();
        }
    };
    let unused = [(8, 27), (10, 7), (14, 1), (15, 1)];
    let prefix: &[(usize, usize)] = if private {
        &[
            (11, 0),
            (10, 2),
            (9, 6),
            (7, 28),
            (6, 58),
            (5, 118),
            (2, 952),
            (0, 3812),
        ]
    } else {
        &[(12, 0)]
    };
    group(&o.pad[..12], prefix);
    group(&o.pad, &unused);
    group(&o.l, &[(12, 3), (12, 2)]);
    let columns: [_; 27] = core::array::from_fn(|i| (8, if i < 16 { 32 + i } else { i }));
    group(&o.z[..8], &columns);
    total
}
fn ood<'a>(t: &mut Channel<'a>, degree: u32, domain: u32) -> Result<W<'a>> {
    let x = t.coin(b"ood", 1)?;
    let mut v = x;
    for j in 1..=domain {
        v *= v;
        if j == degree {
            t.e.nonzero(v - t.e.one());
        }
    }
    t.e.nonzero(v - t.e.k(Fp::coset_shift_after_squarings(domain)));
    Ok(x)
}
fn sumcheck<'a>(
    t: &mut Channel<'a>,
    r: &mut Reader,
    j: usize,
    claim: &mut W<'a>,
    private: bool,
) -> Result<W<'a>> {
    let h = r.fields::<2>(t.e)?;
    t.fields(b"sc", j, &h)?;
    let zk = private && j == 0;
    let x = t.coin(if zk { b"rho_zk" } else { b"fold" }, j)?;
    let one = t.e.one();
    if private {
        t.e.nonzero(x);
        t.e.nonzero(x - one);
    }
    let b = *claim - h[0];
    *claim = lerp(h[0], b, x) + x * (x - one) * (h[0] + h[1] - b - b) * Fp::HALF;
    Ok(x)
}
impl Program {
    fn channel<'a>(
        self,
        e: &'a Engine<'a>,
        context: Pair<'a>,
        root: Pair<'a>,
    ) -> Result<Channel<'a>> {
        let p = self.params;
        let mut t = Channel::session(e, p.wrap_mode as u8, context, b"whir/stage-a")?;
        t.fields(b"witness", 0, &root)?;
        t.bytes(b"degree", p.log_degree, &p.log_inv_rate.to_be_bytes())?;
        for i in 0..2 {
            t.bytes(
                b"schedule",
                index(i),
                &[
                    p.folding_factors[i],
                    1,
                    p.num_queries[i],
                    p.grinding_bits_queries[i],
                ],
            )?;
        }
        Ok(t)
    }
    #[expect(
        clippy::too_many_lines,
        reason = "keep transcript order explicit across the two rounds"
    )]
    pub(super) fn pcs<'a>(
        self,
        e: &'a Engine<'a>,
        r: &mut Reader,
        mut root: Pair<'a>,
        o: &Opening<'a>,
    ) -> Result<()> {
        let p = self.params;
        let private = p.wrap_mode == WrapMode::Zk;
        let n = 16 + u32::from(private);
        let mut t = self.channel(e, o.context, root)?;
        let [_, beta] = t.coins(b"alpha-beta", 0)?;
        let mut claim = o.value;
        for _ in 0..if private { 12 } else { 5 } {
            claim *= beta;
        }
        for &v in o.values.iter().rev() {
            claim = claim * beta + v;
        }
        let mut coins = [e.zero(); 17];
        let mut used = 0;
        let mut terms = [[e.zero(); 2]; 66];
        let mut count = 0;
        let mut poly = [e.zero(); 256];
        for i in 0..2 {
            let begin = used;
            let k = usize::from(p.folding_factors[i]);
            used += k;
            for (j, c) in (begin..).zip(&mut coins[begin..used]) {
                *c = sumcheck(&mut t, r, j, &mut claim, private)?;
            }
            let domain = n + p.log_inv_rate - index(i);
            let degree = n - index(used);
            let mut next = [e.zero(); 2];
            let q = usize::from(p.num_queries[i]);
            let mut answers = [e.zero(); 33];
            if i == 0 {
                next = r.fields(e)?;
                t.fields(b"root", 1, &next)?;
                terms[0][0] = ood(&mut t, degree, domain - 1)?;
                answers[0] = r.field(e)?;
                t.fields(b"answer", 1, &answers[..1])?;
            } else {
                e.band(6656, 256);
                let f = &mut poly[..1 << degree];
                for v in &mut *f {
                    *v = r.field(e)?;
                }
                e.resume();
                t.fields(b"final", i, f)?;
            }
            let nonce = e.input(Fp::from_u64(u64::from_be_bytes(r.take()?)));
            t.work(i, p.grinding_bits_queries[i], nonce)?;
            let height = domain as usize - k;
            let draws = t.queries(i, height, q)?;
            let id = i.to_le_bytes()[0];
            #[cfg(feature = "prover")]
            let paths = if r.bytes.is_some() {
                Some(expand(r, id, 1 << k, &draws[..q], height)?)
            } else {
                None
            };
            for (j, draw) in draws[..q].iter().enumerate() {
                e.query(Some(
                    j + if i == 0 {
                        0
                    } else {
                        usize::from(p.num_queries[0])
                    },
                ));
                #[cfg(feature = "prover")]
                let mut hint = paths.as_ref().map(|paths| paths[j].iter());
                #[cfg(not(feature = "prover"))]
                let mut hint: Option<core::slice::Iter<'_, Fp>> = None;
                let mut read = || -> Result<W<'a>> {
                    let v = match &mut hint {
                        Some(path) => *path.next().ok_or(Invalid)?,
                        None => Fp::ZERO,
                    };
                    Ok(e.input(v))
                };
                let mut leaf = [e.zero(); 32];
                let leaf = &mut leaf[..1 << k];
                for w in &mut *leaf {
                    *w = read()?;
                }
                let bits = &draw[..height];
                authenticate(root, id, bits, leaf, read)?;
                e.band(
                    super::QUERY_BASE + 512 * (e.layout.get().query.ok_or(Invalid)?.0) + 224,
                    128,
                );
                let [x, v] = fold(domain, bits, &coins[begin..used], leaf)?;
                e.resume();
                terms[count + j + 1 - i][0] = x;
                answers[j + 1] = v;
                e.query(None);
            }
            t.fields(b"shift", i, &answers[1..=q])?;
            let gamma = t.coin(b"gamma", i)?;
            let mut power = gamma;
            for &v in &answers[i..=q] {
                if count > 0 {
                    e.band(super::QUERY_BASE + 512 * (count - 1) + 448, 2);
                }
                terms[count][1] = power;
                count += 1;
                claim += power * v;
                power *= gamma;
                e.resume();
            }
            root = next;
        }
        let coins = &mut coins[..n as usize];
        for (j, c) in (used..).zip(&mut coins[used..]) {
            *c = sumcheck(&mut t, r, j, &mut claim, false)?;
        }
        e.band(6912, 256);
        let final_eval = mle(&poly[..1 << (coins.len() - used)], &coins[used..]);
        e.resume();
        let mut check = terminal(o, beta, coins, private);
        for (j, &[mut x, mut w]) in terms[..count].iter().enumerate() {
            let start = if j <= usize::from(p.num_queries[0]) {
                usize::from(p.folding_factors[0])
            } else {
                used
            };
            if j > 0 {
                e.band(super::QUERY_BASE + 512 * (j - 1) + 352, 64);
            }
            for (i, &v) in coins.iter().enumerate().skip(start) {
                w *= lerp(e.one(), x, v);
                if i + 1 < coins.len() {
                    x *= x;
                }
            }
            e.resume();
            check += w;
        }
        e.equal(check * final_eval, claim);
        Ok(())
    }
}
