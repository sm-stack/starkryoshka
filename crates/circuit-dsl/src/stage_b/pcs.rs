//! Algebraic WHIR verification with one fixed path per original draw.
//! Paths stop at a sixteen-digest cap per tree. The host expands the
//! compact multiproof only to supply hints for these paths.
#![expect(
    clippy::many_single_char_names,
    reason = "match the algebraic notation for sumcheck points and terms"
)]
use super::{
    Invalid, Program, Result,
    channel::{Channel, permute},
    engine::{E, Engine, Mode, Reader, W},
    inner::Opening,
};
use starkryoshka_field::Fp;

type Digest<'a> = [W<'a>; 4];

/// Host hints for one tree, absent outside tracing.
#[derive(Default)]
pub(super) struct Hints {
    pub leaves: Vec<Vec<Fp>>,
    pub siblings: Vec<Vec<[[Fp; 4]; 3]>>,
    pub cap: [[Fp; 4]; 16],
    pub upper: [[Fp; 4]; 4],
    pub active: [bool; 4],
}

pub(super) fn node_hash<'a>(id: u8, depth: usize, children: &[Digest<'a>; 4]) -> Digest<'a> {
    let e = children[0][0].e;
    let mut s: [W; 16] = core::array::from_fn(|i| children[i / 4][i % 4]);
    s[15] += e.k(Fp::from_u64(
        0x4e4f_4400_0000_0000 | u64::from(id) << 32 | depth as u64,
    ));
    permute(&mut s);
    core::array::from_fn(|i| s[i] + children[0][i])
}
fn lerp<'a>(x: W<'a>, y: W<'a>, b: W<'a>) -> W<'a> {
    x + b * (y - x)
}
fn lerp_e<'a>(x: E<'a>, y: E<'a>, r: E<'a>) -> E<'a> {
    x + r * (y - x)
}
fn mux<'a>(table: &[W<'a>], bits: &[W<'a>]) -> W<'a> {
    let mut level = table.to_vec();
    for &b in bits {
        level = level.chunks(2).map(|p| lerp(p[0], p[1], b)).collect();
    }
    level[0]
}
fn sumcheck<'a>(
    t: &mut Channel<'a>,
    r: &mut Reader,
    j: usize,
    claim: &mut E<'a>,
    zk: bool,
) -> Result<E<'a>> {
    let e = t.e;
    let h = r.exts::<2>(e)?;
    t.absorb_ext(b"sc", j, &h)?;
    let label: &[u8] = if zk && j == 0 { b"rho_zk" } else { b"fold" };
    let x = t.challenge(label, j)?;
    if zk {
        // Excludes zero and one up to a negligible completeness loss.
        e.nonzero(x.0[1]);
    }
    let [h0, h2] = h;
    let h1 = *claim - h0;
    let one = E::one(e);
    *claim = lerp_e(h0, h1, x) + (x * (x - one)) * (h0 + h2 - h1.double()).scale(Fp::HALF);
    Ok(x)
}
pub(super) fn multilinear<'a>(values: &[E<'a>], point: &[E<'a>]) -> E<'a> {
    let mut level = values.to_vec();
    for &r in point {
        level = level.chunks(2).map(|p| lerp_e(p[0], p[1], r)).collect();
    }
    level[0]
}
fn small(n: usize) -> u32 {
    u32::try_from(n).unwrap_or(u32::MAX)
}

/// One opened draw: its query point and folded answer.
struct Draw<'a> {
    y: W<'a>,
    value: E<'a>,
}

impl Program {
    fn whir_params(self) -> Vec<u8> {
        let p = self.params;
        let mut out = vec![
            p.log_degree.to_le_bytes()[0],
            p.log_inv_rate.to_le_bytes()[0],
        ];
        for i in 0..p.folding_factors.len() {
            out.extend([
                p.folding_factors[i],
                p.domain_shrink[i],
                p.num_queries[i],
                p.grinding_bits_queries[i],
            ]);
        }
        out
    }
    /// Verify the sixteen cap digests and select the live upper nodes.
    fn cap<'a>(
        e: &'a Engine<'a>,
        id: u8,
        root: Digest<'a>,
        hints: &Hints,
    ) -> ([Digest<'a>; 16], [W<'a>; 4]) {
        let cap: [Digest; 16] = core::array::from_fn(|c| hints.cap[c].map(|x| e.input(x)));
        let upper: [Digest; 4] = core::array::from_fn(|m| hints.upper[m].map(|x| e.input(x)));
        let live: [W; 4] = core::array::from_fn(|m| e.bit(hints.active[m]));
        let mut level = [[e.zero(); 4]; 4];
        for m in 0..4 {
            let computed = node_hash(id, 1, &core::array::from_fn(|i| cap[4 * m + i]));
            level[m] = core::array::from_fn(|l| lerp(upper[m][l], computed[l], live[m]));
        }
        let top = node_hash(id, 0, &level);
        for (a, b) in top.into_iter().zip(root) {
            e.equal(a, b);
        }
        (cap, live)
    }
    #[expect(
        clippy::too_many_arguments,
        clippy::too_many_lines,
        reason = "one query of either round, in wire order"
    )]
    fn query<'a>(
        self,
        e: &'a Engine<'a>,
        i: usize,
        lane: W<'a>,
        hints: &Hints,
        j: usize,
        cap: &([Digest<'a>; 16], [W<'a>; 4]),
        table: &[E<'a>],
        coins: &[E<'a>],
    ) -> Result<Draw<'a>> {
        let p = self.params;
        let zk = self.zk();
        let n = p.log_degree + u32::from(zk);
        let k = usize::from(p.folding_factors[i]);
        let domain = n + p.log_inv_rate - small(i);
        let height = domain as usize - k;
        let levels = height / 2;
        let id = u8::try_from(i).map_err(|_| Invalid)?;
        let bits = e.canonical(lane);
        let idx = &bits[..height];
        // Leaf sponge over the opened coset.
        let width = 1 << k;
        let degree = if i == 0 { 1 } else { 3 };
        let leaf: Vec<W> = (0..width * degree)
            .map(|m| {
                e.input(
                    hints
                        .leaves
                        .get(j)
                        .and_then(|l| l.get(m))
                        .copied()
                        .unwrap_or_default(),
                )
            })
            .collect();
        let mut s = [e.zero(); 16];
        s[12] = idx.iter().rev().fold(e.zero(), |acc, &b| acc * Fp::TWO + b)
            + e.k(Fp::from_u64(0x4c45_4146_0000_0000 ^ u64::from(id) << 32));
        s[13] = e.k(Fp::from_u64(width as u64));
        s[14] = e.k(Fp::from_u64(degree as u64));
        for chunk in leaf.chunks(12) {
            for (x, &v) in s.iter_mut().zip(chunk) {
                *x += v;
            }
            permute(&mut s);
        }
        let mut d: Digest = [s[0], s[1], s[2], s[3]];
        for level in 0..levels - 2 {
            let depth = levels - 1 - level;
            let hint = hints
                .siblings
                .get(j)
                .and_then(|s| s.get(level))
                .copied()
                .unwrap_or_default();
            let sib: [Digest; 3] = hint.map(|x| x.map(|v| e.input(v)));
            let (b0, b1) = (idx[2 * level], idx[2 * level + 1]);
            let mut c = [[e.zero(); 4]; 4];
            for l in 0..4 {
                let t = b0 * (sib[0][l] - d[l]);
                let (x0, x1) = (d[l] + t, sib[0][l] - t);
                let u = b1 * (sib[1][l] - x0);
                let v = b1 * (sib[2][l] - x1);
                c[0][l] = x0 + u;
                c[2][l] = sib[1][l] - u;
                c[1][l] = x1 + v;
                c[3][l] = sib[2][l] - v;
            }
            d = node_hash(id, depth, &c);
        }
        let top = &idx[2 * levels - 4..];
        for l in 0..4 {
            let column: Vec<W> = cap.0.iter().map(|c| c[l]).collect();
            e.equal(mux(&column, top), d[l]);
        }
        e.equal(mux(&cap.1, &top[2..]), e.one());
        // Coset point and its inverse.
        let omega = Fp::two_adic_root_of_unity(domain).map_err(|_| Invalid)?;
        let seven = Fp::COSET_SHIFT;
        let mut x = e.k(seven) + idx[0] * (seven * (omega - Fp::ONE));
        let mut power = omega.square();
        for &b in &idx[1..] {
            x = x + (x * b) * (power - Fp::ONE);
            power = power.square();
        }
        let inv = e.inverse(x);
        // D_h = 2^-k sum_m leaf_m omega_k^-mh. The fold is sum_h E_h x^-h D_h.
        let root = Fp::inv_two_adic_root_of_unity(small(k)).map_err(|_| Invalid)?;
        let scale = Fp::HALF.pow_u64(k as u64);
        let twiddle = |t: usize| root.pow_u64((t % width) as u64);
        let value = if i == 0 {
            let mut powers = vec![e.one(), inv];
            for h in 2..width {
                powers.push(powers[h - 1] * inv);
            }
            // Two-level DFT with m = m1 + outer m2: the radix-4 sums
            // G[m1][h mod 4] are cells, so each D_h reads `outer` cells.
            let radix = width.min(4);
            let outer = width / radix;
            let g: Vec<Vec<W>> = (0..outer)
                .map(|m1| {
                    (0..radix)
                        .map(|hr| {
                            let sum = (0..radix).fold(e.zero(), |acc, m2| {
                                acc.linear(leaf[m1 + outer * m2], twiddle(hr * outer * m2))
                            });
                            e.materialize(sum)
                        })
                        .collect()
                })
                .collect();
            let mut total = E::zero(e);
            for (h, &ph) in powers.iter().enumerate() {
                let dh = (0..outer).fold(e.zero(), |acc, m1| {
                    acc.linear(g[m1][h % radix], scale * twiddle(h * m1))
                });
                total += table[h].mul_w(ph * dh);
            }
            total
        } else {
            // Radix-2 butterflies as in WHIR's read_fold: one extension
            // product by the inverse point and one by the coin each.
            let mut buf: Vec<E> = leaf.chunks(3).map(|c| E([c[0], c[1], c[2]])).collect();
            let mut inverse = inv;
            let mut half = width / 2;
            for (level, &r) in coins.iter().enumerate() {
                if level > 0 {
                    inverse = inverse * inverse;
                }
                for j in 0..half {
                    let (a, b) = (buf[j], buf[j + half]);
                    let sum = a + b;
                    let twiddle = root.pow_u64((j << level) as u64);
                    let t = (a - b).mul_w(inverse).scale(twiddle);
                    buf[j] = sum + r * (t - sum);
                }
                half /= 2;
            }
            buf[0].scale(scale)
        };
        let mut y = x;
        for _ in 0..k {
            y = y * y;
        }
        Ok(Draw { y, value })
    }
    // Product over the later coordinates for one shifted point.
    fn term<'a>(coins: &[E<'a>], y: W<'a>) -> E<'a> {
        let e = y.e;
        let one = E::one(e);
        let mut y = y;
        let mut w = one;
        for (m, &r) in coins.iter().enumerate() {
            if m > 0 {
                y = y * y;
            }
            w = w * (one + r.mul_w(y - e.one()));
        }
        w
    }
    #[expect(clippy::too_many_lines, reason = "keep transcript order explicit")]
    pub(super) fn pcs<'a>(
        self,
        e: &'a Engine<'a>,
        r: &mut Reader,
        witness: Digest<'a>,
        o: &Opening<'a>,
    ) -> Result<()> {
        let p = self.params;
        let zk = self.zk();
        let n = (p.log_degree + u32::from(zk)) as usize;
        let zero = E::zero(e);
        let mut t = Channel::session(e, self.mode(), o.context, b"whir/a", &self.whir_params())?;
        let mut ab = [zero; 2];
        t.challenges(b"alpha-beta", 0, &mut ab)?;
        let beta = ab[1];
        let mut claim = o.value;
        for &v in o.values.iter().rev() {
            claim = claim * beta + v;
        }
        let mut coins: Vec<E> = Vec::with_capacity(n);
        let mut used = 0;
        let mut root = witness;
        let mut final_poly = Vec::new();
        let mut ood = None;
        let mut draws: [Vec<Draw>; 2] = [Vec::new(), Vec::new()];
        let mut gammas = [zero; 2];
        let mut starts = [0; 2];
        for i in 0..2 {
            let begin = used;
            let k = usize::from(p.folding_factors[i]);
            used += k;
            for j in begin..used {
                coins.push(sumcheck(&mut t, r, j, &mut claim, zk)?);
            }
            starts[i] = used;
            let domain = n + p.log_inv_rate as usize - i;
            let degree = n - used;
            let height = domain - k;
            let mut next = root;
            if i == 0 {
                next = r.digest(e)?;
                t.absorb_digest(b"root", 1, &next)?;
                let x = t.challenge(b"ood", 1)?;
                // Outside the base field, both filter conditions hold.
                e.nonzero(x.0[1]);
                let answer = r.ext(e)?;
                t.absorb_ext(b"answer", 1, &[answer])?;
                ood = Some((x, answer));
            } else {
                final_poly = (0..1 << degree)
                    .map(|_| r.ext(e))
                    .collect::<Result<Vec<_>>>()?;
                t.absorb_ext(b"final", i, &final_poly)?;
            }
            let nonce = u64::from_be_bytes(r.take()?);
            t.grind(i, p.grinding_bits_queries[i], nonce)?;
            let q = usize::from(p.num_queries[i]);
            let lanes = t.indices(i, small(height), q)?;
            let id = u8::try_from(i).map_err(|_| Invalid)?;
            let hints = if e.mode == Mode::Trace && r.bytes.is_some() {
                let indices: Vec<u64> = lanes
                    .iter()
                    .map(|w| w.v.0[0].as_u64() & ((1 << height) - 1))
                    .collect();
                super::trace::expand(r, id, k, height / 2, &indices, root)?
            } else {
                Hints::default()
            };
            let cap = Self::cap(e, id, root, &hints);
            // Round 0 folds base leaves in closed form, round 1 by butterflies.
            let table = if i == 0 {
                super::functional::eq_wires(&coins[begin..used])
            } else {
                Vec::new()
            };
            for (j, &lane) in lanes.iter().enumerate() {
                e.enter(i, j);
                draws[i].push(self.query(
                    e,
                    i,
                    lane,
                    &hints,
                    j,
                    &cap,
                    &table,
                    &coins[begin..used],
                )?);
                e.leave();
            }
            let answers: Vec<E> = draws[i].iter().map(|d| d.value).collect();
            t.absorb_ext(b"shift", i, &answers)?;
            let gamma = t.challenge(b"gamma", i)?;
            gammas[i] = gamma;
            let mut items = answers;
            if let Some((_, a)) = ood.filter(|_| i == 0) {
                items.insert(0, a);
            }
            let sum = items.iter().rev().fold(zero, |acc, &v| acc * gamma + v);
            claim += sum * gamma;
            root = next;
        }
        for j in used..n {
            coins.push(sumcheck(&mut t, r, j, &mut claim, false)?);
        }
        let v = multilinear(&final_poly, &coins[used..]);
        // Shifted terms, evaluated once all coins are known.
        let mut terms = zero;
        for i in (0..2).rev() {
            let mut items = Vec::new();
            if i == 0
                && let Some((x, _)) = ood
            {
                let one = E::one(e);
                let mut x = x;
                let mut w = one;
                for (m, &c) in coins[starts[0]..].iter().enumerate() {
                    if m > 0 {
                        x = x.square();
                    }
                    w = w * (one + c * (x - one));
                }
                items.push(w);
            }
            for (j, d) in draws[i].iter().enumerate() {
                e.enter(i, j);
                items.push(Self::term(&coins[starts[i]..], d.y));
                e.leave();
            }
            let sum = items.iter().rev().fold(zero, |acc, &x| acc * gammas[i] + x);
            terms += sum * gammas[i];
        }
        let total = self.functional(e, o, &coins, beta) + terms;
        e.equal_e(total * v, claim);
        if e.mode == Mode::Trace && r.bytes.is_some_and(|b| !b.is_empty()) {
            return Err(Invalid);
        }
        Ok(())
    }
    // L beta^W + PW, with the private lift (1 - c0) X - c0 7^a X.
    fn functional<'a>(
        self,
        e: &'a Engine<'a>,
        o: &Opening<'a>,
        coins: &[E<'a>],
        beta: E<'a>,
    ) -> E<'a> {
        let zk = self.zk();
        let low = &coins[usize::from(zk)..];
        let f = super::functional::Factors::new(low);
        let mut beta8 = beta;
        for _ in 0..3 {
            beta8 = beta8.square();
        }
        let [l0, l1] = f.wiring(o.wire, zk);
        let [m0, m1] = match o.eta {
            Some(eta) => f.mask(&o.z, eta),
            None => [E::zero(e); 2],
        };
        let [p0, p1] = f.points(&o.z, beta, zk);
        let g0 = (l0 + m0) * beta8 + p0;
        if !zk {
            return g0;
        }
        let g1 = (l1 + m1) * beta8 + p1;
        g0 - coins[0] * (g0 + g1)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::stage_b::engine::{Layout, eq_table};
    use starkryoshka_field::Ef;

    // The circuit fold agrees with the butterfly in the native verifier.
    #[test]
    fn fold_matches_butterfly() {
        for k in [4usize, 5] {
            let width = 1 << k;
            let mut seed = Fp::from_u64(11 + k as u64);
            let mut draw = || {
                seed = seed.square() + Fp::from_u64(3);
                seed
            };
            let x = draw();
            let leaf: Vec<Fp> = (0..width).map(|_| draw()).collect();
            let coins: Vec<Ef> = (0..k).map(|_| Ef([draw(), draw(), draw()])).collect();
            // Native butterfly, as in WHIR's read_fold.
            let inverse_root =
                Fp::inv_two_adic_root_of_unity(u32::try_from(k).unwrap_or(0)).unwrap_or_default();
            let twiddles: Vec<Fp> = (0..width / 2)
                .map(|j| inverse_root.pow_u64(j as u64))
                .collect();
            let mut buf: Vec<Ef> = leaf.iter().map(|&v| Ef::from_base(v)).collect();
            let mut inverse = x.inv().unwrap_or_default();
            let mut half = width / 2;
            for (i, &r) in coins.iter().enumerate() {
                for j in 0..half {
                    let (a, b) = (buf[j], buf[j + half]);
                    buf[j] = (Ef::ONE - r) * (a + b) + r * inverse * twiddles[j << i] * (a - b);
                }
                inverse = inverse.square();
                half /= 2;
            }
            let expected = buf[0] * Fp::HALF.pow_u64(k as u64);
            // Closed form.
            let table = eq_table(&coins);
            let root = inverse_root;
            let xi = x.inv().unwrap_or_default();
            let got: Ef = (0..width)
                .map(|h| {
                    let d: Fp = (0..width)
                        .map(|m| leaf[m] * root.pow_u64((h * m % width) as u64))
                        .sum::<Fp>()
                        * Fp::HALF.pow_u64(k as u64);
                    table[h] * (xi.pow_u64(h as u64) * d)
                })
                .sum();
            assert_eq!(got, expected);
        }
        let _ = Layout::new([0, 0], None);
    }
}
