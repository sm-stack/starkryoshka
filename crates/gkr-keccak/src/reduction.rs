use super::binding::{DIGEST, FIRST_COEFF, Form, Ledger, WIRE};
#[cfg(feature = "prover")]
use super::bit;
#[cfg(feature = "prover")]
use super::prover::kernels::{self, base, mul, xor};
use super::{E, RC, ROT, Statement, batch_log, domain, eq_kernel, pi, shift, words};
use alloc::{vec, vec::Vec};
use core::array::from_fn;
#[cfg(feature = "prover")]
use rayon::prelude::*;
use starkryoshka_leanpcs::{Duplex, HashSuite, PcsClaim, PcsError, eq_eval, verify as verify_pcs};

pub(super) type Result<T> = core::result::Result<T, PcsError>;
pub(super) fn check(ok: bool) -> Result<()> {
    ok.then_some(()).ok_or(PcsError::LengthMismatch)
}
pub(super) fn dot(a: &[E], b: &[E]) -> E {
    a.iter().zip(b).map(|(&x, &y)| x * y).sum()
}
fn powers<const N: usize>(x: E) -> [E; N] {
    let mut c = E::ONE;
    from_fn(|_| {
        let out = c;
        c *= x;
        out
    })
}
pub(crate) trait Channel {
    fn exchange<const N: usize>(&mut self, values: [E; N]) -> Result<[E; N]>;
    fn masks(&self) -> &[E] {
        &[]
    }
    fn folded_rows(&mut self, _: &[E], _: E, _: E) -> Vec<[E; 2]> {
        Vec::new()
    }
    #[cfg(feature = "prover")]
    fn free(&self) -> &[u64] {
        &[]
    }
    fn table(&self) -> &[[u64; 32]] {
        &[]
    }
    #[cfg(feature = "prover")]
    fn intermediate(&self, _: usize) -> &[[u64; 25]] {
        &[]
    }
    #[cfg(feature = "prover")]
    fn state(&self, _: usize) -> &[[u64; 25]] {
        &[]
    }
}
pub(super) struct Reader<'a>(pub &'a [E]);
impl Channel for Reader<'_> {
    fn exchange<const N: usize>(&mut self, _: [E; N]) -> Result<[E; N]> {
        let (v, tail) = self.0.split_first_chunk().ok_or(PcsError::LengthMismatch)?;
        self.0 = tail;
        Ok(*v)
    }
}
pub(super) struct Game<'a, C, S> {
    pub(super) io: &'a mut C,
    pub(super) sponge: S,
    pub(super) ledger: Ledger,
}
impl<C: Channel, S: Duplex> Game<'_, C, S> {
    pub(super) fn send<const N: usize>(&mut self, x: [E; N]) -> Result<[E; N]> {
        let v = self.io.exchange(x)?;
        for a in v {
            self.sponge.observe(a);
        }
        Ok(v)
    }
    pub(super) fn draw(&mut self, n: usize) -> Vec<E> {
        (0..n).map(|_| self.sponge.sample()).collect()
    }

    fn masked<const N: usize>(&mut self, offset: usize, row: &[E]) -> Result<[E; N]> {
        let data = self.io.masks();
        self.send(from_fn(|i| {
            if data.is_empty() {
                E::ZERO
            } else {
                row[i] + data[offset + i]
            }
        }))
    }

    // Send g(0), g(t) and, for cubics, g(t+1). In characteristic two,
    // (g(X)+g(0)+claim*X)/(X²+X) has degree at most one.
    pub(super) fn sumcheck<const N: usize>(
        &mut self,
        claim: E,
        n: usize,
        cubic: bool,
        mut rows: Vec<[E; N]>,
        f: impl Fn(&[E; N]) -> E + Sync,
    ) -> Result<(Vec<E>, E, [E; N])> {
        self.sumcheck_rows(claim, n, cubic, [&mut rows, &mut Vec::new()], |v, _| f(v))
    }

    // Both buffers stay with the caller so the next χ layer can reuse them.
    // Only the first pass may assume the original bit or base-field layout.
    fn sumcheck_rows<const N: usize>(
        &mut self,
        mut claim: E,
        n: usize,
        cubic: bool,
        [rows, scratch]: [&mut Vec<[E; N]>; 2],
        evaluate: impl Fn(&[E; N], bool) -> E + Sync,
    ) -> Result<(Vec<E>, E, [E; N])> {
        let t = E::new(2, 0, 0);
        let inv = (t * t + t).inv();
        let mut point = Vec::with_capacity(n);
        #[cfg(not(feature = "prover"))]
        let _ = (scratch, &evaluate);
        let start = self.ledger.offset;
        let degree = if cubic { 3 } else { 2 };
        let mut carry = self.ledger.pending.eval(self.io.masks());
        let rho = if self.ledger.finalizing {
            E::ZERO
        } else {
            self.sponge.sample()
        };
        check(self.ledger.finalizing || rho != E::ZERO)?;
        for _ in 0..n {
            #[cfg(feature = "prover")]
            let first = point.is_empty();
            #[cfg(feature = "prover")]
            let mut sums = kernels::sums(rows, cubic, |v| evaluate(v, first));
            // Reader has no rows. Its exchange reads the supplied messages
            // from the proof and ignores these empty-sum placeholders.
            #[cfg(not(feature = "prover"))]
            let mut sums = {
                debug_assert!(rows.is_empty());
                [E::ZERO; 3]
            };
            // h(X)=carry*X+rho*(a+b(X²+X)+c(X³+X)).
            // Its Boolean sum is carry. No separate mask-sum message.
            let proving = !self.io.masks().is_empty() && !self.ledger.finalizing;
            let mut coeff = [E::ZERO; 3];
            if proving {
                let offset = start + degree * point.len();
                coeff[..degree].copy_from_slice(&self.io.masks()[offset..offset + degree]);
            }
            let mask = |x: E| {
                let [a, b, c] = coeff;
                x * carry + rho * (a + b * (x * x + x) + c * (x * x * x + x))
            };
            if proving {
                for (v, x) in sums.iter_mut().zip([E::ZERO, t, t + E::ONE]) {
                    *v += mask(x);
                }
            }
            let [a, b] = self.send([sums[0], sums[1]])?;
            let q = (b + a + t * claim) * inv;
            let slope = if cubic {
                (self.send([sums[2]])?[0] + b + claim) * inv
            } else {
                E::ZERO
            };
            let r = self.sponge.sample();
            if proving {
                carry = mask(r);
            }
            point.push(r);
            claim = a + r * claim + (r * r + r) * (q + (r + t) * slope);
            #[cfg(feature = "prover")]
            kernels::fold(rows, scratch, r, first);
        }
        if !self.ledger.finalizing {
            self.ledger.record_mask(&point, rho, degree);
        }
        Ok((point, claim, rows.first().copied().unwrap_or([E::ZERO; N])))
    }
}
fn chi(w: &[E], v: &[E], rc: E) -> E {
    w[0] * rc
        + (0..25)
            .map(|i| w[i] * (v[i] + (E::ONE + v[shift(i, 1)]) * v[shift(i, 2)]))
            .sum::<E>()
}
// Transpose θ after undoing π and ρ. The next column contributes z+1.
#[cfg(feature = "prover")]
fn linear_rows(z: &[E], alpha: &[E; 25], states: &[[u64; 25]], batch: &[E]) -> Vec<[E; 50]> {
    if states.is_empty() {
        return Vec::new();
    }
    (0..64usize)
        .into_par_iter()
        .with_min_len(4)
        .map(|k| {
            let mut c = [E::ZERO; 5];
            let mut row = [E::ZERO; 50];
            for i in 0..25 {
                let j = (k + ROT[i] as usize) % 64;
                let a = mul(alpha[pi(i)], z[j]);
                row[i + 25] = a;
                c[(i + 4) % 5] = xor(c[(i + 4) % 5], a);
                c[(i + 1) % 5] = xor(c[(i + 1) % 5], mul(alpha[pi(i)], z[(j + 1) % 64]));
            }
            for (i, x) in row[25..].iter_mut().enumerate() {
                *x = xor(*x, c[i % 5]);
            }
            for (state, &factor) in states.iter().zip(batch) {
                for (v, &word) in row.iter_mut().zip(state) {
                    if word >> k & 1 != 0 {
                        *v = xor(*v, factor);
                    }
                }
            }
            row
        })
        .collect()
}
// Cyclic cross-correlation at all offsets. For an odd shift the
// low bit of the source selects the carry to the next coordinate.
fn linear_weights(u: &[E], p: &[E], alpha: &[E; 25]) -> [E; 25] {
    let mut corr = vec![E::ONE];
    for (&x, &y) in u.iter().zip(p).rev() {
        let n = corr.len();
        let same = E::ONE + x + y;
        let carry = y * (E::ONE + x);
        let mut next = vec![E::ZERO; 2 * n];
        for i in 0..n {
            next[2 * i] = same * corr[i];
            next[2 * i + 1] = corr[i] + next[2 * i] + carry * (corr[i] + corr[(i + 1) % n]);
        }
        corr = next;
    }
    let mut col = [E::ZERO; 5];
    let mut weights = from_fn(|i| {
        let t = ROT[i] as usize;
        let c = alpha[pi(i)] * corr[t];
        col[(i + 4) % 5] += c;
        col[(i + 1) % 5] += alpha[pi(i)] * corr[(t + 1) % 64];
        c
    });
    for (i, v) in weights.iter_mut().enumerate() {
        *v += col[i % 5];
    }
    weights
}
struct Claim {
    point: Vec<E>,
    lanes: [E; 32],
    value: E,
    delta: Form,
}
impl<C: Channel, S: Duplex> Game<'_, C, S> {
    fn rounds(&mut self, mut current: Claim) -> Result<Claim> {
        let mut chi_rows = Vec::<[E; 27]>::new();
        let mut scratch = Vec::new();
        for r in (0..24).rev() {
            let n = current.point.len();
            let w = &current.lanes;
            #[cfg(feature = "prover")]
            if !self.io.intermediate(r).is_empty() {
                let states = self.io.intermediate(r);
                kernels::kernel(&current.point)
                    .into_par_iter()
                    .enumerate()
                    .with_min_len(64)
                    .map(|(k, weight)| {
                        let b = &states[k / 64];
                        from_fn(|i| match i {
                            25 => weight,
                            26 => bit(RC[r], k % 64),
                            _ => bit(b[i], k % 64),
                        })
                    })
                    .collect_into_vec(&mut chi_rows);
            }
            let base = 75 * r;
            self.ledger.pending = current.delta;
            let (u, end, row) = self.sumcheck_rows(
                current.value,
                n,
                true,
                [&mut chi_rows, &mut scratch],
                #[cfg(feature = "prover")]
                |v, first| kernels::chi(w, v, first),
                #[cfg(not(feature = "prover"))]
                |v, _| v[25] * chi(w, v, v[26]),
            )?;
            let b: [E; 25] = self.masked(base, &row)?;
            let z = eq_kernel(&u[..6]);
            let rc = (0..64).filter(|i| RC[r] >> i & 1 != 0).map(|i| z[i]).sum();
            let eq = eq_eval(&current.point, &u)?;
            let mut delta = Form::default();
            for (i, &weight) in w[..25].iter().enumerate() {
                let j = shift(i, 1);
                let k = shift(i, 2);
                let a = eq * weight;
                delta.0.extend([
                    (base + i, a),
                    (base + k, a * (E::ONE + b[j])),
                    (base + j, a * b[k]),
                    (base + 50 + i, a),
                ]);
            }
            self.ledger.finish(end + eq * chi(w, &b, rc), delta);
            let alpha = powers::<25>(self.sponge.sample());

            let batch = eq_kernel(&u[6..]);
            #[cfg(not(feature = "prover"))]
            let rows = {
                drop(batch);
                Vec::<[E; 50]>::new()
            };
            #[cfg(feature = "prover")]
            let rows = linear_rows(&z, &alpha, self.io.state(r), &batch);
            self.ledger.pending = Form::block(base, &alpha);
            let (mut point, end, row) = self.sumcheck(dot(&alpha, &b), 6, false, rows, |v| {
                #[cfg(feature = "prover")]
                {
                    kernels::dot(&v[..25], &v[25..])
                }
                #[cfg(not(feature = "prover"))]
                {
                    dot(&v[..25], &v[25..])
                }
            })?;
            let a: [E; 25] = self.masked(base + 25, &row)?;
            let weights = linear_weights(&u[..6], &point, &alpha);
            self.ledger
                .finish(end + dot(&weights, &a), Form::block(base + 25, &weights));
            point.extend_from_slice(&u[6..]);
            let kernel = eq_kernel(&self.draw(5));
            let lanes = from_fn(|i| if i < 25 { kernel[i] } else { E::ZERO });
            current = Claim {
                point,
                lanes,
                value: dot(&lanes, &a),
                delta: Form::block(base + 25, &lanes[..25]),
            };
        }
        Ok(current)
    }
}

// Transpose the wiring into one linear form per instance. Each coefficient
// already includes the random batch weight of the constraint it came from.
// This keeps shifted digest reads and the bit broadcast out of the witness.
struct Wiring {
    linear: Vec<[E; 32]>,
    target: E,
    mix: [E; 73],
    batch: Vec<E>,
    z: Vec<E>,
}
impl Wiring {
    fn new(s: &Statement, p: &[E], alpha: E) -> Self {
        let mix = powers::<73>(alpha);
        let batch = eq_kernel(&p[6..]);
        let z = eq_kernel(&p[..6]);
        let mut linear = vec![[E::ZERO; 32]; batch.len()];
        let mut target = E::ZERO;
        let eval = |word: u64| {
            (0..64)
                .filter(|i| word >> i & 1 != 0)
                .map(|i| z[i])
                .sum::<E>()
        };
        let last = usize::from(s.depth) + 1;
        for (j, &e) in batch.iter().enumerate() {
            // Padding and capacity. Unused permutations have all-zero input.
            for i in 8..25 {
                linear[j][i] += e * mix[32 + i];
            }
            if j <= last {
                target += e * (mix[40] * eval(u64::from(s.mode.suffix())) + mix[48] * z[63]);
            } else {
                for i in 0..8 {
                    linear[j][i] += e * mix[32 + i];
                }
            }
            if j < 2 {
                for (i, d) in words(domain(j == 1)).into_iter().enumerate() {
                    linear[j][i] += e * mix[32 + i];
                    target += e * mix[32 + i] * eval(d);
                    linear[j][4 + i] += mix[57 + i];
                }
            }
            if (2..=last).contains(&j) {
                let prev = if j == 2 { 0 } else { j - 1 };
                for i in 0..4 {
                    linear[j][i] += e * mix[61 + i];
                    linear[prev][26 + i] += e * mix[61 + i];
                }
            } else {
                linear[j][25] += e * mix[65];
            }
            linear[j][25] += e * mix[66];
        }
        for (j, d) in [(1, s.nullifier), (if last == 1 { 0 } else { last }, s.root)] {
            for (i, word) in words(d).into_iter().enumerate() {
                linear[j][26 + i] += batch[j] * mix[69 + i];
                target += batch[j] * mix[69 + i] * eval(word);
            }
        }
        Self {
            linear,
            target,
            mix,
            batch,
            z,
        }
    }
    fn weights(&self, j: usize, z: E, zero: E, product: impl Fn(E, E) -> E) -> [E; 33] {
        let e = self.batch[j];
        from_fn(|i| match i {
            32 => product(e, z),
            25 => product(self.linear[j][25], z) + product(product(self.mix[66], e), zero),
            _ => product(self.linear[j][i], z),
        })
    }
    fn evaluate(&self, v: &[E], weights: &[E]) -> E {
        let boolean = (0..30)
            .map(|i| self.mix[i] * v[i] * (v[i] + E::ONE))
            .sum::<E>();
        let mux = (0..4)
            .map(|i| self.mix[61 + i] * (v[i] + v[i + 4]))
            .sum::<E>();
        dot(&v[..30], weights) + weights[32] * (boolean + v[25] * mux)
    }
}
impl<C: Channel, S: Duplex> Game<'_, C, S> {
    fn wiring(&mut self, s: &Statement, n: usize) -> Result<Claim> {
        let wire = Wiring::new(s, &self.draw(n), self.sponge.sample());
        let mut rows = Vec::<[E; 65]>::new();
        #[cfg(feature = "prover")]
        if !self.io.table().is_empty() {
            let table = self.io.table();
            (0..64 * table.len())
                .into_par_iter()
                .with_min_len(32)
                .map(|k| {
                    let (j, z) = (k / 64, k % 64);
                    let mut row = [E::ZERO; 65];
                    for (slot, &word) in row.iter_mut().zip(&table[j]) {
                        *slot = bit(word, z);
                    }
                    row[32..].copy_from_slice(&wire.weights(j, wire.z[z], bit(1, z), mul));
                    row
                })
                .collect_into_vec(&mut rows);
        }
        let (point, end, row) = self.sumcheck_rows(
            wire.target,
            n,
            true,
            [&mut rows, &mut Vec::new()],
            #[cfg(feature = "prover")]
            |v, first| kernels::wiring(v, &wire.mix, first),
            #[cfg(not(feature = "prover"))]
            |v, _| wire.evaluate(v, &v[32..]),
        )?;
        let lanes: [E; 30] = self.masked(WIRE, &row)?;
        let z = eq_kernel(&point[..6]);
        let factor = dot(&wire.z, &z);
        let mut weights = [E::ZERO; 33];
        for (j, e) in eq_kernel(&point[6..]).into_iter().enumerate() {
            for (w, c) in weights
                .iter_mut()
                .zip(wire.weights(j, factor, z[0], core::ops::Mul::mul))
            {
                *w += e * c;
            }
        }
        self.ledger.finish(
            end + wire.evaluate(&lanes, &weights),
            Form::wire(&lanes, &weights, &wire.mix),
        );
        let mut mix = powers::<32>(self.sponge.sample());
        mix[30..].fill(E::ZERO);
        Ok(Claim {
            point,
            lanes: mix,
            value: dot(&lanes, &mix),
            delta: Form::block(WIRE, &mix[..30]),
        })
    }
    fn combine(&mut self, n: usize, claims: &[Claim; 3]) -> Result<(Vec<E>, E)> {
        let scales = powers::<3>(self.sponge.sample());
        let total = claims.iter().zip(scales).map(|(c, x)| c.value * x).sum();
        let mut rows = Vec::<[E; 2]>::new();
        #[cfg(feature = "prover")]
        if !self.io.table().is_empty() {
            let table = self.io.table();
            let free = self.io.free();
            debug_assert_eq!(free.len(), table.len() * 64);
            let kernels = claims.each_ref().map(|c| kernels::kernel(&c.point));
            let coeff: [[E; 3]; 32] = from_fn(|l| from_fn(|i| mul(scales[i], claims[i].lanes[l])));
            rows = (0..32 * free.len())
                .into_par_iter()
                .with_min_len(512)
                .map(|index| {
                    let l = index / free.len();
                    let k = index % free.len();
                    let value = if l == 31 {
                        E::new(free[k], 0, 0)
                    } else {
                        bit(table[k / 64][l], k % 64)
                    };
                    let weight = (0..3)
                        .filter(|&i| coeff[l][i] != E::ZERO)
                        .fold(E::ZERO, |a, i| xor(a, mul(coeff[l][i], kernels[i][k])));
                    [value, weight]
                })
                .collect();
        }
        for (c, x) in claims.iter().zip(scales) {
            self.ledger.pending.add(&c.delta, x);
        }
        let (mut p, end, row) = self.sumcheck_rows(
            total,
            n + 5,
            false,
            [&mut rows, &mut Vec::new()],
            #[cfg(feature = "prover")]
            |v, first| {
                if first {
                    base(v[1], v[0].limbs()[0])
                } else {
                    mul(v[0], v[1])
                }
            },
            #[cfg(not(feature = "prover"))]
            |v, _| v[0] * v[1],
        )?;
        let lanes = eq_kernel(&p[n..]);
        let mut w = E::ZERO;
        for (c, x) in claims.iter().zip(scales) {
            w += x * eq_eval(&p[..n], &c.point)? * dot(&lanes, &c.lanes);
        }
        let [value] = self.send([row[0]])?;
        self.ledger.finish(end + value * w, Form::default());
        // The first three free K words must span E at the opening point.
        let e = eq_kernel(&p[..2]);
        let [a, b, c] = [0, 1, 2].map(|i| e[i].limbs().map(starkryoshka_leanpcs::K));
        let det = a[0] * (b[1] * c[2] + b[2] * c[1])
            + a[1] * (b[0] * c[2] + b[2] * c[0])
            + a[2] * (b[0] * c[1] + b[1] * c[0]);
        check(
            det != starkryoshka_leanpcs::K(0) && lanes[31] != E::ZERO && !p[2..n].contains(&E::ONE),
        )?;
        // Zero extend to m>=14. Data occupies the upper sub-block of
        // each even lane in the full Theorem 1 layout.
        p.resize(p.len().max(14), E::ZERO);
        let split = p.len() - 5;
        p.insert(split, E::ONE);
        p.insert(split + 1, E::ZERO);
        Ok((p, value))
    }
}

pub(crate) fn reduce<H: HashSuite>(
    s: &Statement,
    root: H::Root,
    mask_root: H::Root,
    io: &mut impl Channel,
) -> Result<[PcsClaim<H>; 2]> {
    check(s.depth <= 32)?;
    let n = batch_log(s.depth) + 6;
    let mut seed = vec![E::ZERO; 16];
    for (v, x) in seed
        .iter_mut()
        .zip(words(s.root).into_iter().chain(words(s.nullifier)))
    {
        *v = E::new(x, 0, 0);
    }
    seed[8] = E::new(u64::from(s.depth), u64::from(s.mode.suffix()), 1);
    let sponge = H::claim_seed(&PcsClaim {
        root,
        point: seed,
        value: E::new(0x474b_524b_4543_3031, 0, 0),
    })?;
    let mut game = Game {
        io,
        sponge,
        ledger: Ledger {
            offset: FIRST_COEFF,
            ..Ledger::default()
        },
    };
    game.sponge.observe_root(mask_root);
    let point = game.draw(n);
    let out = eq_kernel(&game.draw(2));
    let mut lanes = [E::ZERO; 32];
    lanes[26..30].copy_from_slice(&out);
    let mut digest = E::ZERO;
    if !game.io.table().is_empty() {
        for (k, e) in eq_kernel(&point).into_iter().enumerate() {
            let row = &game.io.table()[k / 64];
            for l in 26..30 {
                if row[l] >> (k % 64) & 1 != 0 {
                    digest += e * lanes[l];
                }
            }
        }
    }
    let [value] = game.masked(DIGEST, &[digest])?;
    let output = Claim {
        point: point.clone(),
        lanes,
        value,
        delta: Form::block(DIGEST, &[E::ONE]),
    };
    lanes.fill(E::ZERO);
    lanes[..4].copy_from_slice(&out);
    let input = game.rounds(Claim {
        point,
        lanes,
        value,
        delta: Form::block(DIGEST, &[E::ONE]),
    })?;
    let wiring = game.wiring(s, n)?;
    let (point, value) = game.combine(n, &[output, input, wiring])?;
    game.products()?;
    let masks = game.bind::<H>(mask_root)?;
    Ok([PcsClaim { root, point, value }, masks])
}

/// Experimental two-commitment proof. No production ZK certification.
#[derive(Clone)]
pub struct Proof<H: HashSuite> {
    /// Witness and mask roots in transcript order.
    pub roots: [H::Root; 2],
    /// Extension field messages.
    pub stream: Vec<E>,
    /// One opening per commitment.
    pub openings: [Vec<u8>; 2],
}

/// Verify a membership proof.
///
/// # Errors
/// Rejects invalid depths, inconsistent equations and malformed proofs.
pub fn verify<H: HashSuite>(s: &Statement, proof: &Proof<H>) -> Result<()> {
    let mut reader = Reader(&proof.stream);
    let claims = reduce::<H>(s, proof.roots[0], proof.roots[1], &mut reader)?;
    check(reader.0.is_empty())?;
    for (claim, bytes) in claims.iter().zip(&proof.openings) {
        verify_pcs(claim, bytes)?;
    }
    Ok(())
}
