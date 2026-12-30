use super::binding::{DIGEST, FIRST_COEFF, Form, Ledger, WIRE};
#[cfg(feature = "prover")]
use super::bit;
#[cfg(feature = "prover")]
use super::prover::kernels::{self, mul, xor};
use super::{E, RC, ROT, Statement, batch_log, domain, eq_kernel, pi, shift, words};
use alloc::{vec, vec::Vec};
use core::array::from_fn;
#[cfg(feature = "prover")]
use rayon::prelude::*;
use starkryoshka_leanpcs::{Duplex, HashSuite, PcsClaim, PcsError, eq_eval, verify as verify_pcs};

pub(super) type Result<T> = core::result::Result<T, PcsError>;
pub(super) fn check(ok: bool, error: PcsError) -> Result<()> {
    ok.then_some(()).ok_or(error)
}
pub(super) fn dot(a: &[E], b: &[E]) -> E {
    a.iter().zip(b).map(|(&x, &y)| x * y).sum()
}
pub(super) fn sample(s: &mut impl Duplex) -> E {
    let x = s.sample();
    #[cfg(feature = "witness")]
    let x = starkryoshka_leanpcs::witness::challenge(x);
    x
}
pub(super) fn nonzero(x: E) -> bool {
    #[cfg(feature = "witness")]
    return starkryoshka_leanpcs::witness::checked_nonzero(x);
    #[cfg(not(feature = "witness"))]
    {
        x != E::ZERO
    }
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
    fn public_exchange<const N: usize>(&mut self, values: [E; N]) -> Result<[E; N]> {
        self.exchange(values)
    }
    #[cfg(all(test, feature = "prover"))]
    fn simulate_final(&mut self, _: &[E], _: E) {}
    #[cfg(all(test, feature = "prover"))]
    fn reconstruction(&mut self) -> Option<&mut super::masks::Reconstruction> {
        None
    }
    fn masks(&self) -> &[E] {
        &[]
    }
    #[cfg(feature = "prover")]
    fn packed(&self) -> &[u64] {
        &[]
    }
    #[cfg(feature = "prover")]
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
        let (v, tail) = self.0.split_first_chunk().ok_or(PcsError::ProofExhausted)?;
        self.0 = tail;
        #[cfg(feature = "witness")]
        return Ok(v.map(starkryoshka_leanpcs::witness::scalar));
        #[cfg(not(feature = "witness"))]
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
    fn send_public<const N: usize>(&mut self, values: [E; N]) -> Result<[E; N]> {
        let sent = self.io.public_exchange(values)?;
        for value in sent {
            self.sponge.observe(value);
        }
        Ok(sent)
    }
    pub(super) fn draw(&mut self, n: usize) -> Vec<E> {
        (0..n).map(|_| sample(&mut self.sponge)).collect()
    }

    fn masked<const N: usize>(&mut self, offset: usize, row: &[E]) -> Result<[E; N]> {
        let data = self.io.masks();
        let sent = self.send(from_fn(|i| {
            if data.is_empty() {
                E::ZERO
            } else {
                row[i] + data[offset + i]
            }
        }))?;
        #[cfg(all(test, feature = "prover"))]
        if let Some(rec) = self.io.reconstruction() {
            for i in 0..N {
                rec.data[offset + i] = row[i] + sent[i];
            }
        }
        Ok(sent)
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
        self.sumcheck_rows(
            claim,
            n,
            cubic,
            [&mut rows, &mut Vec::new()],
            #[cfg(feature = "prover")]
            None,
            |v, _| f(v),
        )
    }

    // Both buffers stay with the caller so the next χ layer can reuse them.
    // Only the first pass may assume the original bit or base-field layout.
    #[allow(
        clippy::too_many_lines,
        reason = "keep the masked round transcript and reconstruction in lockstep"
    )]
    fn sumcheck_rows<const N: usize>(
        &mut self,
        mut claim: E,
        n: usize,
        cubic: bool,
        [rows, scratch]: [&mut Vec<[E; N]>; 2],
        #[cfg(feature = "prover")] mut initial: Option<&mut dyn kernels::BitRounds<N>>,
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
            sample(&mut self.sponge)
        };
        check(
            self.ledger.finalizing || nonzero(rho),
            PcsError::ZeroChallenge,
        )?;
        for _ in 0..n {
            #[cfg(feature = "prover")]
            let first = point.is_empty();
            #[cfg(feature = "prover")]
            let mut sums = initial.as_deref_mut().map_or_else(
                || kernels::sums(rows, cubic, |v| evaluate(v, first)),
                |layer| layer.sums(&point),
            );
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
            // The indexed transcript sends coefficients in the same
            // zero-Boolean-sum basis as the masks. This is an invertible
            // triangular change of coordinates for a fixed running claim.
            let coefficients = self.ledger.indexed && !self.ledger.finalizing;
            if coefficients && proving {
                let [a, b, c] = sums;
                let slope = if cubic {
                    (c + b + claim) * inv
                } else {
                    E::ZERO
                };
                sums = [a, (b + a + t * claim) * inv + (t + E::ONE) * slope, slope];
            }
            let [a, b] = self.send([sums[0], sums[1]])?;
            // The recorded membership program allocates q before the third message.
            let q = if coefficients {
                b
            } else {
                (b + a + t * claim) * inv
            };
            let third = if cubic {
                self.send([sums[2]])?[0]
            } else {
                E::ZERO
            };
            let (slope, shift) = if coefficients {
                (third, E::ONE)
            } else {
                let slope = if cubic {
                    (third + b + claim) * inv
                } else {
                    E::ZERO
                };
                (slope, t)
            };
            let r = sample(&mut self.sponge);
            if proving {
                carry = mask(r);
                #[cfg(all(test, feature = "prover"))]
                if let Some(rec) = self.io.reconstruction() {
                    // Interpolate the zero-Boolean-sum difference between
                    // simulated and actual messages, including old carry.
                    let da = a + sums[0];
                    let db = b + sums[1];
                    let dc = if cubic {
                        (third + sums[2] + db) * inv
                    } else {
                        E::ZERO
                    };
                    let delta = if coefficients {
                        [da, db, third + sums[2]]
                    } else {
                        [da, (da + db) * inv + (t + E::ONE) * dc, dc]
                    };
                    let start = start + degree * point.len();
                    for (i, &d) in delta[..degree].iter().enumerate() {
                        rec.data[start + i] += d * rho.inv();
                    }
                    carry += delta[0] + (r * r + r) * (delta[1] + (r + E::ONE) * delta[2]);
                }
            }
            point.push(r);
            claim = a + r * claim + (r * r + r) * (q + (r + shift) * slope);
            #[cfg(feature = "prover")]
            {
                if initial.is_some() {
                    if point.len() == 6
                        && let Some(layer) = initial.take()
                    {
                        layer.finish(&point, rows);
                    }
                } else {
                    kernels::fold(rows, scratch, r, first);
                }
                // χ stores only five y rows until the last three folds.
                if rows.len() == 5 {
                    rows.resize(8, [E::ZERO; N]);
                }
            }
        }
        if !self.ledger.finalizing {
            self.ledger.record_mask(&point, rho, degree);
        }
        Ok((point, claim, rows.first().copied().unwrap_or([E::ZERO; N])))
    }
}
fn chi(w: &[E], v: &[E]) -> E {
    (0..5)
        .map(|i| w[i] * (v[i] + (E::ONE + v[shift(i, 1)]) * v[shift(i, 2)]))
        .sum()
}
// Transpose θ after undoing π and ρ. The next column contributes z+1.
#[cfg(feature = "prover")]
fn linear_rows(z: &[E], alpha: &[E; 25], states: &[[u64; 25]], batch: &[E]) -> Vec<[E; 50]> {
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
        let no_carry = x * (E::ONE + y);
        let mut next = vec![E::ZERO; 2 * n];
        for i in 0..n {
            next[2 * i] = same * corr[i];
            next[2 * i + 1] = no_carry * corr[i] + carry * corr[(i + 1) % n];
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
    #[allow(
        clippy::too_many_lines,
        reason = "keep prover and verifier in lockstep"
    )]
    fn rounds(&mut self, mut current: Claim, extra: usize) -> Result<Claim> {
        let mut rows = Vec::<[E; 10]>::new();
        let mut scratch = Vec::new();
        // After the first round the lane functional is the transpose
        // of the next linear layer, evaluated at each Boolean z.
        let mut alpha = [E::ZERO; 25];
        for r in (0..24).rev() {
            let n = current.point.len();
            let z = eq_kernel(&current.point[..6]);
            let weights = |p: &[E]| -> Result<[E; 25]> {
                if r == 23 {
                    let e = eq_eval(&current.point[..6], p)?;
                    Ok(from_fn(|i| current.lanes[i] * e))
                } else {
                    Ok(linear_weights(&current.point[..6], p, &alpha))
                }
            };
            let mut rc = E::ZERO;
            for k in 0..64 {
                if RC[r] >> k & 1 != 0 {
                    // Only lane zero carries iota. Its transpose needs
                    // the direct term and the two neighbouring columns.
                    if r == 23 {
                        rc += current.lanes[0] * z[k];
                    } else {
                        rc += alpha[0] * z[k];
                        for i in (0..25).step_by(5) {
                            rc += alpha[pi(i + 1)] * z[(k + ROT[i + 1] as usize) % 64];
                            rc += alpha[pi(i + 4)] * z[(k + ROT[i + 4] as usize + 1) % 64];
                        }
                    }
                }
            }
            #[cfg(feature = "prover")]
            let mut packed = (!self.io.intermediate(r).is_empty()).then(|| {
                let weights = if r == 23 {
                    z.iter()
                        .map(|&e| from_fn(|i| mul(current.lanes[i], e)))
                        .collect()
                } else {
                    linear_rows(&z, &alpha, &[], &[])
                        .iter()
                        .map(|row| from_fn(|i| row[25 + i]))
                        .collect()
                };
                kernels::PackedChi {
                    extra_rows: if r == 23 { extra } else { usize::MAX },
                    states: self.io.intermediate(r).to_vec(),
                    batch: kernels::kernel(&current.point[6..]),
                    planes: Vec::new(),
                    weights,
                }
            });
            let base = 10 * r;
            self.ledger.pending = current.delta;
            let (u, end, row) = self.sumcheck_rows(
                current.value + rc,
                n + 3,
                true,
                [&mut rows, &mut scratch],
                #[cfg(feature = "prover")]
                packed
                    .as_mut()
                    .map(|c| c as &mut dyn kernels::BitRounds<10>),
                #[cfg(feature = "prover")]
                kernels::chi,
                #[cfg(not(feature = "prover"))]
                |v, _| chi(&v[5..], v),
            )?;
            let b: [E; 5] = self.masked(base, &row)?;
            let y = eq_kernel(&u[n..]);
            let w = weights(&u[..6])?;
            let e = eq_eval(&current.point[6..], &u[6..n])?;
            let tail = if r == 23 && extra > 0 {
                // Low-to-high recurrence for the common prefix [0, extra).
                let (mut prefix, mut total) = (E::ZERO, E::ONE);
                for (i, (&a, &b)) in current.point[6..].iter().zip(&u[6..n]).enumerate() {
                    let left = (E::ONE + a) * (E::ONE + b);
                    prefix = if extra >> i & 1 == 0 {
                        left * prefix
                    } else {
                        left * total + a * b * prefix
                    };
                    total *= E::ONE + a + b;
                }
                if extra == 1 << (n - 6) { total } else { prefix }
            } else {
                e
            };
            let w: [E; 5] = if r == 23 && extra > 0 {
                from_fn(|i| {
                    (0..5)
                        .map(|j| {
                            let l = 5 * j + i;
                            y[j] * w[l] * if l < 4 { e } else { tail }
                        })
                        .sum::<E>()
                })
            } else {
                from_fn(|i| e * (0..5).map(|j| y[j] * w[5 * j + i]).sum::<E>())
            };
            let mut delta = Form::default();
            for (i, &a) in w.iter().enumerate() {
                let (j, k) = (shift(i, 1), shift(i, 2));
                delta.0.extend([
                    (base + i, a),
                    (base + k, a * (E::ONE + b[j])),
                    (base + j, a * b[k]),
                    (base + 5 + i, a),
                ]);
            }
            self.ledger.finish(end + chi(&w, &b), delta);
            let mix = powers::<5>(sample(&mut self.sponge));
            alpha = from_fn(|i| mix[i % 5] * y[i / 5]);
            current = Claim {
                point: u[..n].to_vec(),
                lanes: [E::ZERO; 32],
                value: dot(&mix, &b),
                delta: Form::block(base, &mix),
            };
        }
        self.input_layer(current, &alpha)
    }

    fn input_layer(&mut self, current: Claim, alpha: &[E; 25]) -> Result<Claim> {
        let u = current.point;
        #[cfg(feature = "prover")]
        let rows = if self.io.state(0).is_empty() {
            vec![]
        } else {
            linear_rows(
                &eq_kernel(&u[..6]),
                alpha,
                self.io.state(0),
                &eq_kernel(&u[6..]),
            )
        };
        #[cfg(not(feature = "prover"))]
        let rows = Vec::<[E; 50]>::new();
        self.ledger.pending = current.delta;
        let (mut point, end, row) =
            self.sumcheck(current.value, 6, false, rows, |v| dot(&v[..25], &v[25..]))?;
        let a: [E; 25] = self.masked(240, &row)?;
        let weights = linear_weights(&u[..6], &point, alpha);
        self.ledger
            .finish(end + dot(&weights, &a), Form::block(240, &weights));
        point.extend_from_slice(&u[6..]);
        let kernel = eq_kernel(&self.draw(5));
        let lanes = from_fn(|i| if i < 25 { kernel[i] } else { E::ZERO });
        Ok(Claim {
            point,
            lanes,
            value: dot(&lanes, &a),
            delta: Form::block(240, &lanes[..25]),
        })
    }
}

// Transpose the wiring into one linear form per instance. Each coefficient
// already includes the random batch weight of the constraint it came from.
// This keeps shifted digest reads and the bit broadcast out of the witness.
struct Wiring {
    #[cfg(feature = "prover")]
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
                #[cfg(feature = "witness")]
                let value = z
                    .iter()
                    .enumerate()
                    .map(|(k, &weight)| {
                        let bit = starkryoshka_leanpcs::K((word >> k) & 1);
                        weight * E::from(starkryoshka_leanpcs::witness::public(bit))
                    })
                    .sum::<E>();
                #[cfg(not(feature = "witness"))]
                let value = eval(word);
                target += batch[j] * mix[69 + i] * value;
            }
        }
        Self {
            #[cfg(feature = "prover")]
            linear,
            target,
            mix,
            batch,
            z,
        }
    }
    #[cfg(feature = "prover")]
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
        let wire = Wiring::new(s, &self.draw(n), sample(&mut self.sponge));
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
            None,
            #[cfg(feature = "prover")]
            |v, first| kernels::wiring(v, &wire.mix, first),
            #[cfg(not(feature = "prover"))]
            |v, _| wire.evaluate(v, &v[32..]),
        )?;
        let lanes: [E; 30] = self.masked(WIRE, &row)?;
        let z = eq_kernel(&point[..6]);
        let factor = dot(&wire.z, &z);
        // Contract the batch selectors before multiplying by the lane
        // coefficients. This is the transpose of Wiring::weights.
        let t = eq_kernel(&point[6..]);
        let last = usize::from(s.depth) + 1;
        let total = dot(&wire.batch, &t);
        let unused = dot(&wire.batch[last + 1..], &t[last + 1..]);
        let path = dot(&wire.batch[2..=last], &t[2..=last]);
        let previous: E = (2..=last)
            .map(|j| wire.batch[j] * t[if j == 2 { 0 } else { j - 1 }])
            .sum();
        let root = if last == 1 { 0 } else { last };
        let output = wire.batch[1] * t[1] + wire.batch[root] * t[root];
        let mix = &wire.mix;
        let mut weights = [E::ZERO; 33];
        for i in 0..4 {
            weights[i] = factor * ((total + path) * mix[32 + i] + path * mix[61 + i]);
            weights[4 + i] = factor * (unused * mix[36 + i] + (t[0] + t[1]) * mix[57 + i]);
            weights[26 + i] = factor * (previous * mix[61 + i] + output * mix[69 + i]);
        }
        weights[32] = total * factor;
        for i in 8..25 {
            weights[i] = weights[32] * mix[32 + i];
        }
        weights[25] =
            factor * ((total + path) * mix[65] + total * mix[66]) + total * mix[66] * z[0];
        self.ledger.finish(
            end + wire.evaluate(&lanes, &weights),
            Form::wire(&lanes, &weights, &wire.mix),
        );
        let mut mix = powers::<32>(sample(&mut self.sponge));
        mix[30..].fill(E::ZERO);
        Ok(Claim {
            point,
            lanes: mix,
            value: dot(&lanes, &mix),
            delta: Form::block(WIRE, &mix[..30]),
        })
    }
    fn combine(&mut self, claims: &[Claim; 3]) -> Result<(Vec<E>, [E; 64])> {
        let log = (claims[0].point.len() - 6).max(6);
        let stride = 1 << log;
        let packed = crate::packed_len(stride);
        let scales = powers::<3>(sample(&mut self.sponge));
        let total = claims.iter().zip(scales).map(|(c, x)| c.value * x).sum();
        let z = claims.each_ref().map(|c| eq_kernel(&c.point[..6]));
        #[cfg(not(feature = "prover"))]
        let rows = Vec::<[E; 6]>::new();
        #[cfg(feature = "prover")]
        let mut rows = Vec::<[E; 6]>::new();
        #[cfg(feature = "prover")]
        if !self.io.packed().is_empty() {
            // Contract z independently for each separable term. Only
            // three pairs of columns must survive the twelve folds.
            let batch = claims.each_ref().map(|c| kernels::kernel(&c.point[6..]));
            rows = self
                .io
                .packed()
                .par_iter()
                .enumerate()
                .map(|(k, &word)| {
                    let (j, l) = (k % stride, k / stride);
                    let mut row = [E::ZERO; 6];
                    let mut bits = word;
                    while bits != 0 {
                        let t = bits.trailing_zeros() as usize;
                        for i in 0..3 {
                            row[i] = xor(row[i], z[i][t]);
                        }
                        bits &= bits - 1;
                    }
                    for i in 0..3 {
                        if l < 32 && j < batch[i].len() {
                            row[i + 3] = mul(scales[i], mul(batch[i][j], claims[i].lanes[l]));
                        }
                    }
                    row
                })
                .collect();
        }
        for (c, x) in claims.iter().zip(scales) {
            self.ledger.pending.add(&c.delta, x);
        }
        let (p, end, _) = self.sumcheck(total, packed.ilog2() as usize, false, rows, |v| {
            dot(&v[..3], &v[3..])
        })?;
        // Only the parity-zero padding participates in admission. Evaluate
        // its kernel lazily on the verifier, with no challenge-indexed tables.
        let free = if stride >= 256 { 30 } else { 32 } * stride;
        let lo = eq_kernel(&p[..6]);
        // Keep all six lane bits together for the registered membership graph.
        // Splitting off its last coordinate interns a sum before the lane checks.
        let split = if !self.ledger.indexed && p.len() == 12 {
            12
        } else {
            // At nine variables eq_kernel switches to challenge-indexed
            // multiplication tables. Keep each recorded factor at most
            // eight variables so fixed columns are independent of the proof.
            11.max(p.len() - 8)
        };
        let hi = eq_kernel(&p[6..split]);
        let top = eq_kernel(&p[split..]);
        let at = |i: usize| (top[i >> split] * hi[(i >> 6) % hi.len()]) * lo[i & 63];
        // A full-rank subset certifies the entire span. Bound even the
        // rejecting path independently of the number of free positions.
        let limit = if self.ledger.indexed { 512 } else { packed };
        check(nonzero(p[0]), PcsError::ZeroChallenge)?;
        check(
            full_rank((free..packed).step_by(2).take(limit).map(at)),
            PcsError::MaskRank,
        )?;
        #[cfg(feature = "prover")]
        let eq: Vec<_> = if self.io.packed().is_empty() {
            Vec::new()
        } else {
            kernels::kernel(&p)
        };
        #[cfg(not(feature = "prover"))]
        let slices = [E::ZERO; 64];
        #[cfg(feature = "prover")]
        let mut slices = [E::ZERO; 64];
        #[cfg(feature = "prover")]
        for (&word, &w) in self.io.packed().iter().zip(&eq) {
            let mut bits = word;
            while bits != 0 {
                let t = bits.trailing_zeros() as usize;
                slices[t] = xor(slices[t], w);
                bits &= bits - 1;
            }
        }
        #[cfg(all(test, feature = "prover"))]
        if let Some(rec) = self.io.reconstruction() {
            rec.fit_slices(&eq);
        }
        let slices = self.send(slices)?;
        let lanes = eq_kernel(&p[log..]);
        let mut value = E::ZERO;
        for (i, c) in claims.iter().enumerate() {
            let b = c.point.len() - 6;
            let pad: E = p[b..log].iter().map(|&x| E::ONE + x).product();
            value += scales[i]
                * pad
                * eq_eval(&p[..b], &c.point[6..])?
                * dot(&lanes, &c.lanes)
                * dot(&z[i], &slices);
        }
        self.ledger.finish(end + value, Form::default());
        Ok((p, slices))
    }
}

pub(crate) use starkryoshka_leanvm_verifier::pcs::full_rank;

const DOMAIN_GKR_KECCAK: u64 = 0x4c45_414e_0000_0006;
pub(crate) fn reduce<H: HashSuite>(
    s: &Statement,
    root: H::Root,
    io: &mut impl Channel,
) -> Result<PcsClaim<H>> {
    check(s.depth <= 32, PcsError::InvalidCircuitShape)?;
    let n = batch_log(s.depth) + 6;
    let mut sponge = H::tagged(DOMAIN_GKR_KECCAK, (2 << 32) | H::LOG_INV_RATE as u64)?;
    #[cfg(feature = "witness")]
    if let Some(d) = H::Sponge::outer(root) {
        starkryoshka_leanpcs::witness::digest(d);
    }
    sponge.observe_root(root);
    sponge.observe(E::new(u64::from(s.depth), u64::from(s.mode.suffix()), 16));
    for x in words(s.root).into_iter().chain(words(s.nullifier)) {
        let x = starkryoshka_leanpcs::K(x);
        #[cfg(feature = "witness")]
        let x = starkryoshka_leanpcs::witness::public(x);
        sponge.observe(E::from(x));
    }
    shared::<H, _>(
        n,
        root,
        io,
        sponge,
        0,
        false,
        |game, _, _| game.wiring(s, n),
        &super::binding::triples(),
    )
}
pub(crate) mod circuit;
#[cfg(feature = "prover")]
pub(crate) use circuit::circuit_triples;
pub(crate) use circuit::reduce_blueprint;
#[allow(
    clippy::too_many_arguments,
    reason = "shared parameters for the two application transcripts"
)]
fn shared<H: HashSuite, C: Channel>(
    n: usize,
    root: H::Root,
    io: &mut C,
    sponge: H::Sponge,
    extra: usize,
    indexed: bool,
    wiring: impl FnOnce(&mut Game<'_, C, H::Sponge>, &Claim, &[E]) -> Result<Claim>,
    triples: &[[usize; 3]],
) -> Result<PcsClaim<H>> {
    let mut game = Game {
        io,
        sponge,
        ledger: Ledger {
            indexed,
            offset: FIRST_COEFF,
            first_rounds: n + 3,
            ..Ledger::default()
        },
    };

    let point = game.draw(n);
    let out_point = game.draw(if extra == 0 { 2 } else { 5 });
    let out = eq_kernel(&out_point);
    let mut lanes = [E::ZERO; 32];
    lanes[26..30].copy_from_slice(&out[..4]);
    #[cfg(not(feature = "prover"))]
    let digest = E::ZERO;
    #[cfg(feature = "prover")]
    let digest = if game.io.table().is_empty() {
        E::ZERO
    } else {
        // Contract the 64 bits before expanding the batch functional.
        // Only the prefix with full outputs contributes lanes 4..25.
        let bits = kernels::BitLookup::new(&point[..6]);
        let batch = kernels::kernel(&point[6..]);
        let states = game.io.state(24);
        game.io
            .table()
            .par_iter()
            .enumerate()
            .map(|(j, row)| {
                let mut v = E::ZERO;
                for i in 0..4 {
                    v = xor(v, mul(out[i], bits.eval(row[26 + i])));
                }
                if j < extra {
                    for (word, &w) in states[j][4..].iter().zip(&out[4..]) {
                        v = xor(v, mul(w, bits.eval(*word)));
                    }
                }
                mul(batch[j], v)
            })
            .reduce(|| E::ZERO, xor)
    };
    let [value] = game.masked(DIGEST, &[digest])?;
    let mut output = Claim {
        point: point.clone(),
        lanes,
        value,
        delta: Form::block(DIGEST, &[E::ONE]),
    };
    lanes.fill(E::ZERO);
    let width = if extra > 0 { 25 } else { 4 };
    lanes[..width].copy_from_slice(&out[..width]);
    if extra > 0 {
        output.lanes = lanes;
    }
    let input = game.rounds(
        Claim {
            point,
            lanes,
            value,
            delta: Form::block(DIGEST, &[E::ONE]),
        },
        extra,
    )?;
    let wiring = wiring(&mut game, &output, &out_point)?;
    if extra > 0 {
        output.lanes.fill(E::ZERO);
        output.value = E::ZERO;
        output.delta = Form::default();
    }
    let (point, value) = game.combine(&[output, input, wiring])?;
    // Large circuits keep the last product masks above the endpoint block.
    if n > 12 {
        game.ledger.offset = crate::binding::product_offset(n - 6);
    }
    game.products(triples)?;
    game.bind::<H>(root, &point, &value)
}

/// Experimental V2 single-commitment proof.
#[derive(Clone)]
pub struct Proof<H: HashSuite> {
    /// Combined commitment.
    pub root: H::Root,
    /// Extension field messages.
    pub stream: Vec<E>,
    /// One WHIR opening.
    pub opening: Vec<u8>,
}

/// Verify a membership proof.
///
/// # Errors
/// Rejects invalid depths, inconsistent equations and malformed proofs.
pub fn verify<H: HashSuite>(s: &Statement, proof: &Proof<H>) -> Result<()> {
    let mut reader = Reader(&proof.stream);
    let claim = reduce::<H>(s, proof.root, &mut reader)?;
    check(reader.0.is_empty(), PcsError::ProofNotConsumed)?;
    verify_opening(claim, &proof.opening)
}

fn verify_opening<H: HashSuite>(claim: PcsClaim<H>, opening: &[u8]) -> Result<()> {
    verify_pcs(&record_claim(claim), opening)
}

fn record_claim<H: HashSuite>(claim: PcsClaim<H>) -> PcsClaim<H> {
    #[cfg(feature = "witness")]
    let claim = PcsClaim::<H> {
        root: claim.root,
        point: claim
            .point
            .into_iter()
            .map(starkryoshka_leanpcs::witness::claim)
            .collect(),
        value: starkryoshka_leanpcs::witness::claim(claim.value),
    };
    claim
}
