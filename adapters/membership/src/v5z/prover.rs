//! Safe scalar implementation of leanEthereum/leanPCS 67e63be3, quotient/v5z.
//! Interpolate over the two halves of β_m + span(β_0,…,β_{m-1}).
use super::{
    Proof, VerifyingKey,
    circuit::{HalfCircuit, gamma1, pins, pole_condition_holds, rows_vanishing},
    claims,
    layout::{self, Layout},
    transcript::AppSuite,
    verifier::y3,
};
use crate::{
    E, Error, K,
    circuit::{self, Circuit, anchor_values, gate_k},
    domain::{chain, evaluate, point, transform},
    half::{cell_at, label},
    statement::{Secret, Statement},
};
use rand_chacha::rand_core::RngCore;
use starkryoshka_leanpcs::{
    Duplex, element_bytes,
    prover::{commit, open},
};
use tiny_keccak::{Hasher, Keccak};

pub struct Index<H: AppSuite> {
    circuit: Circuit,
    half: HalfCircuit,
    wiring: Vec<K>,
    vk: VerifyingKey<H>,
}

fn on_coset<T: crate::domain::Module>(coeffs: &[T], at: K) -> Vec<T> {
    let mut out = coeffs.to_vec();
    transform(&mut out, at, true);
    out
}
fn labels(half: &HalfCircuit, i: usize) -> [K; 2] {
    [0, 1].map(|col| label(half.sigma[cell_at(i ^ col, col)] as usize, half.cells()))
}

fn denominators(alpha: E, y: K, gamma: K, [u, v]: [K; 2]) -> [E; 2] {
    [
        (alpha + E::from(y)) * (alpha + E::from(u)),
        (alpha + E::from(y + gamma)) * (alpha + E::from(v)),
    ]
}

fn raw(data: &[K]) -> Vec<u64> {
    data.iter().map(|w| w.limb()).collect()
}

impl<H: AppSuite> Index<H> {
    pub fn new(log_rows: usize, depth: usize) -> Result<Self, Error> {
        Self::build(circuit::membership(log_rows, depth)?, depth)
    }
    pub fn verifying_key(&self) -> VerifyingKey<H> {
        self.vk
    }

    pub(super) fn build(circuit: Circuit, depth: usize) -> Result<Self, Error> {
        let log_rows = circuit.log_rows;
        let half = HalfCircuit::of(&circuit);
        if !pole_condition_holds(&half.sigma) {
            return Err(Error::Wiring);
        }
        let n = half.cells() / 2;
        let mut wiring = vec![K::ZERO; 2 * n];
        for i in 0..n {
            [wiring[i], wiring[i + n]] = labels(&half, i);
        }
        for col in wiring.chunks_exact_mut(n) {
            transform(col, K::ZERO, false);
        }
        // The denominator has degree ≤2 over K. Evaluating at the cubic
        // generator detects the identically zero polynomial exactly.
        let mut d = vec![E::ZERO; 2 * n];
        let at = point(2 * n);
        for k in 0..2 {
            let offset = at + point(k * n);
            let u = on_coset(&wiring[..n], offset);
            let v = on_coset(&wiring[n..], offset);
            for i in 0..n {
                let [du, dv] = denominators(E::new(0, 1, 0), offset + point(i), gamma1(n), [u[i], v[i]]);
                d[k * n + i] = du * dv;
            }
        }
        transform(&mut d, at, false);
        if d[n] == E::from(wiring[n - 1] * wiring[2 * n - 1]) {
            return Err(Error::Wiring);
        }
        drop(d);
        let root = commit::<H>(raw(&wiring))?.root();
        Ok(Self {
            circuit,
            half,
            wiring,
            vk: VerifyingKey { log_rows, depth, root },
        })
    }
}

fn keccak(parts: &[&[u8]]) -> [u8; 32] {
    let mut h = Keccak::v256();
    for p in parts {
        h.update(p);
    }
    let mut out = [0; 32];
    h.finalize(&mut out);
    out
}

fn derive(seed: &[u8; 32], label: &[u8], cells: &[K]) -> [u8; 32] {
    let mut runs = Vec::new();
    for chunk in cells.chunks(4096) {
        let bytes: Vec<_> = chunk.iter().flat_map(|w| w.to_bytes()).collect();
        runs.extend(keccak(&[&bytes]));
    }
    let digest = keccak(&[b"pcs-quotient-kdf-v3-cells", &(cells.len() as u64).to_le_bytes(), &runs]);
    keccak(&[b"membership-v5z-kdf-key", seed, label, &digest])
}

fn pad(cells: &mut [K], used: usize, key: &[u8; 32]) {
    let mut rng = layout::stream(key, layout::STREAM_PADDING);
    for row in cells[4 * used..].as_chunks_mut::<4>().0 {
        let [x, y, c] = std::array::from_fn(|_| K(rng.next_u64()));
        *row = [x, y, c, gate_k(x, y, c)];
    }
}

fn columns(cells: &[K]) -> Vec<K> {
    let n = cells.len() / 2;
    let mut w: Vec<_> = (0..2 * n).map(|j| cells[cell_at(j % n, j / n)]).collect();
    for col in w.chunks_exact_mut(n) {
        transform(col, K::ZERO, false);
    }
    w
}

fn revealed(w: &[K], wiring: &[K], s: E) -> [E; 5] {
    let n = w.len() / 2;
    let digits = chain(s, n.ilog2() as usize);
    let pair = |f: &[K]| {
        let a = evaluate(f, 0, 2, &digits[1..]);
        let b = evaluate(f, 1, 2, &digits[1..]);
        [a + s * b, a + (s + E::ONE) * b]
    };
    let [x, v] = pair(&w[..n]);
    let [y, c] = pair(&w[n..]);
    [
        x,
        c,
        v + y,
        evaluate(&wiring[..n], 0, 1, &digits),
        evaluate(&wiring[n..], 0, 1, &digits),
    ]
}

// Evaluate h on T'. With absorb=true, include gate and pin errors too,
// so the test prover satisfies the local identity even on erroneous rows.
fn h_coefficients(half: &HalfCircuit, cells: &[K], alpha: E, errors: Option<&Statement>) -> Result<Vec<E>, Error> {
    let n = cells.len() / 2;
    let gamma = gamma1(n);
    let mut h = vec![E::ZERO; n];
    let gate_weight = rows_vanishing(n.ilog2() as usize)[0];
    let mut factors = Vec::new();
    for (chunk, out) in h.chunks_mut(4096).enumerate() {
        factors.clear();
        let mut product = E::ONE;
        for (j, value) in out.iter_mut().enumerate() {
            let i = chunk * 4096 + j;
            let y = point(i);
            let [u, v] = labels(half, i);
            let [du, dv] = denominators(alpha, y, gamma, [u, v]);
            let x = cells[cell_at(i, 0)];
            let c = cells[cell_at(i ^ 1, 1)];
            let mut numerator = dv * (x * (y + u)) + du * (c * (y + gamma + v));
            if let Some(public) = errors {
                if i % 2 == 0 {
                    let gate = gate_k(x, cells[2 * i + 1], c) + cells[2 * i + 3];
                    numerator += y3() * (gate_weight * gate);
                } else if i / 2 < circuit::PUBLIC_ROWS {
                    let pin = x + anchor_values(&public.words())[i / 2];
                    numerator += y3() * dv * (pin * pins().1[i / 2]);
                }
            }
            *value = numerator * product;
            factors.push(du * dv);
            product *= du * dv;
        }
        if product == E::ZERO {
            return Err(Error::Degenerate);
        }
        let mut inverse = product.inv();
        for (x, &d) in out.iter_mut().zip(&factors).rev() {
            *x *= inverse;
            inverse *= d;
        }
    }
    transform(&mut h, K::ZERO, false);
    Ok(h)
}

// Return (X+v)/Z_P at an off-domain point, using a single base inversion.
fn pinned(y: K, x: K, anchors: &[K; 8]) -> K {
    let (points, lambda) = pins();
    let mut num = K::ZERO;
    let mut den = K::ONE;
    for k in 0..8 {
        num = num * (y + points[k]) + den * anchors[k] * lambda[k];
        den = den * (y + points[k]);
    }
    (num + x) * den.inv()
}

fn quotient(w: &[K], wiring: &[K], h: &[E], alpha: E, public: &Statement) -> Result<(Vec<E>, Vec<E>, E), Error> {
    let n = h.len();
    let bits = n.ilog2() as usize;
    let gamma = gamma1(n);
    let offset = point(2 * n);
    let tau = rows_vanishing(bits);
    let anchors = anchor_values(&public.words());
    let mut q = vec![E::ZERO; 2 * n];
    let mut d = vec![E::ZERO; 2 * n];
    for k in 0..2 {
        let at = offset + point(k * n);
        let digits = chain(at, bits + 1);
        let z_inv = digits[bits].inv();
        let zr = digits.iter().zip(&tau).fold(K::ZERO, |a, (&b, &c)| a + b * c);
        let [u, v, su, sv] = [&w[..n], &w[n..], &wiring[..n], &wiring[n..]].map(|f| on_coset(f, at));
        let hv = on_coset(h, at);
        for i in 0..n {
            let j = n * k + i;
            let y = at + point(i);
            let [du, dv] = denominators(alpha, y, gamma, [su[i], sv[i]]);
            d[j] = du * dv;
            let (x, c) = (u[i], v[i ^ 1]);
            let gate = gate_k(x, v[i], c) + u[i ^ 1];
            let zr_next = if i % 2 == 0 { zr + tau[0] } else { zr };
            let copy = hv[i] * d[j] + dv * (x * (y + su[i])) + du * (c * (y + gamma + sv[i]));
            q[j] = (copy + y3() * (zr_next * gate)) * z_inv + y3() * dv * pinned(y, x, &anchors);
        }
    }
    transform(&mut q, offset, false);
    transform(&mut d, offset, false);
    // The 2n coefficient aliases into 0 on this coset. Correct it
    // before dividing the high digit by y in the Cantor novel basis.
    let top = wiring[n - 1] * wiring[2 * n - 1];
    let denominator = d[n] + E::from(top);
    if denominator == E::ZERO {
        return Err(Error::Degenerate);
    }
    let b = q[n] * denominator.inv();
    for (x, y) in q.iter_mut().zip(d) {
        *x += b * y;
    }
    let overflow = b * top;
    q[0] += overflow;
    let mut a1 = vec![E::ZERO; n];
    for j in (1..n).rev() {
        a1[j - 1] = q[n + j] + a1[j + j.isolate_lowest_one() - 1];
    }
    for x in &mut a1 {
        *x += overflow;
    }
    q.truncate(n);
    Ok((q, a1, b))
}

fn times_y(h: &[E]) -> Vec<E> {
    let mut p = vec![E::ZERO; h.len()];
    for j in 1..h.len() {
        p[j] = h[j - 1] + h[j + j.isolate_lowest_one() - 1];
    }
    p
}

/// Prove with fresh entropy. The deterministic interface is available only
/// inside this crate's test build.
pub fn prove<H: AppSuite>(index: &Index<H>, public: &Statement, secret: &Secret) -> Result<Proof, Error> {
    if secret.siblings.len() != index.vk.depth || secret.statement_for(public.piop) != *public {
        return Err(Error::Witness);
    }
    let cells = index.circuit.cells(&circuit::membership_inputs(secret));
    let mut seed = [0; 32];
    getrandom::fill(&mut seed).map_err(|_| Error::Entropy)?;
    prove_cells(index, public, cells, &seed)
}
#[cfg(test)]
pub(super) fn prove_with_seed_insecure<H: AppSuite>(
    index: &Index<H>,
    public: &Statement,
    inputs: &[bool],
    seed: &[u8; 32],
) -> Result<Proof, Error> {
    prove_cells(index, public, index.circuit.cells(inputs), seed)
}

fn prove_cells<H: AppSuite>(
    index: &Index<H>,
    public: &Statement,
    mut cells: Vec<K>,
    seed: &[u8; 32],
) -> Result<Proof, Error> {
    let vk = index.vk;
    let key = derive(seed, &H::label(vk.root, public), &cells);
    pad(&mut cells, index.half.used_rows, &key);
    let w = columns(&cells);
    let witness = commit::<H>(layout::masked_witness(&w, &key, Layout::Pruned))?;
    let mut stream = H::Sponge::encode(witness.root()).as_ref().to_vec();
    let mut state = H::start(vk.root, public, public.words().map(E::from));
    let alpha = H::root(&mut state, witness.root());
    let h = h_coefficients(&index.half, &cells, alpha, None)?;
    drop(cells);
    if h[h.len() - 1] != E::ZERO {
        return Err(Error::Witness);
    }
    let (a0, a1, b) = quotient(&w, &index.wiring, &h, alpha, public)?;
    let t = layout::table([&a0, &a1, &times_y(&h)], b, &key, Layout::Pruned);
    drop((a0, a1, h));
    let table = commit::<H>(t)?;
    stream.extend(H::Sponge::encode(table.root()).as_ref());
    let s = H::root(&mut state, table.root());
    stream.extend(revealed(&w, &index.wiring, s).into_iter().flat_map(element_bytes));
    drop(w);
    let [wc, ic, tc] = claims(&vk, public, &stream)?;
    let openings = [
        open(witness, &wc.point, wc.value)?,
        open(commit::<H>(raw(&index.wiring))?, &ic.point, ic.value)?,
        open(table, &tc.point, tc.value)?,
    ];
    Ok(Proof { stream, openings })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::v5z::{
        tests::{Coins, small},
        verifier,
    };
    use starkryoshka_leanpcs::{Poseidon2Rate4, multilinear_eval};

    fn evaluate_table(words: Vec<u64>, at: &[E]) -> Result<E, Error> {
        Ok(multilinear_eval(&words.into_iter().map(K).collect::<Vec<_>>(), at)?)
    }

    // Check the reduction independently of WHIR. Both layouts must yield
    // the same three evaluations even as the number of in-lane bits changes.
    #[test]
    fn full_and_pruned_claims_agree() -> Result<(), Error> {
        for log in 14..=17 {
            let (index, public) = small::<Poseidon2Rate4>(log)?;
            let mut cells = index.circuit.cells(&circuit::input_bits(&public.msg));
            let key = [7; 32];
            pad(&mut cells, index.half.used_rows, &key);
            let w = columns(&cells);
            let alpha = E::new(5, 4, 19);
            let s = E::new(11, 8, 9);
            let h = h_coefficients(&index.half, &cells, alpha, None)?;
            let (a0, a1, b) = quotient(&w, &index.wiring, &h, alpha, &public)?;
            let p = times_y(&h);
            let mut coins = Coins {
                public,
                alpha,
                s,
                t: E::new(4, 3, 6),
                values: revealed(&w, &index.wiring, s),
                cursor: 0,
            };
            let r = verifier::reduce(&mut coins, log)?;
            assert_eq!(multilinear_eval(&index.wiring, &r.wiring.0)?, r.wiring.1);
            for layout in [Layout::Full, Layout::Pruned] {
                let witness = layout::masked_witness(&w, &key, layout);
                assert_eq!(evaluate_table(witness, &r.witness.0)?, r.witness.1);
                let t = layout::table([&a0, &a1, &p], b, &key, layout);
                assert_eq!(evaluate_table(t, &r.copy.0)?, r.copy.1);
            }
        }
        Ok(())
    }

    #[test]
    fn absorbed_errors_fail_the_copy_claim() -> Result<(), Error> {
        let (index, public) = small::<Poseidon2Rate4>(14)?;
        let input = circuit::input_bits(&public.msg);
        let base = index.circuit.cells(&input);
        let alpha = E::new(3, 4, 19);
        let s = E::new(7, 8, 9);
        for fault in ["none", "gate", "pin", "copy", "padding"] {
            let mut public = public;
            let mut cells = base.clone();
            let used = index.half.used_rows;
            pad(&mut cells, used, &[42; 32]);
            match fault {
                // A free input has all four cells on one cycle. Keep the
                // copies consistent while violating its bit equation.
                "gate" => cells[32..36].fill(K(7)),
                "pin" => public.msg[0] ^= 1,
                // Change X on a packing row with C=0. The gate still holds.
                "copy" => {
                    let (start, count) = index.circuit.packing;
                    let row = (start..start + count)
                        .find(|&r| cells[4 * r + 2] == K::ZERO)
                        .ok_or(Error::Witness)?;
                    cells[4 * row] = K(14);
                }
                "padding" => cells[4 * used + 3] = cells[4 * used + 3] + K::ONE,
                _ => {}
            }
            let w = columns(&cells);
            let h = h_coefficients(&index.half, &cells, alpha, Some(&public))?;
            assert_eq!(h[h.len() - 1] == E::ZERO, fault == "none", "{fault}");
            let (a0, a1, b) = quotient(&w, &index.wiring, &h, alpha, &public)?;
            let mut coins = Coins {
                public,
                alpha,
                s,
                t: E::new(4, 3, 6),
                values: revealed(&w, &index.wiring, s),
                cursor: 0,
            };
            let r = verifier::reduce(&mut coins, 14)?;
            let key = [2; 32];
            let witness = layout::masked_witness(&w, &key, Layout::Pruned);
            assert_eq!(evaluate_table(witness, &r.witness.0)?, r.witness.1);
            assert_eq!(multilinear_eval(&index.wiring, &r.wiring.0)?, r.wiring.1);
            let p = times_y(&h);
            for spill in [E::ZERO, h[h.len() - 1]] {
                let t = layout::table([&a0, &a1, &p], b + spill, &key, Layout::Pruned);
                assert_eq!(evaluate_table(t, &r.copy.0)? == r.copy.1, fault == "none", "{fault}");
            }
        }
        Ok(())
    }

    fn rank(mut matrix: Vec<[K; 9]>) -> usize {
        let mut rank = 0;
        for col in 0..9 {
            let Some(pivot) = (rank..matrix.len()).find(|&i| matrix[i][col] != K::ZERO) else {
                continue;
            };
            matrix.swap(rank, pivot);
            let row = matrix[rank];
            let inv = row[col].inv();
            for other in &mut matrix[rank + 1..] {
                let scale = other[col] * inv;
                for (v, x) in other.iter_mut().zip(row) {
                    *v = *v + scale * x;
                }
            }
            rank += 1;
        }
        rank
    }

    #[test]
    fn revealed_values_are_uniform_by_the_padding_rows() {
        let s = E::new(5, 31, 123);
        for log in 14..=22 {
            let n = 1 << log;
            // Only the last sixteen rows enter the rank calculation. Keep
            // the full transform cross-check for the smaller domains.
            let start = if log <= 17 { 0 } else { n - 16 };
            let mut cells = vec![K::ZERO; 4 * (n - start)];
            pad(&mut cells, n - start - 16, &[7; 32]);
            let z = chain(s, log + 2)[log + 1];
            let mut matrix = Vec::new();
            for r in n - 16..n {
                // Z' has derivative one. The two evaluation weights
                // are therefore Z'(s)/(s+point(2r+j)).
                let [a, b] = [0, 1].map(|j| z * (s + E::from(point(2 * r + j))).inv());
                let factor = K::ONE + cells[4 * (r - start)];
                let delta = [b * factor, a, a * factor + b];
                matrix.push(std::array::from_fn(|i| K(delta[i / 3].limbs()[i % 3])));
                if start == 0 && r == n - 1 {
                    let observe = |c: &[K]| revealed(&columns(c), &vec![K::ZERO; 4 * n], s);
                    let before = observe(&cells);
                    cells[4 * r + 2] = cells[4 * r + 2] + K::ONE;
                    cells[4 * r + 3] = cells[4 * r + 3] + factor;
                    let after = observe(&cells);
                    assert_eq!(delta, std::array::from_fn(|i| before[i] + after[i]));
                }
            }
            assert_eq!(rank(matrix), 9);
        }
    }
}
