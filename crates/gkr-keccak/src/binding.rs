//! Sparse linear forms in one E-valued table. The second half of the
//! commitment is an independent vector used only for the last sumcheck.
use super::{E, eq_kernel, shift};
use alloc::{vec, vec::Vec};
use starkryoshka_leanpcs::{Duplex, HashSuite, PcsClaim};

pub(crate) const SIZE: usize = 4096;
pub(super) const DIGEST: usize = 1800;
pub(super) const WIRE: usize = DIGEST + 1;
const SQUARE: usize = WIRE + 30;
const MUX: usize = SQUARE + 30;
const DUMMY: usize = MUX + 8;
pub(super) const FIRST_COEFF: usize = DUMMY + 3;

pub(crate) fn triples() -> Vec<[usize; 3]> {
    let mut triples = Vec::with_capacity(638);
    for r in 0..24 {
        let base = r * 75;
        for i in 0..25 {
            triples.push([base + shift(i, 1), base + shift(i, 2), base + 50 + i]);
        }
    }
    for i in 0..30 {
        triples.push([WIRE + i, WIRE + i, SQUARE + i]);
    }
    for i in 0..8 {
        triples.push([WIRE + 25, WIRE + i, MUX + i]);
    }
    triples
}
#[derive(Default, Clone)]
pub(super) struct Form(pub Vec<(usize, E)>);
impl Form {
    pub fn block(offset: usize, w: &[E]) -> Self {
        Self(
            w.iter()
                .enumerate()
                .map(|(i, &a)| (offset + i, a))
                .collect(),
        )
    }
    pub fn add(&mut self, f: &Self, scale: E) {
        self.0.extend(f.0.iter().map(|&(i, w)| (i, w * scale)));
    }
    pub fn eval(&self, data: &[E]) -> E {
        if data.is_empty() {
            return E::ZERO;
        }
        self.0.iter().map(|&(i, w)| data[i] * w).sum()
    }
    pub fn wire(v: &[E; 30], w: &[E; 33], mix: &[E]) -> Self {
        let mut f = Self::block(WIRE, &w[..30]);
        for (i, &a) in mix[..30].iter().enumerate() {
            f.0.push((SQUARE + i, a * w[32]));
            f.0.push((WIRE + i, a * w[32]));
        }
        for i in 0..4 {
            let a = mix[61 + i] * w[32];
            f.0.push((WIRE + 25, a * (v[i] + v[i + 4])));
            f.0.push((WIRE + i, a * v[25]));
            f.0.push((WIRE + i + 4, a * v[25]));
            f.0.push((MUX + i, a));
            f.0.push((MUX + 4 + i, a));
        }
        f
    }
}
#[derive(Default)]
pub(super) struct Ledger {
    pub offset: usize,
    pub pending: Form,
    pub equations: Vec<(Form, E)>,
    pub finalizing: bool,
}
impl Ledger {
    pub fn record_mask(&mut self, point: &[E], rho: E, degree: usize) {
        // Apply the suffix products once, after all coordinates are known.
        let form = &mut self.pending.0;
        let old = form.len();
        let mut suffix = E::ONE;
        for (i, &r) in point.iter().enumerate().rev() {
            let weight = rho * suffix;
            let offset = self.offset + i * degree;
            form.push((offset, weight));
            form.push((offset + 1, weight * (r * r + r)));
            if degree == 3 {
                form.push((offset + 2, weight * (r * r * r + r)));
            }
            suffix *= r;
        }
        for (_, a) in &mut form[..old] {
            *a *= suffix;
        }
        self.offset += point.len() * degree;
    }
    pub fn finish(&mut self, end: E, extra: Form) {
        self.pending.0.extend(extra.0);
        self.equations
            .push((core::mem::take(&mut self.pending), end));
    }
    pub fn batch(&self, beta: E) -> (Vec<E>, E) {
        let mut weights = vec![E::ZERO; SIZE];
        let mut target = E::ZERO;
        let mut power = E::ONE;
        for (form, value) in &self.equations {
            for &(i, a) in &form.0 {
                weights[i] += power * a;
            }
            target += power * *value;
            power *= beta;
        }
        (weights, target)
    }
}

use super::reduction::{Channel, Game, Result, check, dot};
impl<C: Channel, S: Duplex> Game<'_, C, S> {
    // A free row at index 1023 blinds all three terminal projections.
    // Its selector is zero throughout the Boolean constraint sum.
    pub fn products(&mut self) -> Result<()> {
        let indices = triples();
        let mut selector = eq_kernel(&self.draw(10));
        selector[indices.len()..].fill(E::ZERO);
        let mut rows = Vec::new();
        if !self.io.masks().is_empty() {
            let data = self.io.masks();
            rows.resize(1024, [E::ZERO; 4]);
            for (k, &[a, b, c]) in indices.iter().enumerate() {
                rows[k] = [data[a], data[b], data[c], selector[k]];
            }
            rows[1023][..3].copy_from_slice(&data[DUMMY..DUMMY + 3]);
        }
        let (p, end, row) =
            self.sumcheck(E::ZERO, 10, true, rows, |v| v[3] * (v[0] * v[1] + v[2]))?;
        let v = self.send([row[0], row[1], row[2]])?;
        let e = eq_kernel(&p);
        check(e[1023] != E::ZERO)?;
        self.ledger.finish(
            end + dot(&selector, &e) * (v[0] * v[1] + v[2]),
            Form::default(),
        );
        for i in 0..3 {
            let mut form = Form(vec![(DUMMY + i, e[1023])]);
            for (k, ids) in indices.iter().enumerate() {
                form.0.push((ids[i], e[k]));
            }
            self.ledger.equations.push((form, v[i]));
        }
        Ok(())
    }

    pub fn bind<H: HashSuite>(&mut self, root: H::Root) -> Result<PcsClaim<H>> {
        let (weights, target) = self.ledger.batch(self.sponge.sample());
        check(weights.iter().any(|&x| x != E::ZERO))?;
        let data = self.io.masks();
        let blind = if data.is_empty() {
            E::ZERO
        } else {
            dot(&weights, &data[SIZE..])
        };
        let [sum] = self.send([blind])?;
        let gamma = self.sponge.sample();
        check(gamma != E::ZERO && gamma != E::ONE)?;
        let rows = self.io.folded_rows(&weights, target + gamma * sum, gamma);
        self.ledger.finalizing = true;
        let (p, end, row) =
            self.sumcheck(target + gamma * sum, 12, false, rows, |v| v[0] * v[1])?;
        let [value] = self.send([row[0]])?;
        check(end == value * dot(&weights, &eq_kernel(&p)))?;
        // Four little-endian slots per E element, with weights 1,Y,Y²,Y³.
        let y = E::new(0, 1, 0);
        let y2 = y * y;
        let scale = (E::ONE + gamma).inv();
        let mut point = vec![y * (E::ONE + y).inv(), y2 * (E::ONE + y2).inv()];
        point.extend(p);
        point.push(gamma * scale);
        point.insert(10, E::ONE);
        point.insert(11, E::ZERO);
        Ok(PcsClaim {
            root,
            point,
            value: value * scale * ((E::ONE + y) * (E::ONE + y2)).inv(),
        })
    }
}
