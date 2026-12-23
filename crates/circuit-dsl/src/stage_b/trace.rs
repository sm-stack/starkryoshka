//! Assign the table from a compact Stage A proof by replaying its verifier.
#![allow(
    clippy::many_single_char_names,
    clippy::needless_range_loop,
    reason = "protocol notation indexes lanes and coordinates"
)]
use super::{
    Invalid, Publics,
    air::{self, external, full, internal, partial_key, sbox},
    claims::Statement,
    layout::{
        A, ACC, B, B0, B1, CARRY, COLS, DIGITS, F1, F2, F3, F4, F5, F6, F7, FA, FB, INV, LEAF_CAP,
        NDIGITS, NODE, OUT, PARTIAL, POW, REM, S_IN, SIZE, Shape, TA, TB, TERM, VALUE, WIDTH, X,
        X4, X16, XQ, Y, slot,
    },
};
use starkryoshka_field::{Ef, Fp};
use starkryoshka_merkle::quaternary;
use starkryoshka_transcript::poseidon2::{Digest, Poseidon2, decode};
use std::collections::BTreeMap;

type Result<T> = core::result::Result<T, Invalid>;

/// Assigned table and the public Stage A values.
pub struct Witness {
    /// Committed table, slot `row + 2048 col`.
    pub table: Vec<Fp>,
    /// Published challenges.
    pub publics: Publics,
}

struct Reader<'a>(&'a [u8]);
impl Reader<'_> {
    fn take<const N: usize>(&mut self) -> Result<[u8; N]> {
        let (w, tail) = self.0.split_first_chunk::<N>().ok_or(Invalid)?;
        self.0 = tail;
        Ok(*w)
    }
    fn base(&mut self) -> Result<Fp> {
        Fp::from_be_bytes(&self.take()?).ok_or(Invalid)
    }
    fn ef(&mut self) -> Result<Ef> {
        Ef::from_be_bytes(&self.take()?).ok_or(Invalid)
    }
    fn efs(&mut self, n: usize) -> Result<Vec<Ef>> {
        (0..n).map(|_| self.ef()).collect()
    }
    fn digest(&mut self) -> Result<Digest> {
        decode(&self.take()?).ok_or(Invalid)
    }
}

struct Duplex {
    state: [Fp; 16],
    cursor: usize,
    inputs: Vec<[Fp; 16]>,
}
impl Duplex {
    fn block(&mut self, lanes: &[Fp]) {
        let mut chunks = lanes.chunks(12);
        loop {
            let chunk = chunks.next().unwrap_or(&[]);
            self.state[..12].fill(Fp::ZERO);
            self.state[..chunk.len()].copy_from_slice(chunk);
            self.inputs.push(self.state);
            Poseidon2::permute(&mut self.state);
            self.cursor = 0;
            if chunks.len() == 0 {
                return;
            }
        }
    }
    fn fields(&mut self, values: &[Ef]) {
        let lanes: Vec<Fp> = values.iter().flat_map(|x| x.0).collect();
        self.block(&lanes);
    }
    fn draw(&mut self) -> Ef {
        if self.cursor == 4 {
            self.block(&[]);
        }
        let i = 3 * self.cursor;
        self.cursor += 1;
        Ef([self.state[i], self.state[i + 1], self.state[i + 2]])
    }
    fn reset(&mut self) {
        self.cursor = 4;
    }
}

// One query: its index, opened leaf lanes, chain inputs and coset point.
struct Query {
    index: u64,
    lane: Fp,
    lanes: Vec<Fp>,
    perms: Vec<[Fp; 16]>,
    x: Fp,
    value: Ef,
}

struct Round {
    work: Fp,
    queries: Vec<Query>,
}

#[expect(clippy::too_many_lines, reason = "one opening of a fixed round")]
fn round(
    r: &mut Reader,
    t: &mut Duplex,
    shape: &Shape,
    i: usize,
    root: Digest,
    coins: &[Ef],
    work: usize,
) -> Result<(Round, Vec<Ef>)> {
    let h = 2 * shape.levels;
    let nonce = u64::from_be_bytes(r.take()?);
    if nonce >= starkryoshka_field::MODULUS {
        return Err(Invalid);
    }
    t.block(&[Fp::from_u64(nonce)]);
    let lane = t.draw().0[0];
    if usize::try_from(lane.as_u64().trailing_zeros()).unwrap_or(0) < work {
        return Err(Invalid);
    }
    let mut draws = Vec::new();
    for _ in 0..shape.q[i] {
        let x = t.draw().0[0];
        if x == Fp::MINUS_ONE {
            return Err(Invalid);
        }
        draws.push((x.as_u64() & ((1 << h) - 1), x));
    }
    let mut sorted: Vec<u64> = draws.iter().map(|d| d.0).collect();
    sorted.sort_unstable();
    sorted.dedup();
    let width = WIDTH[i];
    let mut payloads = BTreeMap::new();
    let mut queue = Vec::new();
    for &index in &sorted {
        let lanes: Vec<Fp> = if i == 0 {
            (0..width).map(|_| r.base()).collect::<Result<_>>()?
        } else {
            r.efs(width)?.iter().flat_map(|x| x.0).collect()
        };
        let digest = if i == 0 {
            quaternary::leaf(index, &lanes)
        } else {
            let v: Vec<Ef> = lanes.chunks(3).map(|c| Ef([c[0], c[1], c[2]])).collect();
            quaternary::leaf(index, &v)
        }
        .map_err(|_| Invalid)?;
        payloads.insert(index, lanes);
        queue.push((index, digest));
    }
    let mut groups: Vec<BTreeMap<u64, [Digest; 4]>> = vec![BTreeMap::new(); shape.levels];
    for level in &mut groups {
        let mut next = Vec::new();
        let mut read = 0;
        while read < queue.len() {
            let parent = queue[read].0 / 4;
            let mut children = [Digest::default(); 4];
            for (j, c) in (4 * parent..).zip(&mut children) {
                if read < queue.len() && queue[read].0 == j {
                    *c = queue[read].1;
                    read += 1;
                } else {
                    *c = r.digest()?;
                }
            }
            level.insert(parent, children);
            next.push((parent, quaternary::node(children)));
        }
        queue = next;
    }
    if queue.len() != 1 || queue[0].1 != root {
        return Err(Invalid);
    }
    let omega = shape.omega(i);
    let mut queries = Vec::new();
    for &(index, lane) in &draws {
        let lanes = payloads.get(&index).ok_or(Invalid)?.clone();
        let mut perms = Vec::new();
        let mut cap = LEAF_CAP;
        for block in lanes.chunks(12) {
            let mut s = [Fp::ZERO; 16];
            s[..block.len()].copy_from_slice(block);
            s[12..].copy_from_slice(&cap);
            perms.push(s);
            let mut o = s;
            Poseidon2::permute(&mut o);
            cap = [o[12], o[13], o[14], o[15]];
        }
        for (level, g) in groups.iter().enumerate() {
            let children = g.get(&(index >> (2 * level + 2))).ok_or(Invalid)?;
            let mut s: [Fp; 16] = core::array::from_fn(|k| children[k / 4][k % 4]);
            s[15] += NODE;
            perms.push(s);
        }
        let x = Fp::COSET_SHIFT * omega.pow(index);
        let inverse = x.inv().ok_or(Invalid)?;
        let mut xs = [Ef::from_base(inverse); 5];
        for k in 1..5 {
            xs[k] = xs[k - 1].square();
        }
        let mut leaf: Vec<Ef> = if i == 0 {
            lanes.iter().map(|&v| Ef::from_base(v)).collect()
        } else {
            lanes.chunks(3).map(|c| Ef([c[0], c[1], c[2]])).collect()
        };
        let value = air::fold(&mut leaf, &xs, coins);
        queries.push(Query {
            index,
            lane,
            lanes,
            perms,
            x,
            value,
        });
    }
    let answers = queries.iter().map(|q| q.value).collect();
    Ok((
        Round {
            work: lane,
            queries,
        },
        answers,
    ))
}

struct Table(Vec<Fp>);
impl Table {
    fn set(&mut self, row: usize, col: usize, v: Fp) {
        self.0[slot(row, col)] = v;
    }
    fn set_ef(&mut self, row: usize, col: usize, v: Ef) {
        for (k, x) in v.0.into_iter().enumerate() {
            self.set(row, col + k, x);
        }
    }
    // All rounds of one permutation. Returns the output.
    fn perm(&mut self, p: usize, input: [Fp; 16]) -> Result<[Fp; 16]> {
        let row = 3 * p;
        let base = |v: &[Ef]| -> [Fp; 16] { core::array::from_fn(|l| v[l].0[0]) };
        let mut s0 = input.map(Ef::from_base);
        external(&mut s0);
        let f1 = full(&s0, 0);
        let f2 = full(&f1, 1);
        let f3 = full(&f2, 2);
        let f4 = full(&f3, 3);
        let mut z = f4;
        let mut partials = [Fp::ZERO; 22];
        for (j, dst) in partials.iter_mut().enumerate() {
            let y = sbox(z[0] + partial_key(j));
            *dst = y.0[0];
            z[0] = y;
            internal(&mut z);
        }
        let f5 = full(&z, 4);
        let f6 = full(&f5, 5);
        let f7 = full(&f6, 6);
        let out = full(&f7, 7);
        let rows: [&[(usize, [Fp; 16])]; 3] = [
            &[
                (S_IN, input),
                (F1, base(&f1)),
                (F2, base(&f2)),
                (F3, base(&f3)),
            ],
            &[(F4, base(&f4)), (F5, base(&f5))],
            &[(F6, base(&f6)), (F7, base(&f7)), (OUT, base(&out))],
        ];
        for (k, cells) in rows.iter().enumerate() {
            for &(col, v) in *cells {
                for (l, &x) in v.iter().enumerate() {
                    self.set(row + k, col + l, x);
                }
            }
        }
        for (j, &v) in partials.iter().enumerate() {
            self.set(row + 1, PARTIAL + j, v);
        }
        for l in 0..4 {
            self.set(row + 1, CARRY + l, input[l]);
            self.set(row + 2, CARRY + l, input[l]);
        }
        let mut check = input;
        Poseidon2::permute(&mut check);
        let out = base(&out);
        if out != check {
            return Err(Invalid);
        }
        Ok(out)
    }
}

/// Replay a compact Stage A proof and assign the full table.
/// # Errors
/// Rejects malformed proofs, failed paths, rejected draws and layout overflow.
#[expect(clippy::too_many_lines, reason = "follows the Stage A wire order")]
pub fn build(shape: &Shape, st: &Statement, proof: &[u8]) -> Result<Witness> {
    let s = shape;
    let mut r = Reader(proof);
    let mut p = Publics::default();
    let mut t = Duplex {
        state: [Fp::ZERO; 16],
        cursor: 4,
        inputs: Vec::new(),
    };
    t.state[12..].copy_from_slice(&st.capacity);
    t.block(&st.words);
    p.roots[0] = r.digest()?;
    t.block(&p.roots[0]);
    t.reset();
    p.gate = t.draw();
    for x in &mut p.row {
        *x = t.draw();
    }
    if s.zk {
        let sum = r.ef()?;
        t.fields(&[sum]);
        p.rho = t.draw();
    }
    for j in 0..12 {
        let msg = r.efs(8)?;
        t.fields(&msg);
        p.z[j] = t.draw();
    }
    if s.zk {
        let eval = r.ef()?;
        t.fields(&[eval]);
    }
    let values = r.efs(8)?;
    p.values.copy_from_slice(&values);
    t.fields(&values);
    if s.zk {
        p.eta = t.draw();
    }
    t.reset();
    p.wire = [t.draw(), t.draw()];
    t.reset();
    let _alpha = t.draw();
    p.beta = t.draw();
    let sumcheck = |r: &mut Reader, t: &mut Duplex, i: usize| -> Result<Ef> {
        let h = r.efs(2)?;
        t.fields(&h);
        let c = t.draw();
        if s.zk && i == 0 && (c == Ef::ZERO || c == Ef::ONE) {
            return Err(Invalid);
        }
        Ok(c)
    };
    for i in 0..5 {
        p.coins[i] = sumcheck(&mut r, &mut t, i)?;
    }
    p.roots[1] = r.digest()?;
    t.block(&p.roots[1]);
    p.ood = t.draw();
    let degree = s.n - 5;
    let shift = Ef::BASE_GENERATOR.pow(1 << s.domain[1]);
    if p.ood.pow(1 << degree) == Ef::ONE || p.ood.pow(1 << s.domain[1]) == shift {
        return Err(Invalid);
    }
    let answer = r.ef()?;
    t.fields(&[answer]);
    let coins0: Vec<Ef> = p.coins[..5].to_vec();
    let (round0, answers) = round(&mut r, &mut t, s, 0, p.roots[0], &coins0, s.work[0])?;
    t.fields(&answers);
    p.gamma[0] = t.draw();
    for i in 5..9 {
        p.coins[i] = sumcheck(&mut r, &mut t, i)?;
    }
    let finals = r.efs(1 << s.final_log())?;
    t.fields(&finals);
    let coins1: Vec<Ef> = p.coins[5..9].to_vec();
    let (round1, answers) = round(&mut r, &mut t, s, 1, p.roots[1], &coins1, s.work[1])?;
    t.fields(&answers);
    p.gamma[1] = t.draw();
    for i in 9..s.n {
        p.coins[i] = sumcheck(&mut r, &mut t, i)?;
    }
    if !r.0.is_empty() || t.inputs.len() != s.nt {
        return Err(Invalid);
    }
    let mut table = finals;
    for &c in &p.coins[9..s.n] {
        let half = table.len() / 2;
        for k in 0..half {
            table[k] = table[2 * k] + c * (table[2 * k + 1] - table[2 * k]);
        }
        table.truncate(half);
    }
    p.v = table[0];
    // Permutation rows.
    let mut w = Table(vec![Fp::ZERO; SIZE]);
    for (k, &input) in t.inputs.iter().enumerate() {
        w.perm(k, input)?;
    }
    let opened = [&round0, &round1];
    for (i, rd) in opened.iter().enumerate() {
        let omega = s.omega(i);
        for (j, q) in rd.queries.iter().enumerate() {
            let f = s.chain(i, j);
            let absorb = s.leaf[i] - 1;
            let mut routed = 0usize;
            let mut prev_cap: Option<[Fp; 4]> = None;
            for (k, &input) in q.perms.iter().enumerate() {
                let mut input = input;
                if let Some(cap) = prev_cap
                    && k < s.leaf[i]
                {
                    input[12..].copy_from_slice(&cap);
                }
                let out = w.perm(f + k, input)?;
                prev_cap = Some([out[12], out[13], out[14], out[15]]);
                let row = 3 * (f + k) + 2;
                let mask = (1u64 << (2 * routed)) - 1;
                let (fa, fb) = if k < absorb {
                    (1, 0)
                } else if k + 1 < s.chain_len(i) {
                    (0, 1)
                } else {
                    (0, 0)
                };
                let bits = if fb == 1 {
                    (q.index >> (2 * routed)) & 3
                } else {
                    0
                };
                let cells = [
                    (REM, Fp::from_u64(q.index >> (2 * routed))),
                    (A, Fp::from_u64(absorb.saturating_sub(k) as u64)),
                    (B, Fp::from_u64((s.levels - routed) as u64)),
                    (ACC, Fp::COSET_SHIFT * omega.pow(q.index & mask)),
                    (POW, omega.pow(1 << (2 * routed))),
                    (FA, Fp::from_u64(fa)),
                    (FB, Fp::from_u64(fb)),
                    (B0, Fp::from_u64(bits & 1)),
                    (B1, Fp::from_u64(bits >> 1)),
                ];
                for (col, v) in cells {
                    w.set(row, col, v);
                }
                routed += usize::try_from(fb).map_err(|_| Invalid)?;
            }
        }
    }
    // Query rows.
    let factor = |c: Ef, y: Ef| Ef::ONE + c * (y - Ef::ONE);
    let n = s.n;
    for (i, rd) in opened.iter().enumerate() {
        for j in 0..=s.q[i] {
            let fq = s.fold_row(i, j);
            let tq = fq + 1;
            let (x, lane) = if let Some(q) = rd.queries.get(j) {
                for (c, &v) in q.lanes.iter().enumerate() {
                    w.set(fq, c, v);
                }
                w.set_ef(fq, VALUE, q.value);
                (q.x, q.lane)
            } else {
                (Fp::ONE, rd.work)
            };
            let mut inverse = x.inv().ok_or(Invalid)?;
            for k in 0..5 {
                w.set(fq, X + k, inverse);
                inverse = inverse.square();
            }
            let x4 = x.square().square();
            let x16 = x4.square().square();
            w.set(tq, XQ, x);
            w.set(tq, X4, x4);
            w.set(tq, X16, x16);
            let mut y = [Fp::ZERO; 12];
            y[0] = x16.square();
            for m in 1..12 {
                y[m] = y[m - 1].square();
            }
            for (m, &v) in y.iter().enumerate() {
                w.set(tq, Y + m, v);
            }
            let bits = lane.as_u64();
            for k in 0..NDIGITS {
                w.set(tq, DIGITS + k, Fp::from_u64((bits >> (2 * k)) & 3));
            }
            let top = Fp::from_u64(bits >> 32) - Fp::from_u64(u64::from(u32::MAX));
            w.set(tq, INV, top.inv().ok_or(Invalid)?);
            let ye = y.map(Ef::from_base);
            let z: [Ef; 13] = core::array::from_fn(|m| {
                if m == 0 {
                    Ef::from_base(x16)
                } else {
                    ye[m - 1]
                }
            });
            let (ta, tb) = if i == 0 {
                (
                    (0..6).map(|m| factor(p.coins[5 + m], ye[m])).product(),
                    (6..n - 5).map(|m| factor(p.coins[5 + m], ye[m])).product(),
                )
            } else {
                (
                    (0..6).map(|m| factor(p.coins[9 + m], z[m])).product(),
                    (6..n - 9)
                        .map(|m| factor(p.coins[9 + m], z[m]))
                        .product::<Ef>(),
                )
            };
            w.set_ef(tq, TA, ta);
            w.set_ef(tq, TB, tb);
            w.set_ef(tq, TERM, ta * tb);
        }
    }
    debug_assert_eq!(w.0.len(), SIZE);
    let _ = COLS;
    Ok(Witness {
        table: w.0,
        publics: p,
    })
}
