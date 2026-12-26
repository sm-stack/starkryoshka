//! Assign the table from an RVM core proof by replaying its verifier.
#![allow(
    clippy::many_single_char_names,
    clippy::needless_range_loop,
    reason = "protocol notation indexes lanes and coordinates"
)]
use crate::{
    Error, FINAL, N, Publics, Q, Result, ZC, ZC_DEGREE,
    air::{external, factors, fold, fold_base, fold_half, full, internal, partial_key, sbox},
    layout::{
        A, ACC, B, B0, B1, CARRY, DIGITS, F1, F2, F3, F4, F5, F6, F7, FA, FB, INV, K, LEAF_BLOCKS,
        LEAF_CAP, LEVELS, NDIGITS, NODE, NT, NY, OUT, PARTIAL, POW, REM, S_IN, SIZE, TA, TB, TERM,
        Tree, VALUE, WIDTH, WORK, X, X4, X16, XC, XQ, Y, block, omega, slot,
    },
    native,
};
use starkryoshka_adapter_common::PublicInputs;
use starkryoshka_field::{Ef, Fp};
use starkryoshka_merkle::quaternary;
use starkryoshka_rvm::{Key, air::TRANSCRIPT_TAG, proof::public_words};
use starkryoshka_transcript::poseidon2::{Digest, Poseidon2, decode};
use std::collections::BTreeMap;

/// Assigned table and the public RVM values.
pub struct Witness {
    /// Committed table, slot `row + 4096 col`.
    pub table: Vec<Fp>,
    /// Published values.
    pub publics: Publics,
}

struct Reader<'a>(&'a [u8]);
impl Reader<'_> {
    fn take<const M: usize>(&mut self) -> Result<[u8; M]> {
        let (w, tail) = self.0.split_first_chunk::<M>().ok_or(Error::Encoding)?;
        self.0 = tail;
        Ok(*w)
    }
    fn base(&mut self) -> Result<Fp> {
        Fp::from_be_bytes(&self.take()?).ok_or(Error::Encoding)
    }
    fn ef(&mut self) -> Result<Ef> {
        Ef::from_be_bytes(&self.take()?).ok_or(Error::Encoding)
    }
    fn efs<const M: usize>(&mut self) -> Result<[Ef; M]> {
        let mut out = [Ef::ZERO; M];
        for x in &mut out {
            *x = self.ef()?;
        }
        Ok(out)
    }
    fn digest(&mut self) -> Result<Digest> {
        decode(&self.take()?).ok_or(Error::Encoding)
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
    fn draws<const M: usize>(&mut self) -> [Ef; M] {
        core::array::from_fn(|_| self.draw())
    }
    fn commit(&mut self, root: &Digest, first: Fp) {
        self.block(&[
            root[0],
            root[1],
            root[2],
            root[3],
            Fp::ZERO,
            Fp::ZERO,
            first,
        ]);
    }
}

/// Opened leaves of one tree and the children of every node on their paths.
struct Opened {
    lanes: BTreeMap<u64, Vec<Fp>>,
    groups: Vec<BTreeMap<u64, [Digest; 4]>>,
}

fn open(r: &mut Reader, sorted: &[u64], ext: bool, levels: usize, root: Digest) -> Result<Opened> {
    let mut lanes = BTreeMap::new();
    let mut queue = Vec::new();
    for &index in sorted {
        let (v, digest) = if ext {
            let v: Vec<Ef> = (0..WIDTH).map(|_| r.ef()).collect::<Result<_>>()?;
            let d = quaternary::leaf(index, &v).map_err(|_| Error::Inner)?;
            (v.iter().flat_map(|x| x.0).collect(), d)
        } else {
            let v: Vec<Fp> = (0..WIDTH).map(|_| r.base()).collect::<Result<_>>()?;
            let d = quaternary::leaf(index, &v).map_err(|_| Error::Inner)?;
            (v, d)
        };
        lanes.insert(index, v);
        queue.push((index, digest));
    }
    let mut groups: Vec<BTreeMap<u64, [Digest; 4]>> = vec![BTreeMap::new(); levels];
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
        return Err(Error::Inner);
    }
    Ok(Opened { lanes, groups })
}

/// One query of one round.
struct Query {
    index: u64,
    lane: Fp,
    x: Fp,
    /// Leaf lanes per tree: `aux`, `main` in round zero, the leaf in round one.
    leaves: Vec<Vec<Fp>>,
    /// Chain permutation inputs per tree.
    chains: Vec<Vec<[Fp; 16]>>,
}

fn chain(lanes: &[Fp], index: u64, groups: &[BTreeMap<u64, [Digest; 4]>]) -> Result<Vec<[Fp; 16]>> {
    let mut perms = Vec::new();
    let mut cap = LEAF_CAP;
    for b in lanes.chunks(12) {
        let mut s = [Fp::ZERO; 16];
        s[..b.len()].copy_from_slice(b);
        s[12..].copy_from_slice(&cap);
        perms.push(s);
        let mut o = s;
        Poseidon2::permute(&mut o);
        cap = [o[12], o[13], o[14], o[15]];
    }
    for (level, g) in groups.iter().enumerate() {
        let children = g.get(&(index >> (2 * level + 2))).ok_or(Error::Inner)?;
        let mut s: [Fp; 16] = core::array::from_fn(|k| children[k / 4][k % 4]);
        s[15] += NODE;
        perms.push(s);
    }
    Ok(perms)
}

/// Work check, query draws and the openings of every tree of round `i`.
fn round(r: &mut Reader, t: &mut Duplex, i: usize, roots: &[Digest]) -> Result<(Fp, Vec<Query>)> {
    let h = 2 * LEVELS[i];
    let nonce = u64::from_be_bytes(r.take()?);
    if nonce >= starkryoshka_field::MODULUS {
        return Err(Error::Encoding);
    }
    t.block(&[Fp::from_u64(nonce)]);
    let work = t.draw().0[0];
    if usize::try_from(work.as_u64().trailing_zeros()).unwrap_or(0) < WORK[i] {
        return Err(Error::Inner);
    }
    let mut draws = Vec::new();
    for _ in 0..Q[i] {
        let x = t.draw().0[0];
        if x == Fp::MINUS_ONE {
            return Err(Error::Inner);
        }
        draws.push((x.as_u64() & ((1 << h) - 1), x));
    }
    let mut sorted: Vec<u64> = draws.iter().map(|d| d.0).collect();
    sorted.sort_unstable();
    sorted.dedup();
    let trees: Vec<Opened> = roots
        .iter()
        .map(|&root| open(r, &sorted, i == 1, LEVELS[i], root))
        .collect::<Result<_>>()?;
    let omega = omega(i);
    let mut queries = Vec::new();
    for &(index, lane) in &draws {
        let mut leaves = Vec::new();
        let mut chains = Vec::new();
        for tree in &trees {
            let lanes = tree.lanes.get(&index).ok_or(Error::Inner)?.clone();
            chains.push(chain(&lanes, index, &tree.groups)?);
            leaves.push(lanes);
        }
        queries.push(Query {
            index,
            lane,
            x: Fp::COSET_SHIFT * omega.pow(index),
            leaves,
            chains,
        });
    }
    Ok((work, queries))
}

fn inverse_powers(x: Fp) -> Result<[Ef; 5]> {
    let mut xs = [Ef::from_base(x.inv().ok_or(Error::Inner)?); 5];
    for k in 1..5 {
        xs[k] = xs[k - 1].square();
    }
    Ok(xs)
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
            return Err(Error::Inner);
        }
        Ok(out)
    }
    fn chain(&mut self, tree: Tree, j: usize, q: &Query, which: usize) -> Result<()> {
        let i = tree.round();
        let f = tree.chain(j);
        let absorb = LEAF_BLOCKS[i] - 1;
        let omega = omega(i);
        let mut routed = 0usize;
        for (k, &input) in q.chains[which].iter().enumerate() {
            self.perm(f + k, input)?;
            let row = 3 * (f + k) + 2;
            let mask = (1u64 << (2 * routed)) - 1;
            let (fa, fb): (u64, u64) = if k < absorb {
                (1, 0)
            } else if k + 1 < tree.len() {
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
                (B, Fp::from_u64((LEVELS[i] - routed) as u64)),
                (ACC, Fp::COSET_SHIFT * omega.pow(q.index & mask)),
                (POW, omega.pow(1 << (2 * routed))),
                (FA, Fp::from_u64(fa)),
                (FB, Fp::from_u64(fb)),
                (B0, Fp::from_u64(bits & 1)),
                (B1, Fp::from_u64(bits >> 1)),
            ];
            for (col, v) in cells {
                self.set(row, col, v);
            }
            routed += usize::from(fb == 1);
        }
        Ok(())
    }
    fn fold_row(&mut self, row: usize, lanes: &[Fp], x: Fp, value: Ef) -> Result<()> {
        for (c, &v) in lanes.iter().enumerate() {
            self.set(row, c, v);
        }
        for (k, v) in inverse_powers(x)?.into_iter().enumerate() {
            self.set(row, X + k, v.0[0]);
        }
        self.set(row, XC, x);
        self.set_ef(row, VALUE, value);
        Ok(())
    }
    fn term_row(&mut self, row: usize, r: usize, x: Fp, lane: Fp, coins: &[Ef; N]) -> Result<()> {
        let x4 = x.square().square();
        let x16 = x4.square().square();
        self.set(row, XQ, x);
        self.set(row, X4, x4);
        self.set(row, X16, x16);
        let mut y = [Fp::ZERO; NY];
        y[0] = x16.square();
        for m in 1..NY {
            y[m] = y[m - 1].square();
        }
        for (m, &v) in y.iter().enumerate() {
            self.set(row, Y + m, v);
        }
        let bits = lane.as_u64();
        for k in 0..NDIGITS {
            self.set(row, DIGITS + k, Fp::from_u64((bits >> (2 * k)) & 3));
        }
        let top = Fp::from_u64(bits >> 32) - Fp::from_u64(u64::from(u32::MAX));
        self.set(row, INV, top.inv().ok_or(Error::Inner)?);
        let [ta, tb] = factors(coins, |m| Ef::from_base(y[m]))[r];
        self.set_ef(row, TA, ta);
        self.set_ef(row, TB, tb);
        self.set_ef(row, TERM, ta * tb);
        Ok(())
    }
}

fn multilinear(mut table: Vec<Ef>, point: &[Ef]) -> Ef {
    for &c in point {
        let half = table.len() / 2;
        for k in 0..half {
            table[k] = table[2 * k] + c * (table[2 * k + 1] - table[2 * k]);
        }
        table.truncate(half);
    }
    table[0]
}

/// Replay an RVM core proof and assign the full table.
///
/// # Errors
/// Rejects an unsupported key, malformed proofs, failed paths, rejected draws
/// and any check of the native verifier.
#[expect(clippy::too_many_lines, reason = "follows the RVM wire order")]
pub fn build(key: &Key, public: PublicInputs, proof: &[u8]) -> Result<Witness> {
    if *key != Key::CORE_SHRINK {
        return Err(Error::Statement);
    }
    let words = public_words(public)?;
    let statement = starkryoshka_rvm::proof::native::statement(key, &words)?;
    let mut r = Reader(proof);
    let mut p = Publics::default();
    let mut t = Duplex {
        state: [Fp::ZERO; 16],
        cursor: 4,
        inputs: Vec::new(),
    };
    t.state[12] = TRANSCRIPT_TAG;
    t.fields(&statement);
    let (main_root, main_first) = (r.digest()?, r.base()?);
    t.commit(&main_root, main_first);
    p.bus = t.draws();
    let (aux_root, aux_first) = (r.digest()?, r.base()?);
    t.commit(&aux_root, aux_first);
    p.roots[0] = main_root;
    p.roots[1] = aux_root;
    p.first = [main_first, aux_first];
    p.alpha = t.draw();
    p.rho = t.draws();
    let mut zc = [[Ef::ZERO; ZC_DEGREE]; ZC];
    for j in 0..ZC {
        zc[j] = r.efs()?;
        t.fields(&zc[j]);
        p.point[j] = t.draw();
    }
    p.main = r.efs()?;
    p.aux = r.efs()?;
    t.fields(&p.main);
    t.fields(&p.aux);
    p.eta = t.draw();
    // The WHIR session.
    t.cursor = 4;
    let values = starkryoshka_rvm::proof::native::values(&p.main, &p.aux, p.eta);
    t.fields(&[values.0]);
    t.fields(&[values.1]);
    [p.wa, p.wb] = t.draws();
    let folds =
        |r: &mut Reader, t: &mut Duplex, p: &mut Publics, range: core::ops::Range<usize>| {
            for i in range {
                let sc: [Ef; 2] = r.efs()?;
                t.fields(&sc);
                p.coins[i] = t.draw();
            }
            Ok::<(), Error>(())
        };
    folds(&mut r, &mut t, &mut p, 0..K)?;
    p.roots[2] = r.digest()?;
    t.block(&p.roots[2]);
    p.ood = t.draw();
    let ood_answer = r.ef()?;
    t.fields(&[ood_answer]);
    let (work0, round0) = round(&mut r, &mut t, 0, &[aux_root, main_root])?;
    let coins0 = &p.coins[..K];
    let mut values0 = Vec::new();
    let mut answers0 = [Ef::ZERO; Q[0]];
    for (j, q) in round0.iter().enumerate() {
        let xs = inverse_powers(q.x)?;
        let leaf = |l: &[Fp]| l.iter().map(|&v| Ef::from_base(v)).collect::<Vec<_>>();
        let va = fold_base(&leaf(&q.leaves[0]), &xs, coins0);
        let vm = fold_base(&leaf(&q.leaves[1]), &xs, coins0);
        answers0[j] = va + p.wa * vm;
        values0.push([va, vm]);
    }
    t.fields(&answers0);
    p.gamma0 = t.draw();
    folds(&mut r, &mut t, &mut p, K..2 * K)?;
    let finals: [Ef; FINAL] = r.efs()?;
    t.fields(&finals);
    let (work1, round1) = round(&mut r, &mut t, 1, &[p.roots[2]])?;
    let coins1 = &p.coins[K..2 * K];
    let mut values1 = Vec::new();
    let mut answers1 = [Ef::ZERO; Q[1]];
    for (j, q) in round1.iter().enumerate() {
        let xs = inverse_powers(q.x)?;
        let lanes: Vec<Ef> = q.leaves[0].iter().map(|&v| Ef::from_base(v)).collect();
        let lo = fold_half(&lanes[..48], 0, &xs, coins1);
        let hi = fold_half(&lanes[48..], 1, &xs, coins1);
        let mut full: Vec<Ef> = q.leaves[0]
            .chunks(3)
            .map(|c| Ef([c[0], c[1], c[2]]))
            .collect();
        if fold(&mut full, &xs, coins1) != lo + hi {
            return Err(Error::Inner);
        }
        answers1[j] = lo + hi;
        values1.push([lo, hi]);
    }
    t.fields(&answers1);
    p.gamma1 = t.draw();
    folds(&mut r, &mut t, &mut p, 2 * K..N)?;
    if !r.0.is_empty() || t.inputs.len() != NT {
        return Err(Error::Encoding);
    }
    p.v = multilinear(finals.to_vec(), &p.coins[2 * K..N]);
    // The zerocheck of an honest proof ends at the constraint polynomial.
    // The WHIR chain is checked by the terminal claim on the table.
    let replay = native::replay(key, &words, &p)?;
    let last: Ef = (zc.iter().zip(&replay.zc))
        .flat_map(|(m, c)| m.iter().zip(c).map(|(&m, &c)| m * c))
        .sum();
    if last != replay.air {
        return Err(Error::Relation);
    }
    // Permutation rows.
    let mut w = Table(vec![Fp::ZERO; SIZE]);
    for (k, &input) in t.inputs.iter().enumerate() {
        w.perm(k, input)?;
    }
    for (j, q) in round0.iter().enumerate() {
        w.chain(Tree::Aux, j, q, 0)?;
        w.chain(Tree::Main, j, q, 1)?;
    }
    for (j, q) in round1.iter().enumerate() {
        w.chain(Tree::One, j, q, 0)?;
    }
    // Query rows.
    for (j, q) in round0.iter().enumerate() {
        let b = block(0, j);
        w.fold_row(b, &q.leaves[0], q.x, values0[j][0])?;
        w.fold_row(b + 1, &q.leaves[1], q.x, values0[j][1])?;
        w.term_row(b + 2, 0, q.x, q.lane, &p.coins)?;
    }
    for (j, q) in round1.iter().enumerate() {
        let b = block(1, j);
        w.fold_row(b, &q.leaves[0][..48], q.x, values1[j][0])?;
        w.fold_row(b + 1, &q.leaves[0][48..], q.x, values1[j][1])?;
        w.term_row(b + 2, 1, q.x, q.lane, &p.coins)?;
    }
    for (r, lane) in [work0, work1].into_iter().enumerate() {
        w.term_row(block(r, Q[r]) + 2, r, Fp::ONE, lane, &p.coins)?;
    }
    Ok(Witness {
        table: w.0,
        publics: p,
    })
}
