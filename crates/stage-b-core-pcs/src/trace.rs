//! Private tape verification and construction of the 2,048 by 64 trace.
#![allow(
    clippy::many_single_char_names,
    clippy::needless_range_loop,
    reason = "AIR lane indices"
)]
use crate::layout::round as round_at;
use crate::{
    DEGREE as ZC_DEGREE, Error, Result, ZC,
    air::round as step,
    layout::{
        A, B, B0, B1, CARRY, CLAIM, CLAIM_IN, CLAIM_OUT, COIN, F1, F2, F3, F4, F5, F6, F7, FA, FB,
        INVERSE, LAMBDA, LAYERS, LEAF_BLOCKS, LEAF_CAP, LEVELS, NEXT_COINS, NODE, NODES, NT, OUT,
        PARTIAL, PRODUCT, REM, RHO, S_IN, SIZE, Tree, ZEROCHECK, layer_row, nodes, slot,
    },
};
use starkryoshka_beep::recursive::{LAST, Q, Reduction};
use starkryoshka_circuit_dsl::stage_b::air::{external, full, internal, partial_key, sbox};
use starkryoshka_field::{Ef, Fp};
use starkryoshka_merkle::quaternary;
use starkryoshka_rvm::{
    air::TRANSCRIPT_TAG,
    gkr::{TERM_LOG, combine, descend},
    proof::lanes,
};
use starkryoshka_transcript::poseidon2::{Digest, Poseidon2, decode};
use std::collections::BTreeMap;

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
            let v: Vec<Ef> = (0..32).map(|_| r.ef()).collect::<Result<_>>()?;
            let d = quaternary::leaf(index, &v).map_err(|_| Error::Inner)?;
            (v.iter().flat_map(|x| x.0).collect(), d)
        } else {
            let v: Vec<Fp> = (0..128).map(|_| r.base()).collect::<Result<_>>()?;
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
    fn chain(&mut self, tree: Tree, j: usize, index: u64, chain: &[[Fp; 16]]) -> Result<()> {
        let i = tree.round();
        let f = tree.chain(j);
        let absorb = LEAF_BLOCKS[i] - 1;

        let mut routed = 0usize;
        for (k, &input) in chain.iter().enumerate() {
            self.perm(f + k, input)?;
            let row = 3 * (f + k) + 2;

            let (fa, fb): (u64, u64) = if k < absorb {
                (1, 0)
            } else if k + 1 < tree.len() {
                (0, 1)
            } else {
                (0, 0)
            };
            let bits = if fb == 1 {
                (index >> (2 * routed)) & 3
            } else {
                0
            };
            let cells = [
                (REM, Fp::from_u64(index >> (2 * routed))),
                (A, Fp::from_u64(absorb.saturating_sub(k) as u64)),
                (B, Fp::from_u64((LEVELS[i] - routed) as u64)),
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
}
/// What the lookup argument leaves in the transcript.
#[derive(Default)]
struct Lookup {
    /// Round messages of each layer, one block each.
    messages: Vec<Vec<[Ef; 4]>>,
    /// Coins of the rounds of each layer.
    coins: Vec<Vec<Ef>>,
    /// Nodes of each layer.
    nodes: Vec<[Ef; 8]>,
    /// The two coordinates and the weight after each layer.
    next: Vec<[Ef; 3]>,
}

impl Lookup {
    fn read(r: &mut Reader, t: &mut Duplex) -> Result<Self> {
        let mut out = Self::default();
        for layer in 0..=LAYERS {
            let mut messages = Vec::new();
            let mut coins = Vec::new();
            for _ in 0..2 * layer {
                let m: [Ef; 4] = r.efs()?;
                t.fields(&m);
                messages.push(m);
                coins.push(t.draw());
            }
            let v: [Ef; 8] = r.efs()?;
            t.fields(&v);
            out.messages.push(messages);
            out.coins.push(coins);
            out.nodes.push(v);
            out.next.push(t.draws());
        }
        Ok(out)
    }
    /// Coordinates of the point after a layer.
    fn point(&self, layer: usize) -> Vec<Ef> {
        let [u0, u1, _] = self.next[layer];
        [&[u0, u1], &self.coins[layer][..]].concat()
    }
}

impl Table {
    /// Claims, coins and coordinates of the lookup argument, its layer rows
    /// and the products of the zerocheck.
    fn lookup(&mut self, g: &Lookup, zc: &[[Ef; ZC_DEGREE]; ZC]) -> Result<()> {
        let mut weight = Ef::ZERO;
        let mut claim = Ef::ZERO;
        for layer in 0..=LAYERS {
            if layer > 0 {
                let point = g.point(layer - 1);
                let rounds = g.messages[layer].iter().zip(&g.coins[layer]);
                for (j, (m, &r)) in rounds.enumerate() {
                    let row = 3 * round_at(layer, j) + 2;
                    self.set_ef(row - 3, RHO, point[j]);
                    claim = step(claim, m, point[j], r);
                    self.set_ef(row, CLAIM, claim);
                    self.set_ef(row, COIN, r);
                }
            }
            let v = &g.nodes[layer];
            let [u0, u1, lambda] = g.next[layer];
            let [n, d] = combine(v);
            if n + weight * d != claim {
                return Err(Error::Relation);
            }
            let row = layer_row(layer);
            for (k, &x) in v.iter().enumerate() {
                self.set_ef(row, NODES + 3 * k, x);
            }
            for (k, x) in [u0, u1, lambda].into_iter().enumerate() {
                self.set_ef(row, NEXT_COINS + 3 * k, x);
            }
            let out = descend(v, [u0, u1], lambda);
            self.set_ef(row, CLAIM_IN, claim);
            self.set_ef(row, LAMBDA, weight);
            self.set_ef(row, CLAIM_OUT, out);
            self.set_ef(row, INVERSE, d.inv().ok_or(Error::Relation)?);
            if layer < LAYERS {
                self.nodes(layer, v, claim, u0, out)?;
            } else {
                // The last constrained row leads here, with a zero coin.
                self.set_ef(3 * nodes(layer) + 2, CLAIM, claim);
            }
            weight = lambda;
            claim = out;
        }
        let rows = &g.point(LAYERS)[TERM_LOG..];
        for (j, m) in zc.iter().enumerate() {
            for (half, m) in m.as_chunks::<4>().0.iter().enumerate() {
                let row = 3 * (ZEROCHECK + 2 * j + half) - 1;
                self.set_ef(row, RHO, rows[j]);
                self.set_ef(row, PRODUCT, rows[j] * m.iter().copied().sum::<Ef>());
            }
        }
        Ok(())
    }
    /// The blocks of the nodes of a layer look like rounds to the
    /// constraint. The first keeps a zero coordinate; the coordinate before
    /// the second leads from its claim to the claim of the next layer.
    fn nodes(&mut self, layer: usize, v: &[Ef; 8], claim: Ef, u0: Ef, out: Ef) -> Result<()> {
        let row = 3 * nodes(layer) + 2;
        let (first, second) = (
            core::array::from_fn(|k| v[k]),
            core::array::from_fn(|k| v[4 + k]),
        );
        let coin = self.ef(row, OUT);
        // The first block of the top nodes follows no claimed row.
        let middle = if layer == 0 {
            Ef::ZERO
        } else {
            step(claim, &first, Ef::ZERO, coin)
        };
        self.set_ef(row, CLAIM, middle);
        self.set_ef(row, COIN, coin);
        let sum: Ef = second.iter().copied().sum();
        let rho = (step(middle, &second, Ef::ZERO, u0) - out) * sum.inv().ok_or(Error::Relation)?;
        self.set_ef(row, RHO, rho);
        self.set_ef(row + 3, CLAIM, out);
        self.set_ef(row + 3, COIN, u0);
        Ok(())
    }
    fn ef(&self, row: usize, col: usize) -> Ef {
        Ef(core::array::from_fn(|k| self.0[slot(row, col + k)]))
    }
}

pub(crate) fn build(p: &Reduction, replay: &crate::Replay, tape: &[u8]) -> Result<Vec<Fp>> {
    let mut r = Reader(tape);
    let mut t = Duplex {
        state: [Fp::ZERO; 16],
        cursor: 4,
        inputs: Vec::new(),
    };
    t.state[12] = TRANSCRIPT_TAG;
    t.fields(&replay.statement);
    t.commit(
        &lanes(&p.seed),
        Fp::from_u64(starkryoshka_rvm::fixed::COMMIT_TAG),
    );
    if t.draws::<2>() != p.machine[..2] {
        return Err(Error::Inner);
    }
    let g = Lookup::read(&mut r, &mut t)?;
    let point = g.point(LAYERS);
    if point[..5] != p.machine[2..7]
        || g.next[LAYERS][2] != p.machine[7]
        || t.draw() != p.machine[8]
    {
        return Err(Error::Inner);
    }
    let [x, y, lambda] = g.next[LAYERS];
    let mut claim = replay.leaf * descend(&g.nodes[LAYERS], [x, y], lambda);
    let mut zc = [[Ef::ZERO; 8]; ZC];
    for (j, m) in zc.iter_mut().enumerate() {
        *m = r.efs()?;
        t.fields(m);
        let c = t.draw();
        if c != p.machine[9 + j] {
            return Err(Error::Inner);
        }
        claim += c * starkryoshka_beep::horner(m, c) - point[5 + j] * m.iter().copied().sum::<Ef>();
    }
    if claim != replay.air {
        return Err(Error::Relation);
    }
    t.fields(&p.machine[22..106]);
    if t.draw() != p.machine[106] {
        return Err(Error::Inner);
    }
    let mut table = Table(vec![Fp::ZERO; SIZE]);
    for tree in Tree::ALL {
        let i = tree.round();
        let draws = &p.indices[i][..Q[i]];
        let mut sorted = draws.to_vec();
        sorted.sort_unstable();
        sorted.dedup();
        let opened = open(&mut r, &sorted, i == 1, LEVELS[i], p.roots[i])?;
        let mut sum = Ef::ZERO;
        let mut power = p.gamma[i].pow(5);
        let weights = starkryoshka_rvm::poly::eq_table(if i == 0 {
            &p.coins[..7]
        } else {
            &p.coins[7..12]
        });
        for (j, &index) in draws.iter().enumerate() {
            let leaf = opened.lanes.get(&index).ok_or(Error::Inner)?;
            let value: Ef = if i == 0 {
                weights.iter().zip(leaf).map(|(&w, &v)| w * v).sum()
            } else {
                weights
                    .iter()
                    .zip(leaf.as_chunks::<3>().0)
                    .map(|(&w, &v)| w * Ef(v))
                    .sum()
            };
            sum += power * value;
            power *= p.gamma[i];
            table.chain(tree, j, index, &chain(leaf, index, &opened.groups)?)?;
        }
        if sum != p.sums[i] {
            return Err(Error::Relation);
        }
        if i == 0 {
            let poly = r.efs::<LAST>()?;
            let weights = starkryoshka_rvm::poly::eq_table(&p.coins[12..]);
            if weights.iter().zip(poly).map(|(&w, v)| w * v).sum::<Ef>() != p.v {
                return Err(Error::Relation);
            }
            t.fields(&poly);
        }
    }
    if !r.0.is_empty() || t.inputs.len() != NT || t.state[12..] != p.closing {
        return Err(Error::Inner);
    }
    for (i, input) in t.inputs.into_iter().enumerate() {
        table.perm(i, input)?;
    }
    table.lookup(&g, &zc)?;
    Ok(table.0)
}
