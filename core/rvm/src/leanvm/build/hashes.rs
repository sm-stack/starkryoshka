//! Bit-sliced Keccak, transcript routing and independent Merkle paths.
use super::{Builder, Bytes, Execution, Hash, Port, Result, RvmError, bit, fp, slot};
use crate::leanvm::{BITS, CHI, PARITY, PUBLIC, ROTATE, ROUTE, SUB, THETA};
use alloc::{vec, vec::Vec};
use starkryoshka_leanvm_verifier::{
    self as vm,
    witness::{self, Input, Message, Witness},
};
use vm::{KECCAK_PI, KECCAK_RC, KECCAK_RHO};

type State = [Bytes; 25];

/// Rows of [`Builder::keccak`] on `len` bytes. The first block is wired
/// directly, each later one costs a row per absorbed byte.
#[cfg(feature = "gkr-keccak")]
pub(crate) const fn keccak_rows(len: usize) -> usize {
    // Parity, theta, rotations in pairs of bytes, then chi in pairs of lanes.
    const ROUND: usize = 5 * 8 + 25 * 8 + 25 * 4 + 13 * 8;
    let blocks = len / 136 + 1;
    // A single padding byte merges both constants.
    let padding = if len % 136 == 135 { 1 } else { 2 };
    padding + blocks * KECCAK_RC.len() * ROUND + (blocks - 1) * 136
}

impl Builder {
    // Rotate two pairs of adjacent bytes. The mask on the first output
    // also implements the last short query chunk.
    pub(crate) fn rotate(
        &mut self,
        pairs: [[Port; 2]; 2],
        shift: usize,
        width: usize,
    ) -> [Port; 2] {
        let row = self.row(ROTATE);
        self.flag(row, BITS);
        self.flag(row, 32 + shift);
        for i in 0..width {
            self.flag(row, 8 + i);
        }
        core::array::from_fn(|j| {
            let [a, b] = pairs[j];
            self.take_byte(row, 3 * j, a);
            self.take_byte(row, 3 * j + 1, b);
            let shifted = u16::from_le_bytes([a.byte(), b.byte()])
                .rotate_left(u32::try_from(shift).unwrap_or_default());
            let mask = if j == 0 {
                u8::MAX >> (8 - width)
            } else {
                u8::MAX
            };
            self.give_byte(row, 3 * j + 2, shifted.to_le_bytes()[0] & mask)
        })
    }

    fn theta(&mut self, a: Port, b: Port, c: Port, d: Port) -> Port {
        let row = self.row(THETA);
        self.flag(row, BITS);
        for (i, v) in [a, b, c, d].into_iter().enumerate() {
            self.take_byte(row, i, v);
        }
        self.give_byte(
            row,
            4,
            a.byte() ^ b.byte() ^ (c.byte() << 1) ^ (d.byte() >> 7),
        )
    }
    fn round(&mut self, state: &State, rc: u64) -> State {
        let parity: [Bytes; 5] = core::array::from_fn(|x| {
            core::array::from_fn(|j| {
                let row = self.row(PARITY);
                self.flag(row, BITS);
                let mut sum = 0;
                for y in 0..5 {
                    let v = state[x + 5 * y][j];
                    self.take_byte(row, y, v);
                    sum ^= v.byte();
                }
                self.give_byte(row, 5, sum)
            })
        });
        let mut b = [[self.zero; 8]; 25];
        for i in 0..25 {
            let left = parity[(i + 4) % 5];
            let right = parity[(i + 1) % 5];
            let theta: Bytes = core::array::from_fn(|k| {
                self.theta(state[i][k], left[k], right[k], right[(k + 7) % 8])
            });
            let rot = KECCAK_RHO[i] as usize;
            for j in (0..8).step_by(2) {
                let pairs = core::array::from_fn(|k| {
                    let index = (j + k + 8 - rot / 8) % 8;
                    [theta[index], theta[(index + 7) % 8]]
                });
                b[KECCAK_PI[i]][j..j + 2].copy_from_slice(&self.rotate(pairs, rot % 8, 8));
            }
        }
        let mut out = [[self.zero; 8]; 25];
        // Pair lanes across rows, keeping lane zero in the first group.
        for i in (0..25).step_by(2) {
            for k in 0..8 {
                let row = self.row(CHI);
                self.flag(row, BITS);
                for j in 0..2 {
                    let index = i + j;
                    if index == 25 {
                        continue;
                    }
                    let lane = |d: usize| b[index / 5 * 5 + (index + d) % 5][k];
                    for d in 0..3 {
                        self.take_byte(row, 4 * j + d, lane(d));
                    }
                    let mut v = lane(0).byte() ^ (!lane(1).byte() & lane(2).byte());
                    if index == 0 {
                        let constant = rc.to_le_bytes()[k];
                        v ^= constant;
                        for h in 0..8 {
                            self.fixed[slot(self.height, row, 32 + h)] =
                                bit(u64::from(constant), h);
                        }
                    }
                    out[index][k] = self.give_byte(row, 4 * j + 3, v);
                }
            }
        }
        out
    }

    pub(crate) fn keccak(&mut self, mut data: Vec<Port>) -> [Port; 32] {
        let pad = 136 - data.len() % 136;
        if pad == 1 {
            data.push(self.constant(129));
        } else {
            data.push(self.constant(1));
            data.resize(data.len() + pad - 2, self.zero);
            data.push(self.constant(128));
        }
        let mut state = [[self.zero; 8]; 25];
        for (j, block) in data.as_chunks::<136>().0.iter().enumerate() {
            for (v, &b) in state.as_flattened_mut().iter_mut().zip(block) {
                *v = if j == 0 {
                    b
                } else {
                    self.theta(*v, b, self.zero, self.zero)
                };
            }
            for rc in KECCAK_RC {
                state = self.round(&state, rc);
            }
        }
        core::array::from_fn(|i| state[i / 8][i % 8])
    }

    fn less(&mut self, left: &[Port], right: &[Port]) {
        let mut carry = self.zero;
        for (&x, &y) in left.iter().zip(right).rev() {
            let row = self.row(SUB);
            self.flag(row, BITS);
            self.take_byte(row, 0, x);
            self.take_byte(row, 1, y);
            self.read(row, 8, carry);
            self.main[slot(self.height, row, 40)] = carry.value;
            let mut borrow = carry.byte();
            let mut diff = 0;
            for i in 0..8 {
                self.main[slot(self.height, row, 24 + i)] = fp(usize::from(borrow));
                let u = (x.byte() >> i) & 1;
                let v = ((y.byte() >> i) & 1) + borrow;
                borrow = u8::from(u < v);
                diff |= ((u + 2 * borrow - v) & 1) << i;
            }
            self.bits(row, 16, diff);
            let value = fp(usize::from(borrow));
            self.main[slot(self.height, row, 32)] = value;
            self.main[slot(self.height, row, 41)] = value;
            carry = self.write(row, 9, value);
        }
        let one = self.constant(1);
        self.same(&[carry], &[one]);
    }

    fn list(&mut self, claims: &[vm::aggregate::SignatureClaim]) -> [Port; 32] {
        let mut last = None;
        let mut input = Vec::new();
        for claim in claims {
            let bytes = self.private(claim);
            if let Some(earlier) = last.as_deref() {
                self.less(earlier, &bytes);
            }
            input.extend_from_slice(&bytes[20..40]);
            input.extend_from_slice(&bytes[..20]);
            input.extend_from_slice(&bytes[40..]);
            last = Some(bytes);
        }
        self.keccak(input)
    }
    fn seed(&mut self, iv: [u8; 32], input: &[Port]) -> [Port; 16] {
        let mut data = self.literal(iv).to_vec();
        data.extend_from_slice(input);
        data.resize(72, self.zero);
        let mut state = [self.zero; 16];
        state[..12].copy_from_slice(&self.pack(&data));
        state[12] = self.constant(0x4c45_414e_0000_0003);
        self.poseidon(state)
    }
    pub(crate) fn draw(&mut self, value: Port) -> [Port; 4] {
        let (_, bytes) = self.canonical(value.value, Some(value), true, false);
        core::array::from_fn(|i| bytes[i])
    }
    fn statement(&mut self, exec: &Execution, sources: &[Vec<Port>]) -> Result<[Port; 32]> {
        let mut data = self.literal(exec.app.iv).to_vec();
        data.extend(self.list(&exec.app.claims.lean_xmss));
        data.extend(self.list(&exec.app.claims.lean_sphincs));
        let root = exec.app.claims.da_commitment.ok_or(RvmError::Statement)?;
        let mut pair = self.private(&root);
        let da = self.seed(vm::keccak_hash(b"leanDA/rs-membership/v1").0, &pair);
        for &lane in &da[..6] {
            pair.extend(self.draw(lane));
        }
        pair.resize(64, self.zero);
        data.extend(self.keccak(pair));
        for bytes in inputs(&exec.w, sources, Input::Deferred) {
            data.extend_from_slice(bytes);
        }
        data.resize(data.len().next_multiple_of(16), self.zero);
        let digest = self.keccak(data);
        for i in 0..4 {
            let row = self.row(PUBLIC);
            self.flag(row, 32 + i);
            for k in 0..8 {
                self.get(row, k, digest[8 * i + k]);
            }
        }
        let mut words = inputs(&exec.w, sources, Input::Public);
        for j in [0, 2, 1, 3, 4, 4] {
            let source = words.next().ok_or(RvmError::Statement)?;
            if j == 4 {
                self.same(source, &[self.zero; 8]);
            } else {
                self.same(source, &digest[8 * j..8 * j + 8]);
            }
        }
        Ok(digest)
    }

    fn duplex(
        &mut self,
        exec: &Execution,
        sources: &[Vec<Port>],
        digest: &[Port; 32],
    ) -> Result<Vec<Hash>> {
        let w = &exec.w;
        let mut roots = Vec::new();
        let mut halves = Vec::new();
        // Four execution roots. The fixed bytecode root is followed by
        // the opening's three folded roots.
        if w.digests.len() != 7 {
            return Err(RvmError::Statement);
        }
        for (j, &root) in w.digests[..4]
            .iter()
            .chain([&exec.app.root])
            .chain(&w.digests[4..])
            .enumerate()
        {
            let mut words = Vec::new();
            let mut hash = [self.zero; 4];
            for (i, &value) in root.iter().enumerate() {
                let (cell, mut bytes) = self.canonical(value, None, false, false);
                bytes.reverse();
                words.extend(bytes);
                hash[i] = cell;
            }
            if j == 4 {
                let fixed = self.constants(exec.app.root);
                self.same(&hash, &fixed);
            }
            roots.push(hash);
            for chunk in words.chunks(16) {
                let mut bytes = chunk.to_vec();
                bytes.resize(24, self.zero);
                halves.push(bytes);
            }
        }
        let mut halves = halves.into_iter();
        let mut states = vec![[self.zero; 16]];
        let mut domain = b"starkryoshka/leanvm/bytecode/v2".to_vec();
        domain.extend(exec.app.iv);
        let mut start = 0;
        let one = self.constant(1);
        let nonce = self.constant(4);
        for message in w.messages.iter().skip(1) {
            let mut input = [self.zero; 16];
            input[12..].copy_from_slice(&states[states.len() - 1][12..]);
            let state = match message {
                Message::Start => {
                    start += 1;
                    if start == 1 {
                        self.seed(exec.app.iv, digest)
                    } else {
                        self.seed(vm::keccak_hash(&domain).0, &[self.zero; 32])
                    }
                }
                Message::Nonce(id) => {
                    input[..4].copy_from_slice(&self.pack(&sources[*id]));
                    input[4] = nonce;
                    let out = self.poseidon(input);
                    self.canonical(out[0].value, Some(out[0]), false, true);
                    out
                }
                Message::Duplex(values) => {
                    for (i, source) in values.iter().enumerate() {
                        let bytes = if let Some(id) = source {
                            sources[*id].clone()
                        } else {
                            halves.next().ok_or(RvmError::Statement)?
                        };
                        if bytes.len() != 24 {
                            return Err(RvmError::Statement);
                        }
                        input[5 * i..5 * i + 4].copy_from_slice(&self.pack(&bytes));
                        input[5 * i + 4] = one;
                    }
                    self.poseidon(input)
                }
            };
            states.push(state);
        }
        if start != 2 || halves.next().is_some() {
            return Err(RvmError::Statement);
        }
        let mut draws = w.draws.iter().skip(6);
        for bytes in inputs(w, sources, Input::Challenge) {
            for chunk in bytes.chunks(4) {
                let &(round, lane) = draws.next().ok_or(RvmError::Statement)?;
                let drawn = self.draw(states[round][lane]);
                self.same(&drawn, chunk);
            }
        }
        if draws.next().is_some() {
            return Err(RvmError::Statement);
        }
        Ok(roots)
    }
    pub(crate) fn query(&mut self, sample: &[Port], offset: usize, depth: usize, word: &[Port]) {
        let mut bytes = Vec::new();
        for i in (0..depth).step_by(8) {
            let start = offset + i;
            let a = sample[start / 8];
            let shift = start % 8;
            let pair = if shift == 0 {
                [a, self.zero]
            } else {
                [sample.get(start / 8 + 1).copied().unwrap_or(self.zero), a]
            };
            bytes.push(self.rotate([pair, [self.zero; 2]], (8 - shift) % 8, (depth - i).min(8))[0]);
        }
        bytes.resize(8, self.zero);
        self.same(&bytes, word);
    }
    pub(crate) fn leaf(&mut self, leaf: &[Port]) -> Hash {
        let mut state = [self.zero; 16];
        state[12] = self.constant(0x4c45_414e_0000_0001);
        state[13] = self.constant((leaf.len() / 8) as u64);
        let mut input = state;
        for group in leaf.chunks(72) {
            let encoded = self.pack(group);
            input = [self.zero; 16];
            input[12..].copy_from_slice(&state[12..]);
            input[..encoded.len()].copy_from_slice(&encoded);
            state = self.poseidon(input);
        }
        self.feed(&input, &state)
    }
    pub(crate) fn merkle(
        &mut self,
        leaf: &[Port],
        index: &[Port],
        path: &witness::Path,
        root: &Hash,
    ) {
        let mut child = self.leaf(leaf);
        let domain = self.constant(0x4c45_414e_0000_0002);
        for (level, sibling) in path.siblings.iter().enumerate() {
            let r = self.row(ROUTE);
            let byte = index[level / 8];
            self.get(r, 12, byte);
            self.bits(r, 16, byte.byte());
            self.flag(r, 32 + level % 8);
            let dir = (byte.byte() >> (level % 8)) & 1;
            let mut parent = [self.zero; 16];
            for j in 0..4 {
                self.get(r, 8 + j, child[j]);
                for side in 0..2 {
                    let v = if side == usize::from(dir) {
                        child[j].value
                    } else {
                        sibling[j]
                    };
                    parent[4 * side + j] = self.put(r, 4 * side + j, v);
                }
            }
            parent[12] = domain;
            let state = self.poseidon(parent);
            child = self.feed(&parent, &state);
        }
        self.same(&child, root);
    }
    pub(super) fn hashes(&mut self, exec: &Execution, sources: &[Vec<Port>]) -> Result<()> {
        let digest = self.statement(exec, sources)?;
        let roots = self.duplex(exec, sources, &digest)?;
        let w = &exec.w;
        let mut leaves = inputs(w, sources, Input::Leaf);
        let mut queries = inputs(w, sources, Input::Query);
        let mut paths = w.paths.iter().zip(&w.queries);
        for (i, (root, count)) in roots
            .iter()
            .zip([56, 32, 23, 18, 66, 38, 26, 21])
            .enumerate()
        {
            for _ in 0..count {
                let (path, &(id, offset, depth)) = paths.next().ok_or(RvmError::Statement)?;
                let index = queries.next().ok_or(RvmError::Statement)?;
                self.query(&sources[id], offset, depth, index);
                let mut words = Vec::new();
                while words.len() < 8 * path.words.len() {
                    words.extend_from_slice(leaves.next().ok_or(RvmError::Statement)?);
                }
                if i % 4 == 0 {
                    words.as_chunks_mut::<8>().0.reverse();
                }
                for chunk in words[..path.zeros * 8].chunks(8) {
                    self.same(chunk, &[self.zero; 8]);
                }
                self.merkle(&words, index, path, root);
            }
        }
        if leaves.next().is_some() || queries.next().is_some() || paths.next().is_some() {
            return Err(RvmError::Statement);
        }
        Ok(())
    }
}

pub(crate) fn inputs<'a>(
    w: &'a Witness,
    bytes: &'a [Vec<Port>],
    kind: Input,
) -> impl Iterator<Item = &'a [Port]> {
    w.cells
        .iter()
        .zip(bytes)
        .filter_map(move |(cell, data)| (cell.input == Some(kind)).then_some(data.as_slice()))
}
