//! Walk the materialized binary AIR by bus address. Equal byte values
//! (especially zeros) must not disguise a dropped or duplicated input.
use super::{
    BLUEPRINT_KECCAK_DOMAIN, BlueprintExecution, Poseidon2, Prover, PublicHash, Result, RvmError,
    gkr,
};
use crate::{
    air::Native,
    leanvm::{
        ADD, CANON, CHI, FIXED, NODE, P2, PACK, PARITY, PUBLIC, ROTATE, ROUTE, SOURCE, THETA,
        WEIGHT, WIRE,
        build::{HEIGHT, prover::row},
        tests::relation,
    },
    proof::late::{Air, BaseTables},
};
use alloc::vec::Vec;
use starkryoshka_field::{Ef, Fp};
use starkryoshka_leanpcs::{
    self as pcs,
    witness::{Input, Message, Witness},
};
use starkryoshka_leanvm_verifier::sponge::{hash_leaf, hash_pair};

struct Trace<'a> {
    base: &'a BaseTables,
    w: &'a Witness,
    starts: Vec<usize>,
}

fn port(r: usize, slot: usize) -> u64 {
    (16 * r + slot + 1) as u64
}

impl Trace<'_> {
    fn fixed(&self, r: usize, col: usize) -> u64 {
        self.base.columns[0][col * HEIGHT + r].as_u64()
    }

    fn value(&self, r: usize, col: usize) -> Fp {
        self.base.columns[1][col * HEIGHT + r]
    }

    fn rows(&self, op: usize) -> impl Iterator<Item = usize> + '_ {
        (0..self.base.rows).filter(move |&r| self.fixed(r, op) == 1)
    }

    fn bits(&self, r: usize) -> u64 {
        (0..64).fold(0, |v, j| v | (self.value(r, j).as_u64() << j))
    }

    fn inputs(&self, kind: Input) -> impl Iterator<Item = (usize, u64)> + '_ {
        self.w
            .cells
            .iter()
            .enumerate()
            .filter(move |(_, c)| c.input == Some(kind))
            .flat_map(move |(id, c)| (0..c.width).map(move |j| (self.starts[id] + j, c.word[j])))
    }

    fn arithmetic(&mut self) {
        let mut at = 0;
        for (id, cell) in self.w.cells.iter().enumerate() {
            self.starts.push(at);
            if let Some(carry) = &cell.carries {
                for _ in carry.chunks(24) {
                    assert_eq!(self.fixed(at, NODE), 1);
                    at += 1;
                }
            } else {
                for j in 0..cell.width {
                    assert_eq!(self.fixed(at, SOURCE), 1);
                    assert_eq!(self.bits(at), cell.word[j]);
                    at += 1;
                }
            }
            assert_eq!(self.fixed(at - 1, 12), id as u64 + 1);
        }
        for (i, edge) in self.w.wires.iter().enumerate() {
            let r = at + i / 4;
            let col = 3 * (i % 4);
            assert_eq!(self.fixed(r, WIRE), 1);
            assert_eq!(self.fixed(r, col), edge.left as u64 + 1);
            assert_eq!(
                self.fixed(r, col + 1),
                edge.right.map_or(0, |v| v as u64 + 1)
            );
            assert_eq!(self.fixed(r, col + 2), edge.output as u64 + 1 + WEIGHT);
        }
        at += self.w.wires.len().div_ceil(4);
        for (i, &(x, y)) in self.w.checks.iter().enumerate() {
            let r = at + i / 4;
            assert_eq!(self.fixed(r, WIRE), 1);
            assert_eq!(self.fixed(r, 36 + i % 4), 1);
            assert_eq!(self.fixed(r, 3 * (i % 4)), x as u64 + 1);
            assert_eq!(self.fixed(r, 3 * (i % 4) + 1), y as u64 + 1);
        }
        assert_eq!(
            self.rows(WIRE).count(),
            self.w.wires.len().div_ceil(4) + self.w.checks.len().div_ceil(4)
        );
    }

    // Two six-byte inputs and their packed outputs occupy slots 0..14.
    fn pack_read(&self, start: usize, byte: usize, src: u64) {
        let r = start + byte / 12;
        let col = byte % 12 + byte % 12 / 6;
        assert_eq!(self.fixed(r, PACK), 1);
        assert_eq!(self.fixed(r, col), src);
        assert_eq!(self.fixed(r, 16 + col), 1);
    }

    // Each PACK reads two groups of six bytes. The leaf sponge absorbs
    // six PACK rows per permutation, with a possibly short final block.
    fn leaf(&self, start: usize, sources: &[usize]) -> usize {
        let mut at = start;
        for group in sources.chunks(9) {
            for (i, &r) in group.iter().enumerate() {
                for j in 0..8 {
                    self.pack_read(at, 8 * i + j, port(r, j));
                }
            }
            let blocks = (8 * group.len()).div_ceil(12);
            let perm = at + blocks;
            assert_eq!(self.fixed(perm, P2), 1);
            for k in 0..(8 * group.len()).div_ceil(6) {
                assert_eq!(self.fixed(perm, k), port(at + k / 2, 6 + 7 * (k % 2)));
            }
            if at != start {
                for j in 12..16 {
                    assert_eq!(self.fixed(perm, j), port(at - 1, j));
                }
            }
            at = perm + 3;
        }
        assert_eq!(self.fixed(at, ADD), 1);
        at
    }

    fn statement(&self, public: &[u64], pvh: &[u8; 32], hash: PublicHash) -> Result<usize> {
        let words = self.inputs(Input::Public).collect::<Vec<_>>();
        assert_eq!(words.iter().map(|&(_, v)| v).collect::<Vec<_>>(), public);
        assert_eq!(
            self.w
                .cells
                .iter()
                .filter(|c| c.input == Some(Input::Public))
                .count(),
            public.len()
        );
        if hash == PublicHash::Keccak256 {
            return self.keccak_statement(&words, pvh);
        }
        let pack = self.rows(PACK).next().ok_or(RvmError::Statement)?;
        let mut sources = alloc::vec![pack - 3];
        for (j, b) in b"index/v1".iter().enumerate() {
            assert_eq!(self.fixed(pack - 3, 32 + j), u64::from(*b));
        }
        assert_eq!(self.fixed(pack - 1, 32), public.len() as u64 + 1);
        sources.extend(words.iter().map(|w| w.0));
        let feed = self.leaf(pack, &sources);
        // PUBLIC contains the canonical digest, not raw K words.
        let rows = self.rows(PUBLIC).collect::<Vec<_>>();
        assert_eq!(rows.len(), 4);
        for (i, &r) in rows.iter().enumerate() {
            assert_eq!(self.fixed(r - 1, CANON), 1);
            assert_eq!(self.fixed(r - 1, 8), port(feed, 8 + i));
            assert_eq!(self.fixed(r, 32 + i), 1);
            for j in 0..8 {
                assert_eq!(self.fixed(r, j), port(r - 1, 7 - j));
                assert_eq!(self.value(r, j).as_u64(), u64::from(pvh[8 * i + j]));
            }
        }
        Ok(rows[3] + 1)
    }

    // Every absorbed byte is a pinned constant or a public source port. The
    // first block enters the parity rows directly, later ones through THETA.
    fn keccak_statement(&self, words: &[(usize, u64)], pvh: &[u8; 32]) -> Result<usize> {
        const RATE: usize = 136;
        let round = self.rows(PARITY).next().ok_or(RvmError::Statement)?;
        let literal = round - 6;
        let mut data = Vec::new();
        for (i, &b) in BLUEPRINT_KECCAK_DOMAIN.iter().enumerate() {
            let r = literal + i / 8;
            assert_eq!(self.fixed(r, FIXED), 1);
            assert_eq!(self.fixed(r, 32 + i % 8), u64::from(b));
            data.push(port(r, i % 8));
        }
        for &(r, _) in words {
            assert_eq!(self.fixed(r, SOURCE), 1);
            data.extend((0..8).map(|j| port(r, j)));
        }
        // Whole words always leave at least eight padding bytes.
        for (r, b) in [(round - 2, 1), (round - 1, 128)] {
            assert_eq!(self.fixed(r, FIXED), 1);
            assert_eq!(self.fixed(r, 32), b);
        }
        let zero = self.fixed(round, 4);
        let source = usize::try_from(zero - 1).map_err(|_| RvmError::Statement)?;
        assert_eq!(source % 16, 0);
        assert_eq!(self.fixed(source / 16, FIXED), 1);
        assert_eq!(self.fixed(source / 16, 32), 0);
        data.push(port(round - 2, 0));
        data.resize(data.len().next_multiple_of(RATE) - 1, zero);
        data.push(port(round - 1, 0));

        let blocks = data.as_chunks::<RATE>().0;
        let rows = self.rows(PUBLIC).collect::<Vec<_>>();
        assert_eq!(rows.len(), 4);
        // Parity, theta, rotations and chi of one permutation.
        let permutation = 24 * (40 + 25 * (8 + 4) + 13 * 8);
        assert_eq!(self.rows(PARITY).count(), blocks.len() * 24 * 40);
        assert_eq!(
            rows[0] - round,
            blocks.len() * permutation + (blocks.len() - 1) * RATE
        );
        // Chi pairs lanes, eight rows per pair.
        let output = |end: usize, i: usize| {
            let r = end - 104 + 8 * (i / 16) + i % 8;
            assert_eq!(self.fixed(r, CHI), 1);
            port(r, 4 * (i / 8 % 2) + 3)
        };
        let mut start = round;
        for (n, block) in blocks.iter().enumerate() {
            let mut state = [zero; 200];
            if n == 0 {
                state[..RATE].copy_from_slice(block);
            } else {
                for (i, lane) in state.iter_mut().enumerate() {
                    *lane = output(start, i);
                }
                for (i, &b) in block.iter().enumerate() {
                    let r = start + i;
                    assert_eq!(self.fixed(r, THETA), 1);
                    for (col, source) in [state[i], b, zero, zero].into_iter().enumerate() {
                        assert_eq!(self.fixed(r, col), source);
                        assert_eq!(self.fixed(r, 16 + col), 1);
                    }
                    state[i] = port(r, 4);
                }
                start += RATE;
            }
            for (i, &source) in state.iter().enumerate() {
                let (lane, byte) = (i / 8, i % 8);
                let r = start + 8 * (lane % 5) + byte;
                assert_eq!(self.fixed(r, PARITY), 1);
                assert_eq!(self.fixed(r, lane / 5), source);
                assert_eq!(self.fixed(r, 16 + lane / 5), 1);
            }
            start += permutation;
        }
        for (i, &r) in rows.iter().enumerate() {
            assert_eq!(r, start + i);
            assert_eq!(self.fixed(r, 32 + i), 1);
            for j in 0..8 {
                assert_eq!(self.fixed(r, j), output(start, 8 * i + j));
                assert_eq!(self.fixed(r, 16 + j), 1);
                assert_eq!(self.value(r, j).as_u64(), u64::from(pvh[8 * i + j]));
            }
        }
        Ok(rows[3] + 1)
    }

    // Literal observations are recorded as None. Locate their two PACK
    // rows independently of the number of witness messages and nonces.
    fn literals(&self, after: usize) -> Result<Vec<usize>> {
        let mut permutations = self.rows(P2).filter(|&r| r >= after);
        let mut literals = Vec::new();
        let mut public = self.inputs(Input::Public);
        for msg in &self.w.messages {
            let perm = permutations.next().ok_or(RvmError::Statement)?;
            // An empty duplex draws another challenge block without
            // absorbing anything. A work nonce has its own permutation.
            let Message::Duplex(block) = msg else {
                continue;
            };
            for (i, id) in block.iter().enumerate() {
                let r = perm - 2 * (block.len() - i);
                assert_eq!(self.fixed(r, PACK), 1);
                assert_eq!(self.fixed(r + 1, PACK), 1);
                if let Some(id) = id {
                    if self.w.cells[*id].input == Some(Input::Public) {
                        assert_eq!(literals.len(), 6);
                        assert_eq!(public.next().map(|pair| pair.0), Some(self.starts[*id]));
                    }
                    for j in 0..8 * self.w.cells[*id].width {
                        self.pack_read(r, j, port(self.starts[*id] + j / 8, j % 8));
                    }
                } else {
                    literals.push(r);
                }
                for k in 0..4 {
                    assert_eq!(
                        self.fixed(perm, 5 * i + k),
                        port(r + k / 2, 6 + 7 * (k % 2))
                    );
                }
            }
        }
        assert!(public.next().is_none());
        Ok(literals)
    }

    fn commitments<const LIGHT: bool>(
        &self,
        vk: &gkr::BlueprintVk<Poseidon2<LIGHT>>,
        start: usize,
    ) -> Result<usize> {
        let index = start + 4 * self.w.digests.len();
        let fixed = index + 6;
        let literal = self.literals(fixed)?;
        for (i, &value) in vk.index_root().iter().enumerate() {
            assert_eq!(self.fixed(index + 4, 32 + i), value.as_u64());
            assert_eq!(self.fixed(index + 5, i), port(index + i, 8));
            assert_eq!(self.fixed(index + 5, 8 + i), port(index + 4, i));
        }
        let key = vk.commitment();
        let values = key
            .as_chunks::<8>()
            .0
            .iter()
            .map(|x| pcs::E::new(u64::from_le_bytes(*x), 0, 0))
            .chain(core::iter::once(vk.header()));
        for (i, word) in values.enumerate() {
            for (j, b) in word.to_bytes().into_iter().enumerate() {
                let src = fixed + 3 * i + j / 8;
                assert_eq!(self.fixed(src, FIXED), 1);
                assert_eq!(self.fixed(src, 32 + j % 8), u64::from(b));
                self.pack_read(literal[i], j, port(src, j % 8));
            }
        }
        // Witness root in the reduction and again in the paired opening,
        // followed by the fixed index root and the remaining WHIR roots.
        let roots = core::iter::once((start, self.w.digests[0]))
            .chain([(start, self.w.digests[0]), (index, vk.index_root())])
            .chain(
                self.w
                    .digests
                    .iter()
                    .enumerate()
                    .skip(1)
                    .map(|(i, d)| (start + 4 * i, *d)),
            );
        assert_eq!(literal.len(), 6 + 2 * roots.clone().count());
        for (k, (base, digest)) in roots.enumerate() {
            for (i, v) in digest.into_iter().enumerate() {
                assert_eq!(self.fixed(base + i, CANON), 1);
                assert_eq!(self.bits(base + i), v.as_u64());
                for j in 0..8 {
                    let byte = 8 * (i % 2) + j;
                    self.pack_read(literal[6 + 2 * k + i / 2], byte, port(base + i, 7 - j));
                }
            }
        }
        Ok(fixed)
    }

    fn openings<const LIGHT: bool>(
        &self,
        vk: &gkr::BlueprintVk<Poseidon2<LIGHT>>,
        start: usize,
    ) -> Result<()> {
        let config =
            pcs::schedule::<Poseidon2<LIGHT>>(vk.committed_n()).map_err(|_| RvmError::Statement)?;
        let count: usize = config.queries.iter().sum();
        let indices = self.inputs(Input::Query).collect::<Vec<_>>();
        assert_eq!(indices.len(), count);
        assert_eq!(self.w.queries.len(), count);
        assert_eq!(self.w.paths.len(), count + config.queries[0]);
        assert_eq!(self.w.digests.len(), config.queries.len());
        let mut leaves = self.inputs(Input::Leaf);
        let mut routes = self.rows(ROUTE);
        // Work checks can use ROTATE before the final challenge draw.
        let draws_end = self.rows(CANON).last().ok_or(RvmError::Statement)?;
        let mut rotations = self.rows(ROTATE).filter(|&r| r > draws_end);
        let mut remaining = vk.committed_n();
        let mut cursor = 0;
        let mut path_id = 0;
        for (level, &queries) in config.queries.iter().enumerate() {
            remaining -= config.folds[level];
            let depth = remaining + config.log_inv_rates[level];
            for paired in 0..=usize::from(level == 0) {
                let (root, root_row) = if paired == 1 {
                    (vk.index_root(), start + 4 * self.w.digests.len())
                } else {
                    (self.w.digests[level], start + 4 * level)
                };
                for i in 0..queries {
                    let (query, position) = indices[cursor + i];
                    let (id, offset, bits) = self.w.queries[cursor + i];
                    assert_eq!(bits, depth);
                    assert_eq!(offset, (i % (192 / depth)) * depth);
                    assert_eq!(self.w.cells[id].input, Some(Input::Challenge));
                    if paired == 0 {
                        self.query(&mut rotations, query, self.starts[id], offset, depth)?;
                    }
                    let path = &self.w.paths[path_id];
                    path_id += 1;
                    assert_eq!(position, path.position);
                    assert_eq!(path.siblings.len(), depth);
                    assert_eq!(path.zeros, 0);
                    let mut sources = Vec::new();
                    for &word in &path.words {
                        let (r, v) = leaves.next().ok_or(RvmError::Statement)?;
                        assert_eq!(v, word);
                        sources.push(r);
                    }
                    let first = routes.next().ok_or(RvmError::Statement)?;
                    let size = path.words.len();
                    let pack = first - 2 - 3 * size.div_ceil(9) - (8 * size).div_ceil(12);
                    assert_eq!(self.leaf(pack, &sources), first - 2);
                    let mut child =
                        hash_leaf(&path.words.iter().copied().map(pcs::K).collect::<Vec<_>>());
                    for (j, &sibling) in path.siblings.iter().enumerate() {
                        let r = first + 5 * j;
                        if j > 0 {
                            assert_eq!(routes.next(), Some(r));
                        }
                        assert_eq!(self.fixed(r, 12), port(query, j / 8));
                        assert_eq!(self.fixed(r, 32 + j % 8), 1);
                        let left = position >> j & 1 == 0;
                        let pair = if left {
                            [child, sibling]
                        } else {
                            [sibling, child]
                        };
                        for (k, &v) in pair.as_flattened().iter().enumerate() {
                            assert_eq!(self.value(r, k), v);
                            assert_eq!(self.fixed(r + 1, k), port(r, k));
                        }
                        for k in 0..4 {
                            assert_eq!(
                                self.fixed(r, 8 + k),
                                port(r - 1 - usize::from(j == 0), 8 + k)
                            );
                        }
                        child = hash_pair(pair[0], pair[1]);
                    }
                    assert_eq!(child, root);
                    let check = first + 5 * depth;
                    assert_eq!(self.fixed(check, ADD), 1);
                    for k in 0..4 {
                        assert_eq!(self.fixed(check, k), port(check - 1, 8 + k));
                        assert_eq!(self.fixed(check, 8 + k), port(root_row + k, 8));
                    }
                }
            }
            cursor += queries;
        }
        assert_eq!(path_id, self.w.paths.len());
        assert!(routes.next().is_none() && rotations.next().is_none() && leaves.next().is_none());
        Ok(())
    }

    fn query(
        &self,
        rotations: &mut impl Iterator<Item = usize>,
        query: usize,
        sample: usize,
        offset: usize,
        depth: usize,
    ) -> Result<()> {
        let mut end = 0;
        for j in (0..depth).step_by(8) {
            let r = rotations.next().ok_or(RvmError::Statement)?;
            end = r + 1;
            let bit = offset + j;
            let col = usize::from(!bit.is_multiple_of(8));
            assert_eq!(self.fixed(r, col), port(sample + bit / 64, bit % 64 / 8));
            if col == 1 && bit / 8 + 1 < 24 {
                assert_eq!(
                    self.fixed(r, 0),
                    port(sample + (bit / 8 + 1) / 8, (bit / 8 + 1) % 8)
                );
            }
            assert_eq!(self.fixed(r, 32 + (8 - bit % 8) % 8), 1);
        }
        for j in 0..8 {
            assert_eq!(self.fixed(end + j / 4, ADD), 1);
            assert_eq!(self.fixed(end + j / 4, 8 + j % 4), port(query, j));
            if j * 8 < depth {
                assert_eq!(
                    self.fixed(end + j / 4, j % 4),
                    port(end - depth.div_ceil(8) + j, 2)
                );
            }
        }
        Ok(())
    }
}

// Alter the pinned key words, then the public hash, on the compiled rows.
fn reject_mutations<const LIGHT: bool>(
    exec: &BlueprintExecution<LIGHT>,
    trace: &Trace,
    fixed: usize,
    hash: PublicHash,
    public: &[u64],
) -> Result<()> {
    let base = trace.base;
    // from_parts recomputes the 40-byte commitment. Mutate each actual
    // fixed word independently, including the fifth word outside the IV.
    let mut rel = relation(exec)?;
    let one = exec.first(base, &rel.point)?;
    let two = exec.second(base, &rel.point, &one, &rel.bus)?;
    for i in 0..5 {
        let mut open = [
            base.columns[0].as_ref(),
            base.columns[1].as_ref(),
            &one,
            &two,
        ]
        .map(|t| row(t, fixed + 3 * i));
        assert_eq!(exec.air().evaluate(&mut Native, &open, &rel), Ef::ZERO);
        for j in 32..40 {
            open[0][j] += Ef::ONE;
            assert_ne!(exec.air().evaluate(&mut Native, &open, &rel), Ef::ZERO);
            open[0][j] -= Ef::ONE;
        }
    }
    // The other mode's digest of the same words must fail on every PUBLIC row.
    let digest = match hash {
        PublicHash::Poseidon2 => PublicHash::Keccak256,
        PublicHash::Keccak256 => PublicHash::Poseidon2,
    }
    .digest(public);
    let digest = crate::proof::lanes(&digest).map(Ef::from_base);
    let own = rel.public;
    for r in trace.rows(PUBLIC) {
        let open = [
            base.columns[0].as_ref(),
            base.columns[1].as_ref(),
            &one,
            &two,
        ]
        .map(|t| row(t, r));
        assert_eq!(exec.air().evaluate(&mut Native, &open, &rel), Ef::ZERO);
        rel.public[5..].copy_from_slice(&digest);
        assert_ne!(exec.air().evaluate(&mut Native, &open, &rel), Ef::ZERO);
        rel.public = own;
    }
    Ok(())
}

pub(super) fn check<const LIGHT: bool>(hash: PublicHash) -> Result<()> {
    let mut c = gkr::edsl::CircuitBuilder::new();
    let words = core::array::from_fn::<_, 10, _>(|_| c.public_word64());
    let digest = c.keccak256(&words);
    let expected = c.public_digest();
    c.assert_eq_digest(digest, expected);
    let bp = c.compile().map_err(|_| RvmError::Statement)?;
    let mut public = (1..=10u64).collect::<Vec<_>>();
    let bytes = public
        .iter()
        .flat_map(|x| x.to_le_bytes())
        .collect::<Vec<_>>();
    let block = pcs::sponge_block(&bytes, 1);
    public.extend(
        block[..32]
            .as_chunks::<8>()
            .0
            .iter()
            .map(|x| u64::from_le_bytes(*x)),
    );
    let key = bp
        .preprocess::<Poseidon2<LIGHT>>()
        .map_err(|_| RvmError::Statement)?;
    let vk = key.vk();
    let inputs = gkr::blueprint::Inputs {
        words: Vec::new(),
        bits: Vec::new(),
    };
    let proof = key
        .prove_succinct(&inputs, &public)
        .map_err(|_| RvmError::Relation)?;
    let exec = BlueprintExecution::<LIGHT>::with_public_hash(vk, &public, &proof, hash)?;
    assert_eq!(exec.pvh, hash.digest(&public));
    assert_eq!(exec.w.digests[0], proof.proof.root);
    for i in 0..public.len() {
        let mut changed = public.clone();
        changed[i] ^= 1;
        assert_ne!(hash.digest(&changed), exec.pvh);
        assert!(BlueprintExecution::<LIGHT>::with_public_hash(vk, &changed, &proof, hash).is_err());
    }
    for i in 0..4 {
        let mut altered = proof.clone();
        altered.proof.root[i] += Fp::ONE;
        assert!(
            BlueprintExecution::<LIGHT>::with_public_hash(vk, &public, &altered, hash).is_err()
        );
        let mut index = vk.index_root();
        index[i] += Fp::ONE;
        let other = gkr::BlueprintVk::from_parts(
            bp.verifying_key(),
            index,
            bp.batch_size(),
            0,
            public.len(),
            vk.index_n(),
        )
        .map_err(|_| RvmError::Statement)?;
        assert!(
            BlueprintExecution::<LIGHT>::with_public_hash(other, &public, &proof, hash).is_err()
        );
    }
    let base = exec.base()?;
    let mut trace = Trace {
        base: &base,
        w: &exec.w,
        starts: Vec::new(),
    };
    trace.arithmetic();
    let start = trace.statement(&public, &exec.pvh, hash)?;
    let fixed = trace.commitments(&vk, start)?;
    trace.openings(&vk, start)?;

    reject_mutations(&exec, &trace, fixed, hash, &public)?;
    super::std::println!(
        "{:?} {hash:?}: {} public words, {} queries, {} paths, {} rows",
        exec.air(),
        public.len(),
        exec.w.queries.len(),
        exec.w.paths.len(),
        base.rows
    );
    Ok(())
}
