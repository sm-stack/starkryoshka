//! PIL2 transcript, cap authentication, OOD quotient and DEEP-FRI.
//! The transport order is fixed by the release `VerifierInfo`.
use super::{Builder, Digest, Ext, Fp, ONE, RvmError, Vec, Wire, ZERO, tables};
use crate::air::M4;
use proofman_fields::{Goldilocks, Poseidon2_8, Poseidon2Constants};
use zisk_verifier::VADCOP_FINAL_VK_POSEIDON2;

const QUERIES: usize = 54;
const STEPS: [usize; 5] = [20, 16, 12, 8, 5];

struct Tree<'a> {
    leaves: &'a [u64],
    paths: &'a [u64],
    cap: &'a [u64],
    bits: usize,
}

fn take<'a>(input: &mut &'a [u64], size: usize) -> &'a [u64] {
    let (head, tail) = input.split_at(size);
    *input = tail;
    head
}

impl<'a> Tree<'a> {
    fn parse(input: &mut &'a [u64], width: usize, bits: usize) -> Self {
        Self {
            leaves: take(input, QUERIES * width),
            paths: take(input, QUERIES * 12 * (bits.div_ceil(2) - 2)),
            cap: take(input, 64),
            bits,
        }
    }

    fn open(&self, b: &mut Builder, root: Digest, queries: &[Wire]) -> Vec<Vec<Wire>> {
        let size = if self.bits.is_multiple_of(2) { 64 } else { 32 };
        let mut cap = b.wires(&self.cap[..size]);
        let mut upper = [0; 16];
        for (i, words) in cap.as_chunks::<16>().0.iter().enumerate() {
            upper[4 * i..4 * i + 4].copy_from_slice(&b.permute(*words)[..4]);
        }
        let actual = b.permute(upper);
        b.equal(root, head(&actual));
        cap.resize(64, 0);
        let width = self.leaves.len() / QUERIES;
        let depth = self.bits.div_ceil(2) - 2;
        let mut result = Vec::with_capacity(QUERIES);
        for (q, query) in queries.as_chunks::<20>().0.iter().enumerate() {
            let leaf = b.wires(&self.leaves[q * width..(q + 1) * width]);
            let mut node = b.hash(&leaf);
            for j in 0..depth {
                let bits = &query[2 * j..];
                let index = b.digit(bits);
                let offset = (q * depth + j) * 12;
                let siblings = &self.paths[offset..offset + 12];
                // Expand to four children at fixed addresses. SELECT
                // constrains the position of the previous digest.
                let children = core::array::from_fn(|k| {
                    let value = match (k / 4).cmp(&index) {
                        core::cmp::Ordering::Equal => b.values[node[k % 4]],
                        core::cmp::Ordering::Less => Fp::from_u64(siblings[k]),
                        core::cmp::Ordering::Greater => Fp::from_u64(siblings[k - 4]),
                    };
                    b.wire(value)
                });
                let selected = b.select(children, bits);
                b.equal(selected, node);
                node = head(&b.permute(children));
            }
            let bits = &query[2 * depth..self.bits];
            let high = [bits[2], bits.get(3).copied().unwrap_or(0)];
            let groups: [Digest; 4] =
                core::array::from_fn(|i| b.select(head(&cap[16 * i..]), bits));
            let expected = b.select(head(groups.as_flattened()), &high);
            b.equal(node, expected);
            result.push(leaf);
        }
        result
    }
}

fn head<const N: usize>(xs: &[Wire]) -> [Wire; N] {
    core::array::from_fn(|i| xs[i])
}

impl Builder {
    fn digit(&self, bits: &[Wire]) -> usize {
        usize::from(self.values[bits[0]] == Fp::ONE)
            + 2 * usize::from(self.values[bits[1]] == Fp::ONE)
    }
    fn wires(&mut self, xs: &[u64]) -> Vec<Wire> {
        xs.iter().map(|&x| self.wire(Fp::from_u64(x))).collect()
    }
    fn absorb(&mut self, capacity: Digest, input: &[Wire]) -> [Wire; 16] {
        let mut state = [0; 16];
        state[..input.len()].copy_from_slice(input);
        state[12..].copy_from_slice(&capacity);
        self.permute(state)
    }
    fn hash(&mut self, words: &[Wire]) -> Digest {
        words
            .chunks(12)
            .fold([0; 4], |c, v| head(&self.absorb(c, v)))
    }
    fn mix8(&mut self, s: [Wire; 8]) -> [Wire; 8] {
        let blocks: [_; 8] = core::array::from_fn(|i| {
            (0..4).fold(0, |acc, j| {
                let c = self.constant(M4[i % 4][j]);
                self.base(s[i / 4 * 4 + j], c, acc)
            })
        });
        let two = self.constant(2);
        core::array::from_fn(|i| self.base(blocks[i], two, blocks[i ^ 4]))
    }
    fn grinding(&mut self, input: [Wire; 4], constants: &[u64]) -> Result<(), RvmError> {
        let mut s = [0; 8];
        s[..4].copy_from_slice(&input);
        s = self.mix8(s);
        let mut keys = constants.iter();
        for round in 0..30 {
            let partial = (4..26).contains(&round);
            for v in s.iter_mut().take(if partial { 1 } else { 8 }) {
                let c = self.constant(*keys.next().ok_or(RvmError::Encoding)?);
                let x = self.base(*v, 1, c);
                let square = self.base(x, x, 0);
                let cube = self.base(square, x, 0);
                let sixth = self.base(cube, cube, 0);
                *v = self.base(sixth, x, 0);
            }
            if partial {
                let sum = s.iter().fold(0, |acc, &v| self.base(v, 1, acc));
                for (v, &d) in s.iter_mut().zip(Poseidon2_8::DIAG) {
                    let c = self.constant(d);
                    *v = self.base(*v, c, sum);
                }
            } else {
                s = self.mix8(s);
            }
        }
        if keys.next().is_some() {
            return Err(RvmError::Encoding);
        }
        self.bits(s[0], 42);
        Ok(())
    }

    fn transcript(
        &mut self,
        publics: &[Wire],
        roots: &[Digest; 8],
        evals: &[Ext],
        terminal: &[Ext],
        nonce: Wire,
    ) -> Result<([Ext; 11], Vec<Wire>), RvmError> {
        let mut c = [ZERO; 11];
        let pub_hash = self.hash(publics);
        let prefix = [roots[0], pub_hash, roots[1]];
        let mut state = self.absorb([0; 4], prefix.as_flattened());
        c[0] = head(&state);
        c[1] = head(&state[3..]);
        let evaluations = self.hash(evals.as_flattened());
        let final_hash = self.hash(terminal.as_flattened());
        for (slot, root) in [
            (2, roots[2]),
            (3, roots[3]),
            (4, evaluations),
            (6, roots[4]),
            (7, roots[5]),
            (8, roots[6]),
            (9, roots[7]),
            (10, final_hash),
        ] {
            state = self.absorb(head(&state), &root);
            c[slot] = head(&state);
            if slot == 4 {
                c[5] = head(&state[3..]);
            }
        }
        let [x, y, z] = c[10];
        let seed = [x, y, z, nonce];
        self.grinding(seed, Poseidon2_8::RC)?;
        let first = self.absorb([0; 4], &seed);
        let second = self.absorb(head(&first), &[]);
        let mut bits = Vec::new();
        for w in first
            .into_iter()
            .chain(second)
            .take((20 * QUERIES).div_ceil(63))
        {
            bits.extend_from_slice(&self.bits(w, 64)[..63]);
        }
        bits.truncate(20 * QUERIES);
        Ok((c, bits))
    }

    fn quotient(&mut self, publics: &[Wire], c: &[Ext; 11], evals: &[Ext]) {
        let xn = (0..16).fold(c[3], |x, _| self.mul(x, x));
        let z = self.sub(xn, ONE);
        let inv = self.inverse(z);
        // Registers mirror scripts/zisk_air.py. Operations are fixed by
        // the release verifier, never read from the submitted proof.
        let mut regs = alloc::vec![ZERO;45];
        regs.extend_from_slice(evals);
        regs.extend(publics.iter().map(|&x| [x, 0, 0]));
        regs.extend_from_slice(c);
        regs.push(inv);
        for &raw in tables::CONSTANTS.as_chunks::<8>().0 {
            regs.push([self.constant(u64::from_le_bytes(raw)), 0, 0]);
        }
        for &[dst, op, a, b, d, e] in tables::CODE.as_chunks::<6>().0 {
            let x = regs[usize::from(u16::from_le_bytes([a, b]))];
            let y = regs[usize::from(u16::from_le_bytes([d, e]))];
            regs[usize::from(dst)] = match op {
                0 => self.fma(x, ONE, y),
                1 => self.sub(x, y),
                _ => self.mul(x, y),
            };
        }
        let claimed = evals[102..109]
            .iter()
            .rev()
            .fold(ZERO, |acc, &v| self.fma(acc, xn, v));
        self.equal(regs[0], claimed);
    }

    fn domain(&mut self, log: usize, bits: &[Wire], inverse: bool) -> Wire {
        let mut shift = Fp::from_u64(Goldilocks::SHIFT).pow(1 << (20 - log));
        let mut root = Fp::from_u64(Goldilocks::W[log]);
        if inverse {
            root = root.inv().unwrap_or_default();
            shift = shift.inv().unwrap_or_default();
        }
        let mut x = self.constant(shift.as_u64());
        for &bit in bits {
            let delta = self.constant((root - Fp::ONE).as_u64());
            let factor = self.base(bit, delta, 1);
            x = self.base(x, factor, 0);
            root *= root;
        }
        x
    }

    fn deep(
        &mut self,
        values: &[Vec<Vec<Wire>>],
        q: usize,
        bits: &[Wire],
        c: &[Ext; 11],
        evals: &[Ext],
        powers: &[Ext],
    ) -> Ext {
        let x = [self.domain(20, bits, false), 0, 0];
        let map = tables::OPENINGS;
        let mut refs = map[5..].as_chunks::<4>().0.iter().zip(evals);
        let mut fri = ZERO;
        for (i, &count) in map[..5].iter().enumerate() {
            let mut acc = ZERO;
            for (&[bucket, offset, dim, col], &evaluation) in refs.by_ref().take(usize::from(count))
            {
                let leaf = &values[usize::from(bucket)][q][usize::from(offset)..];
                let v = if dim == 1 {
                    [leaf[0], 0, 0]
                } else {
                    head(leaf)
                };
                let delta = self.sub(v, evaluation);
                acc = self.fma(delta, powers[usize::from(col)], acc);
            }
            let w = Fp::from_u64(Goldilocks::W[16]).pow((65534 + i as u64) % 65536);
            let factor = self.constant(w.as_u64());
            let point = self.mul(c[3], [factor, 0, 0]);
            let denom = self.sub(x, point);
            let inv = self.inverse(denom);
            let scaled = self.mul(acc, inv);
            fri = self.fma(fri, c[4], scaled);
        }
        fri
    }

    fn intt(&mut self, input: &[Ext]) -> Vec<Ext> {
        let n = input.len();
        let mut v: Vec<_> = (0..n)
            .map(|i| input[i.reverse_bits() >> (usize::BITS - n.ilog2())])
            .collect();
        for j in 1..=n.ilog2() {
            let block = 1 << j;
            let omega = Fp::from_u64(Goldilocks::W[j as usize])
                .inv()
                .unwrap_or_default();
            for chunk in v.chunks_exact_mut(block) {
                let (lo, hi) = chunk.split_at_mut(block / 2);
                let mut twiddle = Fp::ONE;
                for (a, b) in lo.iter_mut().zip(hi) {
                    let w = self.constant(twiddle.as_u64());
                    let minus = self.constant((-twiddle).as_u64());
                    (*a, *b) = (self.fma(*b, [w, 0, 0], *a), self.fma(*b, [minus, 0, 0], *a));
                    twiddle *= omega;
                }
            }
        }
        let inverse = self.constant(Fp::from_u64(n as u64).inv().unwrap_or_default().as_u64());
        v.iter().map(|&x| self.mul(x, [inverse, 0, 0])).collect()
    }

    fn pick(&mut self, values: &[Ext], bits: &[Wire]) -> Ext {
        let mut level: Vec<Digest> = values.iter().map(|&[a, b, c]| [a, b, c, 0]).collect();
        for pair in bits.chunks(2) {
            let selector = [pair[0], pair.get(1).copied().unwrap_or(0)];
            level.resize(level.len().next_multiple_of(4), [0; 4]);
            level = level
                .as_chunks::<4>()
                .0
                .iter()
                .map(|group| self.select(head(group.as_flattened()), &selector))
                .collect();
        }
        head(&level[0])
    }

    fn folds(
        &mut self,
        values: &[Vec<Vec<Wire>>],
        q: usize,
        bits: &[Wire],
        c: &[Ext; 11],
        terminal: &[Ext],
        mut value: Ext,
    ) {
        for (j, step) in STEPS.windows(2).enumerate() {
            let (prev, next) = (step[0], step[1]);
            let leaf = values[4 + j][q].as_chunks::<3>().0;
            let selected = self.pick(leaf, &bits[next..prev]);
            self.equal(value, selected);
            let sinv = self.domain(prev, &bits[..next], true);
            let challenge = self.mul(c[6 + j], [sinv, 0, 0]);
            value = self
                .intt(leaf)
                .iter()
                .rev()
                .fold(ZERO, |acc, &coeff| self.fma(acc, challenge, coeff));
        }
        let expected = self.pick(terminal, &bits[..5]);
        self.equal(value, expected);
    }

    pub(super) fn run(&mut self, rom: [u64; 4], words: &[u64]) -> Result<Digest, RvmError> {
        tables::validate(tables::CODE, tables::CONSTANTS, tables::OPENINGS)?;
        let mut input = &words[7..words.len() - 5];
        let outputs = self.wires(take(&mut input, 64));
        for &word in &outputs {
            self.bits(word, 32);
        }
        let mut publics = alloc::vec![1];
        publics.extend(rom.map(|v| self.constant(v)));
        publics.extend(&outputs);
        let mut roots = [[0; 4]; 8];
        roots[0] = VADCOP_FINAL_VK_POSEIDON2.map(|v| self.constant(v));
        for root in &mut roots[1..4] {
            *root = head(&self.wires(take(&mut input, 4)));
        }
        let evals = self.wires(take(&mut input, 390));
        let evals = evals.as_chunks::<3>().0;
        let mut trees: Vec<_> = tables::WIDTHS
            .map(|w| Tree::parse(&mut input, w, 20))
            .into();
        for root in &mut roots[4..] {
            *root = head(&self.wires(take(&mut input, 4)));
        }
        for step in STEPS.windows(2) {
            trees.push(Tree::parse(&mut input, 3 << (step[0] - step[1]), step[1]));
        }
        let terminal = self.wires(take(&mut input, 96));
        let terminal = terminal.as_chunks::<3>().0;
        let &[nonce] = input else {
            return Err(RvmError::Encoding);
        };
        let nonce = self.wire(Fp::from_u64(nonce));
        let (c, bits) = self.transcript(&publics, &roots, evals, terminal, nonce)?;
        self.quotient(&publics, &c, evals);
        let values: Vec<_> = trees
            .iter()
            .zip(roots)
            .map(|(t, r)| t.open(self, r, &bits))
            .collect();
        let mut powers = [ONE; 130];
        for i in 1..powers.len() {
            powers[i] = self.mul(powers[i - 1], c[5]);
        }
        for (q, query) in bits.as_chunks::<20>().0.iter().enumerate() {
            let deep = self.deep(&values, q, query, &c, evals, &powers);
            self.folds(&values, q, query, &c, terminal, deep);
        }
        for &high in &self.intt(terminal)[2..] {
            self.equal(high, ZERO);
        }
        let mut message = alloc::vec![self.constant(crate::OUTPUT_DOMAIN)];
        message.extend(outputs);
        Ok(self.hash(&message))
    }
}

#[cfg(test)]
mod tests {
    use super::{Builder, Poseidon2_8, Poseidon2Constants, RvmError};

    #[test]
    fn missing_grinding_round_constant() {
        let mut builder = Builder::default();
        builder.constant(0);
        builder.constant(1);
        let keys = Poseidon2_8::RC;
        assert_eq!(
            builder.grinding([0; 4], &keys[..keys.len() - 1]),
            Err(RvmError::Encoding)
        );
    }
}
