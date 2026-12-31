//! Same compact binary tree layout and word packing as the device. Compare
//! against the verifier's scalar tree, including the exact sibling order.
use crate::paths::offsets;
use rayon::prelude::*;
use starkryoshka_field::Fp;
use starkryoshka_leanvm_verifier::{
    E, K, VerifierError,
    opening::{ACCELERATOR, Accelerator, Resident},
    sponge::{OuterDigest as Digest, Sponge, hash_leaf, hash_pair},
};
use starkryoshka_transcript::poseidon2::Poseidon2;

struct Mock;
struct Nodes(Vec<Digest>, Vec<u64>, usize);

fn leaf(row: &[u64]) -> Digest {
    let mut s = [Fp::ZERO; 16];
    s[12] = Fp::from_u64(0x4c45414e00000001);
    s[13] = Fp::from_u64(row.len() as u64);
    let mut first = [Fp::ZERO; 4];
    for chunk in row.chunks(9) {
        let mut block = [0; 9];
        block[..chunk.len()].copy_from_slice(chunk);
        for (dst, &[a, b, c]) in s[..12]
            .as_chunks_mut::<4>()
            .0
            .iter_mut()
            .zip(block.as_chunks::<3>().0)
        {
            *dst = [
                a & 0xffffffffffff,
                (a >> 48) | ((b & 0xffffffff) << 16),
                (b >> 32) | ((c & 65535) << 32),
                c >> 16,
            ]
            .map(Fp::from_u64);
        }
        first.copy_from_slice(&s[..4]);
        Poseidon2::permute(&mut s);
    }
    std::array::from_fn(|i| s[i] + first[i])
}
impl Resident for Nodes {
    fn rows(&self, ids: &[usize]) -> Result<Vec<u64>, VerifierError> {
        Ok(ids
            .iter()
            .flat_map(|&i| self.1[i * self.2..(i + 1) * self.2].iter().copied())
            .collect())
    }
    fn root(&self) -> Digest {
        *self.0.last().unwrap()
    }
    fn siblings(&self, ids: &[usize]) -> Result<Vec<Digest>, VerifierError> {
        let ids: Vec<_> = ids.iter().map(|&i| i as u64).collect();
        let leaves = self.0.len().div_ceil(2) as u64;
        let offsets = offsets(leaves, leaves, 2, &ids).unwrap();
        Ok(offsets.into_iter().map(|i| self.0[i as usize]).collect())
    }
}
fn transform(message: &[u64], width: usize, mu: usize, basis: &[u64]) -> Vec<u64> {
    let depth = basis.len() / mu;
    let mut code = message.repeat(1 << (depth - mu));
    let offset = if width == 64 { 4 } else { 0 };
    let twist = |bit: usize, mut group: usize| {
        let mut x = 0;
        while group != 0 {
            x ^= basis[(bit + 1 + group.trailing_zeros() as usize) * mu + bit];
            group &= group - 1;
        }
        x
    };
    let mut pass = |low: usize, layers: usize, bits: usize| {
        let size = 1 << layers;
        code.par_chunks_mut((width * size) << low)
            .enumerate()
            .for_each(|(group, tile)| {
                for level in 0..layers {
                    let step = (size >> (level + 1)) << low;
                    for j in 0..1 << level {
                        let t = twist(low + layers - 1 - level, (group << level) + j);
                        let mut table = [0u64; 2048];
                        for digit in 0..64 / bits {
                            let shift = digit * bits;
                            let hi = if shift == 0 { 0 } else { t >> (64 - shift) };
                            let mut x = (t << shift) ^ hi ^ (hi << 1) ^ (hi << 3) ^ (hi << 4);
                            let base = digit << bits;
                            for k in 0..bits {
                                for i in 0..1 << k {
                                    table[base + (1 << k) + i] = table[base + i] ^ x;
                                }
                                x = (x << 1) ^ (0x1b * (x >> 63));
                            }
                        }
                        for row in 0..step {
                            let a = (j * 2 * step + row) * width + offset;
                            for i in a..a + 48 {
                                let b = i + step * width;
                                let mut v = tile[b];
                                for d in 0..64 / bits {
                                    tile[i] ^=
                                        table[(d << bits) + ((v as usize) & ((1 << bits) - 1))];
                                    v >>= bits;
                                }
                                tile[b] ^= tile[i];
                            }
                        }
                    }
                }
            });
    };
    for bit in (8..mu).rev() {
        pass(bit, 1, 8);
    }
    for low in [4, 0] {
        pass(low, (mu - low).min(4), 4);
    }
    code
}

fn build(rows: Vec<u64>, width: usize) -> Box<dyn Resident> {
    let mut nodes: Vec<_> = rows.par_chunks_exact(width).map(leaf).collect();
    let mut start = 0;
    while start + 1 < nodes.len() {
        let end = nodes.len();
        let parents: Vec<_> = nodes[start..]
            .par_chunks_exact(2)
            .map(|p| {
                let mut s = [Fp::ZERO; 16];
                s[..4].copy_from_slice(&p[0]);
                s[4..8].copy_from_slice(&p[1]);
                s[12] = Fp::from_u64(0x4c45414e00000002);
                Poseidon2::permute(&mut s);
                std::array::from_fn(|k| s[k] + p[0][k])
            })
            .collect();
        nodes.extend(parents);
        start = end;
    }
    Box::new(Nodes(nodes, rows, width))
}
impl Accelerator for Mock {
    fn encode_tree(
        &self,
        message: &[u64],
        width: usize,
        mu: usize,
        basis: &[u64],
    ) -> Result<Option<Box<dyn Resident>>, VerifierError> {
        Ok(Some(build(transform(message, width, mu, basis), width)))
    }
    fn tree(&self, rows: &[u64], width: usize) -> Result<Option<Box<dyn Resident>>, VerifierError> {
        Ok(Some(build(rows.to_vec(), width)))
    }
    fn grind(&self, cap: Digest, mask: u64) -> Result<Option<u64>, VerifierError> {
        Ok((0..=u64::MAX).find(|&n| {
            let mut s = [Fp::ZERO; 16];
            s[12..].copy_from_slice(&cap);
            s[0] = Fp::from_u64(n & 0xffffffffffff);
            s[1] = Fp::from_u64(n >> 48);
            s[4] = Fp::from_u64(4);
            Poseidon2::permute(&mut s);
            s[0].as_u64() & mask == 0
        }))
    }
}

pub fn compare() {
    let a = ACCELERATOR.get().unwrap();
    for width in [48, 64] {
        let rows: Vec<_> = (0..width * 16)
            .map(|i| u64::MAX - (i as u64).wrapping_mul(0x123456789abcdef))
            .collect();
        let tree = a.tree(&rows, width).unwrap().unwrap();
        let mut hashes = [Digest::default(); 32];
        for (dst, row) in hashes[16..].iter_mut().zip(rows.chunks_exact(width)) {
            *dst = hash_leaf(&row.iter().copied().map(K).collect::<Vec<_>>());
        }
        for i in (1..16).rev() {
            hashes[i] = hash_pair(hashes[2 * i], hashes[2 * i + 1]);
        }
        assert_eq!(
            tree.rows(&[0, 4, 15]).unwrap(),
            [
                &rows[..width],
                &rows[4 * width..5 * width],
                &rows[15 * width..]
            ]
            .concat()
        );
        assert_eq!(tree.root(), hashes[1]);
        assert_eq!(
            tree.siblings(&[0, 1, 4, 15]).unwrap(),
            [21, 30, 9, 11, 14, 6].map(|i| hashes[i])
        );
    }
    for (width, mu) in [(48, 5), (48, 9), (64, 10)] {
        let seed = |i: usize| (i as u64 + 1).wrapping_mul(0xbca93274197a510d);
        let message: Vec<_> = (0..width << mu).map(seed).collect();
        let basis: Vec<_> = (0..(mu + 1) * mu).map(seed).collect();
        let expected = transform(&message, width, mu, &basis);
        let tree = a.encode_tree(&message, width, mu, &basis).unwrap().unwrap();
        let ids: Vec<_> = (0..1 << (mu + 1)).collect();
        assert_eq!(tree.rows(&ids).unwrap(), expected);
    }
    let mut sponge = Sponge::new([7; 4], [11; 4]);
    sponge.observe(E::new(12, 34, 56));
    let mut native = sponge.clone();
    let nonce = (0..)
        .find(|&n| native.clone().absorb_nonce(E::new(n, 0, 0)) & 255 == 0)
        .unwrap();
    native.absorb_nonce(E::new(nonce, 0, 0));
    assert_eq!(sponge.grind(255).unwrap().limbs(), [nonce, 0, 0]);
    for _ in 0..3 {
        assert_eq!(native.sample().limbs(), sponge.sample().limbs());
    }
}
#[test]
fn guest_tree_and_pending_nonce() {
    assert!(ACCELERATOR.set(Box::new(Mock)).is_ok());
    compare();
}

// Run alone in a fresh process, without the tiny-tree mock registered above.
#[test]
#[ignore = "builds the full leanVM level-zero tree, run separately in release"]
fn cached_guest_opening() -> crate::Result<()> {
    use starkryoshka_leanvm_verifier::{opening::Guest, vectors};
    use starkryoshka_rvm::leanvm::Execution;
    use starkryoshka_transcript::poseidon2::encode;
    assert!(ACCELERATOR.set(Box::new(Mock)).is_ok());
    let claims = vectors::claims().unwrap();
    let start = std::time::Instant::now();
    let guest = Guest::new(vectors::guest_words().unwrap(), *vectors::GUEST_IV)?;
    assert_eq!(encode(guest.root()), vectors::OPENING[..32]);
    let mut timer = start;
    for pass in ["cold", "warm"] {
        let (exec, bytes) = Execution::with_guest(vectors::PROOF, &claims, &guest)?;
        assert!(bytes == vectors::OPENING[32..]);
        let key = include_bytes!("../../../core/l1-verifier/fixtures/leanvm.key");
        assert_eq!(exec.pvh, key[key.len() - 32..]);
        eprintln!("leanVM {pass} guest + witness {:?}", timer.elapsed());
        timer = std::time::Instant::now();
    }
    // The program is unchanged, but a different aggregate must drive new
    // transcript-dependent trees and queries.
    let claims =
        starkryoshka_leanvm_verifier::AggregateClaims::from_bytes(vectors::SECOND_CLAIMS).unwrap();
    let second = include_bytes!("../../../adapters/leanvm-verifier/fixtures/leanvm_second.opening");
    let (_, bytes) = Execution::with_guest(vectors::SECOND_PROOF, &claims, &guest)?;
    assert_eq!(encode(guest.root()), second[..32]);
    assert!(bytes == second[32..]);
    assert!(bytes != vectors::OPENING[32..]);
    Ok(())
}

#[test]
fn binary_fft_matches_scalar() {
    for (width, mu) in [(48, 5), (48, 9), (64, 10)] {
        let seed = |i: usize| (i as u64 + 1).wrapping_mul(0xbca93274197a510d);
        let message: Vec<_> = (0..width << mu).map(seed).collect();
        let basis: Vec<_> = (0..(mu + 1) * mu).map(seed).collect();
        let mut expected = message.repeat(2);
        for bit in (0..mu).rev() {
            for (group, block) in expected.chunks_exact_mut(width << (bit + 1)).enumerate() {
                let mut t = 0;
                for j in 0..mu - bit {
                    if group & (1 << j) != 0 {
                        t ^= basis[(bit + 1 + j) * mu + bit];
                    }
                }
                for i in 0..width << bit {
                    if width == 64 && !(4..52).contains(&(i % width)) {
                        continue;
                    }
                    let j = i + (width << bit);
                    block[i] ^= (K(block[j]) * K(t)).limb();
                    block[j] ^= block[i];
                }
            }
        }
        let got = transform(&message, width, mu, &basis);
        assert_eq!(got.iter().zip(&expected).position(|(a, b)| a != b), None);
    }
}
