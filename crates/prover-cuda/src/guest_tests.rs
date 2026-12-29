//! Same compact binary tree layout and word packing as the device. Compare
//! against the verifier's scalar tree, including the exact sibling order.
use crate::paths::offsets;
use starkryoshka_field::Fp;
use starkryoshka_leanvm_verifier::{
    E, K, VerifierError,
    opening::{ACCELERATOR, Accelerator, Resident},
    sponge::{OuterDigest as Digest, Sponge, hash_leaf, hash_pair},
};
use starkryoshka_transcript::poseidon2::Poseidon2;

struct Mock;
struct Nodes(Vec<Digest>);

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
    fn root(&self) -> Digest {
        *self.0.last().unwrap()
    }
    fn siblings(&self, ids: &[usize]) -> Result<Vec<Digest>, VerifierError> {
        let ids: Vec<_> = ids.iter().map(|&i| i as u64).collect();
        let offsets = offsets(self.0.len().div_ceil(2) as u64, 2, &ids).unwrap();
        Ok(offsets.into_iter().map(|i| self.0[i as usize]).collect())
    }
}
impl Accelerator for Mock {
    fn tree(&self, rows: &[u64], width: usize) -> Result<Option<Box<dyn Resident>>, VerifierError> {
        let mut nodes: Vec<_> = rows.chunks_exact(width).map(leaf).collect();
        let mut start = 0;
        while start + 1 < nodes.len() {
            let end = nodes.len();
            for j in (start..end).step_by(2) {
                let mut s = [Fp::ZERO; 16];
                s[..4].copy_from_slice(&nodes[j]);
                s[4..8].copy_from_slice(&nodes[j + 1]);
                s[12] = Fp::from_u64(0x4c45414e00000002);
                Poseidon2::permute(&mut s);
                nodes.push(std::array::from_fn(|k| s[k] + nodes[j][k]));
            }
            start = end;
        }
        Ok(Some(Box::new(Nodes(nodes))))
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
        assert_eq!(tree.root(), hashes[1]);
        assert_eq!(
            tree.siblings(&[0, 1, 4, 15]).unwrap(),
            [21, 30, 9, 11, 14, 6].map(|i| hashes[i])
        );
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
