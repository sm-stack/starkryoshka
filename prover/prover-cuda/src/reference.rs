//! CPU oracles and the exact word layouts consumed by bench.cu.
use crate::Result;
use starkryoshka_field::{Ef, Fp, MODULUS};
use starkryoshka_rvm::{
    gadgets,
    layout::{DEGREE, p2, sel},
    proof::{AUX_OPENINGS, MAIN_OPENINGS},
};

pub fn words(bytes: &[u8]) -> Vec<u64> {
    let (chunks, tail) = bytes.as_chunks::<8>();
    assert!(tail.is_empty());
    chunks.iter().copied().map(u64::from_le_bytes).collect()
}
pub fn lanes(v: &[Fp]) -> Vec<u64> {
    v.iter().map(|x| x.as_u64()).collect()
}

pub fn input(len: usize) -> Vec<Fp> {
    // Include the full cross-product of boundary cases in the base mul pairs.
    let edge = [
        0,
        1,
        2,
        0xffff_ffff,
        1 << 32,
        1 << 63,
        MODULUS - 2,
        MODULUS - 1,
    ];
    let mut seed = 0xface_cafe_0123_4567u64;
    (0..len)
        .map(|i| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            Fp::from_u64(if i < 128 {
                edge[if i % 2 == 0 { i / 16 } else { i / 2 % 8 }]
            } else {
                seed
            })
        })
        .collect()
}

pub fn grind_frame(state: &[u8; 32], round: u32) -> Vec<u64> {
    let mut data = vec![6];
    data.extend(3u32.to_be_bytes());
    for part in [&state[..], &round.to_be_bytes(), &[0; 8]] {
        data.extend((part.len() as u32).to_be_bytes());
        data.extend(part);
    }
    data.push(1);
    data.resize(136, 0);
    data[135] = 128;
    words(&data)
}

// The generic DIF path also handles odd coefficient exponents, including
// leanVM's (25,28), (21,26), (17,24) and (13,22).
pub fn supports_domain(a: u32, b: u32) -> bool {
    (10..=26).contains(&a) && (18..=28).contains(&b) && b.is_multiple_of(2) && b > a && b - a <= 12
}

// Stages fused into the scaling pass. The other passes are radix 16, down
// to a shared-memory tile of ten stages.
pub const LEADS: [&str; 5] = [
    "scale_cosets",
    "scale_dif2",
    "scale_dif4",
    "scale_dif8",
    "scale_dif16",
];
pub fn lead(a: u32) -> u32 {
    if a == 10 { 0 } else { (a - 11) % 4 + 1 }
}

// Split i into low and high halves so shift^i costs one multiply and
// the power table takes O(R sqrt(n)) words, even at the largest blowup.
pub fn shifts(a: u32, b: u32) -> Result<Vec<u64>> {
    let low = 1usize << (a / 2);
    let high = (1usize << a) / low;
    let rate = 1usize << (b - a);
    let mut out = Vec::with_capacity((low + high) * rate);
    let w = Fp::two_adic_root_of_unity(b)?;
    let mut shift = Fp::COSET_SHIFT;
    for _ in 0..rate {
        for (length, base) in [(low, shift), (high, shift.pow(low as u64))] {
            let mut x = Fp::ONE;
            for _ in 0..length {
                out.push(x.as_u64());
                x *= base;
            }
        }
        shift *= w;
    }
    Ok(out)
}

pub fn twiddles(log: u32) -> Result<Vec<u64>> {
    let n = 1usize << log;

    let mut tw = vec![1; n];
    for k in 1..=log {
        let step = Fp::two_adic_root_of_unity(k)?;
        let mut v = Fp::ONE;
        for x in &mut tw[1 << (k - 1)..1 << k] {
            *x = v.as_u64();
            v *= step;
        }
    }
    Ok(tw)
}

pub fn powers(log: u32) -> Result<(Vec<u64>, Vec<u64>)> {
    let n = 1usize << log;
    let w = Fp::two_adic_root_of_unity(log + 6)?;
    let tw = twiddles(log)?;
    let mut p = Vec::new();
    let mut shift = Fp::COSET_SHIFT;
    for _ in 0..64 {
        for (length, base) in [(2048, shift), (n / 2048, shift.pow(2048))] {
            let mut v = Fp::ONE;
            for _ in 0..length {
                p.push(v.as_u64());
                v *= base;
            }
        }
        shift *= w;
    }
    // z^0 through z^8 for the eight residue classes of the coset DIF.
    for r in 0..8 {
        let z = (Fp::COSET_SHIFT * w.pow(r)).pow(n as u64);
        p.extend((0..=8).map(|k| z.pow(k).as_u64()));
    }
    Ok((tw, p))
}

#[cfg(feature = "cuda")]
pub fn fixed() -> Result<(Vec<u64>, Vec<u64>)> {
    use starkryoshka_leanvm_verifier::vectors;
    use starkryoshka_rvm::{leanvm::Execution, proof::late::Prover};
    use starkryoshka_transcript::poseidon2::decode;
    let (root, opening) = vectors::OPENING.split_first_chunk().unwrap();
    let exec = Execution::new(
        vectors::PROOF,
        &vectors::claims().unwrap(),
        *vectors::GUEST_IV,
        decode(root).unwrap(),
        opening,
    )?;
    let [fixed, main] = exec.base()?.columns;
    drop(main);
    let key = include_bytes!("../../../core/l1-verifier/fixtures/leanvm.key");
    assert_eq!(fixed[0].to_be_bytes(), key[32..40]);
    Ok((
        lanes(&fixed),
        lanes(&decode(key[..32].try_into()?).unwrap()),
    ))
}

pub fn whir_root(coeff: &[Fp]) -> Result<Vec<u64>> {
    use starkryoshka_whir::{Committed, DUAL_N26, StageA, WhirParams};
    let params = WhirParams {
        log_degree: 18,
        folding_factors: &[4; 3],
        domain_shrink: &[2, 2, 1],
        num_queries: &[8; 3],
        grinding_bits_queries: &[0; 3],
        num_ood_samples: &[1; 2],
        ..DUAL_N26
    };
    Ok(lanes(
        &Committed::<StageA>::commit_setup(params, coeff)?.root(),
    ))
}

pub struct BeepReference {
    pub first_block: Vec<u64>,
    pub digests: Vec<u64>,
    pub root: Vec<u64>,
}

// Match recursive::prove::commit, including D1's upper half of zero digests.
// Keep the first block in the GPU's polynomial-major layout for diagnostics.
pub fn beep_reference(round: u8, log: u32, polys: &[Vec<Fp>]) -> Result<BeepReference> {
    use starkryoshka_beep as beep;
    use starkryoshka_merkle::quaternary::{Poseidon2Merkle4, leaf_x4};
    use starkryoshka_transcript::poseidon2::Digest;
    use std::sync::OnceLock;

    let first_block = OnceLock::new();
    let leaves = beep::encode(round, log, polys, |first, values, dst: &mut [Digest]| {
        if first == 0 {
            first_block
                .set(values.iter().flat_map(|poly| lanes(poly)).collect())
                .map_err(|_| beep::Error::Params)?;
        }
        let mut payload = [[Fp::ZERO; 128]; 4];
        for (i, out) in dst.as_chunks_mut::<4>().0.iter_mut().enumerate() {
            for (k, poly) in values.iter().enumerate() {
                for (j, leaf) in payload.iter_mut().enumerate() {
                    leaf[k] = poly[4 * i + j];
                }
            }
            *out = leaf_x4(
                std::array::from_fn(|j| first + (4 * i + j) as u64),
                payload.each_ref().map(|x| &x[..polys.len()]),
            )?;
        }
        Ok(())
    })?;
    let digests = lanes(leaves.as_flattened());
    let root = Poseidon2Merkle4::build_padded(leaves, 1 << (log + u32::from(round)))?.root();
    Ok(BeepReference {
        first_block: first_block
            .into_inner()
            .ok_or("missing CPU encode result")?,
        digests,
        root: lanes(&root),
    })
}

#[derive(Clone, Copy)]
pub struct RowShape {
    pub width: usize,
    pub main: usize,
    pub selector: usize,
}

pub const BRIDGE: RowShape = RowShape {
    width: MAIN_OPENINGS + AUX_OPENINGS + sel::COUNT,
    main: 0,
    selector: MAIN_OPENINGS + AUX_OPENINGS + sel::P + 2,
};
pub const N26: RowShape = RowShape {
    width: 4 * MAIN_OPENINGS,
    main: MAIN_OPENINGS,
    // leanvm::LeanVm uses fixed[P2 + 2] for the third permutation row.
    selector: 48 + 2,
};

pub fn extensions(v: &[u64]) -> Vec<Ef> {
    let (cells, tail) = v.as_chunks::<3>();
    assert!(tail.is_empty());
    cells.iter().map(|c| Ef(c.map(Fp::from_u64))).collect()
}

pub fn ef_words(v: &[Ef]) -> Vec<u64> {
    v.iter().flat_map(|x| x.0.map(|a| a.as_u64())).collect()
}

// Project the RVM external matrix onto the powers of alpha. The GPU
// evaluates these dot products. The oracle below applies the full matrix.
pub fn row_batch(alpha: Ef) -> [Ef; 33] {
    let mut batch = [Ef::ONE; 33];
    for i in 1..16 {
        batch[i] = batch[i - 1] * alpha;
    }
    for j in 0..16 {
        let mut basis = [Ef::ZERO; 16];
        basis[j] = Ef::ONE;
        gadgets::external(&mut basis);
        batch[16 + j] = basis.iter().zip(&batch[..16]).map(|(&x, &w)| x * w).sum();
    }
    batch[32] = batch[15] * alpha;
    batch
}

impl RowShape {
    // Only the two full-round constraints and their selector are sampled.
    // All columns participate in the fold and are checked independently.
    pub fn sample_columns(self) -> [usize; 49] {
        std::array::from_fn(|i| match i {
            48 => self.selector,
            _ => self.main + [p2::F6, p2::F7, p2::OUT][i / 16] + i % 16,
        })
    }
}

// The two selected full rounds of air::Chips::third / permutation_rows.
// Restrict each adjacent row pair to t=0..8 by successive differences,
// then reduce over the remaining Boolean variables using RVM eq weights.
pub fn row_samples(cols: &[Vec<Ef>], eq: &[Ef], alpha: Ef) -> [Ef; DEGREE + 1] {
    use rayon::prelude::*;
    eq.par_iter()
        .enumerate()
        .map(|(i, &w)| {
            let mut at: [Ef; 49] = std::array::from_fn(|c| cols[c][2 * i]);
            let step: [Ef; 49] = std::array::from_fn(|c| cols[c][2 * i + 1] - at[c]);
            std::array::from_fn(|t| {
                if t != 0 {
                    starkryoshka_field::packed::advance(&mut at, &step);
                }
                let round6 = gadgets::full(&at[..16], 6);
                let round7 = gadgets::full(&at[16..32], 7);
                let mut acc = Ef::ZERO;
                for j in (0..16).rev() {
                    acc = alpha * acc + (at[32 + j] - round7[j]);
                }
                for j in (0..16).rev() {
                    acc = alpha * acc + (at[16 + j] - round6[j]);
                }
                w * at[48] * acc
            })
        })
        .reduce(
            || [Ef::ZERO; DEGREE + 1],
            |a, b| std::array::from_fn(|i| a[i] + b[i]),
        )
}

#[cfg(test)]
mod tests {
    use super::*;
    use starkryoshka_field::poseidon2_keys::{DIAG_16, KEYS_16};
    use starkryoshka_merkle::quaternary::{LEAF16, NODE};
    use starkryoshka_transcript::{Domain, Hasher, Keccak256Hasher};

    #[test]
    fn row_restriction_matches_transposed_rounds() {
        use starkryoshka_rvm::poly::{eq_table, interpolate};
        let cells = extensions(&lanes(&input(3 * (128 + 49 * 8))));
        assert_eq!(extensions(&ef_words(&cells)), cells);
        let alpha = cells[45];
        let batch = row_batch(alpha);
        let eq = eq_table(&cells[46..48]);
        let cols: Vec<_> = cells[128..]
            .as_chunks::<8>()
            .0
            .iter()
            .map(|v| v.to_vec())
            .collect();
        let mut coeffs = row_samples(&cols, &eq, alpha);
        interpolate(&mut coeffs).unwrap();
        assert_ne!(coeffs[8], Ef::ZERO);
        let t = cells[48];
        let expected = coeffs.iter().rev().fold(Ef::ZERO, |s, &x| s * t + x);
        let mut sum = Ef::ZERO;
        for (i, &w) in eq.iter().enumerate() {
            let at = |c: usize| cols[c][2 * i] + t * (cols[c][2 * i + 1] - cols[c][2 * i]);
            let round = |r: usize| {
                (0..16)
                    .map(|j| {
                        let x = at(16 * r + j) + gadgets::full_key(6 + r, j);
                        batch[j] * at(16 * (r + 1) + j) - batch[16 + j] * x.pow(7)
                    })
                    .sum::<Ef>()
            };
            sum += w * at(48) * (round(0) + batch[32] * round(1));
        }
        assert_eq!(sum, expected);
        for (shape, width, flag) in [(BRIDGE, 150, 128), (N26, 336, 50)] {
            assert_eq!(shape.width, width);
            let cols = shape.sample_columns();
            assert_eq!(cols[48], flag);
            assert!(cols.iter().all(|&c| c < width));
        }
    }

    #[test]
    fn constants() {
        assert_eq!(MODULUS, 0xffffffff00000001);
        assert_eq!(KEYS_16.len(), 150);
        assert_eq!(LEAF16.as_u64(), 0x4c45414600000002);
        assert_eq!(NODE.as_u64(), 0x4e4f444500000001);
        assert_eq!(DIAG_16[15] * Fp::from_u64(1 << 32), Fp::ONE);
        assert_eq!(starkryoshka_l1_verifier::PRODUCTION.domain_log, [22, 21]);
    }
    #[test]
    fn nonce_crosses_lane_boundary() {
        let state = [0x5a; 32];
        let r = 0x12345678;
        let n = 0x0123456789abcdefu64;
        let mut a = [0; 25];
        a[..17].copy_from_slice(&grind_frame(&state, r));
        a[6] |= n.swap_bytes() << 40;
        a[7] |= n.swap_bytes() >> 24;
        tiny_keccak::keccakf(&mut a);
        let digest =
            Keccak256Hasher::hash(Domain::Grind, &[&state, &r.to_be_bytes(), &n.to_be_bytes()])
                .unwrap();
        assert_eq!(a[..4], words(&digest));
    }
    #[test]
    fn generic_cosets_match_domain_points() -> Result<()> {
        use starkryoshka_rvm::Policy;
        use starkryoshka_whir::{DUAL_N22, DUAL_N25, DUAL_N26};
        let mut rates = std::collections::BTreeSet::new();
        for schedule in [
            DUAL_N26,
            DUAL_N25,
            DUAL_N22,
            Policy::BRIDGE_N22.schedule()?,
            Policy::SHRINK_N20.schedule()?,
        ] {
            let mut a = schedule.log_degree;
            let mut b = a + schedule.log_inv_rate;
            for (&k, &shrink) in schedule.folding_factors.iter().zip(schedule.domain_shrink) {
                assert_eq!(k, 4);
                assert!(supports_domain(a, b));
                let rate = 1usize << (b - a);
                rates.insert(rate);
                let p = shifts(a, b)?;
                let low = 1usize << (a / 2);
                let pitch = low + ((1usize << a) / low);
                let w = Fp::two_adic_root_of_unity(b)?;
                for c in [0, 1, rate - 1] {
                    let shift = Fp::COSET_SHIFT * w.pow(c as u64);
                    for i in [0, 1, low - 1, low, (1usize << a) - 1] {
                        let x = Fp::from_u64(p[c * pitch + i % low])
                            * Fp::from_u64(p[c * pitch + low + i / low]);
                        assert_eq!(x, shift.pow(i as u64));
                    }
                }
                a -= u32::from(k);
                b -= u32::from(shrink);
            }
        }
        assert_eq!(
            rates.into_iter().collect::<Vec<_>>(),
            [4, 8, 16, 32, 64, 128, 256, 512, 1024, 4096]
        );
        Ok(())
    }

    #[test]
    fn coset_packing() {
        let (tw, p) = powers(14).unwrap();
        assert_eq!(tw.len(), 16384);
        let s = Fp::COSET_SHIFT * Fp::two_adic_root_of_unity(20).unwrap();
        let pitch = 2048 + 8;
        let c = &p[pitch..];
        assert_eq!(p.len(), 64 * pitch + 72);
        for r in 0..8 {
            for t in 0..8 {
                let z = (Fp::COSET_SHIFT * Fp::two_adic_root_of_unity(20).unwrap().pow(r + 8 * t))
                    .pow(16384);
                let omega = Fp::two_adic_root_of_unity(3).unwrap().pow(t);
                for k in 0..=8 {
                    let weight = Fp::from_u64(p[64 * pitch + 9 * r as usize + k]);
                    assert_eq!(weight * omega.pow(k as u64), z.pow(k as u64));
                }
            }
        }
        assert_eq!(
            Fp::from_u64(c[33]) * Fp::from_u64(c[2048 + 6]),
            s.pow(6 * 2048 + 33)
        );
        assert_eq!(lanes(&input(4)), [0, 0, 0, 1]);
    }
    #[test]
    fn beep_leaf_order_and_padding() {
        use starkryoshka_merkle::quaternary::{Poseidon2Merkle4, leaf};
        for (round, rows, log) in [(0, 128, 8), (1, 96, 7)] {
            let polys: Vec<_> = input(rows * 128)
                .as_chunks::<128>()
                .0
                .iter()
                .map(|row| row.to_vec())
                .collect();
            let reference = beep_reference(round, log, &polys).unwrap();
            let mut leaves = Vec::new();
            for i in 0..1 << log {
                let x = starkryoshka_beep::point(round, i);
                let payload: Vec<_> = polys
                    .iter()
                    .map(|p| p.iter().rev().fold(Fp::ZERO, |a, &b| a * x + b))
                    .collect();
                if i < 128 {
                    for (j, value) in payload.iter().enumerate() {
                        assert_eq!(reference.first_block[128 * j + i as usize], value.as_u64());
                    }
                }
                leaves.push(leaf(i, &payload).unwrap());
            }
            assert_eq!(lanes(leaves.as_flattened()), reference.digests);
            leaves.resize(256, Default::default());
            assert_eq!(
                lanes(&Poseidon2Merkle4::build(leaves).unwrap().root()),
                reference.root
            );
        }
    }
    #[test]
    fn whir_schedule() {
        assert_eq!(whir_root(&input(1 << 18)).unwrap().len(), 4);
    }
}
