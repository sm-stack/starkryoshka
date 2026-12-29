//! CPU oracles and the exact word layouts consumed by bench.cu.
use crate::Result;
use starkryoshka_field::{Fp, MODULUS};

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

pub fn powers(log: u32) -> Result<(Vec<u64>, Vec<u64>)> {
    let n = 1usize << log;
    let w = Fp::two_adic_root_of_unity(log + 6)?;
    let mut tw = vec![1; n];
    for k in 1..=log {
        let step = Fp::two_adic_root_of_unity(k)?;
        let mut v = Fp::ONE;
        for x in &mut tw[1 << (k - 1)..1 << k] {
            *x = v.as_u64();
            v *= step;
        }
    }
    let mut p = Vec::new();
    let mut shift = Fp::COSET_SHIFT;
    for _ in 0..64 {
        p.push(shift.pow(n as u64).as_u64());
        for (length, base) in [(2048, shift), (n / 2048, shift.pow(2048))] {
            let mut v = Fp::ONE;
            for _ in 0..length {
                p.push(v.as_u64());
                v *= base;
            }
        }
        shift *= w;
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
    let key = include_bytes!("../../stage-b-core-pcs/fixtures/case_a.key");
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

#[cfg(test)]
mod tests {
    use super::*;
    use starkryoshka_field::poseidon2_keys::{DIAG_16, KEYS_16};
    use starkryoshka_merkle::quaternary::{LEAF16, NODE};
    use starkryoshka_transcript::{Domain, Hasher, Keccak256Hasher};

    #[test]
    fn constants() {
        assert_eq!(MODULUS, 0xffffffff00000001);
        assert_eq!(KEYS_16.len(), 150);
        assert_eq!(LEAF16.as_u64(), 0x4c45414600000002);
        assert_eq!(NODE.as_u64(), 0x4e4f444500000001);
        assert_eq!(DIAG_16[15] * Fp::from_u64(1 << 32), Fp::ONE);
        assert_eq!(
            starkryoshka_stage_b_core_pcs::PRODUCTION.domain_log,
            [22, 21]
        );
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
    fn coset_packing() {
        let (tw, p) = powers(14).unwrap();
        assert_eq!(tw.len(), 16384);
        let s = Fp::COSET_SHIFT * Fp::two_adic_root_of_unity(20).unwrap();
        let c = &p[2057..];
        assert_eq!(c[0], s.pow(16384).as_u64());
        assert_eq!(
            Fp::from_u64(c[1 + 33]) * Fp::from_u64(c[2049 + 6]),
            s.pow(6 * 2048 + 33)
        );
        assert_eq!(lanes(&input(4)), [0, 0, 0, 1]);
    }
    #[test]
    fn whir_schedule() {
        assert_eq!(whir_root(&input(1 << 18)).unwrap().len(), 4);
    }
}
