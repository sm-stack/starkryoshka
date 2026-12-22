//! Same offline-generated tensor contraction as StageBProjection.sol.
//! Only these compiled-in bytes can address the fixed scratch array.
use super::{Fp, PublicInputs, WrapMode, ZkVmId};
use starkryoshka_circuit_dsl::decode;

fn index(word: &[u8; 32]) -> usize {
    usize::from(u16::from_be_bytes([word[30], word[31]]))
}

pub(super) fn evaluate(
    mode: WrapMode,
    public: PublicInputs,
    point: &[Fp; 17],
    mix: [Fp; 4],
    coins: &[Fp],
    poly: &[Fp],
) -> Option<Fp> {
    if public.zkvm_id != ZkVmId::Zisk || coins.len() != 9 || poly.len() != 256 {
        return None;
    }
    let data: &[u8] = match mode {
        WrapMode::NonZk => include_bytes!("../../../../contracts/src/generated/nonzk.bin"),
        WrapMode::Zk => include_bytes!("../../../../contracts/src/generated/zk.bin"),
    };
    #[expect(
        clippy::large_stack_arrays,
        reason = "fixed 48 KiB scratch space for no_std replay"
    )]
    let mut v = [Fp::ZERO; 2048];
    v[1] = Fp::ONE;
    v[2..19].copy_from_slice(point);
    v[19..28].copy_from_slice(coins);
    v[28..284].copy_from_slice(poly);
    v[284..288].copy_from_slice(&mix);
    v[288..292].copy_from_slice(&decode(public.program_vkey)?.map(Fp::from_u64));
    v[292..296].copy_from_slice(&decode(public.public_values_hash)?.map(Fp::from_u64));

    let (words, tail) = data.as_chunks::<32>();
    let ([count, result], body) = words.split_first_chunk()?;
    let n = index(count);
    if !tail.is_empty() || n > v.len() - 296 || !n.is_multiple_of(4) {
        return None;
    }
    let (constants, ops) = body.split_at_checked(3 * n / 4)?;
    for (dst, bytes) in v[296..]
        .iter_mut()
        .zip(constants.as_flattened().as_chunks::<24>().0)
    {
        *dst = Fp::from_be_bytes(bytes)?;
    }
    // Top three bits select the dot-product lengths. Each operation
    // reads its operands before writing, including at last-use aliases.
    for word in ops {
        let widths: &[usize] = match word[0] >> 5 {
            0 => &[0; 7],
            1 => &[1, 1, 1, 1, 1, 0],
            2 => &[2, 2, 2, 0],
            3 => &[4, 4, 0],
            4 => &[10],
            _ => return None,
        };
        let mut bytes = word.iter().rev();
        let mut bits = 0u32;
        let mut count = 0;
        let mut next = || {
            while count < 11 {
                bits |= u32::from(bytes.next().copied().unwrap_or_default()) << count;
                count += 8;
            }
            let slot = bits & 2047;
            count -= 11;
            bits >>= 11;
            slot as usize
        };
        for &width in widths {
            let dest = next();
            let mut value = if width == 0 { Fp::ZERO } else { v[next()] };
            for _ in 0..width.max(1) {
                value += v[next()] * v[next()];
            }
            v[dest] = value;
        }
    }
    v.get(index(result)).copied()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::stage_b::Policy;

    #[test]
    fn agrees_with_full_map() {
        for mode in [WrapMode::NonZk, WrapMode::Zk] {
            for seed in [731, 2026, 3319] {
                compare(mode, seed);
            }
        }
    }

    fn compare(mode: WrapMode, seed: u64) {
        let mut seed = Fp::from_u64(seed);
        let mut draw = |_| {
            seed = seed.square() + Fp::ONE;
            seed
        };
        let public = PublicInputs {
            zkvm_id: ZkVmId::Zisk,
            program_vkey: core::array::from_fn(|i| i.to_le_bytes()[0]),
            public_values_hash: core::array::from_fn(|i| 0xf2 - i.to_le_bytes()[0]),
        };
        let program = Policy::new(mode).program(public);
        let coins: [Fp; 9] = core::array::from_fn(&mut draw);
        let poly: [Fp; 256] = core::array::from_fn(&mut draw);
        let point = core::array::from_fn(&mut draw);
        let a = draw(0);
        let mix = [Fp::ONE, a, a.square(), a.square() * a];
        let expected = program.project(&point, mix, &coins, &poly);
        assert!(expected.is_ok());
        assert_eq!(
            evaluate(mode, public, &point, mix, &coins, &poly),
            expected.ok()
        );
    }
}
