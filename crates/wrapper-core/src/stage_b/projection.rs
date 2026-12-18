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
    if public.zkvm_id != ZkVmId::Zisk || coins.len() != 10 || poly.len() != 128 {
        return None;
    }
    let data: &[u8] = match mode {
        WrapMode::NonZk => include_bytes!("../../../../contracts/src/generated/nonzk.bin"),
        WrapMode::Zk => include_bytes!("../../../../contracts/src/generated/zk.bin"),
    };
    #[expect(
        clippy::large_stack_arrays,
        reason = "fixed 96 KiB scratch space for no_std replay"
    )]
    let mut v = [Fp::ZERO; 4096];
    v[1] = Fp::ONE;
    v[2..19].copy_from_slice(point);
    v[19..29].copy_from_slice(coins);
    v[29..157].copy_from_slice(poly);
    v[157..161].copy_from_slice(&mix);
    v[161..165].copy_from_slice(&decode(public.program_vkey)?.map(Fp::from_u64));
    v[165..169].copy_from_slice(&decode(public.public_values_hash)?.map(Fp::from_u64));

    let (words, tail) = data.as_chunks::<32>();
    let ([count, result], body) = words.split_first_chunk()?;
    let (constants, ops) = body.split_at_checked(index(count))?;
    if !tail.is_empty() || index(count) > v.len() - 169 {
        return None;
    }
    for (dst, word) in v[169..].iter_mut().zip(constants) {
        *dst = Fp::from_be_bytes(word.last_chunk()?)?;
    }
    // Five 48-bit instructions per word, least significant first.
    for word in ops {
        for bytes in word.rchunks_exact(6) {
            let mut buf = [0; 8];
            buf[2..].copy_from_slice(bytes);
            let op = u64::from_be_bytes(buf);
            let reg = |shift: u32| ((op >> shift) & 4095) as usize;
            v[reg(36)] = v[reg(0)] * v[reg(12)] + v[reg(24)];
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
            let mut seed = Fp::from_u64(731);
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
            let coins: [Fp; 10] = core::array::from_fn(&mut draw);
            let poly: [Fp; 128] = core::array::from_fn(&mut draw);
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
}
