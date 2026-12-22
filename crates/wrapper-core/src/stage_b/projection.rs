//! Same offline-generated tensor contraction as StageBProjection.sol.
//! Only these compiled-in bytes can address the fixed scratch array.
use super::{Ef, Fp, LOG, WIDTH, WrapMode};

/// Registers: zero, one, the row point, the fold coins, the terminal
/// table, the column weights and the eight public words.
pub(super) const INPUTS: usize = 296;
const REGISTERS: usize = 2048;

fn index(word: &[u8; 32]) -> usize {
    usize::from(u16::from_be_bytes([word[30], word[31]]))
}

/// The compiled map of either inner profile.
#[must_use]
pub(super) fn map(mode: WrapMode) -> &'static [u8] {
    match mode {
        WrapMode::NonZk => include_bytes!("../../../../contracts/src/generated/nonzk.bin"),
        WrapMode::Zk => include_bytes!("../../../../contracts/src/generated/zk.bin"),
    }
}

pub(super) fn evaluate(
    mode: WrapMode,
    public: [Fp; 8],
    point: &[Ef; LOG as usize],
    mix: [Ef; WIDTH],
    coins: &[Ef],
    poly: &[Ef],
) -> Option<Ef> {
    run(map(mode), public, point, mix, coins, poly)
}

pub(super) fn run(
    data: &[u8],
    public: [Fp; 8],
    point: &[Ef; LOG as usize],
    mix: [Ef; WIDTH],
    coins: &[Ef],
    poly: &[Ef],
) -> Option<Ef> {
    if coins.len() != 9 || poly.len() > 256 {
        return None;
    }
    #[expect(
        clippy::large_stack_arrays,
        reason = "fixed 48 KiB scratch space for no_std replay"
    )]
    let mut v = [Ef::ZERO; REGISTERS];
    v[1] = Ef::ONE;
    v[2..19].copy_from_slice(point);
    v[19..28].copy_from_slice(coins);
    v[28..28 + poly.len()].copy_from_slice(poly);
    v[284..288].copy_from_slice(&mix);
    for (dst, x) in v[288..296].iter_mut().zip(public) {
        *dst = Ef::from_base(x);
    }
    let (words, tail) = data.as_chunks::<32>();
    let ([count, result], body) = words.split_first_chunk()?;
    let n = index(count);
    if !tail.is_empty() || n > REGISTERS - INPUTS || !n.is_multiple_of(4) {
        return None;
    }
    let (constants, ops) = body.split_at_checked(n / 4)?;
    for (dst, bytes) in v[INPUTS..]
        .iter_mut()
        .zip(constants.as_flattened().as_chunks::<8>().0)
    {
        *dst = Ef::from_base(Fp::from_be_bytes(bytes)?);
    }
    // The top three bits select the dot-product lengths. Each operation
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
            let mut value = if width == 0 { Ef::ZERO } else { v[next()] };
            for _ in 0..width.max(1) {
                value += v[next()] * v[next()];
            }
            v[dest] = value;
        }
    }
    v.get(index(result)).copied()
}

#[cfg(all(test, feature = "prover"))]
mod tests {
    use super::*;
    use crate::{PublicInputs, ZkVmId, stage_b::Policy};

    #[test]
    fn agrees_with_full_map() {
        for mode in [WrapMode::NonZk, WrapMode::Zk] {
            for seed in [731, 2026] {
                compare(mode, seed);
            }
        }
    }

    fn compare(mode: WrapMode, seed: u64) {
        let mut seed = Fp::from_u64(seed);
        let mut draw = |_| {
            seed = seed.square() + Fp::ONE;
            Ef([seed, seed * seed, seed + Fp::TWO])
        };
        let words: [Fp; 8] = core::array::from_fn(|i| Fp::from_u64(1000 + i as u64));
        let public = PublicInputs {
            zkvm_id: ZkVmId::Zisk,
            program_vkey: starkryoshka_circuit_dsl::encode(core::array::from_fn(|i| words[i])),
            public_values_hash: starkryoshka_circuit_dsl::encode(core::array::from_fn(|i| {
                words[4 + i]
            })),
        };
        let program = Policy::new(mode).program(public);
        assert!(program.is_ok());
        let Ok(program) = program else { return };
        let coins: [Ef; 9] = core::array::from_fn(&mut draw);
        let poly: Vec<Ef> = (0..Policy::new(mode).active_blocks())
            .map(&mut draw)
            .collect();
        let point = core::array::from_fn(&mut draw);
        let a = draw(0);
        let mix = [Ef::ONE, a, a.square(), a.square() * a];
        let expected = program.project(&point, mix, &coins, &poly);
        assert!(expected.is_ok());
        assert_eq!(
            evaluate(mode, words, &point, mix, &coins, &poly),
            expected.ok()
        );
    }
}
