//! Export the native wiring on the affine basis of the eight public words.
//!
//! Lines are `m j row column slot coefficient` for entries and `P m base`
//! for permutation tiles. Word `j - 1` contributes the delta at `j > 0`.
use starkryoshka_field::Fp;
use starkryoshka_wrapper_core::{PublicInputs, WrapMode, ZkVmId, stage_b};
use std::collections::BTreeMap;
use std::io::{BufWriter, Write};
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut out = BufWriter::new(std::io::stdout().lock());
    let public = PublicInputs {
        zkvm_id: ZkVmId::Zisk,
        program_vkey: [0; 32],
        public_values_hash: [0; 32],
    };
    for mode in [WrapMode::NonZk, WrapMode::Zk] {
        let m = mode as u8;
        let mut base = BTreeMap::new();
        for j in 0..=8 {
            let mut p = stage_b::Policy::new(mode)
                .program(public)
                .map_err(|e| format!("{e:?}"))?;
            if j != 0 {
                p.public[j - 1] = Fp::ONE;
            }
            let w = p.wiring().map_err(|e| format!("{e:?}"))?;
            if j == 0 {
                for f in &w.perms {
                    writeln!(out, "P {m} {f}")?;
                }
            }
            let mut delta = base.clone();
            for (r, c, x, v) in w.entries {
                *delta.entry((r, c, x)).or_insert(Fp::ZERO) += v;
                if j == 0 {
                    *base.entry((r, c, x)).or_insert(Fp::ZERO) -= v;
                }
            }
            for ((r, c, x), f) in delta {
                if f != Fp::ZERO {
                    writeln!(out, "{m} {j} {r} {c} {x} {:x}", f.as_u64())?;
                }
            }
        }
    }
    Ok(())
}
