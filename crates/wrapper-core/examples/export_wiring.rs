//! Export the native wiring on the affine basis of public inputs.
use starkryoshka_wrapper_core::{PublicInputs, WrapMode, ZkVmId, stage_b};
use std::io::{BufWriter, Write};
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut out = BufWriter::new(std::io::stdout().lock());
    for mode in [WrapMode::NonZk, WrapMode::Zk] {
        let policy = stage_b::Policy::new(mode);
        let mut base = std::collections::BTreeMap::new();
        for j in 0..=8 {
            let mut p = policy.program(PublicInputs {
                zkvm_id: ZkVmId::Zisk,
                program_vkey: [0; 32],
                public_values_hash: [0; 32],
            });
            if j != 0 {
                p.public[8 * j] = 1;
            }
            let entries = p.wiring().map_err(|_| "invalid map")?;
            let mut delta = base.clone();
            for (r, c, x, v) in entries {
                *delta
                    .entry((r, c, x))
                    .or_insert(starkryoshka_field::Fp::ZERO) += v;
                if j == 0 {
                    base.insert((r, c, x), -v);
                }
            }
            for ((r, c, x), f) in delta {
                if f != starkryoshka_field::Fp::ZERO {
                    writeln!(
                        out,
                        "{} {j} {r} {c} {x} {:016x}{:016x}{:016x}",
                        mode as u8,
                        f.to_canonical_limbs()[2],
                        f.to_canonical_limbs()[1],
                        f.to_canonical_limbs()[0]
                    )?;
                }
            }
        }
    }
    Ok(())
}
