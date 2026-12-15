//! Frozen parity fixtures. Private proofs always use fresh OS randomness.
use super::{Fixture, Fp, K, Result, WrapMode, field_word, fs};
use starkryoshka_gkr::{
    Config, GkrVerifier, Reduction,
    zerocheck::{Gates, ONE, Term},
};

use std::path::{Path, PathBuf};

const NAMES: [&str; 4] = ["two", "three", "zero", "lookup"];
fn config(private: bool) -> Config<'static> {
    Config {
        n: 16,
        context: [0; 32],
        mode: if private {
            WrapMode::Zk
        } else {
            WrapMode::NonZk
        },
        mask_params: private.then(starkryoshka_wrapper_core::gkr_mask),
    }
}
fn gates() -> Gates<'static> {
    Gates {
        width: 3,
        terms: &[
            Term {
                gate: 0,
                left: 0,
                right: 1,
                coefficient: Fp::ONE,
            },
            Term {
                gate: 0,
                left: 2,
                right: ONE,
                coefficient: Fp::MINUS_ONE,
            },
        ],
    }
}
fn path(private: bool) -> PathBuf {
    let name = if private { "private" } else { "public" };
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join(format!("../../contracts/test/fixtures/gkr-{name}.json"))
}
fn check(c: Config, name: &str, bytes: &[u8]) -> Result<Vec<u8>> {
    type V = GkrVerifier<K>;
    let r: Reduction = match name {
        "zero" => V::verify_zerocheck(c, gates(), bytes)?,
        "lookup" => V::verify_logup_gkr(c, bytes)?,
        _ => V::verify_sumcheck(
            c,
            if name == "two" { 2 } else { 3 },
            Fp::from_u64(2_147_450_880),
            bytes,
        )?,
    };
    let mut out = vec![r.context, r.mask_root.unwrap_or_default()];
    out.extend(r.point().iter().chain(r.values()).copied().map(field_word));
    if let (Some(x), Some([p, q])) = (r.selector, r.fraction) {
        out.extend([x, p, q].map(field_word));
    }
    println!("GKR {name} {:?} verified ({} bytes)", c.mode, bytes.len());
    Ok(out.concat())
}
pub fn verify_all() -> Result<()> {
    for private in [false, true] {
        let f: Fixture = serde_json::from_slice(&fs::read(path(private))?)?;
        for name in NAMES {
            let read = |key: &str| -> Result<Vec<u8>> {
                Ok(hex::decode(
                    f.get(key)
                        .and_then(|s| s.strip_prefix("0x"))
                        .ok_or("invalid fixture")?,
                )?)
            };
            if check(config(private), name, &read(name)?)? != read(&format!("{name}Output"))? {
                return Err("terminal mismatch".into());
            }
        }
    }
    Ok(())
}
#[cfg(feature = "prover")]
pub fn emit() -> Result<()> {
    use super::encoded;
    use starkryoshka_gkr::{logup, sumcheck, zerocheck};
    let table: Vec<_> = (0..65536).map(Fp::from_u64).collect();
    let ones = vec![Fp::ONE; 65536];
    let query: Vec<_> = table.iter().copied().rev().collect();
    let product: Vec<_> = table.iter().zip(&query).map(|(&x, &y)| x * y).collect();
    let sum = Fp::from_u64(2_147_450_880);
    for private in [false, true] {
        let mut fixture = Fixture::new();
        let c = config(private);
        for name in NAMES {
            let now = std::time::Instant::now();
            let proof = match name {
                "zero" => zerocheck::prove::<K>(c, gates(), &[&table, &query, &product])?,
                "lookup" => logup::prove::<K>(c, &ones, &table, &query)?,
                "two" => sumcheck::prove::<K>(c, &[&table, &ones], sum)?,
                _ => sumcheck::prove::<K>(c, &[&table, &ones, &ones], sum)?,
            };
            println!(
                "{name} {:?} proving {:?}, {} PIOP bytes",
                c.mode,
                now.elapsed(),
                proof.piop_bytes()
            );
            let bytes = proof.encode();
            fixture.insert(format!("{name}Output"), encoded(&check(c, name, &bytes)?));
            fixture.insert(name.into(), encoded(&bytes));
        }
        fs::write(
            path(private),
            serde_json::to_string_pretty(&fixture)? + "\n",
        )?;
    }
    Ok(())
}
