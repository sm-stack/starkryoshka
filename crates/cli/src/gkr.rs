//! Frozen parity fixtures. Private proofs always use fresh OS randomness.
use super::{Fixture, K, Result, WrapMode, ext_words, fs};
use starkryoshka_field::Ef;
use starkryoshka_gkr::{
    Config, GkrVerifier, Reduction,
    zerocheck::{Gates, ONE, Term},
};

use std::path::{Path, PathBuf};

const NAMES: [&str; 5] = ["quintic", "two", "three", "zero", "lookup"];
fn config(private: bool) -> Config {
    Config {
        n: 16,
        context: [0; 32],
        mode: if private {
            WrapMode::Zk
        } else {
            WrapMode::NonZk
        },
    }
}
pub(super) fn gates() -> Gates<'static> {
    Gates {
        width: 3,
        terms: &[
            Term {
                gate: 0,
                left: 0,
                right: 1,
                coefficient: Ef::ONE,
            },
            Term {
                gate: 0,
                left: 2,
                right: ONE,
                coefficient: Ef::MINUS_ONE,
            },
        ],
    }
}
fn quintic() -> Gates<'static> {
    Gates {
        width: 3,
        terms: &[
            Term {
                gate: 0,
                left: 0,
                right: starkryoshka_gkr::zerocheck::POWER5,
                coefficient: Ef::ONE,
            },
            Term {
                gate: 0,
                left: 0,
                right: 1,
                coefficient: Ef::ONE,
            },
            Term {
                gate: 0,
                left: 2,
                right: ONE,
                coefficient: Ef::MINUS_ONE,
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
        "quintic" => V::verify_zerocheck(c, quintic(), bytes)?,
        "zero" => V::verify_zerocheck(c, gates(), bytes)?,
        "lookup" => V::verify_logup_gkr(c, bytes)?,
        _ => V::verify_sumcheck(
            c,
            if name == "two" { 2 } else { 3 },
            Ef::from_u64(2_147_450_880),
            bytes,
        )?,
    };
    let mut out = vec![
        r.context,
        if let Some(m) = &r.mask {
            use starkryoshka_transcript::{Domain, Hasher};
            let mut weights = vec![Ef::ZERO; m.slots()];
            let l = m.claim(0, &mut weights)?;
            let packed: Vec<u8> = l
                .weights
                .iter()
                .flat_map(|&x| ext_words(x))
                .flatten()
                .collect();
            K::hash(Domain::Init, &[&packed, ext_words(l.value).as_flattened()])?
        } else {
            [0; 32]
        },
    ];
    out.extend(
        r.point()
            .iter()
            .chain(r.values())
            .copied()
            .flat_map(ext_words),
    );
    if let (Some(x), Some([p, q])) = (r.selector, r.fraction) {
        out.extend([x, p, q].into_iter().flat_map(ext_words));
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
    use starkryoshka_field::Fp;
    use starkryoshka_gkr::{Statement, logup, sumcheck, zerocheck};
    let table: Vec<_> = (0..65536).map(Ef::from_u64).collect();
    let ones = vec![Ef::ONE; 65536];
    let query: Vec<_> = table.iter().copied().rev().collect();
    let product: Vec<_> = table.iter().zip(&query).map(|(&x, &y)| x * y).collect();
    let fifth: Vec<_> = table
        .iter()
        .zip(&product)
        .map(|(x, &p)| x.pow_u64(5) + p)
        .collect();
    let sum = Ef::from_u64(2_147_450_880);
    for private in [false, true] {
        let mut fixture = Fixture::new();
        let c = config(private);
        for name in NAMES {
            let now = std::time::Instant::now();
            let statement = match name {
                "quintic" => Statement::Gates(quintic()),
                "zero" => Statement::Gates(gates()),
                "lookup" => Statement::Lookup,
                "two" => Statement::Product(2, sum),
                _ => Statement::Product(3, sum),
            };
            let mut reserved = vec![Fp::ZERO; statement.mask_len(c.n, c.mode)?];
            let masks = statement.pack_masks(c.n, c.mode, &mut reserved)?;
            let proof = match name {
                "quintic" => zerocheck::prove::<K>(c, quintic(), &[&table, &query, &fifth], masks)?,
                "zero" => zerocheck::prove::<K>(c, gates(), &[&table, &query, &product], masks)?,
                "lookup" => logup::prove::<K>(c, &ones, &table, &query, masks)?,
                "two" => sumcheck::prove::<K>(c, &[&table, &ones], sum, masks)?,
                _ => sumcheck::prove::<K>(c, &[&table, &ones, &ones], sum, masks)?,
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
