//! Replayable WHIR conformance vectors. Private proofs are never seeded.
use super::{Fixture, K, Result, ext, fs, words};
use starkryoshka_field::Ef;
use starkryoshka_whir::{Claim, Statement, WhirParams, WhirVerifier, WrapMode};
use std::path::{Path, PathBuf};

fn path(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join(format!("../../contracts/test/fixtures/whir-{name}.json"))
}
fn params(name: &str) -> Result<WhirParams<'static>> {
    let mode = if matches!(name, "private" | "n16-private") {
        WrapMode::Zk
    } else {
        WrapMode::NonZk
    };
    let mut p = starkryoshka_wrapper_core::n16(mode, true);
    match name {
        "n16" | "n16-private" => {}
        "fast" | "private" | "single" | "full" => {
            // The production blinding budget covers the smaller fast exposure.
            p.num_queries = &[4, 3];
            p.grinding_bits_queries = &[8; 2];
            // Keep insecure constants confined to the test vector tool. Refuse
            // to replay a fixture if the audited fixture schedule has changed.
            let profile: serde_json::Value = serde_json::from_str(include_str!(
                "../../../soundcalc/params/fast_test_only.json"
            ))?;
            if profile["insecure_test_only"] != true
                || profile["log_degree"] != p.log_degree
                || profile["log_inv_rate"] != p.log_inv_rate
                || profile["hash_size_bits"] != p.hash_size_bits
                || profile["num_queries"] != serde_json::json!(p.num_queries)
                || profile["grinding_bits_queries"] != serde_json::json!(p.grinding_bits_queries)
                || profile["folding_factors"] != serde_json::json!(p.folding_factors)
                || profile["domain_shrink"] != serde_json::json!(p.domain_shrink)
            {
                return Err("fast fixture schedule drift".into());
            }
            if matches!(name, "single" | "full") {
                p.frontier_depth = 0;
            }
            if name == "single" {
                p.batch_size = 1;
            }
        }
        _ => return Err("expected fast, private, single, full, n16 or n16-private".into()),
    }
    Ok(p)
}
fn points() -> [Vec<Ef>; 2] {
    [2, 19].map(|start| (start..start + 16).map(Ef::from_u64).collect())
}
#[cfg(feature = "prover")]
pub fn emit(name: &str) -> Result<()> {
    use super::{Fp, encoded, ext_words};
    use starkryoshka_whir::{Committed, evaluate};
    use std::time::Instant;
    let p = params(name)?;
    let witness: Vec<_> = (0..65536_u64)
        .map(|i| Fp::from_u64(i * i + 3 * i + 9))
        .collect();
    let setup: Vec<_> = (0..65536_u64).map(|i| Fp::from_u64(i * 17 + 5)).collect();
    let points = points();
    let mut claims = Vec::new();
    let mut values = Vec::new();
    for point in &points {
        let value = evaluate(&witness, point)?;
        let fixed = if p.batch_size == 2 {
            evaluate(&setup, point)?
        } else {
            Ef::ZERO
        };
        claims.push(Claim {
            point,
            value,
            setup: fixed,
        });
        values.extend(ext_words(value));
        values.extend(ext_words(fixed));
    }
    let timer = Instant::now();
    let oracle = Committed::<K>::new(p, &witness, (p.batch_size == 2).then_some(setup.as_slice()))?;
    let (root, fixed) = oracle.roots();
    let frontier = oracle.frontier()?.unwrap_or_default();
    let commit = timer.elapsed();
    eprintln!("{name} commitment {commit:?}");
    let proof = oracle.prove([0; 32], &claims)?.encode();
    eprintln!(
        "{name} commit + prove {:?}, {} bytes",
        timer.elapsed(),
        proof.len()
    );
    let fixture = Fixture::from([
        ("roots".into(), encoded([root, fixed].as_flattened())),
        ("values".into(), encoded(values.as_flattened())),
        ("frontier".into(), encoded(frontier.as_flattened())),
        ("proof".into(), encoded(&proof)),
    ]);
    verify(name, &fixture)?;
    fs::write(path(name), serde_json::to_string_pretty(&fixture)? + "\n")?;
    Ok(())
}
fn verify(name: &str, f: &Fixture) -> Result<()> {
    let p = params(name)?;
    let roots = words(f, "roots")?;
    let frontier = words(f, "frontier")?;
    let values = words(f, "values")?;
    let proof = hex::decode(
        f.get("proof")
            .and_then(|s| s.strip_prefix("0x"))
            .ok_or("bad proof hex")?,
    )?;
    if roots.len() != 2 || values.len() != 12 {
        return Err("bad fixture length".into());
    }
    let points = points();
    let decoded = values.chunks(3).map(ext).collect::<Result<Vec<_>>>()?;
    let claims = [0, 1].map(|i| Claim {
        point: &points[i],
        value: decoded[2 * i],
        setup: decoded[2 * i + 1],
    });
    let s = Statement {
        context: [0; 32],
        witness_root: roots[0],
        setup_root: roots[1],
        linear: None,
        claims: &claims,
    };
    WhirVerifier::<K>::verify(
        p,
        s,
        (!frontier.is_empty()).then_some(frontier.as_slice()),
        &proof,
    )?;
    println!("{name} WHIR verified ({} bytes)", proof.len());
    Ok(())
}
pub fn verify_all() -> Result<()> {
    for name in ["fast", "private", "n16", "n16-private", "single", "full"] {
        verify(name, &serde_json::from_slice(&fs::read(path(name))?)?)?;
    }
    Ok(())
}
