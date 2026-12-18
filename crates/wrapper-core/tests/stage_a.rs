//! Stage A end-to-end checks.
mod stage_a_vectors;

#[test]
fn production_replay() -> Result<(), Box<dyn std::error::Error>> {
    stage_a_vectors::replay()
}

#[cfg(all(feature = "prover", feature = "test-vectors"))]
fn exercise(fast: bool) -> Result<(), Box<dyn std::error::Error>> {
    use starkryoshka_wrapper_core::{WrapMode, stage_a::Policy};
    let public = stage_a_vectors::inputs();
    for mode in [WrapMode::NonZk, WrapMode::Zk] {
        let policy = if fast {
            Policy::test_only(mode)
        } else {
            Policy::new(mode)
        };
        let now = std::time::Instant::now();
        let bytes = policy.prove(public)?;
        println!("{mode:?} {} bytes in {:?}", bytes.len(), now.elapsed());
        stage_a_vectors::check(policy, public, &bytes)?;
        assert!(
            Policy::new(if mode == WrapMode::Zk {
                WrapMode::NonZk
            } else {
                WrapMode::Zk
            })
            .verify(public, &bytes)
            .is_err()
        );
        if fast {
            assert!(Policy::new(mode).verify(public, &bytes).is_err());
        }
        if let Some(dir) = std::env::var_os("STAGE_A_OUTPUT") {
            std::fs::write(
                std::path::Path::new(&dir).join(format!("stage-a-{fast}-{mode:?}.bin")),
                &bytes,
            )?;
        }
    }
    Ok(())
}
#[cfg(all(feature = "prover", feature = "test-vectors"))]
#[test]
fn fast() -> Result<(), Box<dyn std::error::Error>> {
    exercise(true)
}
#[cfg(all(feature = "prover", feature = "test-vectors"))]
#[test]
#[ignore = "expensive 26/24-bit production proof of work"]
fn production() -> Result<(), Box<dyn std::error::Error>> {
    exercise(false)
}
