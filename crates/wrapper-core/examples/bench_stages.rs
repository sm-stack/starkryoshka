//! Time one production layer per process to isolate peak RSS.
#[path = "../tests/stage_a_vectors/mod.rs"]
#[allow(dead_code)]
mod stage_a_vectors;
use starkryoshka_wrapper_core::{WrapMode, stage_a, stage_b};
use std::{env, fs, path::PathBuf, time::Instant};
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = env::args().skip(1);
    let dir = PathBuf::from(args.next().ok_or("output directory")?);
    let layer = args.next().ok_or("layer")?;
    let name = args.next().ok_or("mode")?;
    let mode = match name.as_str() {
        "nonzk" => WrapMode::NonZk,
        "zk" => WrapMode::Zk,
        _ => return Err("mode".into()),
    };
    let input = stage_a_vectors::inputs();
    let inner = dir.join(format!("a-{name}.bin"));
    let a = stage_a::Policy::new(mode);
    let b = stage_b::Policy::new(mode);
    let (file, start, proof) = match layer.as_str() {
        "a" => (inner, Instant::now(), a.prove(input)?),
        "b" => {
            let data = fs::read(inner)?;
            a.verify(input, &data)?;
            (
                dir.join(format!("b-{name}.bin")),
                Instant::now(),
                b.prove(input, &data)?,
            )
        }
        _ => return Err("layer".into()),
    };
    println!(
        "{layer} {name} {} bytes proved in {:?}",
        proof.len(),
        start.elapsed()
    );
    let now = Instant::now();
    for _ in 0..10 {
        if layer == "a" {
            a.verify(input, &proof)?;
        } else {
            b.verify(input, &proof)?;
        }
    }
    println!("mean verification {:?}", now.elapsed() / 10);
    fs::write(file, proof)?;
    Ok(())
}
