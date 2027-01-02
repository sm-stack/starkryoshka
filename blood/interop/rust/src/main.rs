//! Rust half of the Blood interop harness.
mod bench;
#[cfg(feature = "witness")]
mod exchange;
#[cfg(feature = "witness")]
mod leanvm;
#[cfg(feature = "witness")]
mod vectors;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    match args[..] {
        ["bench"] | ["bench", _] => bench::run(),
        #[cfg(feature = "witness")]
        ["vectors"] => vectors::run(),
        #[cfg(feature = "witness")]
        ["prove", seed] => exchange::prove(seed.parse().expect("seed")),
        #[cfg(feature = "witness")]
        ["guest", seed] => leanvm::prove_guest(seed.parse().expect("seed")),
        #[cfg(feature = "witness")]
        ["verify"] => exchange::verify(),
        _ => {
            eprintln!(
                "usage: blood-interop bench [NAME] | vectors | prove SEED | guest SEED | verify"
            );
            std::process::exit(2);
        }
    }
}
