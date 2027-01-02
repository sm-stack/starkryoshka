//! Rust half of the Blood interop harness.
mod bench;
mod exchange;
mod vectors;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    match args[..] {
        ["bench"] | ["bench", _] => bench::run(),
        ["vectors"] => vectors::run(),
        ["prove", seed] => exchange::prove(seed.parse().expect("seed")),
        ["verify"] => exchange::verify(),
        _ => {
            eprintln!("usage: blood-interop bench [NAME] | vectors | prove SEED | verify");
            std::process::exit(2);
        }
    }
}
