//! Rust half of the Blood interop harness.
mod bench;
mod bridge_bench;
#[cfg(feature = "witness")]
mod bridges;
mod client;
#[cfg(feature = "witness")]
mod client_proofs;
mod core_bench;
#[cfg(feature = "witness")]
mod cores;
mod entropy;
#[cfg(feature = "witness")]
mod exchange;
#[cfg(feature = "witness")]
mod leanvm;
mod machine;
#[cfg(feature = "witness")]
mod rvm;
mod rvm_bench;
#[cfg(feature = "witness")]
mod vectors;
mod verifier_bench;
#[cfg(feature = "witness")]
mod verifiers;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    match args[..] {
        ["bench"] | ["bench", _] => bench::run(),
        ["client"] | ["client", _] => client::run(),
        ["cores"] | ["cores", _] => core_bench::run(),
        ["rvm"] | ["rvm", _] => rvm_bench::run(),
        ["bridges"] | ["bridges", _] => bridge_bench::run(),
        ["verifiers"] | ["verifiers", _] => verifier_bench::run(),
        #[cfg(feature = "witness")]
        ["vectors"] => vectors::run(),
        #[cfg(feature = "witness")]
        ["prove", seed] => exchange::prove(seed.parse().expect("seed")),
        #[cfg(feature = "witness")]
        ["guest", seed] => leanvm::prove_guest(seed.parse().expect("seed")),
        #[cfg(feature = "witness")]
        ["client-proofs", seed] => client_proofs::prove(seed.parse().expect("seed")),
        #[cfg(feature = "witness")]
        [
            "core-proofs",
            name @ ("whir" | "beep" | "membership" | "rvm" | "bridges" | "l1" | "sp1" | "zisk"),
            seed,
        ] => {
            cores::prove(name, seed.parse().expect("seed"));
        }
        #[cfg(feature = "witness")]
        ["digests"] => client_proofs::digests(),
        #[cfg(feature = "witness")]
        ["verify"] => exchange::verify(),
        _ => {
            eprintln!(
                "usage: blood-interop bench [NAME] | client [NAME] | cores [NAME] | rvm [NAME] | bridges [NAME] | verifiers [NAME] | vectors | prove SEED | guest SEED | client-proofs SEED | core-proofs whir|beep|membership|rvm|bridges|l1|sp1|zisk SEED | digests | verify"
            );
            std::process::exit(2);
        }
    }
}
