//! Standalone NVIDIA prover and benchmark runner.
#[cfg(feature = "cuda")]
mod driver;
#[cfg(feature = "cuda")]
pub use driver::install;
#[cfg(any(feature = "cuda", test))]
mod reference;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

#[cfg(feature = "cuda")]
pub fn run() -> Result<()> {
    driver::run()
}

#[cfg(not(feature = "cuda"))]
pub fn run() -> Result<()> {
    Err("CUDA disabled. Run make cuda-bench on a Linux NVIDIA host.".into())
}

#[test]
#[cfg(not(feature = "cuda"))]
fn disabled_is_explicit() {
    assert!(run().unwrap_err().to_string().contains("CUDA disabled"));
}

#[cfg(any(feature = "cuda", test))]
mod paths;
#[cfg(any(feature = "cuda", test))]
mod pool;

#[cfg(test)]
mod mock;

#[cfg(not(feature = "cuda"))]
pub fn install() -> Result<()> {
    Err("CUDA disabled. Run make cuda-prove on a Linux NVIDIA host.".into())
}

#[cfg(any(feature = "cuda", test))]
mod rows;

#[cfg(test)]
mod guest_tests;

pub mod metrics;
