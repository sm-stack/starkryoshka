//! Standalone CPU oracles and the opt-in NVIDIA benchmark runner.
#[cfg(feature = "cuda")]
mod driver;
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
