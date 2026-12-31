//! Standalone NVIDIA prover and benchmark runner.
#[cfg(feature = "cuda")]
mod driver;
#[cfg(feature = "cuda")]
pub use driver::{Device, install_lanes};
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
#[cfg(test)]
mod simulator;

/// Register the device prover with a single lane.
pub fn install() -> Result<()> {
    install_lanes(1).map(drop)
}

/// The installed device. Without CUDA there is no value of this type.
#[cfg(not(feature = "cuda"))]
pub enum Device {}
#[cfg(not(feature = "cuda"))]
impl Device {
    /// Bytes available to concurrent stages.
    pub fn available(&self) -> Result<u64> {
        match *self {}
    }
}
#[cfg(not(feature = "cuda"))]
pub fn install_lanes(_: usize) -> Result<Device> {
    Err("CUDA disabled. Run make cuda-prove on a Linux NVIDIA host.".into())
}

#[cfg(any(feature = "cuda", test))]
mod rows;

#[cfg(test)]
mod guest_tests;

pub mod budget;
mod cache;
pub mod lane;
pub mod metrics;
pub mod server;
pub mod stages;
pub mod threads;
pub mod wrap;

#[cfg(test)]
#[path = "../../../core/l1-verifier/src/tests/sdk_example.rs"]
mod sdk_example;
