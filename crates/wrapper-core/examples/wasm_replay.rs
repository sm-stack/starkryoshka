//! Run the native conformance matrix in a wasm32-unknown-unknown runtime.
//! Only the fixture loader needs std. The verifier stays allocation-free.
#[path = "../tests/common/mod.rs"]
mod common;

fn main() -> common::Result {
    for case in 0..4 {
        common::check(case)?;
    }
    Ok(())
}
