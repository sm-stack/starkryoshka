//! Run the native conformance matrix in a wasm32-unknown-unknown runtime.
//! Only the fixture loader needs std. The verifier stays allocation-free.
#[path = "../tests/common/mod.rs"]
mod common;
#[path = "../tests/stage_a_vectors/mod.rs"]
mod stage_a_vectors;
#[path = "../tests/stage_b_vectors/mod.rs"]
mod stage_b_vectors;

fn main() -> common::Result {
    for case in 0..4 {
        common::check(case)?;
    }
    stage_a_vectors::replay()?;
    stage_b_vectors::replay(stage_a_vectors::inputs())
}
