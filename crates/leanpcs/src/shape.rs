//! The leanPCS ladder reduces the domain by four bits after the lane rounds.
use crate::{HashSuite, MIN_VARIABLES, PcsError};
use starkryoshka_leanvm_verifier::{
    WhirConfig,
    pcs::{Shape, derive_config_with},
};

pub fn schedule<H: HashSuite>(n: usize) -> Result<WhirConfig, PcsError> {
    let &(queries, work) = n
        .checked_sub(MIN_VARIABLES)
        .and_then(|i| H::SCHEDULES.get(i))
        .ok_or(PcsError::CommittedSize)?;
    let shape = Shape {
        initial_reduction: 4,
        fold: 5,
        order: H::LEAF_ORDER,
        ..Shape::LEANVM
    };
    derive_config_with(shape, n, H::LOG_INV_RATE, queries, work)
}
