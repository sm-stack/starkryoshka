//! End-to-end parity with the Solidity fixtures.
#![cfg(feature = "test-vectors")]
mod common;

#[test]
fn direct() -> common::Result {
    common::check(0)
}
#[test]
fn direct_zk() -> common::Result {
    common::check(1)
}
#[test]
fn tree() -> common::Result {
    common::check(2)
}
#[test]
fn tree_zk() -> common::Result {
    common::check(3)
}
