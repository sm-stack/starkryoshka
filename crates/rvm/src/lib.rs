//! A small virtual machine over Goldilocks and its cubic extension, with a
//! proof of execution.
//!
//! Registers and memory cells are the same thing: RAM words holding one
//! extension element. Ten instructions, a Poseidon2 permutation and a WHIR
//! coset fold share one 64-column trace. See [`layout`] for the blocks and
//! [`air`] for the relation.
#![no_std]

extern crate alloc;

pub mod air;
#[cfg(feature = "prover")]
pub mod emu;
pub mod isa;
pub mod layout;
pub mod proof;
#[cfg(feature = "prover")]
pub mod witness;

#[cfg(all(test, feature = "prover"))]
mod tests;

pub use isa::{Instruction, Opcode, ProgBuilder, Program, SyscallTag, Var, derive_program_vkey};
#[cfg(feature = "prover")]
pub use proof::prove;
pub use proof::{Policy, RvmError, verify};
