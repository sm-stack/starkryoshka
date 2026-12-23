//! Execution trace and exact op-counter for `leanVM` Case A verification.
//!
//! Records every binary-field operation (`K`-mul, `K`-add, `E`-mul, `E`-add) and every
//! width-16 Goldilocks Poseidon2 permutation performed by the verifier so Stage A can
//! arithmetize the exact verification transcript.

use alloc::vec::Vec;

use crate::field::{E, K};
use crate::poseidon2::{PermRecord, PermSink, WIDTH};
use starkryoshka_field::Fp;

/// One recorded `K = GF(2^64)` multiplication `out = a * b`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KMulRecord {
    /// Left operand in `K`.
    pub a: K,
    /// Right operand in `K`.
    pub b: K,
    /// Product `a * b` in `K`.
    pub out: K,
}

/// One recorded `E = GF(2^192)` multiplication `out = a * b`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EMulRecord {
    /// Left operand in `E`.
    pub a: E,
    /// Right operand in `E`.
    pub b: E,
    /// Product `a * b` in `E`.
    pub out: E,
}

/// One recorded `E = GF(2^192)` addition (XOR) `out = a + b`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EAddRecord {
    /// Left operand in `E`.
    pub a: E,
    /// Right operand in `E`.
    pub b: E,
    /// Sum `a ^ b` in `E`.
    pub out: E,
}

/// Summary operation counts from verifying a `leanVM` Case A proof.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct LeanVmStats {
    /// Width-16 Goldilocks Poseidon2 permutations (transcript + Merkle).
    pub poseidon2_perms: usize,
    /// `E = GF(2^192)` multiplications (`6` `K`-muls each via Karatsuba).
    pub e_muls: usize,
    /// `E = GF(2^192)` additions (XORs).
    pub e_adds: usize,
    /// Standalone `K = GF(2^64)` multiplications (e.g. `Subspace`, `novel_basis`).
    pub k_muls: usize,
    /// Proof bytes consumed.
    pub proof_bytes: usize,
}

impl LeanVmStats {
    /// Total effective `GF(2^64)` `clmul` operations (`6 * e_muls + k_muls`).
    #[must_use]
    pub const fn total_k_muls(&self) -> usize {
        6 * self.e_muls + self.k_muls
    }
}

/// Full witness trace captured during `leanVM` Case A verification.
#[derive(Clone, Debug, Default)]
pub struct LeanVmTrace {
    /// Executed width-16 Goldilocks Poseidon2 permutations.
    pub perms: Vec<PermRecord>,
    /// Executed `E`-multiplications.
    pub e_muls: Vec<EMulRecord>,
    /// Executed `E`-additions.
    pub e_adds: Vec<EAddRecord>,
    /// Executed standalone `K`-multiplications.
    pub k_muls: Vec<KMulRecord>,
    /// Whether detailed per-op vectors are stored (when `false`, only `stats` counts).
    record_ops: bool,
    /// Running counts.
    pub stats: LeanVmStats,
}

impl LeanVmTrace {
    /// Create a trace that records full witness vectors for Stage A arithmetization.
    #[must_use]
    pub fn full() -> Self {
        Self {
            record_ops: true,
            ..Self::default()
        }
    }

    /// Create a lightweight trace that only accumulates counts.
    #[must_use]
    pub fn counts_only() -> Self {
        Self::default()
    }

    /// Multiply two `E` elements and record the operation.
    #[inline]
    pub fn mul_e(&mut self, a: E, b: E) -> E {
        let out = a * b;
        self.stats.e_muls += 1;
        if self.record_ops {
            self.e_muls.push(EMulRecord { a, b, out });
        }
        out
    }

    /// Add two `E` elements (XOR) and record the operation.
    #[inline]
    pub fn add_e(&mut self, a: E, b: E) -> E {
        let out = a + b;
        self.stats.e_adds += 1;
        if self.record_ops {
            self.e_adds.push(EAddRecord { a, b, out });
        }
        out
    }

    /// Multiply an `E` element by a base `K` element (`3` `K`-muls) and record them.
    #[inline]
    pub fn mul_ek(&mut self, a: E, b: K) -> E {
        let c0 = self.mul_k(K(a.c0), b).0;
        let c1 = self.mul_k(K(a.c1), b).0;
        let c2 = self.mul_k(K(a.c2), b).0;
        E::new(c0, c1, c2)
    }

    /// Multiply two `K` elements and record the operation.
    #[inline]
    pub fn mul_k(&mut self, a: K, b: K) -> K {
        let out = a * b;
        self.stats.k_muls += 1;
        if self.record_ops {
            self.k_muls.push(KMulRecord { a, b, out });
        }
        out
    }
}

impl PermSink for LeanVmTrace {
    fn record_perm(&mut self, input: [Fp; WIDTH], output: [Fp; WIDTH]) {
        self.stats.poseidon2_perms += 1;
        if self.record_ops {
            self.perms.push(PermRecord { input, output });
        }
    }
}
