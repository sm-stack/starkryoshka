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

    /// Encode this trace into the `"LVMTR01\0"` binary wire format shared with patched
    /// upstream `leanEthereum/leanVM@521e2b2` (`examples/export_case_a_trace.rs`).
    #[must_use]
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(
            48 + self.perms.len() * WIDTH * 16
                + self.k_muls.len() * 24
                + (self.e_muls.len() + self.e_adds.len()) * 72,
        );
        out.extend_from_slice(b"LVMTR01\0");
        out.extend_from_slice(&(self.stats.proof_bytes as u64).to_le_bytes());
        out.extend_from_slice(&(self.perms.len() as u64).to_le_bytes());
        out.extend_from_slice(&(self.k_muls.len() as u64).to_le_bytes());
        out.extend_from_slice(&(self.e_muls.len() as u64).to_le_bytes());
        out.extend_from_slice(&(self.e_adds.len() as u64).to_le_bytes());
        for p in &self.perms {
            for &x in &p.input {
                out.extend_from_slice(&x.as_u64().to_le_bytes());
            }
            for &x in &p.output {
                out.extend_from_slice(&x.as_u64().to_le_bytes());
            }
        }
        for r in &self.k_muls {
            out.extend_from_slice(&r.a.0.to_le_bytes());
            out.extend_from_slice(&r.b.0.to_le_bytes());
            out.extend_from_slice(&r.out.0.to_le_bytes());
        }
        for r in &self.e_muls {
            for w in [
                r.a.c0, r.a.c1, r.a.c2, r.b.c0, r.b.c1, r.b.c2, r.out.c0, r.out.c1, r.out.c2,
            ] {
                out.extend_from_slice(&w.to_le_bytes());
            }
        }
        for r in &self.e_adds {
            for w in [
                r.a.c0, r.a.c1, r.a.c2, r.b.c0, r.b.c1, r.b.c2, r.out.c0, r.out.c1, r.out.c2,
            ] {
                out.extend_from_slice(&w.to_le_bytes());
            }
        }
        out
    }

    /// Decode a `"LVMTR01\0"` binary trace exported by patched upstream `leanVM`.
    ///
    /// Returns `None` on malformed header, truncation, noncanonical Goldilocks lanes,
    /// or trailing bytes.
    #[must_use]
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let (magic, mut rest) = bytes.split_first_chunk::<8>()?;
        if magic != b"LVMTR01\0" {
            return None;
        }
        let read_u64 = |buf: &mut &[u8]| -> Option<u64> {
            let (chunk, tail) = buf.split_first_chunk::<8>()?;
            *buf = tail;
            Some(u64::from_le_bytes(*chunk))
        };
        let proof_bytes = usize::try_from(read_u64(&mut rest)?).ok()?;
        let perm_len = usize::try_from(read_u64(&mut rest)?).ok()?;
        let base_mul_len = usize::try_from(read_u64(&mut rest)?).ok()?;
        let ext_mul_len = usize::try_from(read_u64(&mut rest)?).ok()?;
        let ext_add_len = usize::try_from(read_u64(&mut rest)?).ok()?;

        let mut perms = Vec::with_capacity(perm_len);
        for _ in 0..perm_len {
            let mut input = [Fp::ZERO; WIDTH];
            let mut output = [Fp::ZERO; WIDTH];
            for slot in &mut input {
                let raw = read_u64(&mut rest)?;
                if raw >= starkryoshka_field::MODULUS {
                    return None;
                }
                *slot = Fp::from_u64(raw);
            }
            for slot in &mut output {
                let raw = read_u64(&mut rest)?;
                if raw >= starkryoshka_field::MODULUS {
                    return None;
                }
                *slot = Fp::from_u64(raw);
            }
            perms.push(PermRecord { input, output });
        }
        let mut k_muls = Vec::with_capacity(base_mul_len);
        for _ in 0..base_mul_len {
            let a = K(read_u64(&mut rest)?);
            let b = K(read_u64(&mut rest)?);
            let out = K(read_u64(&mut rest)?);
            k_muls.push(KMulRecord { a, b, out });
        }
        let mut e_muls = Vec::with_capacity(ext_mul_len);
        for _ in 0..ext_mul_len {
            let a = E::new(
                read_u64(&mut rest)?,
                read_u64(&mut rest)?,
                read_u64(&mut rest)?,
            );
            let b = E::new(
                read_u64(&mut rest)?,
                read_u64(&mut rest)?,
                read_u64(&mut rest)?,
            );
            let out = E::new(
                read_u64(&mut rest)?,
                read_u64(&mut rest)?,
                read_u64(&mut rest)?,
            );
            e_muls.push(EMulRecord { a, b, out });
        }
        let mut e_adds = Vec::with_capacity(ext_add_len);
        for _ in 0..ext_add_len {
            let a = E::new(
                read_u64(&mut rest)?,
                read_u64(&mut rest)?,
                read_u64(&mut rest)?,
            );
            let b = E::new(
                read_u64(&mut rest)?,
                read_u64(&mut rest)?,
                read_u64(&mut rest)?,
            );
            let out = E::new(
                read_u64(&mut rest)?,
                read_u64(&mut rest)?,
                read_u64(&mut rest)?,
            );
            e_adds.push(EAddRecord { a, b, out });
        }
        if !rest.is_empty() {
            return None;
        }
        let stats = LeanVmStats {
            poseidon2_perms: perms.len(),
            e_muls: e_muls.len(),
            e_adds: e_adds.len(),
            k_muls: k_muls.len(),
            proof_bytes,
        };
        Some(Self {
            perms,
            e_muls,
            e_adds,
            k_muls,
            record_ops: true,
            stats,
        })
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
