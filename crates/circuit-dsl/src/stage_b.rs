//! Stage B: a narrow algebraic execution trace of the native Stage A verifier.
//!
//! The table has 2048 rows of 64 base columns. Every Poseidon2 permutation of
//! the Stage A transcript and of one authentication path per query takes
//! three rows. Pairs of query rows fold each opened leaf and evaluate its
//! WHIR term. Stage A challenges are public, so every cross-row link is a
//! linear claim, batched with the row openings into one WHIR functional.
pub mod air;
pub mod claims;
pub mod layout;
#[cfg(feature = "prover")]
mod prover;
pub mod select;
pub mod stage_a;
#[cfg(feature = "prover")]
mod trace;
#[cfg(feature = "prover")]
pub use prover::{Zerocheck, eq_table, prove_zerocheck};
#[cfg(feature = "prover")]
pub use trace::{Witness, build};

use starkryoshka_field::{Ef, Fp};

/// Invalid proof, trace, dimensions or layout.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Invalid;

/// Zerocheck rounds over the row variables.
pub const ROUNDS: usize = layout::ROW_LOG;
/// Coefficients sent per round: all but the constant.
pub const DEGREE: usize = 8;

/// Stage A challenges and terminal values, published in the Stage B proof.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Publics {
    /// Zerocheck gate coin.
    pub gate: Ef,
    /// Zerocheck row point.
    pub row: [Ef; 12],
    /// Private mask coin, zero in public mode.
    pub rho: Ef,
    /// Zerocheck sumcheck coins.
    pub z: [Ef; 12],
    /// Private mask batching coin, zero in public mode.
    pub eta: Ef,
    /// Wiring coins.
    pub wire: [Ef; 2],
    /// WHIR claim batching coin.
    pub beta: Ef,
    /// WHIR folding coins, the unused tail zero.
    pub coins: [Ef; 17],
    /// Out-of-domain point.
    pub ood: Ef,
    /// Shift batching coins.
    pub gamma: [Ef; 2],
    /// Terminal column values.
    pub values: [Ef; 8],
    /// Multilinear evaluation of the final polynomial.
    pub v: Ef,
    /// Witness and round-one roots.
    pub roots: [[Fp; 4]; 2],
}

impl Publics {
    /// Number of extension elements on the wire.
    #[must_use]
    pub const fn fields(zk: bool, n: usize) -> usize {
        1 + 12 + 12 + 2 + 1 + n + 1 + 2 + 8 + 1 + 2 * zk as usize
    }
    /// Encoded length.
    #[must_use]
    pub const fn len(zk: bool, n: usize) -> usize {
        24 * Self::fields(zk, n) + 64
    }
    /// Visit the extension elements in wire order.
    pub fn each(&self, zk: bool, n: usize, mut f: impl FnMut(Ef)) {
        f(self.gate);
        self.row.iter().for_each(|&x| f(x));
        if zk {
            f(self.rho);
        }
        self.z.iter().for_each(|&x| f(x));
        if zk {
            f(self.eta);
        }
        self.wire.iter().for_each(|&x| f(x));
        f(self.beta);
        self.coins[..n].iter().for_each(|&x| f(x));
        f(self.ood);
        self.gamma.iter().for_each(|&x| f(x));
        self.values.iter().for_each(|&x| f(x));
        f(self.v);
    }
    /// Decode canonical bytes.
    /// # Errors
    /// Rejects short or noncanonical input.
    pub fn decode(zk: bool, n: usize, bytes: &[u8]) -> Result<Self, Invalid> {
        if bytes.len() != Self::len(zk, n) || n > 17 {
            return Err(Invalid);
        }
        let (fields, roots) = bytes.split_at(24 * Self::fields(zk, n));
        let mut it = fields
            .as_chunks::<24>()
            .0
            .iter()
            .map(|w| Ef::from_be_bytes(w).ok_or(Invalid));
        let mut take = || it.next().ok_or(Invalid)?;
        let mut p = Self {
            gate: take()?,
            ..Self::default()
        };
        for x in &mut p.row {
            *x = take()?;
        }
        if zk {
            p.rho = take()?;
        }
        for x in &mut p.z {
            *x = take()?;
        }
        if zk {
            p.eta = take()?;
        }
        for x in &mut p.wire {
            *x = take()?;
        }
        p.beta = take()?;
        for x in &mut p.coins[..n] {
            *x = take()?;
        }
        p.ood = take()?;
        for x in &mut p.gamma {
            *x = take()?;
        }
        for x in &mut p.values {
            *x = take()?;
        }
        p.v = take()?;
        for (i, w) in roots.as_chunks::<8>().0.iter().enumerate() {
            p.roots[i / 4][i % 4] = Fp::from_be_bytes(w).ok_or(Invalid)?;
        }
        Ok(p)
    }
    /// Append the canonical encoding.
    pub fn encode(&self, zk: bool, n: usize, out: &mut impl Extend<u8>) {
        self.each(zk, n, |x| out.extend(x.to_be_bytes()));
        for root in &self.roots {
            for x in root {
                out.extend(x.to_be_bytes());
            }
        }
    }
}
