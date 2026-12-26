//! A minimal dedicated [`Air`]: a counter. It shows what a dedicated
//! circuit supplies to be proved by this proof system and shrunk by
//! [`crate::recursion::shrink`] onto the same machines as the generic one.
//!
//! Column 0 holds `start + r` at row `r`. The first row sends
//! `(FIRST_TAG, x)` and the last row `(LAST_TAG, x)` on the bus, and the
//! public words receive `(FIRST_TAG, w[5])` and `(LAST_TAG, w[6])`, the first
//! two lanes of the public values hash. The bus balances, except with
//! negligible probability, only if the trace counts from `w[5]` to `w[6]`.
//! Every other column is unconstrained.

#![allow(clippy::many_single_char_names, reason = "protocol notation")]

use starkryoshka_field::{Ef, Fp};
use starkryoshka_transcript::poseidon2::Digest;

use crate::{
    air::{Air, Arith, Inverse, PUBLIC_WORDS, Relation, Row, Terms},
    layout::{MAX_ROW_LOG, MIN_ROW_LOG, TERMS, bus, sel},
};

/// Bus tag of the first value.
const FIRST_TAG: u64 = 1;
/// Bus tag of the last value.
const LAST_TAG: u64 = 2;

/// The counter relation over `2^row_log` rows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Counter {
    /// Logarithm of the trace height.
    pub row_log: usize,
}

impl Counter {
    /// The program digest of the key. A dedicated circuit has no program
    /// table, so this is a fixed constant of the relation.
    pub const PROGRAM: Digest = [
        Fp::from_u64(0x636f_756e_7465_7201),
        Fp::from_u64(2),
        Fp::from_u64(3),
        Fp::from_u64(4),
    ];
}

/// `gamma - tag - x beta`, the shifted tuple `(tag, x)`.
fn tuple<A: Arith>(a: &mut A, beta: &[A::V; bus::WIDTH], gamma: A::V, tag: u64, x: A::V) -> A::V {
    let minus = a.base(Fp::MINUS_ONE);
    let tag = a.base(-Fp::from_u64(tag));
    let shifted = a.fma(tag, beta[0], gamma);
    let x = a.mul(minus, x);
    a.fma(x, beta[1], shifted)
}

impl Air for Counter {
    type Id = [u8; 8];
    fn row_log(&self) -> usize {
        self.row_log
    }
    fn is_valid(&self) -> bool {
        (MIN_ROW_LOG..=MAX_ROW_LOG).contains(&self.row_log)
    }
    fn id(&self) -> Self::Id {
        (self.row_log as u64).to_be_bytes()
    }
    fn tag(&self) -> Option<&'static [u8]> {
        Some(b"starkryoshka/air/counter/v1")
    }
    fn selectors_at_row(&self, row: usize) -> [Ef; sel::COUNT] {
        let mut s = [Ef::ZERO; sel::COUNT];
        if row == 0 {
            s[sel::FIRST] = Ef::ONE;
        }
        if row + 1 == 1 << self.row_log {
            s[sel::LAST] = Ef::ONE;
        }
        s
    }
    fn selectors_at_point<A: Arith>(&self, a: &mut A, point: &[A::V]) -> [A::V; sel::COUNT] {
        let (zero, one) = (a.zero(), a.one());
        let mut s = [zero; sel::COUNT];
        let (mut first, mut last) = (one, one);
        for &x in point {
            let less = a.sub(one, x);
            first = a.mul(first, less);
            last = a.mul(last, x);
        }
        s[sel::FIRST] = first;
        s[sel::LAST] = last;
        s
    }
    fn public_sum<A: Arith>(
        &self,
        a: &mut A,
        public: &[A::V; PUBLIC_WORDS],
        beta: &[A::V; bus::WIDTH],
        gamma: A::V,
        inverse: &mut Inverse<'_, A>,
    ) -> Option<A::V> {
        let first = tuple(a, beta, gamma, FIRST_TAG, public[5]);
        let last = tuple(a, beta, gamma, LAST_TAG, public[6]);
        let first = inverse(a, first)?;
        let last = inverse(a, last)?;
        let minus = a.base(Fp::MINUS_ONE);
        let sum = a.sum(&[first, last]);
        Some(a.mul(minus, sum))
    }
    fn terms<A: Arith>(
        &self,
        a: &mut A,
        row: &Row<A::V>,
        s: &[A::V; sel::COUNT],
        r: &Relation<A::V>,
    ) -> Terms<A::V> {
        let (zero, one) = (a.zero(), a.one());
        let mut t = Terms {
            num: [zero; TERMS],
            den: [one; TERMS],
        };
        let x = row.main[0];
        t.num[0] = s[sel::FIRST];
        t.den[0] = tuple(a, &r.beta, r.gamma, FIRST_TAG, x);
        t.num[1] = s[sel::LAST];
        t.den[1] = tuple(a, &r.beta, r.gamma, LAST_TAG, x);
        t
    }
    fn constraints<A: Arith>(
        &self,
        a: &mut A,
        row: &Row<A::V>,
        s: &[A::V; sel::COUNT],
        r: &Relation<A::V>,
        lookups: impl FnOnce(&mut A, &Terms<A::V>) -> A::V,
    ) -> A::V {
        let terms = self.terms(a, row, s, r);
        let lookups = lookups(a, &terms);
        // Every row but the last steps by one.
        let (one, minus) = (a.one(), a.base(Fp::MINUS_ONE));
        let step = a.sub(row.next[0], row.main[0]);
        let step = a.sub(step, one);
        let not_last = a.fma(minus, s[sel::LAST], one);
        let e = a.mul(not_last, step);
        a.fma(r.alpha[0], e, lookups)
    }
}

#[cfg(feature = "prover")]
pub use prover::statement;
#[cfg(feature = "prover")]
pub use prover::trace;

#[cfg(feature = "prover")]
mod prover {
    use super::Counter;
    use crate::{
        layout::{COLS, slot},
        witness::Trace,
    };
    use alloc::vec;
    use starkryoshka_adapter_common::{PublicInputs, ZkVmId};
    use starkryoshka_field::Fp;

    /// The statement that `count` values from `start` were counted: the
    /// public values hash starts with both ends as big-endian lanes.
    #[must_use]
    pub fn statement(start: u64, count: u64) -> PublicInputs {
        let mut public_values_hash = [0; 32];
        public_values_hash[..8].copy_from_slice(&start.to_be_bytes());
        public_values_hash[8..16].copy_from_slice(&(start + count - 1).to_be_bytes());
        PublicInputs {
            zkvm_id: ZkVmId::LeanVm,
            program_vkey: [7; 32],
            public_values_hash,
        }
    }

    /// The trace that counts from `start`.
    #[must_use]
    pub fn trace(air: Counter, start: u64) -> Trace<Counter> {
        let mut main = vec![Fp::ZERO; COLS << air.row_log];
        for r in 0..1usize << air.row_log {
            main[slot(r, 0, air.row_log)] = Fp::from_u64(start + r as u64);
        }
        Trace {
            main,
            layout: air,
            program: Counter::PROGRAM,
        }
    }
}
