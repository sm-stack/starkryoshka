//! Operation counts of one verification, for sizing a circuit of this verifier. They exist only with the `count`
//! feature; without it every hook is empty and compiles away.
//!
//! An inversion, and a product by a tabulated factor, counts as one operation: a circuit takes the result as a
//! witness and checks one product, so the operations inside them are not counted.
//!
//! [`flow`] follows values through the arithmetic to count the values a circuit must commit. Additions and squares
//! are F2-linear, so a circuit carries them as linear forms of committed bits until a product needs them. A value
//! is *live* if it is a product, a square, or a sum with a live term; a live operand of a product, square or
//! inversion is a *node*, which the circuit commits; an inverse is a node too, its witness. Values are keyed by
//! their limbs, so equal values are one node, and 0 and 1 are constants, never live.

/// A counted operation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    /// `K * K`.
    KMul,
    /// `K^2`.
    KSquare,
    /// `K^-1`.
    KInv,
    /// `K + K`.
    KAdd,
    /// `E * E`, tabulated products included.
    EMul,
    /// `E * K`.
    EMulK,
    /// `E^2`.
    ESquare,
    /// `E^-1`.
    EInv,
    /// `E + E`.
    EAdd,
    /// Poseidon2 permutations of Merkle nodes.
    Poseidon2Node,
    /// Poseidon2 permutations of Merkle leaves.
    Poseidon2Leaf,
    /// Poseidon2 permutations of the Fiat-Shamir sponge.
    Poseidon2Sponge,
    /// Keccak-f\[1600\] permutations.
    KeccakF,
    /// Challenges squeezed: six 32-bit truncations of lanes each.
    Squeeze,
    /// Scalars observed: three words packed into four 48-bit lanes each.
    Observe,
    /// Words hashed into Merkle leaves, packed three to four lanes.
    LeafWords,
    /// Merkle leaves opened.
    Leaves,
    /// Merkle siblings read from the proof.
    Siblings,
    /// Query positions sampled.
    Queries,
    /// Bits of the sampled query positions.
    QueryBits,
    /// Proof-of-work checks.
    Grinds,
    /// Bits of the proof-of-work checks.
    GrindBits,
}

/// A phase of [`crate::reduce_execution`], in order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Phase {
    /// Sizes, the commitment and its OOD sample.
    Setup,
    /// The batched GKR of the bus.
    Bus,
    /// The table sumcheck and the public input.
    Tables,
    /// The KECCAK claims and their opening.
    Keccak,
    /// Ring switching.
    RingSwitch,
    /// The stacked WHIR opening.
    Opening,
}

/// Number of phases.
#[cfg(feature = "count")]
pub const PHASES: usize = Phase::Opening as usize + 1;

/// Their names, in order.
#[cfg(feature = "count")]
pub const PHASE_NAMES: [&str; PHASES] = ["setup", "bus", "tables", "keccak", "ring switch", "opening"];

/// Number of counted operations.
#[cfg(feature = "count")]
pub const OPS: usize = Op::GrindBits as usize + 1;

/// Their names, in order.
#[cfg(feature = "count")]
pub const NAMES: [&str; OPS] = [
    "K*K",
    "K^2",
    "K^-1",
    "K+K",
    "E*E",
    "E*K",
    "E^2",
    "E^-1",
    "E+E",
    "Poseidon2 node",
    "Poseidon2 leaf",
    "Poseidon2 sponge",
    "Keccak-f",
    "squeeze",
    "observe",
    "leaf words",
    "leaves",
    "siblings",
    "queries",
    "query bits",
    "grinds",
    "grind bits",
];

#[cfg(feature = "count")]
mod counters {
    use super::OPS;
    use core::sync::atomic::{AtomicBool, AtomicU64, Ordering::Relaxed};

    static COUNTS: [AtomicU64; OPS] = [const { AtomicU64::new(0) }; OPS];
    static PAUSED: AtomicBool = AtomicBool::new(false);
    static ENABLED: AtomicBool = AtomicBool::new(false);

    /// Start counting in this process. Until then every hook does nothing, so other tests built with the feature
    /// pay nothing.
    pub fn enable() {
        ENABLED.store(true, Relaxed);
    }

    pub(super) fn running() -> bool {
        ENABLED.load(Relaxed) && !PAUSED.load(Relaxed)
    }

    pub(super) fn add(op: usize, n: u64) {
        if running() {
            COUNTS[op].fetch_add(n, Relaxed);
        }
    }

    static PHASE_COUNTS: [[AtomicU64; OPS + 1]; super::PHASES] =
        [const { [const { AtomicU64::new(0) }; OPS + 1] }; super::PHASES];
    static SEEN: [AtomicU64; OPS + 1] = [const { AtomicU64::new(0) }; OPS + 1];

    /// Charge everything since the previous phase to `phase`; the last entry is nodes.
    pub(super) fn end(phase: usize, nodes: u64) {
        if !ENABLED.load(Relaxed) {
            return;
        }
        for (i, seen) in SEEN.iter().enumerate() {
            let now = if i < OPS { COUNTS[i].load(Relaxed) } else { nodes };
            let before = seen.swap(now, Relaxed);
            PHASE_COUNTS[phase][i].fetch_add(now.saturating_sub(before), Relaxed);
        }
    }

    /// Operations and nodes of each phase since the last call, which resets them.
    pub fn take_phases() -> [[u64; OPS + 1]; super::PHASES] {
        for seen in &SEEN {
            seen.store(0, Relaxed);
        }
        core::array::from_fn(|p| core::array::from_fn(|i| PHASE_COUNTS[p][i].swap(0, Relaxed)))
    }

    pub(super) fn paused<T>(f: impl FnOnce() -> T) -> T {
        let was = PAUSED.swap(true, Relaxed);
        let out = f();
        PAUSED.store(was, Relaxed);
        out
    }

    /// The counts since the last call, which resets them. Counters are global: count in a process that verifies one
    /// proof at a time.
    pub fn take() -> [u64; OPS] {
        core::array::from_fn(|i| COUNTS[i].swap(0, Relaxed))
    }
}

#[cfg(feature = "count")]
pub use counters::{enable, take, take_phases};

/// The end of `phase`: everything counted since the previous phase's end, or since a reset, is its.
#[inline]
pub(crate) fn end(phase: Phase) {
    #[cfg(feature = "count")]
    if counters::running() {
        counters::end(phase as usize, flow::nodes() as u64);
    }
    #[cfg(not(feature = "count"))]
    let _ = phase;
}

/// Count `n` operations `op`.
#[inline]
pub(crate) fn add(op: Op, n: u64) {
    #[cfg(feature = "count")]
    counters::add(op as usize, n);
    #[cfg(not(feature = "count"))]
    let _ = (op, n);
}

/// Count one operation `op`.
#[inline]
pub(crate) fn bump(op: Op) {
    add(op, 1);
}

/// Run `f` without counting.
#[inline]
pub(crate) fn paused<T>(f: impl FnOnce() -> T) -> T {
    #[cfg(feature = "count")]
    return counters::paused(f);
    #[cfg(not(feature = "count"))]
    f()
}

/// Dataflow of values, see the module documentation.
pub(crate) mod flow {
    use crate::field::{E, K};

    /// A value: its three limbs, a base element with zeros above.
    pub(crate) type Value = [u64; 3];

    #[inline]
    pub(crate) fn e(v: E) -> Value {
        [v.c0, v.c1, v.c2]
    }

    #[inline]
    pub(crate) fn k(v: K) -> Value {
        [v.0, 0, 0]
    }

    #[cfg(feature = "count")]
    mod state {
        use super::Value;
        use std::collections::BTreeSet;
        use std::sync::Mutex;

        pub(super) struct Flow {
            pub(super) live: BTreeSet<Value>,
            pub(super) nodes: BTreeSet<Value>,
        }

        pub(super) static FLOW: Mutex<Flow> = Mutex::new(Flow {
            live: BTreeSet::new(),
            nodes: BTreeSet::new(),
        });

        pub(super) fn with(f: impl FnOnce(&mut Flow)) {
            if super::super::counters::running() {
                let mut flow = FLOW.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
                f(&mut flow);
            }
        }

        pub(super) const fn constant(v: Value) -> bool {
            v[1] == 0 && v[2] == 0 && v[0] < 2
        }

        impl Flow {
            pub(super) fn operand(&mut self, v: Value) {
                if self.live.contains(&v) {
                    self.nodes.insert(v);
                }
            }
            pub(super) fn produce(&mut self, v: Value) {
                if !constant(v) {
                    self.live.insert(v);
                }
            }
        }
    }

    /// `out = a * b`.
    #[inline]
    pub(crate) fn product(a: Value, b: Value, out: Value) {
        #[cfg(feature = "count")]
        state::with(|f| {
            f.operand(a);
            f.operand(b);
            f.produce(out);
        });
        #[cfg(not(feature = "count"))]
        let _ = (a, b, out);
    }

    /// `out = a^2`.
    #[inline]
    pub(crate) fn square(a: Value, out: Value) {
        #[cfg(feature = "count")]
        state::with(|f| {
            f.operand(a);
            f.produce(out);
        });
        #[cfg(not(feature = "count"))]
        let _ = (a, out);
    }

    /// `out = a + b`.
    #[inline]
    pub(crate) fn sum(a: Value, b: Value, out: Value) {
        #[cfg(feature = "count")]
        state::with(|f| {
            if f.live.contains(&a) || f.live.contains(&b) {
                f.produce(out);
            }
        });
        #[cfg(not(feature = "count"))]
        let _ = (a, b, out);
    }

    /// `out = a^-1`.
    #[inline]
    pub(crate) fn inverse(a: Value, out: Value) {
        #[cfg(feature = "count")]
        state::with(|f| {
            f.operand(a);
            if !state::constant(out) {
                f.nodes.insert(out);
            }
        });
        #[cfg(not(feature = "count"))]
        let _ = (a, out);
    }

    /// Nodes so far.
    #[cfg(feature = "count")]
    pub(crate) fn nodes() -> usize {
        state::FLOW
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .nodes
            .len()
    }

    /// Nodes since the last call, which forgets every value: those of E with a nonzero high limb, then those of K.
    #[cfg(feature = "count")]
    pub fn take_nodes() -> [usize; 2] {
        let mut flow = state::FLOW.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
        flow.live.clear();
        let nodes = core::mem::take(&mut flow.nodes);
        let base = nodes.iter().filter(|v| v[1] == 0 && v[2] == 0).count();
        [nodes.len() - base, base]
    }
}

#[cfg(feature = "count")]
pub use flow::take_nodes;
