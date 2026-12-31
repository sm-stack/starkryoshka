//! Flat aggregation: one proof that verifies two or four normalized proofs.
//!
//! A child is a proof under [`Policy::AGG_SHRINK_N20`] and
//! [`Layout::SHRINK_N20`]. All children have this shape, whatever their
//! programs, keys and zkVMs are. The aggregate runs on `2^16` rows and is
//! shrunk onto the unchanged [`Layout::SHRINK_N20`], so the fixed core and the
//! L1 verifier see an ordinary statement:
//!
//! ```text
//! (ZkVmId::Aggregate, AGGREGATE_VKEY_V1, H)
//! ```
//!
//! `H` is [`aggregate_public_hash`] of the ordered [`AggregateLeaf`]s. The
//! circuit computes each leaf from the statement that the child proves. The
//! chain of the aggregate is therefore the same for all children.
//!
//! Every child was proved with its own transcript. The generic machine starts
//! one transcript, so [`Aggregate`] is a relation of its own that also fixes
//! where the second one starts. [`Aggregate4`] fixes three such places. Both
//! prove the same kind of statement. Their programs, and so their L1 keys,
//! differ, and the commitment contains the number of leaves.

use starkryoshka_adapter_common::{PublicInputs, ZkVmId};
use starkryoshka_field::{Ef, Fp};
use starkryoshka_merkle::quaternary::leaf;
use starkryoshka_transcript::poseidon2::{Digest, encode};

use crate::{
    Key, Policy, RvmError,
    air::{Air, Arith, Inverse, PUBLIC_WORDS, Relation, Row, Terms, generic_constraints},
    layout::{Layout, bus, row_at_point, sel, selectors_at_point, selectors_at_row, small},
    leanpcs::{LeanPcsMembership, RateProfile},
    leanvm::LeanVm,
    proof::{lanes, late},
    registry::{chain_vkey, step},
};

#[cfg(feature = "prover")]
mod build;
#[cfg(feature = "prover")]
pub use build::{Child, Machine, aggregate, aggregate4, key, key4, leaf_programs4};
#[cfg(all(test, feature = "prover"))]
mod tests;

/// Children of an [`Aggregate`].
pub const ARITY: usize = 2;
/// Program key in the statement of every aggregate. Its lanes are canonical.
pub const AGGREGATE_VKEY_V1: [u8; 32] = *b"starkryoshka/rvm/aggregate/v1\0\0\0";
/// Domain tag of the batch commitment.
pub const AGG_LEAF_V1: Fp = Fp::from_u64(0x4147_474c_0000_0001);
/// Last program of a [`ZkVmId::LeanVm`] leaf chain with an N25 first proof.
///
/// It verifies a bridge of the layout that these chains share, and only under
/// [`Policy::AGG_BRIDGE_N22`]. A leaf chain that ends in it therefore has the
/// bridge that the security bound requires. It says nothing about the client,
/// nor about the work of the first proof, see [`Aggregate4::admits`].
pub const AGG_SHRINK_PROGRAM: Digest = [
    Fp::from_u64(0x97be_8efd_e210_e5f0),
    Fp::from_u64(0x0185_ec4f_89be_24e2),
    Fp::from_u64(0x03f9_b319_1ea3_f5a5),
    Fp::from_u64(0xabe0_48b2_b472_0828),
];
/// [`AGG_SHRINK_PROGRAM`] for an N26 first proof, whose bridge is larger.
pub const AGG_SHRINK_N26_PROGRAM: Digest = [
    Fp::from_u64(0x6123_6558_740d_b450),
    Fp::from_u64(0x389c_e2b8_4ac2_4889),
    Fp::from_u64(0x83db_70c8_2ad4_da9a),
    Fp::from_u64(0x8f90_7f60_6b8b_138d),
];

/// The generic machine with a second transcript.
///
/// The capacity of transcript block `restart` is that of an empty transcript,
/// `[TRANSCRIPT_TAG, 0, 0, 0]`. Every other constraint and lookup is the one
/// of [`Layout`]. The restart belongs to the protocol description.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Aggregate {
    /// Block sizes of the machine.
    pub layout: Layout,
    /// Transcript permutations of the first child.
    pub restart: usize,
}

impl Aggregate {
    /// The key that every aggregate is proved for.
    pub const KEY: Key<Self> = Key {
        policy: Policy::AGG_BRIDGE_N22,
        layout: Self {
            layout: Layout {
                row_log: 16,
                hash: 978,
                transcript: 403,
                chain: 2874,
                base_folds: 60,
                ext_folds: 93,
                digits: 236,
                equality: 266,
                dots: 1003,
                sboxes: 75,
                gates: 984,
                constants: 16,
                memory: 780,
            },
            restart: 201,
        },
        program: [
            Fp::from_u64(12_991_702_504_495_989_735),
            Fp::from_u64(14_124_040_849_419_724_094),
            Fp::from_u64(1_332_965_214_861_252_939),
            Fp::from_u64(10_652_731_506_390_300_921),
        ],
    };
    /// Program digest of the machine that shrinks an aggregate.
    pub const SHRINK_PROGRAM: Digest = [
        Fp::from_u64(2_783_254_437_283_063_583),
        Fp::from_u64(13_587_123_928_773_988_720),
        Fp::from_u64(3_360_611_188_966_390_120),
        Fp::from_u64(10_289_770_993_569_773_950),
    ];

    /// Programs of the chain to register for [`ZkVmId::Aggregate`].
    #[must_use]
    pub const fn programs() -> [Digest; 2] {
        [Self::KEY.program, Self::SHRINK_PROGRAM]
    }
}

/// Third row of the permutation before transcript block `block`.
const fn turn(l: &Layout, block: usize) -> usize {
    3 * (l.hash + block) + 2
}

/// Selectors of the generic machine, with [`sel::HASH_LAST`] also on the row
/// before every restart.
fn marked_at_row(l: &Layout, restarts: &[usize], row: usize) -> [Ef; sel::COUNT] {
    let mut s = selectors_at_row(l, row);
    if restarts.iter().any(|&block| row == turn(l, block)) {
        s[sel::HASH_LAST] = Ef::ONE;
    }
    s
}

/// [`marked_at_row`] at a verifier point.
fn marked_at_point<A: Arith>(
    a: &mut A,
    l: &Layout,
    restarts: &[usize],
    point: &[A::V],
) -> [A::V; sel::COUNT] {
    let mut s = selectors_at_point(a, l, point);
    for &block in restarts {
        let restart = row_at_point(a, point, turn(l, block));
        s[sel::HASH_LAST] = a.sum(&[s[sel::HASH_LAST], restart]);
    }
    s
}

/// Selector of the row that ends the program hash. Of the marked rows it is
/// the first. Each factor is a line in the row index that is one there and
/// zero at its restart.
fn hash_end<A: Arith>(a: &mut A, l: &Layout, restarts: &[usize], s: &[A::V; sel::COUNT]) -> A::V {
    restarts.iter().fold(s[sel::HASH_LAST], |end, &block| {
        let scale = small(3 * block).inv().unwrap_or(Fp::ZERO);
        let line = a.base(scale * small(turn(l, block)));
        let line = a.linear([(-scale, s[sel::INDEX])], line);
        a.mul(end, line)
    })
}

impl Air for Aggregate {
    type Id = [u8; 8 * 14];
    fn row_log(&self) -> usize {
        self.layout.row_log
    }
    fn is_valid(&self) -> bool {
        // Block zero is the start that the generic machine already has.
        self.layout.is_valid() && 0 < self.restart && self.restart < self.layout.transcript
    }
    fn id(&self) -> Self::Id {
        let mut out = [0; 8 * 14];
        out[..8 * 13].copy_from_slice(&self.layout.id());
        out[8 * 13..].copy_from_slice(&(self.restart as u64).to_be_bytes());
        out
    }
    fn tag(&self) -> &'static [u8] {
        b"starkryoshka/rvm/aggregate-2/v1"
    }
    fn selectors_at_row(&self, row: usize) -> [Ef; sel::COUNT] {
        marked_at_row(&self.layout, &[self.restart], row)
    }
    fn selectors_at_point<A: Arith>(&self, a: &mut A, point: &[A::V]) -> [A::V; sel::COUNT] {
        marked_at_point(a, &self.layout, &[self.restart], point)
    }
    fn public_sum<A: Arith>(
        &self,
        a: &mut A,
        public: &[A::V; PUBLIC_WORDS],
        beta: &[A::V; bus::WIDTH],
        gamma: A::V,
        inverse: &mut Inverse<'_, A>,
    ) -> Option<A::V> {
        self.layout.public_sum(a, public, beta, gamma, inverse)
    }
    fn terms<A: Arith>(
        &self,
        a: &mut A,
        row: &Row<A::V>,
        s: &[A::V; sel::COUNT],
        r: &Relation<A::V>,
    ) -> Terms<A::V> {
        self.layout.terms(a, row, s, r)
    }
    fn constraints<A: Arith>(
        &self,
        a: &mut A,
        row: &Row<A::V>,
        s: &[A::V; sel::COUNT],
        r: &Relation<A::V>,
        lookups: impl FnOnce(&mut A, &Terms<A::V>) -> A::V,
    ) -> A::V {
        let hash_end = |a: &mut A| hash_end(a, &self.layout, &[self.restart], s);
        generic_constraints(a, row, s, r, &self.layout, hash_end, lookups)
    }
}

/// The generic machine with four transcripts, as [`Aggregate`] has two.
///
/// Each of the three blocks `restarts` starts from the capacity of an empty
/// transcript.
///
/// **What binds the restarts.** [`Key::program`] is the digest of the wiring
/// and the constants. It covers neither the block sizes nor the restarts, so
/// two machines that differ only there share it. [`Air::id`] writes all three
/// positions into [`Key::description`], which starts every transcript of the
/// relation. The machine above verifies one description, which is a constant of
/// its program. [`Self::SHRINK_PROGRAM`] therefore fixes the restarts, and with
/// it every chain key of [`Self::programs`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Aggregate4 {
    /// Block sizes of the machine.
    pub layout: Layout,
    /// First transcript block of the second, third and fourth child.
    pub restarts: [usize; Self::ARITY - 1],
}

impl Aggregate4 {
    /// Children of the aggregate.
    pub const ARITY: usize = 4;
    /// The key that every aggregate of four is proved for. Its program alone
    /// does not fix the restarts, see [`Aggregate4`].
    pub const KEY: Key<Self> = Key {
        policy: Policy::AGG_BRIDGE_N22,
        layout: Self {
            layout: Layout {
                row_log: 16,
                hash: 1935,
                transcript: 805,
                chain: 5748,
                base_folds: 120,
                ext_folds: 186,
                digits: 475,
                equality: 532,
                dots: 2006,
                sboxes: 150,
                gates: 1966,
                constants: 16,
                memory: 1542,
            },
            restarts: [201, 402, 603],
        },
        program: [
            Fp::from_u64(12_500_566_779_493_001_057),
            Fp::from_u64(11_458_922_074_593_295_995),
            Fp::from_u64(7_594_584_898_140_653_495),
            Fp::from_u64(1_239_458_049_109_872_523),
        ],
    };
    /// Program digest of the machine that shrinks an aggregate of four. It
    /// binds the description of [`Self::KEY`] and so the restarts.
    pub const SHRINK_PROGRAM: Digest = [
        Fp::from_u64(10_608_116_377_217_996_061),
        Fp::from_u64(17_911_392_244_828_569_468),
        Fp::from_u64(13_243_997_579_827_096_512),
        Fp::from_u64(13_871_928_398_050_217_221),
    ];

    /// Programs of the chain to register for [`ZkVmId::Aggregate`]. The inner
    /// key is [`AGGREGATE_VKEY_V1`], as for [`Aggregate::programs`].
    #[must_use]
    pub const fn programs() -> [Digest; 2] {
        [Self::KEY.program, Self::SHRINK_PROGRAM]
    }

    /// Statement that an aggregate of these leaves proves.
    ///
    /// # Errors
    /// Propagates [`aggregate_public_hash`].
    pub fn statement(leaves: &[AggregateLeaf; Self::ARITY]) -> Result<PublicInputs, RvmError> {
        statement(leaves)
    }

    /// Statement that the L1 verifier accepts for an aggregate of these leaves.
    ///
    /// # Errors
    /// Propagates [`aggregate_public_hash`].
    pub fn l1_statement(leaves: &[AggregateLeaf; Self::ARITY]) -> Result<PublicInputs, RvmError> {
        l1_statement(&Self::programs(), leaves)
    }

    /// Whether four first proofs of this relation leave the aggregate 129 bits.
    ///
    /// Four children share the error budget that two have in [`Aggregate`], so
    /// more first proofs need [`late::MoreWork`]. With the work of a single
    /// chain only leanVM, leanPCS at rate 1/16 and `ZisK` fit. SP1, leanPCS at
    /// rate 1/4 and gkr-keccak do not. `soundcalc_wrapper/aggregate.py` has the
    /// bound of each. For leanPCS it covers the wrapper alone. Its client error
    /// is too large for a batch of four.
    ///
    /// The aggregate does not check this and neither does the last program of a
    /// leaf chain, which is the same for both amounts of work. Only the key and
    /// the programs below it differ. Compute the programs of an accepted leaf
    /// from its client key with [`leaf_programs4`], which applies this rule.
    #[must_use]
    pub fn admits(air: &impl late::Air) -> bool {
        let is = |shape: &[u8]| air.zkvm_id() == ZkVmId::LeanVm && air.shape().as_ref() == shape;
        match air.schedule() {
            late::AGG4_N25 => air.zkvm_id() == ZkVmId::LeanVm,
            late::AGG4_N26 => matches!(air.zkvm_id(), ZkVmId::LeanVm | ZkVmId::Sp1),
            late::N25 => {
                is(late::Air::shape(&LeanVm))
                    || is(late::Air::shape(&LeanPcsMembership(RateProfile::Rate16)))
            }
            late::N22 => air.zkvm_id() == ZkVmId::Zisk,
            _ => false,
        }
    }
}

impl Air for Aggregate4 {
    type Id = [u8; 8 * 16];
    fn row_log(&self) -> usize {
        self.layout.row_log
    }
    fn is_valid(&self) -> bool {
        // Strictly increasing from block zero, where the first child starts.
        let [second, third, fourth] = self.restarts;
        self.layout.is_valid()
            && 0 < second
            && second < third
            && third < fourth
            && fourth < self.layout.transcript
    }
    fn id(&self) -> Self::Id {
        let mut out = [0; 8 * 16];
        let (layout, restarts) = out.split_at_mut(8 * 13);
        layout.copy_from_slice(&self.layout.id());
        for (o, block) in restarts.as_chunks_mut().0.iter_mut().zip(self.restarts) {
            *o = (block as u64).to_be_bytes();
        }
        out
    }
    fn tag(&self) -> &'static [u8] {
        b"starkryoshka/rvm/aggregate-4/v1"
    }
    fn selectors_at_row(&self, row: usize) -> [Ef; sel::COUNT] {
        marked_at_row(&self.layout, &self.restarts, row)
    }
    fn selectors_at_point<A: Arith>(&self, a: &mut A, point: &[A::V]) -> [A::V; sel::COUNT] {
        marked_at_point(a, &self.layout, &self.restarts, point)
    }
    fn public_sum<A: Arith>(
        &self,
        a: &mut A,
        public: &[A::V; PUBLIC_WORDS],
        beta: &[A::V; bus::WIDTH],
        gamma: A::V,
        inverse: &mut Inverse<'_, A>,
    ) -> Option<A::V> {
        self.layout.public_sum(a, public, beta, gamma, inverse)
    }
    fn terms<A: Arith>(
        &self,
        a: &mut A,
        row: &Row<A::V>,
        s: &[A::V; sel::COUNT],
        r: &Relation<A::V>,
    ) -> Terms<A::V> {
        self.layout.terms(a, row, s, r)
    }
    fn constraints<A: Arith>(
        &self,
        a: &mut A,
        row: &Row<A::V>,
        s: &[A::V; sel::COUNT],
        r: &Relation<A::V>,
        lookups: impl FnOnce(&mut A, &Terms<A::V>) -> A::V,
    ) -> A::V {
        let hash_end = |a: &mut A| hash_end(a, &self.layout, &self.restarts, s);
        generic_constraints(a, row, s, r, &self.layout, hash_end, lookups)
    }
}

/// One proved statement of a batch, as a consumer knows it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AggregateLeaf {
    /// The zkVM.
    pub zkvm_id: ZkVmId,
    /// Chain key of all programs of the child, including the normalized one:
    /// what [`crate::registry::chain_vkey`] returns.
    ///
    /// Accept only keys of chains whose bridge, or generic adapter, is proved
    /// under [`Policy::AGG_BRIDGE_N22`]. The aggregate does not check this. A
    /// proof under [`Policy::BRIDGE_N22`] can also be shrunk to a valid child,
    /// whose key is the one registered for its single chain. Keep a separate
    /// list of leaf keys and do not take them from the single-chain registry.
    ///
    /// For an [`Aggregate`] of two this rule is enough. A leaf of an
    /// [`Aggregate4`] also needs a first proof with the work that
    /// [`Aggregate4::admits`] requires. Its bridge does not show that work, so
    /// keep another list for batches of four, with keys from
    /// [`leaf_programs4`].
    pub chain_vkey: [u8; 32],
    /// Hash of the public values.
    pub public_values_hash: [u8; 32],
}

impl AggregateLeaf {
    /// Leaf of a child with this program digest and statement.
    #[must_use]
    pub fn new(program: &Digest, public: PublicInputs) -> Self {
        Self {
            zkvm_id: public.zkvm_id,
            chain_vkey: step(program, &public.program_vkey),
            public_values_hash: public.public_values_hash,
        }
    }
    /// Nine base lanes in three cells.
    fn cells(&self) -> [Ef; 3] {
        let v = lanes(&self.chain_vkey);
        let h = lanes(&self.public_values_hash);
        let zkvm = Fp::from_u64(self.zkvm_id as u64);
        [
            Ef([v[0], v[1], v[2]]),
            Ef([v[3], zkvm, h[0]]),
            Ef([h[1], h[2], h[3]]),
        ]
    }
}

/// Commitment to an ordered batch. From `A = 0`, each pair of leaves gives
///
/// ```text
/// A' = C(p(A0, A1, A2), p(A3, AGG_LEAF_V1, K), L[2j], L[2j + 1])
/// ```
///
/// where `K` is the length of the batch, `p(a, b, c) = a + b u + c u^2`, a leaf
/// is `L = [p(V0, V1, V2), p(V3, zkvm, h0), p(h1, h2, h3)]` and `C` is the
/// digest of eight cells as a Merkle leaf. Keys and hashes are read by their
/// [`lanes`], so byte strings that are equal modulo `p` commit alike.
///
/// [`Aggregate`] proves batches of two and [`Aggregate4`] batches of four. The
/// other lengths are defined so that a different count never has the same
/// preimage.
///
/// # Errors
/// Rejects an empty batch, an odd length and a leaf that is an aggregate.
pub fn aggregate_public_hash(leaves: &[AggregateLeaf]) -> Result<[u8; 32], RvmError> {
    if leaves.iter().any(|l| l.zkvm_id == ZkVmId::Aggregate) {
        return Err(RvmError::Statement);
    }
    commitment(leaves)
}

/// [`aggregate_public_hash`] of leaves with any zkVM.
fn commitment(leaves: &[AggregateLeaf]) -> Result<[u8; 32], RvmError> {
    let (pairs, []) = leaves.as_chunks::<2>() else {
        return Err(RvmError::Statement);
    };
    if pairs.is_empty() {
        return Err(RvmError::Statement);
    }
    let count = Fp::from_u64(leaves.len() as u64);
    let mut state = Digest::default();
    for [left, right] in pairs {
        let mut cells = [Ef::ZERO; 8];
        cells[0] = Ef([state[0], state[1], state[2]]);
        cells[1] = Ef([state[3], AGG_LEAF_V1, count]);
        cells[2..5].copy_from_slice(&left.cells());
        cells[5..].copy_from_slice(&right.cells());
        state = leaf(0, &cells).map_err(|_| RvmError::Statement)?;
    }
    Ok(encode(state))
}

/// Statement that an aggregate of these leaves proves.
///
/// # Errors
/// Propagates [`aggregate_public_hash`].
pub fn aggregate_statement(leaves: &[AggregateLeaf; ARITY]) -> Result<PublicInputs, RvmError> {
    statement(leaves)
}

fn statement(leaves: &[AggregateLeaf]) -> Result<PublicInputs, RvmError> {
    Ok(PublicInputs {
        zkvm_id: ZkVmId::Aggregate,
        program_vkey: AGGREGATE_VKEY_V1,
        public_values_hash: aggregate_public_hash(leaves)?,
    })
}

/// Statement that the L1 verifier accepts for an aggregate of these leaves.
///
/// # Errors
/// Propagates [`aggregate_public_hash`].
pub fn aggregate_l1_statement(leaves: &[AggregateLeaf; ARITY]) -> Result<PublicInputs, RvmError> {
    l1_statement(&Aggregate::programs(), leaves)
}

fn l1_statement(programs: &[Digest], leaves: &[AggregateLeaf]) -> Result<PublicInputs, RvmError> {
    let public = statement(leaves)?;
    Ok(PublicInputs {
        program_vkey: chain_vkey(programs, &public.program_vkey),
        ..public
    })
}
