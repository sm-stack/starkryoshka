//! The proof stages shared by `cuda-prove` and the wrap service: registered
//! wiring for the first proof, then bridge n22, n20, n19 and n17. An aggregate
//! joins two or four chains that stop at n20 and replaces their last stages.
use crate::{Result, budget::Budget, lane};
use starkryoshka_adapter_common::{PublicInputs, ZkVmId};
use starkryoshka_field::Fp;
use starkryoshka_l1_verifier::vmless;
use starkryoshka_rvm::{
    self as rvm, Key, Policy, RvmError,
    aggregate::{self as agg, Aggregate, Aggregate4, AggregateLeaf, aggregate_l1_statement},
    air::Air,
    layout::Layout,
    proof::late,
    recursion::{
        ProofReader, complete,
        late::{bridge, build_bridge},
        shrink, shrink_key,
    },
    registry::chain_vkey,
};
use starkryoshka_transcript::{
    phase,
    poseidon2::{Digest, decode},
    prover_pool,
};
use std::sync::{Arc, OnceLock};

// Peak device GiB of each stage beyond the shared tables, rounded up from
// the table dimensions. The n20 trees span 2^28 points at rate 1/256.
/// First proof at n25, excluding its registered fixed tree.
pub const N25_GIB: u64 = 13;
/// Registered n25 wiring: coefficients, codeword and tree.
pub const FIXED_GIB: u64 = 3;
/// First proof at n26. Its live tables take 16 GiB. This also covers the peak
/// of 25.47 GiB that the whole device reached for one n26 proof of SP1.
pub const N26_GIB: u64 = 20;
/// Registered n26 wiring. Both sizes have codewords of 2^28 elements.
pub const FIXED_N26_GIB: u64 = 4;
const BRIDGE_GIB: u64 = 3;
const SHRINK_GIB: u64 = 8;
const OUTER_GIB: u64 = 1;
// An aggregate holds no registered wiring while it runs. Its stages still find
// room, because the wiring of others always leaves that of a first proof.
const _: () = assert!(BRIDGE_GIB <= N25_GIB && SHRINK_GIB <= N25_GIB);

/// The device stream of one wrap.
#[derive(Clone, Copy)]
pub struct Lane<'a> {
    pub index: usize,
    /// Present only when other wraps share the device.
    pub budget: Option<&'a Budget>,
}
impl Lane<'_> {
    /// Run one accelerated stage on this wrap's lane. The wait for device
    /// memory stays outside the pool, whose workers all wraps share.
    pub fn run<T: Send>(&self, gib: u64, f: impl FnOnce() -> T + Send) -> Result<T> {
        let _permit = self.budget.map(|b| b.acquire(gib << 30));
        Ok(prover_pool()?.install(|| lane::scoped(self.index, f)))
    }
}

/// Fixed wiring with its commitment resident on the device.
pub struct Fixed {
    /// Lets later proofs of the same program skip rebuilding the table.
    pub table: late::RegisteredTable,
    pub key: late::Key,
    pub commitment: late::FixedCommitment,
}

/// Replace a rebuilt table by the registered one, or fail if they differ. A
/// table that already is the registered one needs no comparison.
pub fn reuse(registered: &Arc<Vec<Fp>>, table: &mut Arc<Vec<Fp>>) -> Result<()> {
    use rayon::prelude::*;
    if Arc::ptr_eq(registered, table) {
        return Ok(());
    }
    let same = registered.len() == table.len()
        && prover_pool()?.install(|| {
            let pairs = registered.par_chunks(1 << 16);
            pairs.zip(table.par_chunks(1 << 16)).all(|(a, b)| a == b)
        });
    if !same {
        return Err("fixed table differs from its registration".into());
    }
    *table = registered.clone();
    Ok(())
}

/// Bridge and shrink keys of one inner program, built by its first wrap. The
/// two kinds of [`Chain`] have different keys.
#[derive(Clone, Copy)]
pub struct Keys {
    program_vkey: [u8; 32],
    statement: PublicInputs,
    pub bridge: Key,
    pub shrink: Key,
}

/// What a chain is proved for, which fixes the schedules of its bridge and of
/// the n20 proof above it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Chain {
    /// Its own L1 proof.
    Single,
    /// A child of an aggregate of either size.
    Leaf,
}
impl Chain {
    const fn policies(self) -> (Policy, Policy) {
        match self {
            Self::Single => (Policy::BRIDGE_N22, Policy::SHRINK_N20),
            Self::Leaf => (Policy::AGG_BRIDGE_N22, Policy::AGG_SHRINK_N20),
        }
    }
}

/// An n20 proof of the shape that aggregates verify.
#[derive(Clone, Debug)]
pub struct Normalized {
    /// Program of the machine that made the proof.
    pub program: Digest,
    pub public: PublicInputs,
    pub proof: Vec<u8>,
}
impl Normalized {
    /// Run the native verifier. [`aggregate`] and [`aggregate4`] expect this of
    /// their children.
    pub fn verify(&self) -> std::result::Result<(), RvmError> {
        rvm::verify(&agg::Child::key(self.program), self.public, &self.proof)
    }
    /// What the aggregate says about this child.
    pub fn leaf(&self) -> AggregateLeaf {
        AggregateLeaf::new(&self.program, self.public)
    }
    fn child(&self) -> agg::Child<'_> {
        agg::Child {
            program: self.program,
            public: self.public,
            proof: ProofReader::new(&self.proof),
        }
    }
}

/// The children of the checked-in aggregate, of two different systems. They
/// are the stage inputs of `cuda-prove --route aggregate` and of the tests.
pub fn pinned_children() -> Result<[Normalized; agg::ARITY]> {
    pinned(
        include_str!("../../../core/l1-verifier/fixtures/aggregate.json"),
        [
            include_bytes!("../../../core/l1-verifier/fixtures/aggregate_leanvm.n20"),
            include_bytes!("../../../core/l1-verifier/fixtures/aggregate_gkr_keccak.n20"),
        ],
    )
}

/// The children of the checked-in aggregate of four, for `--route aggregate4`.
/// The leanVM child is the one of [`pinned_children`]. The gkr-keccak child has
/// another first proof with the work that [`Aggregate4::admits`] requires.
pub fn pinned_children4() -> Result<[Normalized; Aggregate4::ARITY]> {
    let leanvm = include_bytes!("../../../core/l1-verifier/fixtures/aggregate_leanvm.n20");
    let gkr = include_bytes!("../../../core/l1-verifier/fixtures/aggregate4_gkr_keccak.n20");
    pinned(
        include_str!("../../../core/l1-verifier/fixtures/aggregate4.json"),
        [leanvm, gkr, gkr, leanvm],
    )
}

/// The leaves of a checked-in aggregate with their proofs, in this order.
fn pinned<const K: usize>(info: &str, proofs: [&[u8]; K]) -> Result<[Normalized; K]> {
    let info: serde_json::Value = serde_json::from_str(info)?;
    let child = |(leaf, proof): (&serde_json::Value, &[u8])| -> Option<Normalized> {
        let bytes = |v: &serde_json::Value| -> Option<[u8; 32]> {
            crate::server::unhex(v.as_str()?)?.try_into().ok()
        };
        let program = |i: usize| decode(&bytes(&leaf["programs"][i])?);
        (leaf["zkvmId"] == ZkVmId::LeanVm as u8).then_some(())?;
        Some(Normalized {
            program: program(2)?,
            public: PublicInputs {
                zkvm_id: ZkVmId::LeanVm,
                program_vkey: chain_vkey(&[program(0)?, program(1)?], &bytes(&leaf["vk"])?),
                public_values_hash: bytes(&leaf["pvh"])?,
            },
            proof: proof.to_vec(),
        })
    };
    let leaves = info["leaves"].as_array().filter(|l| l.len() == K);
    let children = leaves.and_then(|l| l.iter().zip(proofs).map(child).collect::<Option<Vec<_>>>());
    let children = children.and_then(|c| c.try_into().ok());
    children.ok_or_else(|| "leaves of the checked-in aggregate".into())
}

/// Receives each proof as soon as it exists. An error stops the wrap.
pub trait Observer {
    /// Stages count from zero, the first proof. A child ends with stage two,
    /// and an aggregate starts with stage one.
    fn proof(&mut self, stage: usize, bytes: &[u8]) -> Result<()>;
    /// The L1 statement, before the last two proofs.
    fn outer(&mut self, _: PublicInputs) -> Result<()> {
        Ok(())
    }
}

/// The stages behind the first proof.
pub struct Tail<'a> {
    pub lane: Lane<'a>,
    /// Keys of one program. Use another cell for [`Self::normalize`].
    pub keys: &'a OnceLock<Keys>,
    /// Add the native checks of the first three proofs.
    pub verify_intermediate: bool,
}
impl Tail<'_> {
    /// Compress a first proof to the L1 proof and verify the result.
    pub fn finish(
        &self,
        air: &(impl late::Air + Sync),
        key: late::Key,
        public: PublicInputs,
        proof: Vec<u8>,
        observer: &mut impl Observer,
    ) -> Result<(PublicInputs, Keys, Vec<u8>)> {
        let (keys, n20, proof) = self.compress(Chain::Single, air, key, public, proof, observer)?;
        let (outer, proof) = finish(&self.lane, &keys.shrink, n20, &proof, observer)?;
        Ok((outer, keys, proof))
    }

    /// Compress a first proof to a child for [`aggregate`] or [`aggregate4`].
    /// Most children of the latter need [`late::MoreWork`] in `air`, see
    /// [`Aggregate4::admits`]. The caller must verify the final proof before
    /// releasing it.
    pub fn normalize(
        &self,
        air: &(impl late::Air + Sync),
        key: late::Key,
        public: PublicInputs,
        proof: Vec<u8>,
        observer: &mut impl Observer,
    ) -> Result<(Keys, Normalized)> {
        let (keys, public, proof) =
            self.compress(Chain::Leaf, air, key, public, proof, observer)?;
        let program = keys.shrink.program;
        if keys.shrink != agg::Child::key(program) {
            return Err("child shape".into());
        }
        let child = Normalized {
            program,
            public,
            proof,
        };
        Ok((keys, child))
    }

    /// Bridge n22 and n20. Returns the statement of the last proof with it.
    fn compress(
        &self,
        chain: Chain,
        air: &(impl late::Air + Sync),
        key: late::Key,
        public: PublicInputs,
        proof: Vec<u8>,
        observer: &mut impl Observer,
    ) -> Result<(Keys, PublicInputs, Vec<u8>)> {
        observer.proof(0, &proof)?;
        let timer = phase("prep");
        let pool = prover_pool()?;
        let (bridge_policy, shrink_policy) = chain.policies();
        let keys = self.keys.get().copied();
        let keys = keys
            .filter(|k| k.program_vkey == public.program_vkey && k.bridge.policy == bridge_policy);
        let (trusted, actual) = pool.install(|| {
            rayon::join(
                || {
                    if let Some(mut keys) = keys {
                        keys.statement.public_values_hash = public.public_values_hash;
                        return Ok((keys.statement, keys.bridge));
                    }
                    let (statement, blank) = bridge(air, &key, public, None)?;
                    let machine = complete(bridge_policy, blank)?;
                    Ok::<_, RvmError>((
                        statement,
                        Key {
                            policy: bridge_policy,
                            layout: machine.layout,
                            program: machine.program_digest(),
                        },
                    ))
                },
                || {
                    let (bound, circuit) = if self.verify_intermediate {
                        bridge(air, &key, public, Some(&proof))?
                    } else {
                        build_bridge(air, &key, public, Some(&proof))?
                    };
                    Ok::<_, RvmError>((bound, complete(bridge_policy, circuit)?.trace()))
                },
            )
        });
        let (statement, bridge_key) = trusted?;
        // Trace construction already hashed the program to populate memory.
        let (bound, trace) = actual?;
        if bound != statement || trace.program != bridge_key.program {
            return Err("bridge binding".into());
        }
        drop(timer);
        let check = self.verify_intermediate;
        let proof = layer(&self.lane, BRIDGE_GIB, &bridge_key, statement, trace, check)?;
        observer.proof(1, &proof)?;

        let timer = phase("prep");
        let (key20, actual) = pool.install(|| {
            rayon::join(
                || {
                    keys.map_or_else(
                        || shrink_key(shrink_policy, &bridge_key),
                        |keys| Ok(keys.shrink),
                    )
                },
                || shrink_trace(shrink_policy, &bridge_key, statement, &proof),
            )
        });
        let key20 = key20?;
        let (n20, trace) = actual?;
        if trace.program != key20.program {
            return Err("shrink binding".into());
        }
        let keys = Keys {
            program_vkey: public.program_vkey,
            statement,
            bridge: bridge_key,
            shrink: key20,
        };
        self.keys.get_or_init(|| keys);
        drop(timer);
        let proof = layer(&self.lane, SHRINK_GIB, &key20, n20, trace, check)?;
        observer.proof(2, &proof)?;
        Ok((keys, n20, proof))
    }
}

/// Join two children in one L1 proof and verify the result. Every key is a
/// constant, so there is nothing to register or to keep.
pub fn aggregate(
    lane: &Lane<'_>,
    children: [&Normalized; agg::ARITY],
    verify_intermediate: bool,
    observer: &mut impl Observer,
) -> Result<(PublicInputs, Vec<u8>)> {
    let expected = aggregate_l1_statement(&children.map(Normalized::leaf))?;
    let compile = || agg::aggregate(children.map(Normalized::child));
    let keys = (Aggregate::KEY, Aggregate::SHRINK_PROGRAM);
    join(lane, keys, compile, expected, verify_intermediate, observer)
}

/// [`aggregate`] for four children.
///
/// This proves the relation and no more. A child whose first proof
/// [`Aggregate4::admits`] refuses is joined as well, and can leave the batch below
/// 129 bits. Nothing in a [`Normalized`] shows that work. Callers that make the
/// first proofs have to ensure it, and consumers accept only leaf keys from
/// [`agg::leaf_programs4`].
pub fn aggregate4(
    lane: &Lane<'_>,
    children: [&Normalized; Aggregate4::ARITY],
    verify_intermediate: bool,
    observer: &mut impl Observer,
) -> Result<(PublicInputs, Vec<u8>)> {
    let expected = Aggregate4::l1_statement(&children.map(Normalized::leaf))?;
    let compile = || agg::aggregate4(children.map(Normalized::child));
    let keys = (Aggregate4::KEY, Aggregate4::SHRINK_PROGRAM);
    join(lane, keys, compile, expected, verify_intermediate, observer)
}

/// The four stages of an aggregate of any size. `keys` are the key of its
/// machine and the program that shrinks it, and `expected` is the L1 statement
/// of the leaves.
fn join<M: Air + Send + Sync>(
    lane: &Lane<'_>,
    (key, shrink_program): (Key<M>, Digest),
    compile: impl FnOnce() -> std::result::Result<(PublicInputs, agg::Machine<M>), RvmError> + Send,
    expected: PublicInputs,
    verify_intermediate: bool,
    observer: &mut impl Observer,
) -> Result<(PublicInputs, Vec<u8>)> {
    let pool = prover_pool()?;
    let timer = phase("prep");
    let (public, trace) = pool.install(|| {
        let (public, machine) = compile()?;
        Ok::<_, RvmError>((public, machine.trace()))
    })?;
    if (trace.layout, trace.program) != (key.layout, key.program) {
        return Err("aggregate binding".into());
    }
    drop(timer);
    let proof = layer(lane, BRIDGE_GIB, &key, public, trace, verify_intermediate)?;
    observer.proof(1, &proof)?;

    let timer = phase("prep");
    let key20 = Key {
        policy: Policy::SHRINK_N20,
        layout: Layout::SHRINK_N20,
        program: shrink_program,
    };
    let (n20, trace) = pool.install(|| shrink_trace(key20.policy, &key, public, &proof))?;
    if trace.program != key20.program {
        return Err("aggregate shrink binding".into());
    }
    drop(timer);
    let proof = layer(lane, SHRINK_GIB, &key20, n20, trace, verify_intermediate)?;
    observer.proof(2, &proof)?;

    let (outer, proof) = finish(lane, &key20, n20, &proof, observer)?;
    if outer != expected {
        return Err("L1 statement differs from the children".into());
    }
    Ok((outer, proof))
}

/// Prove one machine on the lane, and check the proof if `verify` is set.
fn layer<M: Air + Sync>(
    lane: &Lane<'_>,
    gib: u64,
    key: &Key<M>,
    public: PublicInputs,
    trace: rvm::witness::Trace<M>,
    verify: bool,
) -> Result<Vec<u8>> {
    let proof = lane.run(gib, || rvm::prove(key, public, &trace))??;
    drop(trace);
    if verify {
        let _timer = phase("verify");
        rvm::verify(key, public, &proof)?;
    }
    Ok(proof)
}

/// The machine that verifies `proof`, with its statement.
fn shrink_trace<M: Air>(
    policy: Policy,
    inner: &Key<M>,
    public: PublicInputs,
    proof: &[u8],
) -> std::result::Result<(PublicInputs, rvm::witness::Trace), RvmError> {
    let (outer, circuit) = shrink(inner, public, &mut ProofReader::new(proof))?;
    Ok((outer, complete(policy, circuit)?.trace()))
}

/// The fixed core n19 and the L1 proof above an n20 proof.
fn finish(
    lane: &Lane<'_>,
    key20: &Key,
    public: PublicInputs,
    proof: &[u8],
    observer: &mut impl Observer,
) -> Result<(PublicInputs, Vec<u8>)> {
    let timer = phase("prep");
    let (outer, table) = rvm::fixed::materialize_proved(key20, public, proof)?;
    if outer.zkvm_id != public.zkvm_id {
        return Err("outer statement binding".into());
    }
    observer.outer(outer)?;
    drop(timer);
    let (core, checked) = lane.run(OUTER_GIB, || vmless::prove_checked_core(outer, &table))??;
    observer.proof(3, &core)?;
    let proof = lane.run(OUTER_GIB, || checked.prove())??;
    {
        let _timer = phase("verify");
        vmless::verify(outer, &proof)?;
    }
    observer.proof(4, &proof)?;
    Ok((outer, proof))
}

#[test]
fn registered_wiring_is_reused_only_for_the_same_table() -> Result<()> {
    let registered = Arc::new(vec![Fp::ONE; 3 << 16]);
    let mut table = Arc::new(registered.to_vec());
    reuse(&registered, &mut table)?;
    assert!(Arc::ptr_eq(&registered, &table));
    for i in [0, 1 << 16, (3 << 16) - 1] {
        let mut other = registered.to_vec();
        other[i] = Fp::TWO;
        assert!(reuse(&registered, &mut Arc::new(other)).is_err());
    }
    let short = registered[1..].to_vec();
    assert!(reuse(&registered, &mut Arc::new(short)).is_err());
    Ok(())
}

/// The children verify natively and give the statement of the checked-in L1
/// proof, which verifies too.
#[test]
fn pinned_children_belong_to_the_pinned_aggregate() -> Result<()> {
    const STATEMENT: &[u8; 65] =
        include_bytes!("../../../core/l1-verifier/fixtures/aggregate.statement");
    const PROOF: &[u8] = include_bytes!("../../../core/l1-verifier/fixtures/vmless/aggregate.bin");
    let children = pinned_children()?;
    for child in &children {
        child.verify()?;
        let mut other = child.clone();
        other.public.public_values_hash[31] ^= 1;
        assert!(other.verify().is_err());
        assert_ne!(other.leaf(), child.leaf());
    }
    // Two systems below the same last program, since both start at n25.
    assert!(
        children
            .iter()
            .all(|c| c.program == agg::AGG_SHRINK_PROGRAM)
    );
    let leaves = children.each_ref().map(Normalized::leaf);
    assert_ne!(leaves[0].chain_vkey, leaves[1].chain_vkey);
    let outer = aggregate_l1_statement(&leaves)?;
    assert_eq!(STATEMENT[0], outer.zkvm_id as u8);
    assert_eq!(STATEMENT[1..33], outer.program_vkey);
    assert_eq!(STATEMENT[33..], outer.public_values_hash);
    vmless::verify(outer, PROOF)?;
    Ok(())
}

/// The same for four children, in the order leanVM, gkr-keccak, gkr-keccak and
/// leanVM.
#[test]
fn pinned_children4_belong_to_the_pinned_aggregate4() -> Result<()> {
    const STATEMENT: &[u8; 65] =
        include_bytes!("../../../core/l1-verifier/fixtures/aggregate4.statement");
    const PROOF: &[u8] = include_bytes!("../../../core/l1-verifier/fixtures/vmless/aggregate4.bin");
    let children = pinned_children4()?;
    for child in &children {
        child.verify()?;
        assert_eq!(child.program, agg::AGG_SHRINK_PROGRAM);
    }
    let leaves = children.each_ref().map(Normalized::leaf);
    let [leanvm, gkr, ..] = leaves;
    assert_eq!(leaves, [leanvm, gkr, gkr, leanvm]);
    let outer = Aggregate4::l1_statement(&leaves)?;
    assert_eq!(STATEMENT[0], outer.zkvm_id as u8);
    assert_eq!(STATEMENT[1..33], outer.program_vkey);
    assert_eq!(STATEMENT[33..], outer.public_values_hash);
    vmless::verify(outer, PROOF)?;
    let swapped = Aggregate4::l1_statement(&[gkr, leanvm, gkr, leanvm])?;
    assert!(vmless::verify(swapped, PROOF).is_err());

    // The gkr-keccak client of the pair makes the same statement with less work
    // in its first proof. Only the leaf key tells them apart.
    let [other, weak] = pinned_children()?;
    assert_eq!(other.leaf(), leanvm);
    assert_eq!(weak.program, children[1].program);
    assert_eq!(weak.leaf().public_values_hash, gkr.public_values_hash);
    assert_ne!(weak.leaf().chain_vkey, gkr.chain_vkey);
    Ok(())
}

/// Proofs of the first three stages, taken one step further into children and
/// compared with the pinned ones.
#[cfg(test)]
mod children {
    use super::*;
    use starkryoshka_leanvm_verifier::vectors;
    use starkryoshka_rvm::{gkr_keccak, leanvm::LeanVm, proof::late::Prover as _};

    const LANE: Lane<'_> = Lane {
        index: 0,
        budget: None,
    };

    struct Expect<'a>(&'a Normalized, Vec<usize>);
    impl Observer for Expect<'_> {
        fn proof(&mut self, stage: usize, bytes: &[u8]) -> Result<()> {
            self.1.push(stage);
            if stage == 2 && bytes != self.0.proof {
                return Err("child differs from its fixture".into());
            }
            Ok(())
        }
    }
    fn statement(air: &impl late::Air, key: &late::Key, pvh: [u8; 32]) -> Result<PublicInputs> {
        Ok(PublicInputs {
            zkvm_id: air.zkvm_id(),
            program_vkey: key.vk(air)?,
            public_values_hash: pvh,
        })
    }
    /// Returns the programs of the child, innermost first.
    fn check(
        air: &(impl late::Air + Sync),
        key: late::Key,
        pvh: [u8; 32],
        first: Vec<u8>,
        expected: &Normalized,
    ) -> Result<[Digest; 3]> {
        let public = statement(air, &key, pvh)?;
        let keys = OnceLock::new();
        let tail = Tail {
            lane: LANE,
            keys: &keys,
            verify_intermediate: true,
        };
        let start = std::time::Instant::now();
        let mut observer = Expect(expected, Vec::new());
        let (made, child) = tail.normalize(air, key, public, first, &mut observer)?;
        println!("child in {:.0} ms", start.elapsed().as_secs_f64() * 1000.);
        assert_eq!(observer.1, [0, 1, 2]);
        assert_eq!(
            (child.program, child.public),
            (expected.program, expected.public)
        );
        assert_eq!(made.bridge.policy, Policy::AGG_BRIDGE_N22);
        let chain = [key.program(air)?, made.bridge.program, made.shrink.program];
        assert_eq!(
            chain_vkey(&chain, &public.program_vkey),
            child.leaf().chain_vkey
        );
        // The single chain has the same programs up to its last machine.
        let bridge = Key {
            policy: Policy::BRIDGE_N22,
            ..made.bridge
        };
        assert_ne!(
            shrink_key(Policy::SHRINK_N20, &bridge)?.program,
            made.shrink.program
        );
        Ok(chain)
    }
    /// Digest and first value of the registered wiring.
    fn commitment(key: &[u8]) -> Option<late::Commitment> {
        let first = u64::from_be_bytes(*key[32..].first_chunk()?);
        Some((decode(key.first_chunk()?)?, Fp::from_u64(first)))
    }
    fn gkr_keccak_client() -> Result<(gkr_keccak::Execution, late::Key)> {
        let exec = gkr_keccak::fixture::execution()?;
        let raw = include_bytes!("../../../core/l1-verifier/fixtures/gkr_keccak.key");
        let key = exec.key(commitment(raw).ok_or("gkr_keccak.key")?);
        Ok((exec, key))
    }

    /// Bridge and n20 of both children from the pinned first proofs. The bytes
    /// are those that `aggregate` starts from.
    #[test]
    #[ignore = "proves two bridges and two children, run in release or on a device"]
    fn normalized_children_match_fixtures() -> Result<()> {
        #[cfg(feature = "cuda")]
        crate::install()?;
        let [leanvm, gkr] = pinned_children()?;
        let raw = include_bytes!("../../../core/l1-verifier/fixtures/leanvm.key");
        let key = late::Key {
            iv: *vectors::GUEST_IV,
            bytecode: decode(vectors::OPENING.first_chunk().ok_or("opening")?).ok_or("root")?,
            fixed: commitment(raw).ok_or("leanvm.key")?,
        };
        let first = include_bytes!("../../../core/l1-verifier/fixtures/leanvm.n25");
        let pvh = *raw.last_chunk().ok_or("leanvm.key")?;
        check(&LeanVm, key, pvh, first.to_vec(), &leanvm)?;

        let (exec, key) = gkr_keccak_client()?;
        let first = include_bytes!("../../../core/l1-verifier/fixtures/gkr_keccak.n25");
        check(&exec.air(), key, exec.pvh, first.to_vec(), &gkr)?;
        Ok(())
    }

    /// The gkr-keccak child of the aggregate of four. Its first proof has more
    /// work and no fixture, so this makes it too. The wiring is registered for
    /// the plain relation, as [`crate::wrap::WrapService`] does it.
    #[test]
    #[ignore = "proves an n25 proof with 18 bits of work, its bridge and child, run on a device"]
    fn child_with_more_work_matches_fixture() -> Result<()> {
        #[cfg(feature = "cuda")]
        crate::install()?;
        let [_, expected, ..] = pinned_children4()?;
        let (exec, key) = gkr_keccak_client()?;
        let weak = exec.air();
        let air = late::MoreWork::new(weak).ok_or("schedule")?;
        assert!(Aggregate4::admits(&air) && !Aggregate4::admits(&weak));
        let public = statement(&air, &key, exec.pvh)?;

        let base = prover_pool()?.install(|| exec.base())?;
        let table = base.columns[0].clone();
        let fixed = LANE.run(0, || late::FixedCommitment::new(&weak, table))??;
        assert_eq!(fixed.commitment(), key.fixed);
        let first = LANE.run(N25_GIB, || {
            late::prove_prepared(&air, &key, public, &exec, Some(&fixed), (base, None))
        })??;
        late::verify(&air, &key, public, &first)?;
        let weak = statement(&weak, &key, exec.pvh).map(|public| (weak, public))?;
        assert!(late::verify(&weak.0, &key, weak.1, &first).is_err());

        let chain = check(&air, key, exec.pvh, first, &expected)?;
        assert_eq!(chain, agg::leaf_programs4(&air, &key)?);
        Ok(())
    }
}
