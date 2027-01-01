//! The aggregate as a program: a verifier for each child and the batch
//! commitment.

use super::{
    AGG_LEAF_V1, AGGREGATE_VKEY_V1, ARITY, Aggregate, Aggregate4, AggregateLeaf, statement,
};
use crate::{
    Key, Policy, RvmError,
    air::{Air, Arith},
    circuit::{Circuit, Finished, Var},
    gadgets::{U, U2},
    layout::Layout,
    proof::{lanes, late, public_words},
    recursion::{self, Checks, ProofReader, Statement, complete, shrink_key, verify},
    witness::Trace,
};
use starkryoshka_adapter_common::{PublicInputs, ZkVmId};
use starkryoshka_field::{Ef, Fp};
use starkryoshka_transcript::poseidon2::Digest;

/// A normalized proof to aggregate.
#[derive(Clone, Copy, Debug)]
pub struct Child<'a> {
    /// Program digest.
    pub program: Digest,
    /// Statement.
    pub public: PublicInputs,
    /// Proof, which the native verifier accepts for [`Child::key`].
    pub proof: ProofReader<'a>,
}

impl Child<'_> {
    /// Placeholder that determines the program of the aggregate.
    #[must_use]
    pub const fn blank() -> Self {
        Self {
            program: [Fp::ZERO; 4],
            public: PublicInputs {
                zkvm_id: ZkVmId::LeanVm,
                program_vkey: [0; 32],
                public_values_hash: [0; 32],
            },
            proof: ProofReader::blank(),
        }
    }
    /// Key that the child is proved for. Only the program varies.
    #[must_use]
    pub const fn key(program: Digest) -> Key {
        Key {
            policy: Policy::AGG_SHRINK_N20,
            layout: Layout::SHRINK_N20,
            program,
        }
    }
}

/// A complete aggregate with its witness.
#[derive(Clone, Debug)]
pub struct Machine<M = Aggregate> {
    finished: Finished,
    air: M,
}

/// The machine of the policy and its restarts.
fn finish<const R: usize>(
    policy: Policy,
    circuit: Circuit,
) -> Result<(Finished, [usize; R]), RvmError> {
    circuit
        .finish_restarted(policy.row_log())
        .filter(|(f, _)| f.layout.row_log == policy.row_log())
        .ok_or(RvmError::Statement)
}

impl Machine {
    pub(super) fn new(policy: Policy, circuit: Circuit) -> Result<Self, RvmError> {
        let (finished, [restart]) = finish(policy, circuit)?;
        let air = Aggregate {
            layout: finished.layout,
            restart,
        };
        Ok(Self { finished, air })
    }
}

impl Machine<Aggregate4> {
    pub(super) fn four(policy: Policy, circuit: Circuit) -> Result<Self, RvmError> {
        let (finished, restarts) = finish(policy, circuit)?;
        let air = Aggregate4 {
            layout: finished.layout,
            restarts,
        };
        Ok(Self { finished, air })
    }
}

impl<M: Air> Machine<M> {
    /// The compiled circuit, whose chunks the program digest hashes.
    #[cfg(test)]
    pub(super) const fn finished(&self) -> &Finished {
        &self.finished
    }

    pub(super) fn key(&self, policy: Policy) -> Key<M> {
        Key {
            policy,
            layout: self.air,
            program: self.finished.program_digest(),
        }
    }
    /// The first committed table, to be proved for [`Aggregate::KEY`] or
    /// [`Aggregate4::KEY`].
    #[must_use]
    pub fn trace(&self) -> Trace<M> {
        let Trace { main, program, .. } = self.finished.trace();
        Trace {
            main,
            layout: self.air,
            program,
        }
    }
}

/// Commitment cells of one verified child.
///
/// The verifier absorbs its statement as extension elements. Each packed word
/// must be in the base field, otherwise one cell could hold several triples.
/// [`Checks`] leaves the statement to its caller.
pub(super) fn leaf(c: &mut Circuit, child: &Statement) -> [Var; 3] {
    let mut step = [Var::ZERO; 8];
    step[..4].copy_from_slice(&child.program);
    step[4..].copy_from_slice(&child.public[1..5]);
    for &word in step.iter().chain(&child.public[5..]) {
        c.base_element(word);
    }
    let key = c.compress(step);
    // The chip binds only the first limb of the second digest cell.
    c.base_element(key.at(1));
    let zkvm = child.public[0];
    c.short(zkvm);
    // An aggregate is not a child, so the depth is one.
    let nested = c.base(Fp::from_u64(ZkVmId::Aggregate as u64));
    let other = c.sub(zkvm, nested);
    c.inverse(other);

    let [u, u2] = [U, U2].map(|x| c.constant(x));
    let hash = &child.public[5..];
    [
        key,
        c.dot(&[(u, zkvm), (u2, hash[0])], key.at(1)),
        c.dot(&[(u, hash[2]), (u2, hash[3])], hash[1]),
    ]
}

/// Compress the next pair of leaves into the running commitment.
///
/// `frame` holds the tag and the count. The last lane of the state shares its
/// cell. As for a leaf key, the chip leaves the other limbs of that lane open.
pub(super) fn absorb_pair(
    c: &mut Circuit,
    state: Option<Var>,
    frame: Var,
    pair: &[[Var; 3]; 2],
) -> Var {
    let mut cells = [Var::ZERO; 8];
    cells[1] = frame;
    if let Some(state) = state {
        c.base_element(state.at(1));
        cells[0] = state;
        cells[1] = c.sum(&[state.at(1), frame]);
    }
    cells[2..].copy_from_slice(pair.as_flattened());
    c.compress(cells)
}

/// Constrain the public words to the statement of a batch.
pub(super) fn commit<const K: usize>(c: &mut Circuit, leaves: [[Var; 3]; K]) {
    const { assert!(K > 0 && K.is_multiple_of(2)) };
    let count = Fp::from_u64(K as u64);
    let frame = c.constant(Ef([Fp::ZERO, AGG_LEAF_V1, count]));
    let mut state = None;
    for pair in leaves.as_chunks().0 {
        state = Some(absorb_pair(c, state, frame, pair));
    }
    let digest = state.unwrap_or(Var::ZERO);
    let word = Var::public;
    let [u, u2] = [U, U2].map(|x| c.constant(x));
    let first = c.dot(&[(u, word(6)), (u2, word(7))], word(5));
    c.equal(first, digest);
    c.equal(word(8), digest.at(1));
    let zkvm = c.base(Fp::from_u64(ZkVmId::Aggregate as u64));
    c.equal(word(0), zkvm);
    for (i, lane) in lanes(&AGGREGATE_VKEY_V1).into_iter().enumerate() {
        let lane = c.base(lane);
        c.equal(word(1 + i), lane);
    }
}

/// [`aggregate`] for children of any one shape and any claimed statement.
pub(super) fn circuit<const K: usize>(
    shape: (Policy, Layout),
    claim: PublicInputs,
    children: [Child; K],
) -> Result<Circuit, RvmError> {
    let (policy, layout) = shape;
    let schedule = policy.schedule()?;
    let mut circuit = Circuit::new(public_words(claim));
    let c = &mut circuit;
    let mut leaves = [[Var::ZERO; 3]; K];
    for (i, mut child) in children.into_iter().enumerate() {
        if i > 0 {
            c.restart();
        }
        let key = Key {
            policy,
            layout,
            program: child.program,
        };
        let statement = (child.program, public_words(child.public));
        let description = key.description()?;
        let inner = verify(
            c,
            Checks::Digits,
            layout,
            &schedule,
            description,
            statement,
            &mut child.proof,
        );
        leaves[i] = leaf(c, &inner);
    }
    commit(c, leaves);
    Ok(circuit)
}

/// Verify two children and commit to their statements. Returns the statement
/// to prove for [`Aggregate::KEY`] and the machine with its witness.
///
/// # Errors
/// Rejects an aggregate as a child.
pub fn aggregate(children: [Child; ARITY]) -> Result<(PublicInputs, Machine), RvmError> {
    let (public, circuit) = normalized(children)?;
    Ok((public, Machine::new(Policy::AGG_BRIDGE_N22, circuit)?))
}

/// [`aggregate`] for four children, to prove for [`Aggregate4::KEY`].
///
/// # Errors
/// Rejects an aggregate as a child.
pub fn aggregate4(
    children: [Child; Aggregate4::ARITY],
) -> Result<(PublicInputs, Machine<Aggregate4>), RvmError> {
    let (public, circuit) = normalized(children)?;
    Ok((public, Machine::four(Policy::AGG_BRIDGE_N22, circuit)?))
}

/// Statement and circuit of a batch of children under [`Child::key`].
fn normalized<const K: usize>(children: [Child; K]) -> Result<(PublicInputs, Circuit), RvmError> {
    let leaves = children.map(|c| AggregateLeaf::new(&c.program, c.public));
    let public = statement(&leaves)?;
    let shape = (Policy::AGG_SHRINK_N20, Layout::SHRINK_N20);
    Ok((public, circuit(shape, public, children)?))
}

/// Compile the key of the aggregate, which is [`Aggregate::KEY`].
///
/// # Errors
/// Propagates [`aggregate`].
pub fn key() -> Result<Key<Aggregate>, RvmError> {
    let (_, machine) = aggregate([Child::blank(); ARITY])?;
    Ok(machine.key(Policy::AGG_BRIDGE_N22))
}

/// Compile the key of the aggregate of four, which is [`Aggregate4::KEY`].
///
/// # Errors
/// Propagates [`aggregate4`].
pub fn key4() -> Result<Key<Aggregate4>, RvmError> {
    let (_, machine) = aggregate4([Child::blank(); Aggregate4::ARITY])?;
    Ok(machine.key(Policy::AGG_BRIDGE_N22))
}

/// Programs of a leaf of an [`Aggregate4`] for a trusted client key, innermost
/// first: the first proof, its bridge and the normalized shrink. The leaf key
/// is their [`chain_vkey`](crate::registry::chain_vkey) of [`late::Key::vk`].
///
/// Derive the accepted leaf keys with this function. The last program alone
/// shows the bridge schedule and not the work of the first proof.
///
/// **leanPCS is admitted for the soundness of the wrapper alone**, without the
/// error of its client. With that error no batch of four leanPCS leaves has 129
/// bits: rate 1/16 has 128.743742 with 16 bits of work and 128.801122 with
/// [`late::MoreWork`]. See `docs/security.md`.
///
/// # Errors
/// Rejects a relation that [`Aggregate4::admits`] does not.
pub fn leaf_programs4(air: &impl late::Air, key: &late::Key) -> Result<[Digest; 3], RvmError> {
    if !Aggregate4::admits(air) {
        return Err(RvmError::Statement);
    }
    let public = PublicInputs {
        zkvm_id: air.zkvm_id(),
        program_vkey: key.vk(air)?,
        public_values_hash: [0; 32],
    };
    let (_, circuit) = recursion::late::bridge(air, key, public, None)?;
    let policy = Policy::AGG_BRIDGE_N22;
    let bridge = complete(policy, circuit)?;
    let bridge = Key {
        policy,
        layout: bridge.layout,
        program: bridge.program_digest(),
    };
    let shrink = shrink_key(Policy::AGG_SHRINK_N20, &bridge)?;
    Ok([key.program(air)?, bridge.program, shrink.program])
}
