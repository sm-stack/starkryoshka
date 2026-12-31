//! The aggregate as a program: two verifiers and the batch commitment.

use super::{AGG_LEAF_V1, AGGREGATE_VKEY_V1, ARITY, Aggregate, AggregateLeaf, aggregate_statement};
use crate::{
    Key, Policy, RvmError,
    air::Arith,
    circuit::{Circuit, Finished, Var},
    gadgets::{U, U2},
    layout::Layout,
    proof::{lanes, public_words},
    recursion::{ProofReader, Statement, verify},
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
pub struct Machine {
    finished: Finished,
    air: Aggregate,
}

impl Machine {
    pub(super) fn new(policy: Policy, circuit: Circuit) -> Result<Self, RvmError> {
        let (finished, restart) = circuit
            .finish_aggregate(policy.row_log())
            .filter(|(f, _)| f.layout.row_log == policy.row_log())
            .ok_or(RvmError::Statement)?;
        let air = Aggregate {
            layout: finished.layout,
            restart,
        };
        Ok(Self { finished, air })
    }
    pub(super) fn key(&self, policy: Policy) -> Key<Aggregate> {
        Key {
            policy,
            layout: self.air,
            program: self.finished.program_digest(),
        }
    }
    /// The first committed table, to be proved for [`Aggregate::KEY`].
    #[must_use]
    pub fn trace(&self) -> Trace<Aggregate> {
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

/// Constrain the public words to the statement of a batch.
pub(super) fn commit(c: &mut Circuit, leaves: [[Var; 3]; ARITY]) {
    let count = Fp::from_u64(ARITY as u64);
    let mut cells = [Var::ZERO; 8];
    cells[1] = c.constant(Ef([Fp::ZERO, AGG_LEAF_V1, count]));
    cells[2..].copy_from_slice(leaves.as_flattened());
    let digest = c.compress(cells);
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
pub(super) fn circuit(
    shape: (Policy, Layout),
    claim: PublicInputs,
    children: [Child; ARITY],
) -> Result<Circuit, RvmError> {
    let (policy, layout) = shape;
    let schedule = policy.schedule()?;
    let mut circuit = Circuit::new(public_words(claim));
    let c = &mut circuit;
    let mut leaves = [[Var::ZERO; 3]; ARITY];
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
    if children
        .iter()
        .any(|c| c.public.zkvm_id == ZkVmId::Aggregate)
    {
        return Err(RvmError::Statement);
    }
    let leaves = children.map(|c| AggregateLeaf::new(&c.program, c.public));
    let public = aggregate_statement(&leaves)?;
    let shape = (Policy::AGG_SHRINK_N20, Layout::SHRINK_N20);
    let circuit = circuit(shape, public, children)?;
    Ok((public, Machine::new(Policy::AGG_BRIDGE_N22, circuit)?))
}

/// Compile the key of the aggregate, which is [`Aggregate::KEY`].
///
/// # Errors
/// Propagates [`aggregate`].
pub fn key() -> Result<Key<Aggregate>, RvmError> {
    let (_, machine) = aggregate([Child::blank(); ARITY])?;
    Ok(machine.key(Policy::AGG_BRIDGE_N22))
}
