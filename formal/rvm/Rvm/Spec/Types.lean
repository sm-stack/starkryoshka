import Rvm.Field
import Rvm.Rat

/-! What an eligible child is, for a human reader.

Four checks decide whether a proof may become a child of an aggregate. They are
different predicates about different objects, and no theorem connects them.

1. `StatementIdEligible` is a test of one number. The leaf circuit enforces it.
2. `BudgetProfile` is a row of a table that `soundcalc` computes. The budget
   theorems quantify over lists of these rows. No circuit knows them.
3. `Aggregate4::admits` in Rust looks at the zkVM, the shape and the schedule of
   a first proof before the aggregation starts. The circuit does not repeat it, so
   it does not bind a prover.
4. `leafAllowed` in Solidity is the list of leaf keys of one deployment. It is the
   only check of a child's key that binds a prover.

The theorems use 1 and 2. A deployment must allow only leaf keys whose proofs have
an admitted profile. That is an obligation outside of this package. -/
namespace Rvm.Spec

/-- The gate of `leaf` in `core/rvm/src/aggregate/build.rs` on the zkVM
identifier: it is below `2^16` and is not four, `ZkVmId::Aggregate`. It says
nothing about the program, the key or the error of the child. -/
def StatementIdEligible (zkvm : Fp) : Prop := zkvm.val < 2 ^ 16 ∧ zkvm ≠ Fp.ofNat 4

/-- Errors that `soundcalc` computes for one kind of child: that of its first
proof, and that of the client whose statement it proves. A client error of zero
means that the profile covers the wrapper alone. The name is only a label. -/
structure BudgetProfile where
  name : String
  first : Q
  client : Q

end Rvm.Spec
