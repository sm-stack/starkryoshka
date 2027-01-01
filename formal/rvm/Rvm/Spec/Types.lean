import Rvm.Field
import Rvm.Rat

/-! What an eligible child is, and what a recorded run of `air.rs` computes, for a human
reader.

## Children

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
an admitted profile. That is an obligation outside of this package.

## Recorded runs

`core/rvm/src/air.rs` is written once over the trait `Arith`. A test runs it on a recorder that
turns every call of an operation into one `AirOp`, and exports the lists without repeated
operations (`Compiled.Air`).
`airValue` is the value of a result of such a list. It follows `impl Arith for Native`, which the
native verifier runs, with two differences. `Native::absent` skips blocks with a zero guard
(`Rvm.AirSkip`), and Rust has no inverse of zero (`AirOp.inverse`).

The provers have two implementations of their own, and nothing here is about them. `ProverArith`
skips a block like `Native`, if the value of its guard is zero. `Graph` in
`prover/prover-cuda/src/rows/program.rs` skips one only if its guard is the constant zero. -/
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

/-- One operation of `air::Arith` with the names of its operands. -/
inductive AirOp where
  /-- `constant`, with the three lanes of the element. -/
  | constant (x y z : Nat)
  /-- `fma`: `a b + d`. -/
  | fma (a b d : Nat)
  /-- `dot`: `d` plus the sum of all products. -/
  | dot (pairs : List (Nat × Nat)) (d : Nat)
  /-- `seventh`: `(x + k)^7` for a base element `k`. -/
  | seventh (x k : Nat)
  /-- The reciprocal that `Relation::new` asks for. That of zero is zero here. In Rust
  `Relation::new` returns `None` then, and the verifier rejects. -/
  | inverse (x : Nat)

/-- The value of an operation, where `v` has the values of all names. -/
def AirOp.value (v : Nat → Ef) : AirOp → Ef
  | constant x y z => ⟨Fp.ofNat x, Fp.ofNat y, Fp.ofNat z⟩
  | fma a b d => v a * v b + v d
  | dot pairs d => pairs.foldl (fun sum q => sum + v q.1 * v q.2) (v d)
  | seventh x k => (v x + Ef.ofBase (Fp.ofNat k)) ^ 7
  | inverse x => (v x).inv

/-- The values of all names after a list of operations. The first one has the name `n`, and
every other one the name after that of the operation before it. -/
def AirOp.run : List AirOp → Nat → (Nat → Ef) → Nat → Ef
  | [], _, v => v
  | op :: ops, n, v => run ops (n + 1) fun i => if i = n then op.value v else v i

/-- Everything that the relation reads. No field has to do with another one. -/
structure AirInputs where
  main : Nat → Ef
  /-- The leading columns of the next row. -/
  next : Nat → Ef
  /-- The three columns of the running sum, those of the twelve pairs, and the running sum of
  the next row. -/
  aux : Nat → Ef
  selectors : Nat → Ef
  program : Nat → Ef
  /-- The entries of `Relation::alpha` and `Relation::beta`, which should be powers. -/
  alphas : Nat → Ef
  betas : Nat → Ef
  gamma : Ef
  /-- `Relation::public`. -/
  publicSum : Ef
  beta : Ef
  alpha : Ef
  /-- The public words. -/
  words : Nat → Ef
  /-- The point of the selectors. -/
  point : Nat → Ef

/-- Input `i` of a kind. -/
def AirInputs.ofKind (x : AirInputs) (kind i : Nat) : Ef :=
  match kind with
  | 0 => x.main i
  | 1 => x.next i
  | 2 => x.aux i
  | 3 => x.selectors i
  | 4 => x.program i
  | 5 => x.alphas i
  | 6 => x.betas i
  | 7 => match i with
    | 0 => x.gamma
    | 1 => x.publicSum
    | 2 => x.beta
    | 3 => x.alpha
    | _ => 0
  | 8 => x.words i
  | 9 => x.point i
  | _ => 0

/-- The value of an input by its name. Input `i` of a kind has the name `16 i + kind`. -/
def AirInputs.value (x : AirInputs) (name : Nat) : Ef := x.ofKind (name % 16) (name / 16)

/-- The value of the result `out` of a recorded run. Inputs have the names below 4096. -/
def airValue (ops : List AirOp) (x : AirInputs) (out : Nat) : Ef := AirOp.run ops 4096 x.value out

end Rvm.Spec
