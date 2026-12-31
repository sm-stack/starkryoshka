import Rvm.Spec.Types
import Rvm.Memory
import Rvm.Compiled.Budget
import Rvm.Compiled.Commit
import Rvm.Compiled.Drift
import Rvm.Compiled.Machines
import Rvm.Compiled.Production

/-! The data that the claims are about, where it comes from, and what is missing.

Lean does not check where these values come from. Two tests outside of Lean compare
every file in `Compiled` byte by byte with values that they compute again:

- `lean_export_in_sync` in `core/rvm/src/aggregate/tests/lean_export.rs` for
  `Machines`, `Production`, `Commit`, `Poseidon2Keys` and `Drift`.
- `test_lean_budget_in_sync` in `soundcalc/tests/test_aggregate.py` for `Budget`.

## What remains external

No claim covers the following. Each is an assumption of the security argument.

- **Hand-written models.** `Chips`, `Poseidon2`, `Bus`, `Digits` and `Restart` restate
  the constraints of `core/rvm/src/air.rs`. `Drift` compares every chip, the lookup terms,
  the whole constraint and one permutation at one sample. It does not prove that the
  formulas are equal. `Layout.Valid` and `aggregatePublicHash` restate `Layout::is_valid`
  and the native `aggregate_public_hash`, and nothing compares these two.
- **Fold rows.** `FoldRow.Holds` is a hypothesis of `accepted_trace_sound`.
  `compression_fold_rows_sound` gives its value and point from the constraints. Its
  digest needs the Merkle chains, whose transitions the bus connects. `Chips` and `Bus`
  have their equations, but no claim says that a chain computes a compression.
- **Facts that only the Rust test checks.** `slice` in `lean_export.rs` compiles both
  programs. It checks that the exported chunks are part of the program whose digest is
  `KEY.program`, that they include every row that `leaf` and `commit` add, so that no
  other chunk belongs to the commitment, and that the ports are exactly the cells
  that each child verifier reads as its statement.
- **Program hash.** `accepted_trace_sound` says that the claimed digest is the sponge hash
  of the absorbed chunks. That these are the chunks of the key needs collision
  resistance of that hash, and is the hypothesis `Trace.Absorbs`. Lean does not compute
  the digest of a program.
- **Poseidon2.** `poseidon2_three_rows_iff` says that three rows compute the permutation.
  That collisions of a compression made from it are hard to find is not proved, and
  `Compression` stays an arbitrary function.
- **Challenges.** `logup_memory_coherent` and the claims about chips need constraints that
  vanish at several values of `alpha` and `gamma`, and a `beta` that separates the tuples
  of a trace. A verifier draws one of each. The probability that one draw misleads it is
  in the error of the aggregate layer, and its connection to these claims is not proved.
  The same holds for the zerocheck and the commitment that carry the constraints to a
  verifier.
- **Child verifiers.** The rest of a production program is the recursive WHIR
  verifier of each child. No claim says that a child has a valid proof.
- **Lower layers.** The errors in `Budget` are results of `soundcalc`. Their
  derivation, and that a real child has the errors of its profile, is not proved.
- **Fiat–Shamir and extraction.** That a false aggregate implies one of the added
  errors needs the random oracle model and an extractor through the recursion. -/
namespace Rvm
namespace Spec
namespace Inputs

/-! ## Keys, from `Aggregate::KEY` and `Aggregate4::KEY` -/

/-- Block sizes and transcript restarts. The Rust test checks that the compiled
programs have these keys under `Policy::AGG_BRIDGE_N22`. -/
abbrev machine2 : Aggregate := Compiled.Two.machine
abbrev machine4 : Aggregate4 := Compiled.Four.machine

/-- `KEY.program`, the four lanes of the program digest. -/
abbrev programHash2 : List Nat := Compiled.Two.program
abbrev programHash4 : List Nat := Compiled.Four.program

/-! ## Production programs, from `Finished::chunks` -/

/-- All constants, and every packed chunk that has a row of `leaf` or `commit`,
with its position. The Rust test takes them from the program whose digest is
`KEY.program`. -/
abbrev production2 : ProductionSlice := Compiled.Production.Two.slice
abbrev production4 : ProductionSlice := Compiled.Production.Four.slice

/-- The cells of each child: its program digest and public words, which are
transcript cells of its verifier, and the three packed leaf cells. -/
abbrev productionPorts2 : List LeafPorts := Compiled.Production.Two.ports
abbrev productionPorts4 : List LeafPorts := Compiled.Production.Four.ports

/-- Where the constants of the commitment are. -/
abbrev productionCells2 : CommitCells := Compiled.Production.Two.cells
abbrev productionCells4 : CommitCells := Compiled.Production.Four.cells

/-! ## Standalone commitments, compiled by the test without child verifiers -/

abbrev standalone2 : Program := Compiled.Commit2.program
abbrev standalone4 : Program := Compiled.Commit4.program
abbrev standalonePorts2 : List LeafPorts := Compiled.Commit2.ports
abbrev standalonePorts4 : List LeafPorts := Compiled.Commit4.ports

/-! ## Budget, from `soundcalc`

The tests also compare the frozen tail (`shrinkN20`, `fixedN19`, `stageBN17`) and
`singleBridgeN22` with the pins of S-28 in
`tarn/l1-verifier/soundness/BeepVmless/Pins.lean`, and the relation sizes with
`Machines`. -/

/-- The profiles that `soundcalc` admits as children, 15 for two and 17 for four. -/
abbrev profiles2 : List BudgetProfile := Compiled.Budget.admitted2
abbrev profiles4 : List BudgetProfile := Compiled.Budget.admitted4
/-- The errors of the aggregate layer in `soundcalc`. -/
abbrev aggregateLayer2 : Q := Compiled.Budget.aggregateLayer2
abbrev aggregateLayer4 : Q := Compiled.Budget.aggregateLayer4

end Inputs

/-! ## The sample of `Compiled/Drift`

One row, one point and one challenge, all arbitrary, with the values that the Rust
constraints take there. It is a regression check and not a proof of equality. -/

end Spec

/-- An element from its exported limbs. -/
def element (x : Nat × Nat × Nat) : Ef := ⟨Fp.ofNat x.1, Fp.ofNat x.2.1, Fp.ofNat x.2.2⟩

/-- An exported list as a function of the position. -/
def elements (xs : List (Nat × Nat × Nat)) (i : Nat) : Ef := element (xs.getD i (0, 0, 0))

/-- The cells of the exported row that a third permutation row reads. -/
def driftRow : ThirdRow where
  next := elements Compiled.Drift.next
  out i := elements Compiled.Drift.main (36 + i)
  nextGenerator := elements Compiled.Drift.main 59
  absorb := elements Compiled.Drift.main 60
  node := elements Compiled.Drift.main 61

/-- All 24 selectors at once. No real row has them, but the constraint is a polynomial. -/
def driftSelectors : Nat → Ef := elements Compiled.Drift.Bus.allSelectors

/-- The input of the sampled permutation, the first lanes of sixteen columns. -/
def driftState : Poseidon2.State := fun i => Ef.ofBase (elements Compiled.Drift.main i).c0

/-- Lookup term `k` of the exported row. -/
def driftTerm (l : Layout) (k : Nat) : Bus.Term :=
  Bus.term l driftSelectors (elements Compiled.Drift.main) (elements Compiled.Drift.next) k

/-- Lookup equation `i` of the exported row, from the exported terms. -/
def driftLookup (num den : Nat → Ef) (i : Nat) : Ef :=
  Bus.lookup num den (fun k => triple (elements Compiled.Drift.Bus.pairs) (3 * k))
    (triple (elements Compiled.Drift.Bus.sum) 0) (triple (elements Compiled.Drift.Bus.sumNext) 0)
    (element Compiled.Drift.Bus.publicSum) (driftSelectors Sel.FIRST) (driftSelectors Sel.LAST) i

/-- The constraint of the exported row, from the exported lookup equations. -/
def driftConstraint (l : Layout) (restarts : List Nat) (lookups : Nat → Ef) : Ef :=
  let alpha := element Compiled.Drift.alpha
  Chips.evaluate driftSelectors (elements Compiled.Drift.main) (elements Compiled.Drift.next)
    (elements Compiled.Drift.Bus.program) (hashEnd l restarts driftSelectors) alpha +
  alpha ^ Chips.COUNT * batch alpha Bus.LOOKUPS lookups

end Rvm
