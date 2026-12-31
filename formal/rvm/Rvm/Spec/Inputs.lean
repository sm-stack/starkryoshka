import Rvm.Spec.Types
import Rvm.Compiled.Budget
import Rvm.Compiled.Commit
import Rvm.Compiled.Drift
import Rvm.Compiled.Machines
import Rvm.Compiled.Production

/-! The data that the claims are about, where it comes from, and what is missing.

Lean does not check where these values come from. Two tests outside of Lean compare
every file in `Compiled` byte by byte with values that they compute again:

- `lean_export_in_sync` in `core/rvm/src/aggregate/tests/lean_export.rs` for
  `Machines`, `Production`, `Commit` and `Drift`.
- `test_lean_budget_in_sync` in `soundcalc/tests/test_aggregate.py` for `Budget`.

## What remains external

No claim covers the following. Each is an assumption of the security argument.

- **Hand-written models.** `Gate.Holds`, `Dot.Holds`, `DigitRow.Holds` and
  `FoldRow.Holds` say what the AIR enforces on a row of each kind, and `Layout.Valid`
  and `aggregatePublicHash` restate `Layout::is_valid` and the native
  `aggregate_public_hash`. That they agree with the Rust code is not proved. `Drift`
  compares the digit equations at one sample, and nothing compares the others.
- **Facts that only the Rust test checks.** `slice` in `lean_export.rs` compiles both
  programs. It checks that the exported chunks are part of the program whose digest is
  `KEY.program`, that they include every row that `leaf` and `commit` add, so that no
  other chunk belongs to the commitment, and that the ports are exactly the cells
  that each child verifier reads as its statement.
- **Memory.** An `Assignment` gives one value to each cell. That the LogUp
  argument of the relation enforces this is assumed.
- **Poseidon2.** `Compression` is an arbitrary function. That the permutation
  rows compute one, and that collisions of it are hard to find, is not proved. Lean
  recomputes no program digest.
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

end Rvm
