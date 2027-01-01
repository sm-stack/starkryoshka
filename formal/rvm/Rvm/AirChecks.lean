import Rvm.Compiled.Air
import Rvm.Compiled.AirCert
import Rvm.Compiled.Machines
import Rvm.Compiled.Verifier
import Rvm.Reflect.Recorded

/-! What the kernel checks about the recorded runs of `air.rs`. `Rvm.AirEquiv` uses it.

For each list there are two checks. Every row of the circuit computes a new cell from earlier ones
(`orderedCheck`), and every recorded operation is in these rows (`replays`). For each machine the
formula of Lean is in the same rows too, and its results have the cells of the recorded results
(`relates`, `selects` and `evaluates`). Each check has its own declaration, which bounds the memory
of the kernel. -/
namespace Rvm

open Reflect
open Compiled.Air Compiled.Verifier

private theorem relation_ordered : Relation.circuit.orderedCheck = true := by decide +kernel
private theorem relation_replays :
    Relation.circuit.replays Relation.ops (Relation.circuit.reciprocals Relation.ops) = true := by
  decide +kernel
private theorem relation_relates :
    Relation.circuit.relates Relation.ops Relation.out Relation.evidence = true := by decide +kernel

private theorem selectors_ordered : Selectors.circuit.orderedCheck = true := by decide +kernel
private theorem selectors_replays : Selectors.circuit.replays Selectors.ops [] = true := by
  decide +kernel
private theorem selectors_two : Selectors.circuit.selects Selectors.ops Selectors.outTwo
    Compiled.Two.machine.layout Compiled.Two.machine.restarts Selectors.evidenceTwo = true := by
  decide +kernel
private theorem selectors_four : Selectors.circuit.selects Selectors.ops Selectors.outFour
    Compiled.Four.machine.layout Compiled.Four.machine.restarts Selectors.evidenceFour = true := by
  decide +kernel
private theorem selectors_child : Selectors.circuit.selects Selectors.ops Selectors.outChild
    Child.layout [] Selectors.evidenceChild = true := by decide +kernel

private theorem evaluate_ordered : Evaluate.circuit.orderedCheck = true := by decide +kernel
private theorem evaluate_replays : Evaluate.circuit.replays Evaluate.ops [] = true := by
  decide +kernel
private theorem evaluate_two : Evaluate.circuit.evaluates Evaluate.ops (Evaluate.outTwo.getD 0 0)
    Compiled.Two.machine.layout Compiled.Two.machine.restarts Evaluate.evidenceTwo = true := by
  decide +kernel
private theorem evaluate_four : Evaluate.circuit.evaluates Evaluate.ops (Evaluate.outFour.getD 0 0)
    Compiled.Four.machine.layout Compiled.Four.machine.restarts Evaluate.evidenceFour = true := by
  decide +kernel
private theorem evaluate_child : Evaluate.circuit.evaluates Evaluate.ops (Evaluate.outChild.getD 0 0)
    Child.layout [] Evaluate.evidenceChild = true := by decide +kernel

/-- `Relation::new`, which is the same for all machines. -/
theorem recorded_relation_passes : Relation.circuit.orderedCheck = true ∧
    Relation.circuit.replays Relation.ops (Relation.circuit.reciprocals Relation.ops) = true ∧
    Relation.circuit.relates Relation.ops Relation.out Relation.evidence = true :=
  ⟨relation_ordered, relation_replays, relation_relates⟩

/-- `Air::selectors_at_point` of both aggregates and of their children. -/
theorem recorded_selectors_pass : Selectors.circuit.orderedCheck = true ∧
    Selectors.circuit.replays Selectors.ops [] = true ∧
    Selectors.circuit.selects Selectors.ops Selectors.outTwo Compiled.Two.machine.layout
      Compiled.Two.machine.restarts Selectors.evidenceTwo = true ∧
    Selectors.circuit.selects Selectors.ops Selectors.outFour Compiled.Four.machine.layout
      Compiled.Four.machine.restarts Selectors.evidenceFour = true ∧
    Selectors.circuit.selects Selectors.ops Selectors.outChild Child.layout []
      Selectors.evidenceChild = true :=
  ⟨selectors_ordered, selectors_replays, selectors_two, selectors_four, selectors_child⟩

/-- `evaluate` of both aggregates and of their children. -/
theorem recorded_constraints_pass : Evaluate.circuit.orderedCheck = true ∧
    Evaluate.circuit.replays Evaluate.ops [] = true ∧
    Evaluate.circuit.evaluates Evaluate.ops (Evaluate.outTwo.getD 0 0) Compiled.Two.machine.layout
      Compiled.Two.machine.restarts Evaluate.evidenceTwo = true ∧
    Evaluate.circuit.evaluates Evaluate.ops (Evaluate.outFour.getD 0 0) Compiled.Four.machine.layout
      Compiled.Four.machine.restarts Evaluate.evidenceFour = true ∧
    Evaluate.circuit.evaluates Evaluate.ops (Evaluate.outChild.getD 0 0) Child.layout []
      Evaluate.evidenceChild = true :=
  ⟨evaluate_ordered, evaluate_replays, evaluate_two, evaluate_four, evaluate_child⟩

end Rvm
