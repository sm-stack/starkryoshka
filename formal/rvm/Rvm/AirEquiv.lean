import Rvm.AirChecks
import Rvm.Spec.Inputs

/-! `core/rvm/src/air.rs` computes the formulas of this package, for all inputs.

The Rust test runs `Relation::new`, `Air::selectors_at_point` and `evaluate` of the crate on a
recorder, which writes down every operation (`Compiled.Air`). The theorem here is about these
lists. It has no hypothesis about the inputs apart from the powers of `alpha` and `beta` that
`evaluate` gets, and its first part says that `Relation::new` computes these powers. The lists have
total arithmetic, where the inverse of zero is zero. Rust returns no relation if one of the nine
public denominators is zero, so the first part is about its result whenever all nine are nonzero.

The proof does not expand the polynomials. Each list is also a circuit, whose rows are a
certificate. The checks for the recursive verifier (`Rvm.Reflect`) find the formula of Lean in these
rows, a second check finds every recorded operation in the same rows, and the results have the same
cells (`Rvm.AirChecks`). Every row computes a new cell, so for any inputs there is an assignment
that satisfies all rows (`DagCircuit.realizes`), and both sides are the value of one cell in it. -/
namespace Rvm

open Reflect Spec Spec.Inputs

theorem rust_air_symbolic_equiv (x : AirInputs) :
    ((∀ i < 8, airValue recordedRelation x (relationResults.getD i 0) = x.beta ^ i) ∧
      (∀ i < 82, airValue recordedRelation x (relationResults.getD (8 + i) 0) = x.alpha ^ i) ∧
      airValue recordedRelation x (relationResults.getD 90 0) =
        Bus.publicSum x.beta x.gamma x.words) ∧
    ∀ r ∈ recordedMachines,
      (∀ i < Sel.COUNT, airValue recordedSelectors x (r.selected.getD i 0) =
        markedAtPoint r.layout r.restarts x.point i) ∧
      ((∀ i < 82, x.alphas i = x.alpha ^ i) → (∀ i < 8, x.betas i = x.beta ^ i) →
        airValue recordedEvaluate x (r.result.getD 0 0) =
          Bus.rowConstraint x.selectors x.main x.next x.program
            (hashEnd r.layout r.restarts x.selectors)
            (Bus.lookup (fun k => (Bus.term r.layout x.selectors x.main x.next k).num)
              (fun k => (Bus.term r.layout x.selectors x.main x.next k).den x.beta x.gamma)
              (fun k => triple x.aux (3 + 3 * k)) (triple x.aux 0) (triple x.aux 39) x.publicSum
              (x.selectors Sel.FIRST) (x.selectors Sel.LAST)) x.alpha) := by
  have ⟨r₁, r₂, r₃⟩ := recorded_relation_passes
  have ⟨s₁, s₂, two, four, child⟩ := recorded_selectors_pass
  have ⟨e₁, e₂, two', four', child'⟩ := recorded_constraints_pass
  refine ⟨DagCircuit.relates_sound r₁ r₂ r₃ x, fun r m => ?_⟩
  simp only [recordedMachines, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl
  · exact ⟨DagCircuit.selects_sound s₁ s₂ two x, DagCircuit.evaluates_sound e₁ e₂ two' x⟩
  · exact ⟨DagCircuit.selects_sound s₁ s₂ four x, DagCircuit.evaluates_sound e₁ e₂ four' x⟩
  · exact ⟨DagCircuit.selects_sound s₁ s₂ child x, DagCircuit.evaluates_sound e₁ e₂ child' x⟩

end Rvm
