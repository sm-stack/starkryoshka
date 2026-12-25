import Refine.Exec

/-!
# Raw draws (Phase B7b, Mathlib-free)

`drawHash` always succeeds; `dh` is its value, so query draws chain as
plain functions of the call.
-/

namespace Refine.Raw

open Tarn Tarn.Surface Refine.Exec

/-- The value of a draw. -/
def dh (state label round index retry : Nat) (cd : Call) : Nat :=
  match StageB.drawHash state label round index retry cd with
  | .ok d => d
  | .error _ => 0

theorem drawHash_eq (state label round index retry : Nat) (cd : Call) :
    StageB.drawHash state label round index retry cd = .ok (dh state label round index retry cd) ∧
      dh state label round index retry cd < 2 ^ 256 := by
  have : ∃ d, StageB.drawHash state label round index retry cd = .ok d ∧ d < 2 ^ 256 := by
    unfold StageB.drawHash StdDo.run
    delta StdDo.Action
    simp only [bind, pure, Pure.runIf, seq_run, ret_run, keccakPacked_run, Except.bind]
    repeat' split
    all_goals exact ⟨_, rfl, keccakOf_lt _ _⟩
  obtain ⟨d, hd, hlt⟩ := this
  unfold dh; rw [hd]; exact ⟨rfl, hlt⟩

theorem run_drawHash_ok {state label round index retry a : Nat} {cd : Call}
    (e : StdDo.run (monadLift (StageB.drawHash state label round index retry) : StdDo.Action Nat) cd
      = .ok a) : a = dh state label round index retry cd := by
  have h := (drawHash_eq state label round index retry cd).1
  have e' : StageB.drawHash state label round index retry cd = .ok a := e
  rw [h] at e'; injection e'.symm

end Refine.Raw
