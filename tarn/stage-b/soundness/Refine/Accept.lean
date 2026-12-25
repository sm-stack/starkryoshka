import Refine.AccFin

/-!
# An accepting run is accepted by the game's verifier (Phase B7c)

`accept_of_run`: for every run of `verify` that reaches its last `require!`
(`Decode.Run`), the decoded statement, prover, round-zero word and coins satisfy
`Beep.accept` of the concrete model with the transcript's query domains. The
model is `concreteModel`, whose constraint, opening and claim formulas are the
verifier's own; nothing about Fiat–Shamir or hashing is assumed: the coins are
whatever the transcript hashes decode to.
-/

namespace Refine.Acc

open Finset Beep BeepSoundness Refine.Model Refine.Decode Tarn Refine.Exec StageB.Bounds

noncomputable section

attribute [local irreducible] AirF.term

/-- The verifier's view of the decoded run. -/
abbrev vw (cd : Tarn.Call) (A : Arr) := view (mdl cd A) (prover cd A) (U0 cd A) (coins cd A)

theorem vw_v0 {cd : Tarn.Call} {A : Arr} (H : Run cd A) : (vw cd A).v0v = toF A.s1[100]! := v0_eq H

theorem vw_vend0 {cd : Tarn.Call} {A : Arr} (H : Run cd A) : (vw cd A).vend0 = toF A.s2[100]! := by
  show runV shape.k (W0 (mdl cd A) (coins cd A).2.1) (vw cd A).v0v
    (fun j => ((prover cd A).s0 (coins cd A).1 (coins cd A).2.1 (coins cd A).2.2.1 j).1) (coins cd A).2.2.1 = _
  rw [vw_v0 H]; exact (round0_ok H).2.1

theorem vw_yend0 {cd : Tarn.Call} {A : Arr} (H : Run cd A) :
    (vw cd A).yend0 = fun t : Fin shape.m => toF A.s2[139 + (t : ℕ)]! := (round0_ok H).2.2

theorem vw_v1 {cd : Tarn.Call} {A : Arr} (H : Run cd A) : (vw cd A).v1v = toF A.s8[100]! := by
  show ∑ s : Fin (1 + shape.m + shape.q0), (coins cd A).2.2.2.2.1.2.2 ^ (s : ℕ) *
    valvec (vw cd A).vend0 (vw cd A).yend0 (vw cd A).u0 (coins cd A).2.2.2.2.1.2.1 s = _
  rw [vw_vend0 H, vw_yend0 H]; exact v1v_eq H

theorem vw_vend1 {cd : Tarn.Call} {A : Arr} (H : Run cd A) : (vw cd A).vend1 = toF A.s9[100]! := by
  show runV shape.k (vw cd A).W1v (vw cd A).v1v
    (fun j => ((prover cd A).s1 ((coins cd A).1, (coins cd A).2.1, (coins cd A).2.2.1) (coins cd A).2.2.2.1
      (coins cd A).2.2.2.2.1 (coins cd A).2.2.2.2.2.1 j).1) (coins cd A).2.2.2.2.2.1 = _
  rw [vw_v1 H]; exact (round1_ok H (vw cd A).W1v).2.1

theorem vw_yend1 {cd : Tarn.Call} {A : Arr} (H : Run cd A) :
    (vw cd A).yend1 = fun t : Fin shape.m => toF A.s9[139 + (t : ℕ)]! := (round1_ok H (vw cd A).W1v).2.2

/-- **Every run of `verify` that reaches its last check is accepted by the game's
verifier** on the decoded statement, prover, round-zero word and coins. -/
theorem accept_of_run {cd : Tarn.Call} {A : Arr} (H : Run cd A) :
    accept (mdl cd A) (prover cd A) (U0 cd A) (coins cd A) := by
  refine ⟨piop_ok H, ?_, pow0_zero H, ?_, pow1_zero H, ?_, fun t => ?_, fun j => q1_eq H j⟩
  · have r := (round0_ok H).1
    rw [← vw_v0 H] at r
    exact r
  · have r := (round1_ok H (vw cd A).W1v).1
    rw [← vw_v1 H] at r
    exact r
  · show ip (vw cd A).Wend1 _ = (vw cd A).vend1
    rw [vw_vend1 H]; exact wend_eq H
  · show _ = (vw cd A).yend1 t
    rw [vw_yend1 H]; exact z1_eq H t

end

end Refine.Acc
