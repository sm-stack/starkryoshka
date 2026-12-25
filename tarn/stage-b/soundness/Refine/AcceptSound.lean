import Refine.Accept
import Refine.ModelSound

/-!
# An accepting run and the soundness bounds, on the same event

`run_sound`: for every run of `verify` that reaches its last check, with `S`
the decoded statement, `Pr` the decoded prover and `U` the decoded word, the
run's domains and coins `(x0 cd, x1 cd, coins cd A)` lie in the accepting
event of `(S, Pr, U)` (`accept_of_run`), and if `S` has no valid trace, that
event has density at most `epsTotal` over uniform domains and coins
(`beep_stage_b_sound_concrete`), and the composed Stage A + Stage B errors of
both profiles are below `0.89 · 2^-128` (`beep_composed_{nonzk,zk}_concrete`).

The density is over uniformly random domains and coins. In `verify` they are
hash outputs of the transcript (Fiat–Shamir); that step, the random-oracle
model, is the one link that is not proved in Lean.
-/

namespace Refine.Acc

open Finset Beep BeepSoundness Refine.Model Refine.Decode

/-- **An accepting run, in the event the soundness theorems bound.** -/
theorem run_sound {cd : Tarn.Call} {A : Arr} (H : Run cd A) :
    accept (withDomains (concreteModel (stmt cd A)) embed63 (x0 cd) (x1 cd)) (prover cd A) (U0 cd A)
        (coins cd A) ∧
      ((∀ c, ¬ Valid (concreteModel (stmt cd A)) c) →
        (∑ y0 : Fin shape.n0 → Word63, ∑ y1 : Fin shape.n1 → Word63,
            ((univ.filter (accept (withDomains (concreteModel (stmt cd A)) embed63 y0 y1) (prover cd A)
              (U0 cd A))).card : ℚ)) /
          ((Fintype.card (Fin shape.n0 → Word63) : ℚ) * Fintype.card (Fin shape.n1 → Word63) *
            Fintype.card (Coins F shape)) ≤ epsTotal ∧
        epsStageANonZk +
          (∑ y0 : Fin shape.n0 → Word63, ∑ y1 : Fin shape.n1 → Word63,
            ((univ.filter (accept (withDomains (concreteModel (stmt cd A)) embed63 y0 y1) (prover cd A)
              (U0 cd A))).card : ℚ)) /
          ((Fintype.card (Fin shape.n0 → Word63) : ℚ) * Fintype.card (Fin shape.n1 → Word63) *
            Fintype.card (Coins F shape)) < 89 / (100 * 2 ^ 128) ∧
        epsStageAZk +
          (∑ y0 : Fin shape.n0 → Word63, ∑ y1 : Fin shape.n1 → Word63,
            ((univ.filter (accept (withDomains (concreteModel (stmt cd A)) embed63 y0 y1) (prover cd A)
              (U0 cd A))).card : ℚ)) /
          ((Fintype.card (Fin shape.n0 → Word63) : ℚ) * Fintype.card (Fin shape.n1 → Word63) *
            Fintype.card (Coins F shape)) < 89 / (100 * 2 ^ 128)) :=
  ⟨accept_of_run H, fun hM =>
    ⟨concrete_sound (stmt cd A) hM (fun _ _ => prover cd A) (fun _ _ => U0 cd A),
     concrete_nonzk (stmt cd A) hM (fun _ _ => prover cd A) (fun _ _ => U0 cd A),
     concrete_zk (stmt cd A) hM (fun _ _ => prover cd A) (fun _ _ => U0 cd A)⟩⟩

end Refine.Acc
