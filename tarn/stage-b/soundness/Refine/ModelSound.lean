import Refine.Model
import Refine.Concrete

/-!
# The concrete Stage B theorems for the concrete model

`beep_stage_b_sound_concrete` and the composed bounds of `Refine.Concrete`
instantiated at `concreteModel S` (split out of `Refine.Model`, which does not
import the bound).
-/

namespace Refine.Model

open Finset Beep BeepSoundness

/-- **Concrete Stage B soundness for the concrete model.** For a statement
whose model has no valid trace, the accepting fraction over domains and coins
is at most `epsTotal`. -/
theorem concrete_sound (S : Stmt) (hM : ∀ c, ¬ Valid (concreteModel S) c)
    (Pr : (Fin shape.n0 → Word63) → (Fin shape.n1 → Word63) → Prover F shape)
    (U : (Fin shape.n0 → Word63) → (Fin shape.n1 → Word63) → Fin shape.n0 → Rows shape.k → F) :
    (∑ x0 : Fin shape.n0 → Word63, ∑ x1 : Fin shape.n1 → Word63,
        ((univ.filter (accept (withDomains (concreteModel S) embed63 x0 x1) (Pr x0 x1) (U x0 x1))).card : ℚ)) /
      ((Fintype.card (Fin shape.n0 → Word63) : ℚ) * Fintype.card (Fin shape.n1 → Word63) *
        Fintype.card (Coins F shape)) ≤ epsTotal :=
  beep_stage_b_sound_concrete (concreteModel S) hM Pr U

/-- **End to end for the concrete model**, non-ZK profile. -/
theorem concrete_nonzk (S : Stmt) (hM : ∀ c, ¬ Valid (concreteModel S) c)
    (Pr : (Fin shape.n0 → Word63) → (Fin shape.n1 → Word63) → Prover F shape)
    (U : (Fin shape.n0 → Word63) → (Fin shape.n1 → Word63) → Fin shape.n0 → Rows shape.k → F) :
    epsStageANonZk +
      (∑ x0 : Fin shape.n0 → Word63, ∑ x1 : Fin shape.n1 → Word63,
        ((univ.filter (accept (withDomains (concreteModel S) embed63 x0 x1) (Pr x0 x1) (U x0 x1))).card : ℚ)) /
      ((Fintype.card (Fin shape.n0 → Word63) : ℚ) * Fintype.card (Fin shape.n1 → Word63) *
        Fintype.card (Coins F shape)) < 89 / (100 * 2 ^ 128) :=
  beep_composed_nonzk_concrete (concreteModel S) hM Pr U

/-- **End to end for the concrete model**, ZK profile. -/
theorem concrete_zk (S : Stmt) (hM : ∀ c, ¬ Valid (concreteModel S) c)
    (Pr : (Fin shape.n0 → Word63) → (Fin shape.n1 → Word63) → Prover F shape)
    (U : (Fin shape.n0 → Word63) → (Fin shape.n1 → Word63) → Fin shape.n0 → Rows shape.k → F) :
    epsStageAZk +
      (∑ x0 : Fin shape.n0 → Word63, ∑ x1 : Fin shape.n1 → Word63,
        ((univ.filter (accept (withDomains (concreteModel S) embed63 x0 x1) (Pr x0 x1) (U x0 x1))).card : ℚ)) /
      ((Fintype.card (Fin shape.n0 → Word63) : ℚ) * Fintype.card (Fin shape.n1 → Word63) *
        Fintype.card (Coins F shape)) < 89 / (100 * 2 ^ 128) :=
  beep_composed_zk_concrete (concreteModel S) hM Pr U

end Refine.Model
