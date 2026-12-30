import Beep.Piop
import Beep.Fold
import Mathlib.Logic.Equiv.Fin.Basic

/-! Factoring the dense leaf functional is an identity over every field. -/
open Finset Beep

namespace BeepVmless

variable {F : Type} [Field F] {k : ℕ}

lemma leaf_index {n : ℕ} (q : Fin n) (l : Fin 4) :
    (finProdFinEquiv (q,l)).val = 4 * q.val + l.val := Nat.add_comm _ _

/-- For the base leaf k=5 (128 lanes), and for the cubic leaf k=3 (32
lanes). Values can already include a draw weight, row weight and the
column contraction. This identity needs no independence of the values. -/
theorem factored_leaf (lo : Fin 2 → F) (hi : Fin k → F)
    (lowBits : Fin 4 → Rows 2) (highBits : Fin (2^k) → Rows k)
    (v : Fin (2^k * 4) → F) :
    (∑ i : Fin (2^k * 4), eqB (Fin.append lo hi)
      (Fin.append (lowBits (finProdFinEquiv.symm i).2) (highBits (finProdFinEquiv.symm i).1)) *
        v i) =
    ∑ q, eqB hi (highBits q) * ∑ l, eqB lo (lowBits l) * v (finProdFinEquiv (q,l)) := by
  rw [← (finProdFinEquiv (m := 2^k) (n := 4)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  simp only [Equiv.symm_apply_apply, eqB, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  ring

end BeepVmless
