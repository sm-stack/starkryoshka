import Refine.Model
import Refine.Claim0
import Refine.Pins

/-!
# The claim values of the concrete model (Phase B7c, Leg C)

`valPoly S` has its coefficients in degrees `89 .. 1768`, so the batched
claim value `∑_j δ^(89+j) claimVal j` of `Beep.v0` is `valPoly S` at `δ`
(`claim_sum`), and its pin part is the verifier's Horner sum `pinH`
(`pinPoly_eval`).
-/

namespace Refine.V0

open Polynomial Finset Refine.Model BeepSoundness

noncomputable section

/-- The pin fold of `valPoly`. -/
def pinStep (S : Stmt) (acc : F[X]) (i : ℕ) : F[X] :=
  if StageB.pinCell (87 * S.mode + (86 - i)) = 0 then acc else acc * X + C (S.pin (86 - i))

def pinPoly (S : Stmt) : F[X] :=
  (List.range 87).foldl (pinStep S) (C (S.pub 68) * X ^ 2 + C S.chain * X + C S.zv)

theorem valPoly_eq (S : Stmt) : valPoly S = pinPoly S * X ^ 89 + C S.slot0 * X ^ 1768 := rfl

theorem natDeg_fold (S : Stmt) : ∀ (L : List ℕ) (acc : F[X]) (d : ℕ), acc.natDegree ≤ d →
    (L.foldl (pinStep S) acc).natDegree ≤ d + L.length
  | [], acc, d, h => by simpa using h
  | i :: L, acc, d, h => by
    rw [List.foldl_cons, List.length_cons]
    have : (pinStep S acc i).natDegree ≤ d + 1 := by
      unfold pinStep
      split_ifs
      · omega
      · refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
        exact (natDegree_mul_le).trans (by simp; omega)
    have := natDeg_fold S L _ _ this
    omega

theorem pinPoly_deg (S : Stmt) : (pinPoly S).natDegree ≤ 89 := by
  have h0 : (C (S.pub 68) * X ^ 2 + C S.chain * X + C S.zv : F[X]).natDegree ≤ 2 := by
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) (by simp))
    · exact natDegree_C_mul_X_pow_le _ _
    · exact natDegree_mul_le.trans (by simp)
  have := natDeg_fold S (List.range 87) _ 2 h0
  unfold pinPoly
  simpa using this

theorem valPoly_low (S : Stmt) {n : ℕ} (hn : n < 89) : (valPoly S).coeff n = 0 := by
  rw [valPoly_eq, coeff_add, coeff_mul_X_pow', if_neg (by omega), coeff_C_mul_X_pow, if_neg (by omega),
    add_zero]

theorem valPoly_deg (S : Stmt) : (valPoly S).natDegree < 1769 := by
  rw [valPoly_eq]
  refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
  · exact lt_of_le_of_lt natDegree_mul_le (by have := pinPoly_deg S; simp; omega)
  · exact lt_of_le_of_lt (natDegree_C_mul_X_pow_le _ _) (by norm_num)

/-- **The batched claim value** is `valPoly` at `δ`. -/
theorem claim_sum (S : Stmt) (δ : F) :
    ∑ j : Fin 1680, δ ^ (89 + (j : ℕ)) * (valPoly S).coeff (89 + j) = (valPoly S).eval δ := by
  have h0 : ∑ i ∈ range 89, (valPoly S).coeff i * δ ^ i = 0 :=
    sum_eq_zero fun i hi => by rw [valPoly_low S (mem_range.1 hi), zero_mul]
  have h1 := sum_range_add (fun i => (valPoly S).coeff i * δ ^ i) 89 1680
  rw [eval_eq_sum_range' (valPoly_deg S), h1, h0, zero_add,
    Fin.sum_univ_eq_sum_range (fun j => δ ^ (89 + j) * (valPoly S).coeff (89 + j)) 1680]
  exact sum_congr rfl fun j _ => mul_comm _ _

theorem valPoly_eval (S : Stmt) (δ : F) :
    (valPoly S).eval δ = (pinPoly S).eval δ * δ ^ 89 + S.slot0 * δ ^ 1768 := by
  rw [valPoly_eq, eval_add, eval_mul, eval_pow, eval_X, eval_mul, eval_C, eval_pow, eval_X]

/-- **The pin fold is the verifier's Horner sum.** -/
theorem pinPoly_eval (S : Stmt) {c : Array ℕ} (hpin : ∀ u, u < 87 → S.pin u = toF c[116 + u]!) (δ : F) :
    (pinPoly S).eval δ =
      pinH c S.mode δ (S.pub 68 * δ ^ 2 + S.chain * δ + S.zv) 87 := by
  have hm := S.hmode
  suffices ∀ n, n ≤ 87 → ((List.range n).foldl (pinStep S) (C (S.pub 68) * X ^ 2 + C S.chain * X + C S.zv)).eval δ =
      pinH c S.mode δ (S.pub 68 * δ ^ 2 + S.chain * δ + S.zv) n from this 87 le_rfl
  intro n hn
  induction n with
  | zero => simp [pinH]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, pinH]
    have ho : pinOn S.mode (86 - n) = !decide (StageB.pinCell (87 * S.mode + (86 - n)) = 0) := by
      unfold pinOn
      rw [Nat.mod_eq_of_lt (by omega), pins_eq _ (by omega)]
      cases StageB.pinCell (87 * S.mode + (86 - n)) <;> simp
    have hs : ∀ A : F[X], pinStep S A n =
        if StageB.pinCell (87 * S.mode + (86 - n)) = 0 then A else A * X + C (S.pin (86 - n)) := fun _ => rfl
    rw [hs]
    by_cases h : StageB.pinCell (87 * S.mode + (86 - n)) = 0
    · rw [if_pos h, ho, h]; simp only [decide_true, Bool.not_true, Bool.false_eq_true, if_false]
      exact ih (by omega)
    · rw [if_neg h, ho, decide_eq_false h]
      simp only [Bool.not_false, if_true]
      rw [eval_add, eval_mul, eval_X, eval_C, ih (by omega), hpin _ (by omega)]

set_option maxRecDepth 20000 in
/-- **The batched round-zero claim of the concrete model**, by its parts. -/
theorem v0_concrete (S : Stmt) (δ : F) (o : Fin shape.No → F) {c : Array ℕ}
    (hpin : ∀ u, u < 87 → S.pin u = toF c[116 + u]!) :
    Beep.v0 (concreteModel S) δ o = (∑ i : Fin shape.No, δ ^ (i : ℕ) * o i) +
      pinH c S.mode δ (S.pub 68 * δ ^ 2 + S.chain * δ + S.zv) 87 * δ ^ 89 + S.slot0 * δ ^ 1768 := by
  have e : (∑ j : Fin shape.Nc, δ ^ (shape.No + j : ℕ) * (concreteModel S).claimVal j) =
      ∑ j : Fin 1680, δ ^ (89 + (j : ℕ)) * (valPoly S).coeff (89 + j) := rfl
  unfold Beep.v0
  rw [e, claim_sum, valPoly_eval, pinPoly_eval S hpin]
  ring

end

end Refine.V0
