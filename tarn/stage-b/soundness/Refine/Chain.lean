import Beep.Round
import Refine.Seq

/-!
# Fold sequences are the BEEP round recursions (Phase B7b)

The verifier reads `c0` and `c2` of each round polynomial and derives
`c1 = v - 2 c0 - c2` from the running claim `v`, so the check
`c(0) + c(1) = v` of `Beep.runOk` holds by construction. `runOk_sumMsgs`,
`runV_sumMsgs` and `runY_ySeq` equate the forward sequences of `Refine.Seq`
with the head-first recursions of `Beep.Round`.
-/

noncomputable section

namespace Refine

open Beep

variable {K n m : ℕ}

/-- A round polynomial whose `c1` comes from the claim. -/
def msgOf (c0 c2 v : F) : Fin 3 → F := ![c0, v - 2 * c0 - c2, c2]

theorem evalC_msgOf (c0 c2 v x : F) :
    evalC (msgOf c0 c2 v) x = c0 + (v - 2 * c0 - c2) * x + c2 * x ^ 2 := by
  simp [evalC, msgOf, Fin.sum_univ_three]

/-- The round polynomials, each with `c1` from the claim before it. -/
def sumMsgs (c0 c2 ρ : ℕ → F) (v : F) (k : ℕ) : Fin k → Fin 3 → F :=
  fun i => msgOf (c0 i) (c2 i) (vSeq c0 c2 ρ v i)

/-- **The derived round polynomials pass every check**, and the final claim
is `vSeq`. -/
theorem runOk_sumMsgs (D : Fin n → F) : ∀ (k : ℕ) (W : Rows k → Fin K → F) (c0 c2 ρ : ℕ → F)
    (v : F), runOk D k W v (sumMsgs c0 c2 ρ v k) (fun i => ρ i) ∧
      runV k W v (sumMsgs c0 c2 ρ v k) (fun i => ρ i) = vSeq c0 c2 ρ v k
  | 0, _, _, _, _, _ => ⟨trivial, rfl⟩
  | k + 1, W, c0, c2, ρ, v => by
    have ht : Fin.tail (sumMsgs c0 c2 ρ v (k + 1)) =
        sumMsgs (shift c0) (shift c2) (shift ρ) (evalC (msgOf (c0 0) (c2 0) v) (ρ 0)) k := by
      funext i
      simp only [Fin.tail, sumMsgs, Fin.val_succ, vSeq_shift, evalC_msgOf]; rfl
    have hr : Fin.tail (fun i : Fin (k + 1) => ρ i) = fun i : Fin k => shift ρ i := by
      funext i; simp [Fin.tail, shift]
    have h0 : sumMsgs c0 c2 ρ v (k + 1) 0 = msgOf (c0 0) (c2 0) v := rfl
    obtain ⟨ok, hv⟩ := runOk_sumMsgs D k (fold (ρ 0) W) (shift c0) (shift c2) (shift ρ)
      (evalC (msgOf (c0 0) (c2 0) v) (ρ 0))
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h0, evalC_msgOf, evalC_msgOf]; ring
    · rw [ht, hr, h0]; exact ok
    · simp only [runV, Fin.val_zero]; rw [ht, hr, h0, hv, vSeq_shift, evalC_msgOf]

/-- `foldE` of a split answer, as `ySeq` and the verifier's `foldY` do it. -/
theorem foldE_splitE (r : F) (y β s : Fin m → F) (t : Fin m) :
    foldE r (splitE y β s) t = (1 - r) * (y t - β t * s t) + r * s t := by
  simp only [foldE, splitE, ite_true, Bool.false_eq_true, ite_false]; ring

/-- **`runY` is `ySeq`**, with fold `i` of `k` split by `cn (k - 1 - i)`. -/
theorem runY_ySeq (cn : ℕ → Fin m → F) : ∀ (k : ℕ) (b ss : ℕ → Fin m → F) (ρ : ℕ → F)
    (y : Fin m → F), (∀ i < k, b i = cn (k - 1 - i)) →
      runY cn k y (fun i => ss i) (fun i => ρ i) = ySeq b ss ρ y k
  | 0, _, _, _, _, _ => rfl
  | k + 1, b, ss, ρ, y, hb => by
    have hs : Fin.tail (fun i : Fin (k + 1) => ss i) = fun i : Fin k => shift ss i := by
      funext i; simp [Fin.tail, shift]
    have hr : Fin.tail (fun i : Fin (k + 1) => ρ i) = fun i : Fin k => shift ρ i := by
      funext i; simp [Fin.tail, shift]
    have hf : foldE (ρ 0) (splitE y (cn k) (ss 0)) =
        fun t => (1 - ρ 0) * (y t - b 0 t * ss 0 t) + ρ 0 * ss 0 t := by
      funext t; rw [foldE_splitE, hb 0 (by omega)]; rfl
    simp only [runY, Fin.val_zero]
    rw [hs, hr, ySeq_shift, hf]
    exact runY_ySeq cn k (shift b) (shift ss) (shift ρ) _ (fun i hi => by
      simp only [shift]; rw [hb (i + 1) (by omega)]; congr 1; omega)

end Refine

end
