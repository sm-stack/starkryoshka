import Refine.S0F

/-!
# The round-one terminal weight, split (Phase B7c, Leg C)

`ip_wend`: the folded round-one weight `foldAll ρ1 W1v` of `Beep.view`,
paired with the final polynomial, is the round-zero weight folded twice
(the left side of `S0.s0_F`) plus, for every round-zero point and every
round-zero query point `z`, its batching power times
`prod_t (1 + ρ1_t (z^(2^t) - 1))` times the final polynomial at `z^32`.
`sum_eqB_eqW` reads a row fold as a sum over row numbers.
-/

namespace Refine.Wend

open Finset Beep BeepSoundness Refine.Model Refine.ProjK Sel

noncomputable section

/-- `prod_t (1 + ρ_t (z^(2^t) - 1))`, the sum of `eq(ρ, b) z^(rowNum b)`. -/
def eP {k : ℕ} (ρ : Fin k → F) (z : F) : F := ∏ t ∈ range k, (1 + co ρ t * (z ^ 2 ^ t - 1))

theorem sum_eqB_pow {k : ℕ} (ρ : Fin k → F) (z : F) : ∑ b : Rows k, eqB ρ b * z ^ rowNum b = eP ρ z := by
  let f : Fin k → Bool → F := fun i x => if x then ρ i * z ^ 2 ^ (i : ℕ) else 1 - ρ i
  have e : ∀ b : Rows k, eqB ρ b * z ^ rowNum b = ∏ i : Fin k, f i (b i) := by
    intro b
    rw [eqB, rowNum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    simp only [f]
    cases b i <;> simp
  calc ∑ b : Rows k, eqB ρ b * z ^ rowNum b = ∑ b : Rows k, ∏ i : Fin k, f i (b i) := sum_congr rfl fun b _ => e b
    _ = ∏ i : Fin k, ∑ x : Bool, f i x := (Fintype.prod_sum (κ := fun _ => Bool) f).symm
    _ = eP ρ z := by
      rw [eP, ← Fin.prod_univ_eq_prod_range]
      refine prod_congr rfl fun i _ => ?_
      rw [Fintype.sum_bool, co, dif_pos i.2]
      simp only [f, if_true, Bool.false_eq_true, if_false]
      ring

/-- The `eq` weight of row number `q` at five coins (`Refine.eqW` of `Pcs1`). -/
def eqR (ρ : ℕ → F) (q : ℕ) : F := ∏ t ∈ range 5, if q.testBit t then ρ t else 1 - ρ t

theorem sum_eqB_eqW (ρ : Fin 5 → F) (f : ℕ → F) :
    ∑ b : Rows 5, eqB ρ b * f (rowNum b) = ∑ q ∈ range 32, eqR (co ρ) q * f q := by
  rw [← Fin.sum_univ_eq_sum_range (fun q => eqR (co ρ) q * f q) 32,
    ← Equiv.sum_comp rowsEquiv (fun q : Fin 32 => eqR (co ρ) q * f q)]
  refine sum_congr rfl fun b _ => ?_
  rw [rowsEquiv_val, eqB_range]
  rfl

theorem ip_sum {ι : Type} {K : ℕ} (s : Finset ι) (c : ι → F) (W : ι → Rows 0 → Fin K → F)
    (P : Rows 0 → Fin K → F) : ip (∑ i ∈ s, c i • W i) P = ∑ i ∈ s, c i * ip (W i) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ip]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, ← ih]
    simp only [ip, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem foldAll_sum {ι : Type} {k K : ℕ} (s : Finset ι) (ρ : Fin k → F) (c : ι → F)
    (W : ι → Rows k → Fin K → F) : foldAll k ρ (∑ i ∈ s, c i • W i) = ∑ i ∈ s, c i • foldAll k ρ (W i) := by
  funext a
  rw [Finset.sum_apply, Multi.foldAll_eq]
  simp only [Finset.sum_apply, Pi.smul_apply, Multi.foldAll_eq, smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun y _ => smul_comm _ _ _

theorem ip_fold {k K : ℕ} (ρ : Fin k → F) (W : Rows k → Fin K → F) (Pf : Fin K → F) :
    ip (foldAll k ρ W) (fun _ => Pf) = ∑ x : Fin K, (∑ b : Rows k, eqB ρ b * W b x) * Pf x := by
  rw [ip, Fintype.sum_unique]
  refine sum_congr rfl fun x _ => ?_
  rw [Multi.foldAll_eq, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]

theorem ip_pow {k K K0 : ℕ} (ρ : Fin k → F) (z : F) (Pf : Fin K → F) (fl : Rows k × Fin K ≃ Fin K0)
    (hfl : ∀ b x, (fl (b, x) : ℕ) = rowNum b + 32 * (x : ℕ)) :
    ip (foldAll k ρ (fun (b : Rows k) (x : Fin K) => z ^ (fl (b, x) : ℕ))) (fun _ => Pf) =
      eP ρ z * evalC Pf (z ^ 32) := by
  rw [ip_fold, evalC, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have : ∑ b : Rows k, eqB ρ b * z ^ (fl (b, x) : ℕ) = eP ρ z * z ^ (32 * (x : ℕ)) := by
    rw [← sum_eqB_pow, sum_mul]
    refine sum_congr rfl fun b _ => ?_
    rw [hfl, pow_add, mul_assoc]
  rw [this, pow_mul]; ring

/-- **The round-one terminal weight, split.** -/
theorem ip_wend (M : Model F shape) (hfl : ∀ b x, (M.fl (b, x) : ℕ) = rowNum b + 32 * (x : ℕ))
    (Wend0 : Rows 0 → Fin shape.K0 → F)
    (z0 : Fin shape.m → F) (Q0 : Fin shape.q0 → Fin shape.n0) (γ : F) (ρ1 : Fin shape.k → F)
    (Pf : Fin shape.K1 → F) :
    ip (foldAll shape.k ρ1 (∑ s : Fin (1 + shape.m + shape.q0), γ ^ (s : ℕ) • wvec M Wend0 z0 Q0 s))
        (fun _ => Pf) =
      ∑ x : Fin shape.K1, (∑ b' : Rows shape.k, eqB ρ1 b' * Wend0 default (M.fl (b', x))) * Pf x +
        ∑ t : Fin shape.m, γ ^ (1 + (t : ℕ)) * (eP ρ1 (z0 t) * evalC Pf (z0 t ^ 32)) +
        ∑ q : Fin shape.q0, γ ^ (1 + shape.m + (q : ℕ)) * (eP ρ1 (M.D0 (Q0 q)) * evalC Pf (M.D0 (Q0 q) ^ 32)) := by
  rw [foldAll_sum, ip_sum, Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_one]
  simp only [wvec, Fin.append_left, Fin.append_right, Fin.castAdd_zero, Fin.coe_castAdd,
    Fin.coe_natAdd, Fin.val_zero]
  rw [ip_fold, pow_zero, one_mul]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
  all_goals exact sum_congr rfl fun t _ => by rw [ip_pow _ _ _ _ hfl]

end

end Refine.Wend
