import Refine.Lane
import Refine.Packed

/-!
# The final evaluation in `F` (Phase B7b glue)

`toF_evW`: at a base point `x < p`, the value word `evW` of the packed
final polynomial is `∑_{q<128} c_q x^q` in `F`, for coefficients with limbs
below `2^64`. With `evaluate_spec` and `finalStage_leaves` this reads the
final check of `finalStage` in the field.
-/

namespace Refine

open Tarn Tarn.Surface Refine.Exec StageB.Bounds Finset Refine.Raw

theorem cast_mulmod (a b : ℕ) : ((Surface.mulmod a b StageB.p : ℕ) : F) = (a : F) * b := by
  show ((Tarn.wmulmod a b StageB.p : ℕ) : F) = _
  unfold Tarn.wmulmod
  simp only [show StageB.p ≠ 0 by decide, ↓reduceIte]
  rw [cast_mod, Nat.cast_mul]

theorem cast_powX (x : ℕ) : ∀ k, k ≤ 7 → ((powX x k : ℕ) : F) = (x : F) ^ (k + 1) := by
  intro k hk
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega)
    with h | h | h | h | h | h | h | h <;> subst h <;> simp only [powX, cast_mulmod] <;> ring

/-- One limb of the Horner state after `g` groups, in `F`. -/
theorem cast_hornerG (c : ℕ → ℕ) (x : ℕ) (L : ℕ → ℕ)
    (proj : ℕ × ℕ × ℕ → ℕ) (hstep : ∀ g st, proj (gstep c (powX x) g st) =
      (proj st * powX x 7 + gsum (fun k => L (127 - 8 * g - k)) (powX x)) % StageB.p)
    (h0 : proj (0, 0, 0) = 0) :
    ∀ g, g ≤ 16 → ((proj (hornerG c (powX x) g) : ℕ) : F) =
      ∑ j ∈ range (8 * g), (L (128 - 8 * g + j) : F) * (x : F) ^ j := by
  intro g
  induction g with
  | zero => intro _; simp [hornerG, h0]
  | succ g ih =>
    intro hg
    rw [hornerG, hstep, cast_mod]
    unfold gsum
    push_cast
    rw [ih (by omega), cast_powX x 7 le_rfl]
    rw [cast_powX x 6 (by omega), cast_powX x 5 (by omega), cast_powX x 4 (by omega), cast_powX x 3 (by omega),
      cast_powX x 2 (by omega), cast_powX x 1 (by omega), cast_powX x 0 (by omega)]
    rw [show 8 * (g + 1) = 8 + 8 * g by ring, sum_range_add]
    simp only [sum_range_succ, sum_range_zero]
    have e : ∀ j, 128 - (8 + 8 * g) + (8 + j) = 128 - 8 * g + j := fun j => by omega
    simp only [e, pow_add, sum_mul]
    rw [show 128 - (8 + 8 * g) = 127 - 8 * g - 7 by omega]
    rw [show 127 - 8 * g - 7 + 1 = 127 - 8 * g - 6 by omega, show 127 - 8 * g - 7 + 2 = 127 - 8 * g - 5 by omega,
      show 127 - 8 * g - 7 + 3 = 127 - 8 * g - 4 by omega, show 127 - 8 * g - 7 + 4 = 127 - 8 * g - 3 by omega,
      show 127 - 8 * g - 7 + 5 = 127 - 8 * g - 2 by omega, show 127 - 8 * g - 7 + 6 = 127 - 8 * g - 1 by omega,
      show 127 - 8 * g - 7 + 7 = 127 - 8 * g - 0 by omega]
    rw [show 127 - 8 * g - 7 + 0 = 127 - 8 * g - 7 by omega]
    rw [← sum_mul]
    have hs : ∑ i ∈ range (8 * g), (L (128 - 8 * g + i) : F) * ((x : F) ^ 8 * (x : F) ^ i) =
        (x : F) ^ 8 * ∑ i ∈ range (8 * g), (L (128 - 8 * g + i) : F) * (x : F) ^ i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [hs]
    ring

/-- **The value word in `F`.** -/
theorem toF_evW {s : Array ℕ} {c : ℕ → ℕ} {x : ℕ} {cd : Call} (hs : 264 ≤ s.size) (hx : x < StageB.p)
    (hpk : ∀ q, q < 128 → s[2 * q]! = pk0 (c q) ∧ s[2 * q + 1]! = pk1 (c q))
    (hc : ∀ q, q < 128 → l0 (c q) < 2 ^ 64 ∧ l1 (c q) < 2 ^ 64 ∧ l2 (c q) < 2 ^ 64) :
    toF (evW s x cd) = ∑ q ∈ range 128, toF (c q) * (x : F) ^ q := by
  rw [evW_eq hs hx hpk (fun q hq => (hc q hq).1)]
  have l : (hornerG c (powX x) 16).1 < 0xffffffff00000001 ∧ (hornerG c (powX x) 16).2.1 < 0xffffffff00000001 ∧
      (hornerG c (powX x) 16).2.2 < 0xffffffff00000001 := gstep_lt c (powX x) 15 (hornerG c (powX x) 15)
  rw [or3 (by have := l.1; omega) (by have := l.2.1; omega) (by have := l.2.2; omega),
    toF_reg (by have := l.2.1; omega) (by have := l.2.2; omega)]
  have h0 := cast_hornerG c x (cl0 c) (fun st => st.1) (fun g st => rfl) rfl 16 le_rfl
  have h1 := cast_hornerG c x (cl1 c) (fun st => st.2.1) (fun g st => rfl) rfl 16 le_rfl
  have h2 := cast_hornerG c x (cl2 c) (fun st => st.2.2) (fun g st => rfl) rfl 16 le_rfl
  simp only [Nat.reduceMul, Nat.sub_self, Nat.zero_add] at h0 h1 h2
  unfold lift3
  rw [h0, h1, h2, sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun q hq => ?_
  have hq' := mem_range.1 hq
  obtain ⟨c0, c1, c2⟩ := hc q hq'
  have e1 : cl1 c q = l1 (c q) := by
    unfold cl1 l1; rw [wand_lane, wand_low]; unfold l1 at c1; rw [wand_low] at c1; omega
  have e2 : cl2 c q = l2 (c q) := by
    unfold cl2 l2; rw [wand_lane, wand_low]; unfold l2 at c2; rw [wand_low] at c2; omega
  rw [e1, e2]
  unfold toF lift3 cl0 l0
  ring

end Refine

#print axioms Refine.toF_evW
