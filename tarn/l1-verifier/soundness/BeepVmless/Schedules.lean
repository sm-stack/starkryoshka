import BeepVmless.Terminal
import BeepVmless.Domains

/-!
Instantiate both schedules. The domain sizes, code widths, agreements
and list sizes are common to the two frozen Dual-LP certificates.
The n20 WHIR input to composition uses m = 6, queries (30, 24, 21)
and work (20, 18, 16). Its exact error is supplied in Pins.shrink.
The two BEEP schedules below retain their original work factors.
-/

open Finset Beep BeepVmless.Params
open BeepVmless.Domains (listSize e0 e1 domainErr bad0_card bad1_card double_sum sum_ite_const)

namespace BeepVmless

set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1000

inductive Schedule where
  | core
  | outer
  deriving DecidableEq

abbrev shape (s : Schedule) : BeepRvm.Shape where
  n0 := domain0
  n1 := domain1
  K0 := width0
  K1 := width1
  m := deep
  k0 := if s = .core then 7 else 5
  k1 := 5
  q0 := 14
  q1 := 10
  w0 := if s = .core then 24 else 22
  w1 := 21
  a0 := agree0
  a1 := agree1
  ℓ := if s = .core then 13 else 11
  C := if s = .core then 69 else 200
  Dz := 8
  No := if s = .core then 84 else 90
  Nc := if s = .core then 0 else 231

theorem degrees : (shape .outer).No + (shape .outer).Nc - 1 = 320 ∧
    copies (shape .outer) = lookupCopies ∧
    copies (shape .outer) - 1 = 222 ∧ copies (shape .core) = 0 := by decide

variable (s : Schedule)

def good : ℚ :=
  epsB (shape s) extSize listSize e0 e1 + closingError (shape s) extSize

def gameError : ℚ := good s + domainErr domain0 + domainErr domain1

lemma good_nonneg : 0 ≤ good s := by
  unfold good epsB BeepRvm.epsB closingError
  positivity

variable {F I : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]

def domains (M : Model F (shape s)) (embed : I ↪ F)
    (x0 : Fin domain0 → I) (x1 : Fin domain1 → I) : Model F (shape s) :=
  { M with D0 := fun i => embed (x0 i), D1 := fun i => embed (x1 i) }

/-- The random domains are sampled before the committed word. Only
earlier coins are visible to each of the subsequent strategies. -/
structure Strategy (F I : Type) [Field F] where
  pr : (Fin domain0 → I) → (Fin domain1 → I) → Prover F (shape s)
  word : (Fin domain0 → I) → (Fin domain1 → I) → Fin (shape s).n0 → Rows (shape s).k0 → F
  last : (Fin domain0 → I) → (Fin domain1 → I) → Coins F (shape s) → CloseProver F

def rate (embed : I ↪ F) (M : Model F (shape s)) (ix : Rows 7 ≃ Fin (shape s).K1)
    (p : Strategy s F I) : ℚ :=
  (∑ x0 : Fin domain0 → I, ∑ x1 : Fin domain1 → I,
    ((univ.filter (folded (domains s M embed x0 x1) (p.pr x0 x1) (p.word x0 x1) ix
      (p.last x0 x1))).card : ℚ)) /
    ((Fintype.card (Fin domain0 → I) : ℚ) * Fintype.card (Fin domain1 → I) *
      Fintype.card (AllCoins F (shape s)))

/-- No list-decoding hypothesis. The imported bad-domain counts depend
on the two kernel-checked band covers for arbitrary interleaving. -/
theorem sound (hF : Fintype.card F = extSize) (hI : Fintype.card I = 2 ^ domainBits)
    (embed : I ↪ F) (M : Model F (shape s)) (hM : ∀ c, ¬ Valid M c)
    (ix : Rows 7 ≃ Fin (shape s).K1) (p : Strategy s F I) :
    rate s embed M ix p ≤ gameError s := by
  unfold rate
  classical
  set X0 := Fintype.card (Fin domain0 → I)
  set X1 := Fintype.card (Fin domain1 → I)
  set Co := Fintype.card (AllCoins F (shape s))
  set P0 : (Fin domain0 → I) → Prop := Domain.Bad embed 4095 agree0 listSize
  set P1 : (Fin domain1 → I) → Prop := Domain.Bad embed 127 agree1 listSize
  set B0 := univ.filter P0
  set B1 := univ.filter P1
  have he0 : Fintype.card F ^ 3 * (listSize ^ 3 * ((shape s).K0 - 1 + (shape s).k0) ^ (shape s).m) ≤
      e0 ^ 3 * Fintype.card F ^ (shape s).m := by
    rw [hF]
    cases s <;> decide +kernel
  have he1 : Fintype.card F ^ 3 * (listSize ^ 3 * ((shape s).K1 - 1 + (shape s).k1) ^ (shape s).m) ≤
      e1 ^ 3 * Fintype.card F ^ (shape s).m := by
    rw [hF]
    cases s <;> decide +kernel
  -- one pair of domains
  have hpt : ∀ x0 x1,
      ((univ.filter (folded (domains s M embed x0 x1) (p.pr x0 x1) (p.word x0 x1) ix (p.last x0 x1))).card : ℚ) ≤
        good s * Co + ((if P0 x0 then (Co : ℚ) else 0) + (if P1 x1 then (Co : ℚ) else 0)) := by
    intro x0 x1
    have hall : ((univ.filter (folded (domains s M embed x0 x1) (p.pr x0 x1) (p.word x0 x1) ix (p.last x0 x1))).card : ℚ)
        ≤ Co := by exact_mod_cast card_le_univ _
    by_cases h0 : P0 x0
    · have : (0 : ℚ) ≤ good s * Co := mul_nonneg (good_nonneg s) (Nat.cast_nonneg _)
      simp only [h0, ite_true]
      split_ifs <;> linarith
    by_cases h1 : P1 x1
    · have : (0 : ℚ) ≤ good s * Co := mul_nonneg (good_nonneg s) (Nat.cast_nonneg _)
      simp only [h1, ite_true]
      split_ifs; linarith
    simp only [h0, h1, ite_false, add_zero]
    have h := stage_b_sound (M := domains s M embed x0 x1) (Pr := p.pr x0 x1) (U := p.word x0 x1)
      listSize e0 e1 (by change 0 < domain0; decide) (by change 0 < domain1; decide)
      (fun j _ => Domain.listBound_of_not_bad h0 j) (fun j _ => Domain.listBound_of_not_bad h1 j) he0 he1
      (fun c _ => hM c)
    have total := folded_bound _ _ _ ix (p.last x0 x1) _ h
    rw [hF] at total
    exact total
  have hB0 : (B0.card : ℚ) ≤ domainErr domain0 * X0 := bad0_card (F := F) hI embed
  have hB1 : (B1.card : ℚ) ≤ domainErr domain1 * X1 := bad1_card (F := F) hI embed
  have hCo : (0 : ℚ) ≤ Co := Nat.cast_nonneg _
  have hX0 : (0 : ℚ) ≤ X0 := Nat.cast_nonneg _
  have hX1 : (0 : ℚ) ≤ X1 := Nat.cast_nonneg _
  have hsum := sum_le_sum fun x0 (_ : x0 ∈ univ) => sum_le_sum fun x1 (_ : x1 ∈ univ) => hpt x0 x1
  rw [double_sum, sum_ite_const, sum_ite_const] at hsum
  have k0 : (B0.card : ℚ) * Co * X1 ≤ domainErr domain0 * X0 * Co * X1 := by
    have := mul_le_mul_of_nonneg_right hB0 (mul_nonneg hCo hX1)
    calc (B0.card : ℚ) * Co * X1 = B0.card * (Co * X1) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have k1 : (X0 : ℚ) * (B1.card * Co) ≤ X0 * (domainErr domain1 * X1 * Co) := by
    have := mul_le_mul_of_nonneg_right hB1 hCo
    exact mul_le_mul_of_nonneg_left this hX0
  have htot : 0 ≤ gameError s := by
    unfold gameError domainErr
    have := (good_nonneg s)
    positivity
  refine div_le_of_le_mul₀ (by positivity) htot ?_
  calc _ ≤ _ := hsum
    _ = X0 * X1 * (good s * Co) + (B0.card * Co * X1 + X0 * (B1.card * Co)) := by ring
    _ ≤ X0 * X1 * (good s * Co) +
        (domainErr domain0 * X0 * Co * X1 + X0 * (domainErr domain1 * X1 * Co)) := by linarith
    _ = gameError s * (X0 * X1 * Co) := by unfold gameError; ring

end BeepVmless
