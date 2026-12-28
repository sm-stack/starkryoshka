import Beep.Domain
import Beep.Certs.Round0
import Beep.Certs.Round1
import BeepVmless.Params
open Finset Beep BeepVmless.Params

namespace BeepVmless.Domains

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000

/-- The proved list size. -/
def listSize : ℕ := 2 ^ listLog
/-- Fold-chain bounds for the shared BEEP codes. -/
def e0 : ℕ := 2 ^ 49
def e1 : ℕ := 2 ^ 42
/-- The bad fraction of the domain words of one round. -/
def domainErr (n : ℕ) : ℚ :=
  1 / 2 ^ 258 + ((n ^ (2 * (collisions + 1)) : ℕ) : ℚ) / ((2 ^ (domainBits * (collisions + 1)) : ℕ) : ℚ)
section Domains

variable {F I : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]

lemma sum_ite_const {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] (c : ℚ) :
    ∑ x : α, (if p x then c else 0) = (univ.filter p).card * c := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]

/-- `C(n, t) n^t ≤ n^(2t)`, stated over symbolic `n t b` so that no numeral is
evaluated. -/
lemma double_sum {α β : Type} [Fintype α] [Fintype β] (a : ℚ) (f : α → ℚ) (g : β → ℚ) :
    ∑ x : α, ∑ y : β, (a + (f x + g y)) =
      Fintype.card α * Fintype.card β * a + (Fintype.card β * ∑ x, f x + Fintype.card α * ∑ y, g y) := by
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  ring

lemma weaken (n t b : ℕ) (X : ℕ) :
    (1 / 2 ^ 258 + ((n.choose t * n ^ t : ℕ) : ℚ) / (((2 ^ b) ^ t : ℕ) : ℚ)) * ((X : ℕ) : ℚ) ≤
      (1 / 2 ^ 258 + ((n ^ (2 * t) : ℕ) : ℚ) / ((2 ^ (b * t) : ℕ) : ℚ)) * ((X : ℕ) : ℚ) := by
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← pow_mul]
  refine add_le_add le_rfl ?_
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h : n.choose t * n ^ t ≤ n ^ (2 * t) := by
    rw [two_mul, pow_add]; exact Nat.mul_le_mul_right _ (Nat.choose_le_pow n t)
  exact Nat.cast_le.mpr h

open Classical in
/-- Bad round-0 domain words. -/
lemma bad0_card (hI : Fintype.card I = 2 ^ domainBits) (embed : I ↪ F) :
    ((univ.filter (Domain.Bad embed 4095 agree0 listSize (n := domain0))).card : ℚ) ≤
      domainErr domain0 * Fintype.card (Fin domain0 → I) := by
  haveI : Nonempty I := Fintype.card_pos_iff.mp (by rw [hI]; positivity)
  have h := Domain.card_bad (n := domain0) embed 4095 agree0 collisions listSize
    Certs.Round0.layer.m Certs.Round0.layer.N Certs.Round0.guessP Certs.Round0.guessR
    Certs.Round0.layer.e (hI ▸ Certs.Round0.certifiedCover) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by simp only [Certs.Round0.guessP, Certs.Round0.layer]; norm_num)
    (by decide +kernel) (by decide +kernel)
  rw [hI] at h
  refine h.trans ((weaken domain0 (collisions + 1) domainBits _).trans (le_of_eq ?_))
  rw [domainErr, Fintype.card_fun, Fintype.card_fin, hI]

open Classical in
/-- Bad round-1 domain words. -/
lemma bad1_card (hI : Fintype.card I = 2 ^ domainBits) (embed : I ↪ F) :
    ((univ.filter (Domain.Bad embed 127 agree1 listSize (n := domain1))).card : ℚ) ≤
      domainErr domain1 * Fintype.card (Fin domain1 → I) := by
  haveI : Nonempty I := Fintype.card_pos_iff.mp (by rw [hI]; positivity)
  have h := Domain.card_bad (n := domain1) embed 127 agree1 collisions listSize
    Certs.Round1.layer.m Certs.Round1.layer.N Certs.Round1.guessP Certs.Round1.guessR
    Certs.Round1.layer.e (hI ▸ Certs.Round1.certifiedCover) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by simp only [Certs.Round1.guessP, Certs.Round1.layer]; norm_num)
    (by decide +kernel) (by decide +kernel)
  rw [hI] at h
  refine h.trans ((weaken domain1 (collisions + 1) domainBits _).trans (le_of_eq ?_))
  rw [domainErr, Fintype.card_fun, Fintype.card_fin, hI]

end Domains
end BeepVmless.Domains
