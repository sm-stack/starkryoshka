import Beep.Piop
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Degree bounds for `Beep.Deg` (Phase B7c, Leg B)

`Beep.Deg ℓ G D` says every variable of `G` has degree at most `D`.
These closure lemmas build such bounds for the AIR term: constants and
coordinates, sums, products (degrees add), powers, and the multilinear
extensions `∑_y eqB r y * a y`.
-/

namespace Refine

open Finset Beep Polynomial

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem sliceDeg_of_poly {ℓ D : ℕ} {G : (Fin (ℓ + 1) → F) → F}
    (h : ∀ pt, ∃ q : F[X], q.natDegree ≤ D ∧ ∀ X, G (Fin.cons X pt) = q.eval X) : SliceDeg G D := by
  intro pt
  obtain ⟨q, hq, he⟩ := h pt
  refine ⟨fun j => q.coeff j, fun X => ?_⟩
  rw [he, evalC, eval_eq_sum_range' (n := D + 1) (by omega)]
  exact (Fin.sum_univ_eq_sum_range (fun j => q.coeff j * X ^ j) (D + 1)).symm

theorem poly_of_sliceDeg {ℓ D : ℕ} {G : (Fin (ℓ + 1) → F) → F} (h : SliceDeg G D) (pt : Fin ℓ → F) :
    ∃ q : F[X], q.natDegree ≤ D ∧ ∀ X, G (Fin.cons X pt) = q.eval X := by
  obtain ⟨coef, hc⟩ := h pt
  refine ⟨∑ j : Fin (D + 1), C (coef j) * X ^ (j : ℕ), ?_, fun x => ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · rw [hc, evalC, eval_finsetSum]
    simp only [eval_mul, eval_C, eval_pow, eval_X]

namespace Deg

theorem const (a : F) : ∀ (ℓ D : ℕ), Deg ℓ (fun _ : Fin ℓ → F => a) D
  | 0, _ => trivial
  | ℓ + 1, D => ⟨sliceDeg_of_poly fun _ => ⟨C a, by simp, fun X => by simp⟩, fun _ => const a ℓ D⟩

theorem mono : ∀ {ℓ D D' : ℕ} {G : (Fin ℓ → F) → F}, D ≤ D' → Deg ℓ G D → Deg ℓ G D'
  | 0, _, _, _, _, _ => trivial
  | ℓ + 1, _, _, _, hD, ⟨hs, hr⟩ =>
    ⟨sliceDeg_of_poly fun pt => by
      obtain ⟨q, hq, he⟩ := poly_of_sliceDeg hs pt
      exact ⟨q, hq.trans hD, he⟩, fun a => mono hD (hr a)⟩

theorem add : ∀ {ℓ D : ℕ} {G H : (Fin ℓ → F) → F}, Deg ℓ G D → Deg ℓ H D →
    Deg ℓ (fun r => G r + H r) D
  | 0, _, _, _, _, _ => trivial
  | ℓ + 1, _, _, _, ⟨gs, gr⟩, ⟨hs, hr⟩ =>
    ⟨sliceDeg_of_poly fun pt => by
      obtain ⟨q1, h1, e1⟩ := poly_of_sliceDeg gs pt
      obtain ⟨q2, h2, e2⟩ := poly_of_sliceDeg hs pt
      exact ⟨q1 + q2, (natDegree_add_le _ _).trans (max_le h1 h2), fun X => by rw [e1, e2, eval_add]⟩,
      fun a => add (gr a) (hr a)⟩

theorem mul : ∀ {ℓ D E : ℕ} {G H : (Fin ℓ → F) → F}, Deg ℓ G D → Deg ℓ H E →
    Deg ℓ (fun r => G r * H r) (D + E)
  | 0, _, _, _, _, _, _ => trivial
  | ℓ + 1, _, _, _, _, ⟨gs, gr⟩, ⟨hs, hr⟩ =>
    ⟨sliceDeg_of_poly fun pt => by
      obtain ⟨q1, h1, e1⟩ := poly_of_sliceDeg gs pt
      obtain ⟨q2, h2, e2⟩ := poly_of_sliceDeg hs pt
      exact ⟨q1 * q2, natDegree_mul_le.trans (Nat.add_le_add h1 h2), fun X => by rw [e1, e2, eval_mul]⟩,
      fun a => mul (gr a) (hr a)⟩

theorem neg {ℓ D : ℕ} {G : (Fin ℓ → F) → F} (h : Deg ℓ G D) : Deg ℓ (fun r => -G r) D := by
  have := mul (const (-1 : F) ℓ 0) h
  simp only [neg_one_mul, Nat.zero_add] at this
  exact this

theorem sub {ℓ D : ℕ} {G H : (Fin ℓ → F) → F} (hG : Deg ℓ G D) (hH : Deg ℓ H D) :
    Deg ℓ (fun r => G r - H r) D := by
  have := add hG (neg hH)
  simp only [← sub_eq_add_neg] at this
  exact this

theorem cmul {ℓ D : ℕ} (a : F) {G : (Fin ℓ → F) → F} (h : Deg ℓ G D) : Deg ℓ (fun r => a * G r) D := by
  have := mul (const a ℓ 0) h
  simp only [Nat.zero_add] at this
  exact this

theorem sum {ℓ D : ℕ} {ι : Type*} (s : Finset ι) {G : ι → (Fin ℓ → F) → F} (h : ∀ i ∈ s, Deg ℓ (G i) D) :
    Deg ℓ (fun r => ∑ i ∈ s, G i r) D := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (0 : F) ℓ D
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact add (h a (mem_insert_self a s)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem pow {ℓ D : ℕ} {G : (Fin ℓ → F) → F} (h : Deg ℓ G D) : ∀ n, Deg ℓ (fun r => G r ^ n) (n * D)
  | 0 => by simpa using const (1 : F) ℓ 0
  | n + 1 => by
    have := mul (pow h n) h
    simp only [← pow_succ] at this
    exact mono (by rw [Nat.succ_mul]) this

/-- A coordinate has degree one. -/
theorem coord : ∀ {ℓ : ℕ} (i : Fin ℓ), Deg ℓ (fun r : Fin ℓ → F => r i) 1
  | ℓ + 1, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · refine ⟨sliceDeg_of_poly fun _ => ⟨X, natDegree_X_le, fun x => by simp⟩, fun a => ?_⟩
      simpa using const a ℓ 1
    · refine ⟨sliceDeg_of_poly fun pt => ⟨C (pt j), by simp, fun x => by simp⟩, fun a => ?_⟩
      simpa using coord j

/-- An `eq` weight has degree one in every variable. -/
theorem eqB : ∀ {ℓ : ℕ} (y : Fin ℓ → Bool), Deg ℓ (fun r : Fin ℓ → F => Beep.eqB r y) 1
  | 0, _ => trivial
  | ℓ + 1, y => by
    have hy : y = Fin.cons (y 0) (Fin.tail y) := (Fin.cons_self_tail y).symm
    have e : ∀ (a : F) (pt : Fin ℓ → F), Beep.eqB (Fin.cons a pt : Fin (ℓ + 1) → F) y =
        (if y 0 then a else 1 - a) * Beep.eqB pt (Fin.tail y) := fun a pt => by
      conv_lhs => rw [hy]
      exact eqB_cons a pt (y 0) (Fin.tail y)
    refine ⟨sliceDeg_of_poly fun pt => ?_, fun a => ?_⟩
    · refine ⟨(if y 0 then X else 1 - X) * C (Beep.eqB pt (Fin.tail y)), ?_, fun x => ?_⟩
      · refine natDegree_mul_le.trans ?_
        have h1 : (if y 0 then (X : F[X]) else 1 - X).natDegree ≤ 1 := by
          split
          · exact natDegree_X_le
          · exact (natDegree_sub_le _ _).trans (max_le (by simp) natDegree_X_le)
        simpa using h1
      · rw [e]; split <;> simp only [eval_mul, eval_C, eval_X, eval_sub, eval_one] <;> ring
    · simp only [e]
      exact cmul _ (eqB (Fin.tail y))

/-- A multilinear extension has degree one in every variable. -/
theorem mle {ℓ : ℕ} (a : (Fin ℓ → Bool) → F) :
    Deg ℓ (fun r : Fin ℓ → F => ∑ y, Beep.eqB r y * a y) 1 :=
  sum _ fun y _ => by
    have := mul (eqB (F := F) y) (const (a y) ℓ 0)
    simpa using this

end Deg

end Refine
