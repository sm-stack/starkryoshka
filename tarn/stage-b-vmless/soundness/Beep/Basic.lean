import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Choose
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Set
import Mathlib.Tactic.Use
import Mathlib.Tactic.Convert

/-!
# Coefficient vectors, interleaved codes, lists and folds

Everything is over an arbitrary field `F`. A polynomial of degree `< K` is a
coefficient vector `Fin K → F`. An interleaved codeword with rows `ι` is
`ι → Fin K → F`. A word over the evaluation domain `D : Fin n → F` is
`Fin n → ι → F`. Probabilities are counts over finite coin spaces.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Beep

section Poly

variable {F : Type*} [Field F] {K : ℕ}

/-- Evaluate a coefficient vector at `x`. -/
def evalC (c : Fin K → F) (x : F) : F := ∑ j : Fin K, c j * x ^ (j : ℕ)

@[simp] lemma evalC_zero (x : F) : evalC (0 : Fin K → F) x = 0 := by simp [evalC]

lemma evalC_add (c d : Fin K → F) (x : F) : evalC (c + d) x = evalC c x + evalC d x := by
  simp [evalC, add_mul, sum_add_distrib]

lemma evalC_sub (c d : Fin K → F) (x : F) : evalC (c - d) x = evalC c x - evalC d x := by
  simp [evalC, sub_mul, sum_sub_distrib]

lemma evalC_smul (a : F) (c : Fin K → F) (x : F) : evalC (a • c) x = a * evalC c x := by
  simp [evalC, mul_sum, mul_assoc]

lemma evalC_sum {β : Type*} (s : Finset β) (c : β → Fin K → F) (x : F) :
    evalC (∑ b ∈ s, c b) x = ∑ b ∈ s, evalC (c b) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih => rw [sum_insert hb, sum_insert hb, evalC_add, ih]

/-- The polynomial with coefficient vector `c`. -/
noncomputable def toPoly (c : Fin K → F) : Polynomial F :=
  ∑ j : Fin K, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)

lemma eval_toPoly (c : Fin K → F) (x : F) : (toPoly c).eval x = evalC c x := by
  simp [toPoly, evalC, Polynomial.eval_finsetSum]

lemma coeff_toPoly (c : Fin K → F) (j : Fin K) : (toPoly c).coeff j = c j := by
  simp only [toPoly, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]
    exact fun h => absurd (Fin.ext h.symm) hb
  · simp

lemma toPoly_ne_zero {c : Fin K → F} (h : c ≠ 0) : toPoly c ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp h
  intro h0
  apply hj
  rw [← coeff_toPoly c j, h0]
  simp

lemma natDegree_toPoly_le (c : Fin K → F) : (toPoly c).natDegree ≤ K - 1 := by
  unfold toPoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j _
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

/-- A nonzero coefficient vector of length `K` has at most `K - 1` roots. -/
lemma card_roots_le [DecidableEq F] (s : Finset F) {c : Fin K → F} (h : c ≠ 0) :
    (s.filter (fun x => evalC c x = 0)).card ≤ K - 1 := by
  have hp := toPoly_ne_zero h
  refine (Polynomial.card_le_degree_of_subset_roots ?_).trans (natDegree_toPoly_le c)
  intro x hx
  rw [Finset.mem_val, Finset.mem_filter] at hx
  rw [Polynomial.mem_roots hp, Polynomial.IsRoot, eval_toPoly]
  exact hx.2

variable [Fintype F] [DecidableEq F]

/-- `m` independent samples all hit roots of a nonzero vector with count at most
`(K - 1) ^ m`. -/
lemma card_vanish_le (m : ℕ) {c : Fin K → F} (h : c ≠ 0) :
    (univ.filter (fun z : Fin m → F => ∀ t, evalC c (z t) = 0)).card ≤ (K - 1) ^ m := by
  have : univ.filter (fun z : Fin m → F => ∀ t, evalC c (z t) = 0) =
      Fintype.piFinset (fun _ : Fin m => univ.filter (fun x => evalC c x = 0)) := by
    ext z; simp [Fintype.mem_piFinset]
  rw [this, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
  exact Nat.pow_le_pow_left (card_roots_le univ h) m

end Poly

section Code

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {n K m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Encode an interleaved codeword on the domain. -/
def enc (D : Fin n → F) (c : ι → Fin K → F) : Fin n → ι → F :=
  fun x i => evalC (c i) (D x)

/-- Points where the word agrees with the codeword on every row. -/
def agreeSet (D : Fin n → F) (U : Fin n → ι → F) (c : ι → Fin K → F) : Finset (Fin n) :=
  univ.filter (fun x => U x = enc D c x)

/-- Interleaved codewords agreeing with the word on at least `a` points. -/
def lst (D : Fin n → F) (K a : ℕ) (U : Fin n → ι → F) : Finset (ι → Fin K → F) :=
  univ.filter (fun c => a ≤ (agreeSet D U c).card)

/-- The list-decoding hypothesis: every word has at most `L` codewords with
agreement at least `a`. -/
def ListBound (D : Fin n → F) (K a L : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ U : Fin n → ι → F, (lst D K a U).card ≤ L

/-- Combined out-of-domain consistency: at every point `t`, the `B t`-weighted
combination of the rows of `c` evaluates to `y t` at `z t`. -/
def wOK (B : Fin m → ι → F) (c : ι → Fin K → F) (z : Fin m → F) (y : Fin m → F) : Prop :=
  ∀ t, ∑ i, B t i * evalC (c i) (z t) = y t

instance wOK.decidable (B : Fin m → ι → F) (c : ι → Fin K → F) (z : Fin m → F)
    (y : Fin m → F) : Decidable (wOK B c z y) := by
  unfold wOK; infer_instance

/-- Every weighted row combination of `c` vanishes at its point. -/
def van (B : Fin m → ι → F) (c : ι → Fin K → F) (z : Fin m → F) : Prop :=
  ∀ t, ∑ i, B t i * evalC (c i) (z t) = 0

instance van.decidable (B : Fin m → ι → F) (c : ι → Fin K → F) (z : Fin m → F) :
    Decidable (van B c z) := by
  unfold van; infer_instance

lemma van_sub {B : Fin m → ι → F} {c c' : ι → Fin K → F} {z : Fin m → F} {y : Fin m → F}
    (h : wOK B c z y) (h' : wOK B c' z y) : van B (c - c') z := by
  intro t
  simp only [Pi.sub_apply, evalC_sub, mul_sub, sum_sub_distrib, h t, h' t, sub_self]

/-- Inner product of a weight with a coefficient matrix. -/
def ip (W c : ι → Fin K → F) : F := ∑ i, ∑ j, W i j * c i j

lemma ip_add_right (W c d : ι → Fin K → F) : ip W (c + d) = ip W c + ip W d := by
  simp [ip, mul_add, sum_add_distrib]

lemma ip_sub_right (W c d : ι → Fin K → F) : ip W (c - d) = ip W c - ip W d := by
  simp [ip, mul_sub, sum_sub_distrib]

lemma ip_smul_right (W c : ι → Fin K → F) (a : F) : ip W (a • c) = a * ip W c := by
  simp only [ip, Pi.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma ip_add_left (W V c : ι → Fin K → F) : ip (W + V) c = ip W c + ip V c := by
  simp [ip, add_mul, sum_add_distrib]

lemma ip_sub_left (W V c : ι → Fin K → F) : ip (W - V) c = ip W c - ip V c := by
  simp [ip, sub_mul, sum_sub_distrib]

lemma ip_smul_left (W c : ι → Fin K → F) (a : F) : ip (a • W) c = a * ip W c := by
  simp only [ip, Pi.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

end Code

section Count

variable {α β : Type*} [Fintype α] [Fintype β]

lemma card_filter_prod (P : α × β → Prop) [DecidablePred P] :
    (univ.filter P).card = ∑ a, (univ.filter (fun b => P (a, b))).card := by
  rw [card_eq_sum_ones, sum_filter, ← univ_product_univ, sum_product]
  refine sum_congr rfl fun a _ => ?_
  rw [card_eq_sum_ones, sum_filter]

lemma card_filter_prod_le (P : α × β → Prop) [DecidablePred P] (e : ℕ)
    (h : ∀ a, (univ.filter (fun b => P (a, b))).card ≤ e) :
    (univ.filter P).card ≤ Fintype.card α * e := by
  rw [card_filter_prod]
  calc ∑ a, (univ.filter (fun b => P (a, b))).card ≤ ∑ _a : α, e := sum_le_sum fun a _ => h a
    _ = Fintype.card α * e := by simp

lemma card_filter_prod_le' (P : α × β → Prop) [DecidablePred P] (e : ℕ)
    (h : ∀ b, (univ.filter (fun a => P (a, b))).card ≤ e) :
    (univ.filter P).card ≤ Fintype.card β * e := by
  have : (univ.filter P).card = (univ.filter (fun q : β × α => P (q.2, q.1))).card := by
    refine card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
    · intro q hq; simpa using hq
    · intro q _ q' _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
    · intro q hq; exact ⟨(q.2, q.1), by simpa using hq, rfl⟩
  rw [this]
  exact card_filter_prod_le _ e h

/-- A count only depending on the first coordinate. -/
lemma card_filter_fst (P : α → Prop) [DecidablePred P] :
    (univ.filter (fun q : α × β => P q.1)).card = (univ.filter P).card * Fintype.card β := by
  rw [card_filter_prod, card_eq_sum_ones (univ.filter P), sum_filter, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : P a <;> simp [h]

lemma card_filter_mono {P Q : α → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ a, P a → Q a) : (univ.filter P).card ≤ (univ.filter Q).card :=
  card_le_card fun a ha => by simp only [mem_filter, mem_univ, true_and] at ha ⊢; exact h a ha

lemma card_filter_or_le [DecidableEq α] (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] :
    (univ.filter (fun a => P a ∨ Q a)).card ≤ (univ.filter P).card + (univ.filter Q).card := by
  rw [filter_or]; exact card_union_le _ _

lemma card_filter_equiv {γ : Type*} [Fintype γ] (e : α ≃ γ) (P : γ → Prop) [DecidablePred P] :
    (univ.filter (fun a => P (e a))).card = (univ.filter P).card := by
  refine card_bij (fun a _ => e a) ?_ ?_ ?_
  · intro a ha; simpa using ha
  · intro a _ b _ h; exact e.injective h
  · intro c hc; exact ⟨e.symm c, by simpa using hc, by simp⟩

end Count

end Beep
