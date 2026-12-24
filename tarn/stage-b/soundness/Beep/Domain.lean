import Beep.Basic
import Beep.Fold
import Recmo.RS130Dual

/-!
# Random evaluation domains are list decodable

This file discharges the list-decoding hypothesis `ListBound` of the Stage B
game for all but a tiny fraction of random domains. A domain is
`D = embed ∘ x` for a word `x : Fin n → I` drawn uniformly, with `embed : I ↪ F`
injective.

The counting argument is the finite Dual-LP occupancy method of
recursion.fast (ePrint 2026/2930), vendored under `Recmo/` (Apache-2.0):
`witness_of_marks` turns `L + 1` marked codewords into a witness, and
`count_witnesses` bounds the number of words `x` that admit a witness, given a
kernel-checked band cover (`Guess.Cover`).

What this file adds:

* `card_reps_le`: words with at least `t` repeated positions number at most
  `C(n, t) n^t |I|^(n - t)`. Away from these, `x` is injective on all but `s`
  positions, so an agreement of `a` gives `a - s` distinct points.
* `witness_of_list`: more than `L` interleaved codewords (any row set `ι`)
  agreeing with a word on `a` points give a recursion.fast witness. The marks
  are the agreement sets with the repeated positions removed, cut to exactly
  `m` points. The shared space is spanned by the row polynomials.
* `card_bad`: the bad words for one round number at most
  `|I|^n / 2^258 + C(n, s + 1) n^(s + 1) |I|^(n - s - 1)`.
-/

open Finset Polynomial
open Lvm6.Balanced.Adaptive (RSSpace rsSeparate rsRow)
open Lvm6.Balanced.Adaptive.DensePrefix (Witness witness_of_marks)
open Lvm6.Balanced.Adaptive.DensePrefix.Guess (Cover count_witnesses)

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option exponentiation.threshold 600

namespace Beep.Domain

section Collision

variable {I : Type} [DecidableEq I] {n : ℕ}

/-- Positions whose value already occurs at an earlier position. -/
def reps (x : Fin n → I) : Finset (Fin n) :=
  univ.filter fun i => ∃ j, j < i ∧ x j = x i

/-- A word is injective off its repeated positions. -/
lemma injOn_reps (x : Fin n → I) : Set.InjOn x ↑(univ \ reps x) := by
  intro i hi j hj h
  have hi' : i ∉ reps x := (mem_sdiff.mp (mem_coe.mp hi)).2
  have hj' : j ∉ reps x := (mem_sdiff.mp (mem_coe.mp hj)).2
  simp only [reps, mem_filter, mem_univ, true_and, not_exists, not_and] at hi' hj'
  replace hi := hi'
  replace hj := hj'
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd h (hj i hij)
  · exact hij
  · exact absurd h.symm (hi j hij)

variable [Fintype I]

lemma card_pi_ite_univ (A : Finset (Fin n)) :
    (Fintype.piFinset fun i : Fin n => if i ∈ A then (univ : Finset (Fin n)) else {i}).card =
      n ^ A.card := by
  rw [Fintype.card_piFinset]
  simp only [apply_ite card, card_univ, Fintype.card_fin, card_singleton]
  rw [prod_ite, prod_const, prod_const_one, mul_one, filter_mem_eq_inter, univ_inter]

lemma card_pi_ite_const (A : Finset (Fin n)) (i0 : I) :
    (Fintype.piFinset fun i : Fin n => if i ∈ A then ({i0} : Finset I) else univ).card =
      Fintype.card I ^ (n - A.card) := by
  rw [Fintype.card_piFinset]
  simp only [apply_ite card, card_univ, card_singleton]
  rw [prod_ite, prod_const_one, one_mul, prod_const, filter_not, filter_mem_eq_inter,
    univ_inter, card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin]

/-- **Collisions.** Words with at least `t` repeated positions number at most
`C(n, t) n^t |I|^(n - t)`: such a word is determined by `t` repeated positions,
an earlier position for each, and its values elsewhere. -/
theorem card_reps_le (t : ℕ) (i0 : I) :
    (univ.filter fun x : Fin n → I => t ≤ (reps x).card).card ≤
      n.choose t * (n ^ t * Fintype.card I ^ (n - t)) := by
  classical
  let T : (Fin n → I) → Finset (Fin n) := fun x =>
    if h : t ≤ (reps x).card then Classical.choose (exists_subset_card_eq h) else ∅
  have hT : ∀ x, t ≤ (reps x).card → T x ⊆ reps x ∧ (T x).card = t := fun x h => by
    simp only [T, dif_pos h]
    exact Classical.choose_spec (exists_subset_card_eq h)
  let g : (Fin n → I) → Fin n → Fin n := fun x i =>
    if h : ∃ j, j < i ∧ x j = x i then Classical.choose h else i
  have hg : ∀ x i, i ∈ reps x → g x i < i ∧ x (g x i) = x i := fun x i hi => by
    have h : ∃ j, j < i ∧ x j = x i := (mem_filter.mp hi).2
    simp only [g, dif_pos h]
    exact Classical.choose_spec h
  let φ : (Fin n → I) → Finset (Fin n) × (Fin n → Fin n) × (Fin n → I) := fun x =>
    (T x, fun i => if i ∈ T x then g x i else i, fun i => if i ∈ T x then i0 else x i)
  let S : Finset (Finset (Fin n) × (Fin n → Fin n) × (Fin n → I)) :=
    (powersetCard t univ).biUnion fun A =>
      {A} ×ˢ ((Fintype.piFinset fun i => if i ∈ A then univ else {i}) ×ˢ
        (Fintype.piFinset fun i => if i ∈ A then {i0} else univ))
  set B := univ.filter fun x : Fin n → I => t ≤ (reps x).card
  have hinj : Set.InjOn φ ↑B := by
    intro x hx x' hx' h
    simp only [B, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx hx'
    simp only [φ, Prod.mk.injEq] at h
    obtain ⟨hA, hG, hY⟩ := h
    suffices key : ∀ k, ∀ i : Fin n, (i : ℕ) = k → x i = x' i from funext fun i => key _ i rfl
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hik
      by_cases hiT : i ∈ T x
      · have hiT' : i ∈ T x' := hA ▸ hiT
        have e1 := hg x i ((hT x hx).1 hiT)
        have e2 := hg x' i ((hT x' hx').1 hiT')
        have hgi : g x i = g x' i := by
          have := congrFun hG i
          simp only [if_pos hiT, if_pos hiT'] at this
          exact this
        rw [← e1.2, ← e2.2, ← hgi]
        exact ih _ (by rw [← hik]; exact Fin.lt_def.mp e1.1) _ rfl
      · have hiT' : i ∉ T x' := hA ▸ hiT
        have := congrFun hY i
        simp only [if_neg hiT, if_neg hiT'] at this
        exact this
  have hsub : B.image φ ⊆ S := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    have hx' := (mem_filter.mp hx).2
    refine mem_biUnion.mpr ⟨T x, mem_powersetCard.mpr ⟨subset_univ _, (hT x hx').2⟩, ?_⟩
    simp only [φ, mem_product, mem_singleton, Fintype.mem_piFinset, true_and]
    constructor
    · intro i; split_ifs <;> simp
    · intro i; split_ifs <;> simp
  have hcardS : S.card ≤ n.choose t * (n ^ t * Fintype.card I ^ (n - t)) := by
    refine card_biUnion_le.trans ?_
    have h : ∀ A ∈ powersetCard t (univ : Finset (Fin n)),
        ({A} ×ˢ ((Fintype.piFinset fun i => if i ∈ A then univ else {i}) ×ˢ
          (Fintype.piFinset fun i => if i ∈ A then ({i0} : Finset I) else univ))).card ≤
          n ^ t * Fintype.card I ^ (n - t) := by
      intro A hA
      have hc := (mem_powersetCard.mp hA).2
      rw [card_product, card_product, card_singleton, one_mul, card_pi_ite_univ,
        card_pi_ite_const, hc]
    refine (sum_le_card_nsmul _ _ _ h).trans (le_of_eq ?_)
    rw [card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
  calc B.card = (B.image φ).card := (card_image_of_injOn hinj).symm
    _ ≤ S.card := card_le_card hsub
    _ ≤ _ := hcardS

end Collision

section Bridge

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {I : Type} [DecidableEq I]

/-- A coefficient vector as a polynomial of degree `< K`. -/
noncomputable def lane {K : ℕ} (c : Fin K → F) : degreeLT F K :=
  ⟨toPoly c, mem_degreeLT.mpr (degree_sum_fin_lt c)⟩

lemma lane_eval {K : ℕ} (c : Fin K → F) (z : F) : (lane c).val.eval z = evalC c z :=
  eval_toPoly c z

lemma lane_injective {K : ℕ} : Function.Injective (lane (F := F) (K := K)) := by
  intro c c' h
  funext j
  have := congrArg (fun p : degreeLT F K => (p : F[X]).coeff j) h
  simpa [lane, coeff_toPoly] using this

/-- **The bridge.** If more than `L` interleaved codewords of degree `< d + 1`
agree with a word on at least `a` points of `D = embed ∘ x`, and `x` has at
most `s` repeated positions with `m + s ≤ a`, then `x` has a recursion.fast
witness. The row set `ι` is arbitrary. -/
theorem witness_of_list {n d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (embed : I ↪ F) (x : Fin n → I) (U : Fin n → ι → F) (a s L m N p r : ℕ) (ε : ℝ)
    (hs : (reps x).card ≤ s) (hm : m + s ≤ a)
    (big : L < (lst (fun i => embed (x i)) (d + 1) a U).card)
    (hp : 0 < p) (pos : 0 < N) (ak : d + 1 ≤ m)
    (margin : ((p : ℝ) / (p + 1)) ^ (p + 1) / p + 1 / ((d + 1 : ℕ) : ℝ) ≤ ε)
    (suff : n * (d + 1) ≤ r * m)
    (keep : N * r ^ (p + 1) ≤ (L + 1) * (d + 1) ^ (p + 1)) :
    ∃ P q, Witness embed x P q d m N (ε * (d + 1 : ℕ)) := by
  classical
  set D : Fin n → F := fun i => embed (x i) with hD
  obtain ⟨T, hTs, hTc⟩ := exists_subset_card_eq (show L + 1 ≤ (lst D (d + 1) a U).card from big)
  let e : Fin (L + 1) ≃ T := (T.equivFinOfCardEq hTc).symm
  let cw : Fin (L + 1) → ι → Fin (d + 1) → F := fun b => (e b).1
  have cw_mem : ∀ b, cw b ∈ lst D (d + 1) a U := fun b => hTs (e b).2
  have cw_inj : Function.Injective cw := fun b b' h => e.injective (Subtype.ext h)
  have hagree : ∀ b, a ≤ (agreeSet D U (cw b)).card := fun b => (mem_filter.mp (cw_mem b)).2
  have hbig : ∀ b, m ≤ (agreeSet D U (cw b) \ reps x).card := fun b =>
    le_trans (by have := hagree b; omega) (le_card_sdiff _ _)
  choose mk hmk hmc using fun b => exists_subset_card_eq (hbig b)
  have mk_supp : ∀ b, mk b ⊆ univ \ reps x := fun b j hj => by
    have := mem_sdiff.mp (hmk b hj)
    exact mem_sdiff.mpr ⟨mem_univ _, this.2⟩
  have mk_agree : ∀ b j, j ∈ mk b → U j = enc D (cw b) j := fun b j hj =>
    (mem_filter.mp (mem_sdiff.mp (hmk b hj)).1).2
  refine witness_of_marks embed x (univ \ reps x) (injOn_reps x) mk mk_supp hmc ?_ ?_
    p r hp pos ak margin ?_ ?_
  · intro b b' hne
    obtain ⟨i, hi⟩ : ∃ i, cw b i ≠ cw b' i := Function.ne_iff.mp (cw_inj.ne hne)
    have hsub : (mk b ∩ mk b').image D ⊆
        univ.filter (fun z => evalC (cw b i - cw b' i) z = 0) := by
      intro z hz
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hz
      obtain ⟨h1, h2⟩ := mem_inter.mp hj
      have e1 := congrFun (mk_agree b j h1) i
      have e2 := congrFun (mk_agree b' j h2) i
      simp only [enc] at e1 e2
      simp [evalC_sub, ← e1, ← e2]
    have hinj : Set.InjOn D ↑(mk b ∩ mk b') := fun j hj j' hj' h =>
      injOn_reps x (mk_supp b (mem_inter.mp hj).1) (mk_supp b (mem_inter.mp hj').1)
        (embed.injective h)
    have h := (card_le_card hsub).trans (by simpa using card_roots_le univ (sub_ne_zero.mpr hi))
    rw [card_image_of_injOn hinj] at h
    convert h using 2
    ext j
    simp only [mem_inter]
  · intro t f
    let gen : ι → (Fin t → degreeLT F (d + 1)) := fun r i => lane (cw (f i) r)
    refine ⟨Submodule.span F (Set.range gen), ?_, ?_⟩
    · intro i k hik
      obtain ⟨r, hr⟩ : ∃ r, cw (f i) r ≠ cw (f k) r :=
        Function.ne_iff.mp (cw_inj.ne (f.injective.ne hik))
      exact ⟨gen r, Submodule.subset_span ⟨r, rfl⟩, fun h => hr (lane_injective h)⟩
    · intro j i k hi hk
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨r, rfl⟩
      refine LinearMap.mem_ker.mpr ?_
      have e1 := congrFun (mk_agree (f i) j hi) r
      have e2 := congrFun (mk_agree (f k) j hk) r
      simp only [enc] at e1 e2
      show (lane (cw (f i) r)).val.eval (embed (x j)) -
        (lane (cw (f k) r)).val.eval (embed (x j)) = 0
      rw [lane_eval, lane_eval]
      change evalC (cw (f i) r) (D j) - evalC (cw (f k) r) (D j) = 0
      rw [← e1, ← e2, sub_self]
  · simpa using suff
  · simpa using keep

end Bridge

section Count

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {n : ℕ}

/-- A domain word is bad when some interleaving of the code of degree `< d + 1`
has more than `L` codewords within agreement `a` of some word. -/
def Bad (embed : I ↪ F) (d a L : ℕ) (x : Fin n → I) : Prop :=
  ∃ j : ℕ, ¬ ListBound (fun i => embed (x i)) (d + 1) a L (Rows j)

omit [Fintype I] [Nonempty I] in
/-- A good domain word gives the list bound at every row count. -/
lemma listBound_of_not_bad {embed : I ↪ F} {d a L : ℕ} {x : Fin n → I} (h : ¬ Bad embed d a L x)
    (j : ℕ) : ListBound (fun i => embed (x i)) (d + 1) a L (Rows j) :=
  not_not.mp fun hc => h ⟨j, hc⟩

open scoped Classical in
/-- **Bad domains of one round.** Given a band cover for `(n, |I|, d, m, N)`,
the bad words number at most `|I|^n / 2^258 + C(n, s+1) n^(s+1) |I|^(n-s-1)`. -/
theorem card_bad (embed : I ↪ F) (d a s L m N p r e : ℕ)
    (C : Cover n (Fintype.card I) d m N n (((e : ℝ) / 1000000) * (d + 1 : ℕ)))
    (hm : m + s ≤ a) (hp : 0 < p) (pos : 0 < N) (ak : d + 1 ≤ m)
    (margin : ((p : ℝ) / (p + 1)) ^ (p + 1) / p + 1 / ((d + 1 : ℕ) : ℝ) ≤ (e : ℝ) / 1000000)
    (suff : n * (d + 1) ≤ r * m)
    (keep : N * r ^ (p + 1) ≤ (L + 1) * (d + 1) ^ (p + 1)) :
    ((univ.filter (Bad embed d a L (n := n))).card : ℚ) ≤
      (1 / 2 ^ 258 + (n.choose (s + 1) * n ^ (s + 1) : ℕ) /
        (Fintype.card I ^ (s + 1) : ℕ)) * (Fintype.card I ^ n : ℕ) := by
  classical
  set q := Fintype.card I
  have hq : 0 < q := Fintype.card_pos
  set W := univ.filter fun x : Fin n → I => (reps x).card ≤ s ∧ Bad embed d a L x
  set Cc := univ.filter fun x : Fin n → I => s + 1 ≤ (reps x).card
  have hcover : univ.filter (Bad embed d a L (n := n)) ⊆ W ∪ Cc := by
    intro x hx
    by_cases h : (reps x).card ≤ s
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h, (mem_filter.mp hx).2⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by omega⟩)
  have hW : W.card * 2 ^ 258 ≤ q ^ n := by
    have h := count_witnesses (I := I) (J := Fin n) (W := n) embed
      (by rw [Fintype.card_fin]; exact C) W ?_
    · simpa [Fintype.card_fun, Fintype.card_fin] using h
    intro x hx
    obtain ⟨hs, j, hj⟩ := (mem_filter.mp hx).2
    simp only [ListBound, not_forall, not_le] at hj
    obtain ⟨U, hU⟩ := hj
    obtain ⟨P, w, hw⟩ := witness_of_list embed x U a s L m N p r ((e : ℝ) / 1000000)
      hs hm hU hp pos ak margin suff keep
    exact ⟨P, w, (card_le_univ P).trans (by simp), hw⟩
  have hC := card_reps_le (n := n) (s + 1) (Classical.arbitrary I)
  have hs1 : s + 1 ≤ n ∨ n < s + 1 := le_or_gt _ _
  have hqn : (0 : ℚ) < (q ^ n : ℕ) := by exact_mod_cast pow_pos hq n
  have hqs : (0 : ℚ) < (q ^ (s + 1) : ℕ) := by exact_mod_cast pow_pos hq _
  -- the collision part as a rational bound
  have hCq : (Cc.card : ℚ) ≤ (n.choose (s + 1) * n ^ (s + 1) : ℕ) / (q ^ (s + 1) : ℕ) *
      (q ^ n : ℕ) := by
    rcases hs1 with h1 | h1
    · have hsplit : q ^ n = q ^ (s + 1) * q ^ (n - (s + 1)) := by
        rw [← pow_add, Nat.add_sub_cancel' h1]
      rw [hsplit, div_mul_eq_mul_div, le_div_iff₀ hqs]
      have : (Cc.card : ℚ) ≤ (n.choose (s + 1) * (n ^ (s + 1) * q ^ (n - (s + 1))) : ℕ) := by
        exact_mod_cast hC
      have h2 : ((n.choose (s + 1) * n ^ (s + 1) : ℕ) : ℚ) * ((q ^ (s + 1) * q ^ (n - (s + 1)) : ℕ) : ℚ) =
          ((n.choose (s + 1) * (n ^ (s + 1) * q ^ (n - (s + 1))) : ℕ) : ℚ) *
            ((q ^ (s + 1) : ℕ) : ℚ) := by push_cast; ring
      rw [h2]
      exact mul_le_mul_of_nonneg_right this (le_of_lt hqs)
    · have h0 : Cc = ∅ := by
        refine filter_eq_empty_iff.mpr fun x _ h => ?_
        have := card_le_univ (reps x)
        rw [Fintype.card_fin] at this
        omega
      rw [h0, card_empty, Nat.cast_zero]
      positivity
  have hWq : (W.card : ℚ) ≤ 1 / 2 ^ 258 * (q ^ n : ℕ) := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    exact_mod_cast hW
  calc ((univ.filter (Bad embed d a L (n := n))).card : ℚ)
      ≤ ((W ∪ Cc).card : ℚ) := by exact_mod_cast card_le_card hcover
    _ ≤ (W.card : ℚ) + Cc.card := by exact_mod_cast card_union_le W Cc
    _ ≤ 1 / 2 ^ 258 * (q ^ n : ℕ) + (n.choose (s + 1) * n ^ (s + 1) : ℕ) / (q ^ (s + 1) : ℕ) *
          (q ^ n : ℕ) := add_le_add hWq hCq
    _ = _ := by ring

end Count

end Beep.Domain
