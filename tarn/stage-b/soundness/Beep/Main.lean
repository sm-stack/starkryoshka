import Beep.Sound

/-!
# Transition, final check and the union bound
-/

open Finset

namespace Beep

set_option linter.unusedSectionVars false

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {P : Shape}

section Helpers

lemma card_pi_mem_le {q n : ℕ} (A : Finset (Fin n)) (b : ℕ) (hA : A.card ≤ b) :
    (univ.filter (fun Q : Fin q → Fin n => ∀ j, Q j ∈ A)).card ≤ b ^ q := by
  have : univ.filter (fun Q : Fin q → Fin n => ∀ j, Q j ∈ A) =
      Fintype.piFinset (fun _ : Fin q => A) := by
    ext Q; simp [Fintype.mem_piFinset]
  rw [this, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
  exact Nat.pow_le_pow_left hA q

lemma card_zero_fst {w : ℕ} {β : Type*} [Fintype β] (R : β → Prop) [DecidablePred R] :
    (univ.filter (fun q : Fin (2 ^ w) × β => q.1 = 0 ∧ R q.2)).card =
      (univ.filter R).card := by
  rw [card_filter_prod, Fintype.sum_eq_single (0 : Fin (2 ^ w))]
  · simp
  · intro π hπ; simp [hπ]

lemma consistent_card_le_one {n K m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Fin n → F) (a : ℕ) (U : Fin n → ι → F) (z : Fin m → F) (y : Fin m → ι → F)
    (hp : ¬ pre D K a U z) : (consistent D K a U z y).card ≤ 1 := by
  refine card_le_one.mpr fun c hc c' hc' => ?_
  by_contra hne
  apply hp
  refine ⟨c, (mem_filter.mp hc).1, c', (mem_filter.mp hc').1, hne, fun t i => ?_⟩
  rw [(mem_filter.mp hc).2 t i, (mem_filter.mp hc').2 t i]

/-- Reindex a matrix sum through the flattening. -/
lemma sum_fl (M : Model F P) (f : Fin P.K0 → F) (c : Rows P.k → Fin P.K1 → F) :
    ∑ i, ∑ j, f (M.fl (i, j)) * c i j = ∑ x, f x * flat M c default x := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv M.fl _ _ fun p => by simp [flat]

end Helpers

section Transition

variable (M : Model F P)

/-- The batched round-1 weight and value. -/
def W1 (Wend : Rows 0 → Fin P.K0 → F) (z0 : Fin P.m → F) (μ : Mid F P) :
    Rows P.k → Fin P.K1 → F :=
  ∑ s : Fin (1 + P.m + P.q0), μ.2.2 ^ (s : ℕ) • wvec M Wend z0 μ.2.1 s

def v1 (vend : F) (yend : Fin P.m → Rows 0 → F) (u : Fin P.n0 → Rows 0 → F) (μ : Mid F P) : F :=
  ∑ s : Fin (1 + P.m + P.q0), μ.2.2 ^ (s : ℕ) * valvec vend yend u μ.2.1 s

/-- Constraint errors of a round-1 matrix. -/
def ev (Wend : Rows 0 → Fin P.K0 → F) (vend : F) (z0 : Fin P.m → F)
    (yend : Fin P.m → Rows 0 → F) (u : Fin P.n0 → Rows 0 → F) (Q0 : Fin P.q0 → Fin P.n0)
    (c : Rows P.k → Fin P.K1 → F) : Fin (1 + P.m + P.q0) → F :=
  fun s => ip (wvec M Wend z0 Q0 s) c - valvec vend yend u Q0 s

lemma W1_sub (Wend : Rows 0 → Fin P.K0 → F) (vend : F) (z0 : Fin P.m → F)
    (yend : Fin P.m → Rows 0 → F) (u : Fin P.n0 → Rows 0 → F) (μ : Mid F P)
    (c : Rows P.k → Fin P.K1 → F) :
    ip (W1 M Wend z0 μ) c - v1 vend yend u μ =
      ∑ s : Fin (1 + P.m + P.q0), μ.2.2 ^ (s : ℕ) * ev M Wend vend z0 yend u μ.2.1 c s := by
  simp only [W1, v1, ev, ip_sum_left, ip_smul_left', mul_sub, sum_sub_distrib]

lemma ev_zero (Wend : Rows 0 → Fin P.K0 → F) (vend : F) (z0 : Fin P.m → F)
    (yend : Fin P.m → Rows 0 → F) (u : Fin P.n0 → Rows 0 → F) (Q0 : Fin P.q0 → Fin P.n0)
    (c : Rows P.k → Fin P.K1 → F) (h : ev M Wend vend z0 yend u Q0 c = 0) :
    ip Wend (flat M c) = vend ∧ (∀ t, evalC (flat M c default) (z0 t) = yend t default) ∧
      ∀ q, evalC (flat M c default) (M.D0 (Q0 q)) = u (Q0 q) default := by
  have hs : ∀ s, ip (wvec M Wend z0 Q0 s) c = valvec vend yend u Q0 s := fun s =>
    sub_eq_zero.mp (congrFun h s)
  refine ⟨?_, fun t => ?_, fun q => ?_⟩
  · have := hs (Fin.castAdd P.q0 (Fin.castAdd P.m 0))
    simp only [wvec, valvec, Fin.append_left] at this
    rw [← this]
    simp only [ip, Fintype.sum_unique]
    rw [sum_fl M (fun x => Wend default x) c]
    congr!
  · have := hs (Fin.castAdd P.q0 (Fin.natAdd 1 t))
    simp only [wvec, valvec, Fin.append_left, Fin.append_right] at this
    rw [← this, ip, sum_fl M (fun x => z0 t ^ (x : ℕ)) c, evalC]
    exact sum_congr rfl fun x _ => mul_comm _ _
  · have := hs (Fin.natAdd (1 + P.m) q)
    simp only [wvec, valvec, Fin.append_right] at this
    rw [← this, ip, sum_fl M (fun x => M.D0 (Q0 q) ^ (x : ℕ)) c, evalC]
    exact sum_congr rfl fun x _ => mul_comm _ _

/-- **Round-1 commitment.** From a doomed round-0 end state, the outcomes of
`(z1, π0, Q0, γ)` that pass the proof of work and revive the state number at
most `L² (K1-1)^m |Mid| + |F|^m (a0-1)^q0 |F| + |F|^m 2^w0 n0^q0 (1+m+q0-1)`. -/
theorem trans_bound (L : ℕ) (hL1 : ListBound M.D1 P.K1 P.a1 L (Rows P.k))
    (u : Fin P.n0 → Rows 0 → F) (Wend : Rows 0 → Fin P.K0 → F) (vend : F)
    (z0 : Fin P.m → F) (yend : Fin P.m → Rows 0 → F)
    (hdoom : doom M.D0 P.K0 P.a0 u Wend vend z0 yend)
    (U1 : Fin P.n1 → Rows P.k → F) (y1 : (Fin P.m → F) → Fin P.m → Rows P.k → F) :
    (univ.filter (fun q : (Fin P.m → F) × Mid F P => q.2.1 = 0 ∧
      ¬ doom M.D1 P.K1 P.a1 U1 (W1 M Wend z0 q.2) (v1 vend yend u q.2) q.1 (y1 q.1))).card ≤
      L * (L * (P.K1 - 1) ^ P.m) * Fintype.card (Mid F P) +
        Fintype.card F ^ P.m * ((P.a0 - 1) ^ P.q0 * Fintype.card F) +
        Fintype.card F ^ P.m * (2 ^ P.w0 * (P.n0 ^ P.q0 * (1 + P.m + P.q0 - 1))) := by
  classical
  set N := Fintype.card F
  let EP : (Fin P.m → F) × Mid F P → Prop := fun q => pre M.D1 P.K1 P.a1 U1 q.1
  let EQ : (Fin P.m → F) × Mid F P → Prop := fun q => q.2.1 = 0 ∧
    (¬ pre M.D1 P.K1 P.a1 U1 q.1 ∧ ∃ c ∈ consistent M.D1 P.K1 P.a1 U1 q.1 (y1 q.1),
      (agreeSet M.D0 u (flat M c)).card < P.a0 ∧ ∀ j, q.2.2.1 j ∈ agreeSet M.D0 u (flat M c))
  let EB : (Fin P.m → F) × Mid F P → Prop := fun q =>
    ¬ pre M.D1 P.K1 P.a1 U1 q.1 ∧ ∃ c ∈ consistent M.D1 P.K1 P.a1 U1 q.1 (y1 q.1),
      ev M Wend vend z0 yend u q.2.2.1 c ≠ 0 ∧
        ∑ s : Fin (1 + P.m + P.q0), q.2.2.2 ^ (s : ℕ) * ev M Wend vend z0 yend u q.2.2.1 c s = 0
  have hcover : ∀ q : (Fin P.m → F) × Mid F P, (q.2.1 = 0 ∧
      ¬ doom M.D1 P.K1 P.a1 U1 (W1 M Wend z0 q.2) (v1 vend yend u q.2) q.1 (y1 q.1)) →
      (EP q ∨ EQ q) ∨ EB q := by
    rintro ⟨z1, π0, Q0, γ⟩ ⟨hπ, hlive⟩
    simp only [doom, not_forall, not_not, exists_prop] at hlive
    obtain ⟨c, hcl, hcd, hcv⟩ := hlive
    by_cases hp : pre M.D1 P.K1 P.a1 U1 z1
    · left; left; exact hp
    have hcm : c ∈ consistent M.D1 P.K1 P.a1 U1 z1 (y1 z1) := mem_filter.mpr ⟨hcl, hcd⟩
    by_cases he : ev M Wend vend z0 yend u Q0 c = 0
    · left; right
      obtain ⟨h0, hd, hq⟩ := ev_zero M Wend vend z0 yend u Q0 c he
      have hagree : ∀ x, u x = enc M.D0 (flat M c) x ↔
          evalC (flat M c default) (M.D0 x) = u x default := by
        intro x
        constructor
        · intro h; rw [h]; rfl
        · intro h; funext i; rw [Subsingleton.elim i default]; exact h.symm
      refine ⟨hπ, hp, c, hcm, ?_, fun j => ?_⟩
      · by_contra hge
        push Not at hge
        apply hdoom (flat M c)
        · simp only [lst, mem_filter, mem_univ, true_and]; exact hge
        · intro t i; rw [Subsingleton.elim i default]; exact hd t
        · exact h0
      · simp only [agreeSet, mem_filter, mem_univ, true_and]
        exact (hagree _).mpr (hq j)
    · right
      refine ⟨hp, c, hcm, he, ?_⟩
      rw [← W1_sub, hcv, sub_self]
  have cP : (univ.filter EP).card ≤ L * (L * (P.K1 - 1) ^ P.m) * Fintype.card (Mid F P) := by
    rw [card_filter_fst (β := Mid F P) (fun z => pre M.D1 P.K1 P.a1 U1 z)]
    exact Nat.mul_le_mul_right _ (card_pre_le M.D1 P.K1 P.a1 L hL1 U1)
  have cQ : (univ.filter EQ).card ≤ N ^ P.m * ((P.a0 - 1) ^ P.q0 * N) := by
    have h := card_filter_prod_le EQ ((P.a0 - 1) ^ P.q0 * N) fun z1 => by
      rw [card_zero_fst (w := P.w0) (fun r : (Fin P.q0 → Fin P.n0) × F =>
        ¬ pre M.D1 P.K1 P.a1 U1 z1 ∧ ∃ c ∈ consistent M.D1 P.K1 P.a1 U1 z1 (y1 z1),
          (agreeSet M.D0 u (flat M c)).card < P.a0 ∧ ∀ j, r.1 j ∈ agreeSet M.D0 u (flat M c))]
      rw [card_filter_fst (β := F) (fun Q : Fin P.q0 → Fin P.n0 =>
        ¬ pre M.D1 P.K1 P.a1 U1 z1 ∧ ∃ c ∈ consistent M.D1 P.K1 P.a1 U1 z1 (y1 z1),
          (agreeSet M.D0 u (flat M c)).card < P.a0 ∧ ∀ j, Q j ∈ agreeSet M.D0 u (flat M c))]
      refine Nat.mul_le_mul_right _ ?_
      by_cases hp : pre M.D1 P.K1 P.a1 U1 z1
      · simp [hp]
      have h1 := consistent_card_le_one M.D1 P.a1 U1 z1 (y1 z1) hp
      have := card_filter_exists_le (consistent M.D1 P.K1 P.a1 U1 z1 (y1 z1))
        (fun c (Q : Fin P.q0 → Fin P.n0) => (agreeSet M.D0 u (flat M c)).card < P.a0 ∧
          ∀ j, Q j ∈ agreeSet M.D0 u (flat M c)) ((P.a0 - 1) ^ P.q0) fun c _ => by
            by_cases ha : (agreeSet M.D0 u (flat M c)).card < P.a0
            · exact (card_filter_mono fun Q hQ => hQ.2).trans
                (card_pi_mem_le (agreeSet M.D0 u (flat M c)) (P.a0 - 1) (by omega))
            · simp [ha]
      refine (card_filter_mono fun Q hQ => hQ.2).trans (this.trans ?_)
      exact (Nat.mul_le_mul_right _ h1).trans (by rw [one_mul])
    simpa [Fintype.card_pi, N] using h
  have inner : ∀ z1 π0 Q0, (univ.filter (fun γ : F => EB (z1, π0, Q0, γ))).card ≤
      1 + P.m + P.q0 - 1 := by
    intro z1 π0 Q0
    by_cases hp : pre M.D1 P.K1 P.a1 U1 z1
    · have : ∀ γ : F, ¬ EB (z1, π0, Q0, γ) := fun γ h => h.1 hp
      simp [this]
    have h1 := consistent_card_le_one M.D1 P.a1 U1 z1 (y1 z1) hp
    have := card_filter_exists_le (consistent M.D1 P.K1 P.a1 U1 z1 (y1 z1))
      (fun c (γ : F) => ev M Wend vend z0 yend u Q0 c ≠ 0 ∧
        ∑ s : Fin (1 + P.m + P.q0), γ ^ (s : ℕ) * ev M Wend vend z0 yend u Q0 c s = 0)
      (1 + P.m + P.q0 - 1) fun c _ => by
        by_cases he : ev M Wend vend z0 yend u Q0 c = 0
        · simp [he]
        · exact (card_filter_mono fun γ hγ => hγ.2).trans (card_batch_le he)
    refine (card_filter_mono fun γ (hγ : EB (z1, π0, Q0, γ)) => hγ.2).trans (this.trans ?_)
    exact (Nat.mul_le_mul_right _ h1).trans (by rw [one_mul])
  have cB : (univ.filter EB).card ≤
      N ^ P.m * (2 ^ P.w0 * (P.n0 ^ P.q0 * (1 + P.m + P.q0 - 1))) := by
    have h := card_filter_prod_le EB (2 ^ P.w0 * (P.n0 ^ P.q0 * (1 + P.m + P.q0 - 1))) fun z1 => by
      have h2 := card_filter_prod_le (fun b : Mid F P => EB (z1, b)) _ fun π0 =>
        card_filter_prod_le (fun b : (Fin P.q0 → Fin P.n0) × F => EB (z1, π0, b)) _ fun Q0 =>
          inner z1 π0 Q0
      simpa only [Fintype.card_fin, Fintype.card_pi, prod_const, card_univ] using h2
    simpa only [Fintype.card_fin, Fintype.card_pi, prod_const, card_univ, N] using h
  have s1 := card_filter_mono hcover
  have s2 := card_filter_or_le (fun q => EP q ∨ EQ q) EB
  have s3 := card_filter_or_le EP EQ
  refine s1.trans (s2.trans ?_)
  have := add_le_add (s3.trans (add_le_add cP cQ)) cB
  exact this

/-- **Final check.** From a doomed round-1 end state, the outcomes of
`(π1, Q1)` that accept number at most `(a1 - 1) ^ q1`. -/
theorem final_bound (u : Fin P.n1 → Rows 0 → F) (Wend : Rows 0 → Fin P.K1 → F) (vend : F)
    (z1 : Fin P.m → F) (yend : Fin P.m → Rows 0 → F)
    (hdoom : doom M.D1 P.K1 P.a1 u Wend vend z1 yend) (Pf : Fin P.K1 → F) :
    (univ.filter (fun q : Fin (2 ^ P.w1) × (Fin P.q1 → Fin P.n1) => q.1 = 0 ∧
      (ip Wend (fun _ => Pf) = vend ∧ (∀ t, evalC Pf (z1 t) = yend t default) ∧
        ∀ j, evalC Pf (M.D1 (q.2 j)) = u (q.2 j) default))).card ≤ (P.a1 - 1) ^ P.q1 := by
  classical
  rw [card_zero_fst (w := P.w1) (fun Q : Fin P.q1 → Fin P.n1 =>
    ip Wend (fun _ => Pf) = vend ∧ (∀ t, evalC Pf (z1 t) = yend t default) ∧
      ∀ j, evalC Pf (M.D1 (Q j)) = u (Q j) default)]
  by_cases hc : ip Wend (fun _ => Pf) = vend ∧ ∀ t, evalC Pf (z1 t) = yend t default
  · have hlow : (agreeSet M.D1 u (fun _ => Pf)).card < P.a1 := by
      by_contra hge
      push Not at hge
      refine hdoom (fun _ => Pf) ?_ ?_ hc.1
      · simp only [lst, mem_filter, mem_univ, true_and]; exact hge
      · intro t i; rw [Subsingleton.elim i default]; exact hc.2 t
    refine (card_filter_mono fun Q hQ j => ?_).trans
      (card_pi_mem_le (agreeSet M.D1 u (fun _ => Pf)) (P.a1 - 1) (by omega))
    simp only [agreeSet, mem_filter, mem_univ, true_and]
    funext i
    rw [Subsingleton.elim i default]
    exact (hQ.2.2 j).symm
  · have : ∀ Q : Fin P.q1 → Fin P.n1, ¬ (ip Wend (fun _ => Pf) = vend ∧
        (∀ t, evalC Pf (z1 t) = yend t default) ∧
          ∀ j, evalC Pf (M.D1 (Q j)) = u (Q j) default) :=
      fun Q h => hc ⟨h.1, h.2.1⟩
    rw [filter_false_of_mem fun Q _ => this Q, card_empty]
    exact Nat.zero_le _

end Transition

end Beep
