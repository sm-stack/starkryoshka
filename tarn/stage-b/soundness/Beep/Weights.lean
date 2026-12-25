import Beep.Fold

/-!
# Combined-row out-of-domain samples

A round's out-of-domain sample is `ζ : Ood F m k`: for each of the `m` points
`t`, an evaluation point `(ζ t).1` and `k` row-combining coins `(ζ t).2`. The
prover answers one combined value per point, the `mono k`-weighted sum of the
rows. Row bit `0` of a level-`j+1` matrix is weighted by coin `j`, so folding
row bit `0` consumes coin `j` and leaves the level-`j` weights `mono j`.

`card_ood_van_le` is the pretender count: for a nonzero level-`j` matrix `d`,
the samples where every weighted row combination of `d` vanishes at its point
number at most `((K - 1 + j) |F|^k)^m`, a `((K - 1 + j) / |F|)^m` fraction.
The proof is Schwartz–Zippel in the multilinear coins (`card_mono_vanish_le`)
plus the root bound in the point.
-/

open Finset

namespace Beep

set_option linter.unusedSectionVars false

variable {F : Type} [Field F]

/-- Coin `j` of a coin vector, zero past its end. -/
def coin {k : ℕ} (β : Fin k → F) (j : ℕ) : F := if h : j < k then β ⟨j, h⟩ else 0

/-- Monomial row weights at level `j`: row bit `0` of a level-`j+1` row is
weighted by coin `j`, the remaining bits by the level-`j` weights. -/
def mono : (j : ℕ) → (ℕ → F) → Rows j → F
  | 0, _, _ => 1
  | j + 1, γ, i => (if i 0 then γ j else 1) * mono j γ (Fin.tail i)

lemma mono_zero (γ : ℕ → F) (i : Rows 0) : mono 0 γ i = 1 := rfl

lemma mono_cons (j : ℕ) (γ : ℕ → F) (b : Bool) (i : Rows j) :
    mono (j + 1) γ (Fin.cons b i) = (if b then γ j else 1) * mono j γ i := by
  simp [mono]

lemma mono_congr : ∀ (j : ℕ) {γ γ' : ℕ → F}, (∀ n < j, γ n = γ' n) → mono j γ = mono j γ'
  | 0, _, _, _ => rfl
  | j + 1, γ, γ', h => by
    funext i
    simp only [mono]
    rw [h j (by omega), mono_congr j (fun n hn => h n (by omega))]

/-- Out-of-domain samples of one round: per point, an evaluation point and `k`
row-combining coins. -/
abbrev Ood (F : Type) (m k : ℕ) := Fin m → F × (Fin k → F)

variable {m k : ℕ}

/-- The evaluation points of a sample. -/
def dpt (ζ : Ood F m k) : Fin m → F := fun t => (ζ t).1

/-- The level-`j` row weights of a sample. -/
def dwt (j : ℕ) (ζ : Ood F m k) : Fin m → Rows j → F := fun t => mono j (coin (ζ t).2)

/-- The coin of a sample that splits the level-`j+1` claims. -/
def dcn (j : ℕ) (ζ : Ood F m k) : Fin m → F := fun t => coin (ζ t).2 j

lemma dwt_cons (j : ℕ) (ζ : Ood F m k) (t : Fin m) (b : Bool) (i : Rows j) :
    dwt (j + 1) ζ t (Fin.cons b i) = (if b then dcn j ζ t else 1) * dwt j ζ t i :=
  mono_cons j _ b i

lemma dwt_zero (ζ : Ood F m k) (t : Fin m) (i : Rows 0) : dwt 0 ζ t i = 1 := rfl

section Count

variable [Fintype F] [DecidableEq F]

lemma card_coord_zero (jj : Fin k) :
    (univ.filter (fun β : Fin k → F => β jj = 0)).card * Fintype.card F =
      Fintype.card F ^ k := by
  have h : univ.filter (fun β : Fin k → F => β jj = 0) =
      Fintype.piFinset (fun b : Fin k => if b = jj then ({0} : Finset F) else univ) := by
    ext β
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h b
      by_cases hb : b = jj
      · subst hb; simp [h]
      · simp [hb]
    · intro h
      simpa using h jj
  rw [h, Fintype.card_piFinset]
  have : ∀ b : Fin k, (if b = jj then ({0} : Finset F) else univ).card =
      if b = jj then 1 else Fintype.card F := by
    intro b; split_ifs <;> simp
  simp only [this]
  rw [prod_ite_eq_ite_prod_aux jj]
  have hk : 0 < k := Fin.pos jj
  rw [← pow_succ]
  congr 1
  omega
where
  prod_ite_eq_ite_prod_aux (jj : Fin k) :
      ∏ b : Fin k, (if b = jj then 1 else Fintype.card F) = Fintype.card F ^ (k - 1) := by
    rw [prod_ite, prod_const_one, one_mul, prod_const, filter_ne', card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin]

/-- Schwartz–Zippel for the monomial row weights: for a nonzero row vector `g`
and `j ≤ k`, `|F| · #{β | ∑ᵢ mono j β i · g i = 0} ≤ j |F|^k`. -/
lemma card_mono_vanish_le : ∀ (j : ℕ), j ≤ k → ∀ (g : Rows j → F), g ≠ 0 →
    Fintype.card F * (univ.filter (fun β : Fin k → F =>
      ∑ i, mono j (coin β) i * g i = 0)).card ≤ j * Fintype.card F ^ k
  | 0, _, g, h => by
    have : ∀ β : Fin k → F, ∑ i, mono 0 (coin β) i * g i ≠ 0 := by
      intro β
      rw [Fintype.sum_unique, mono_zero, one_mul]
      intro h0; apply h; funext x; rw [Subsingleton.elim x default]; convert h0
    rw [filter_false_of_mem (fun β _ => this β)]
    simp
  | j + 1, hj, g, h => by
    classical
    set N := Fintype.card F
    let jj : Fin k := ⟨j, by omega⟩
    let g0 : Rows j → F := fun i => g (Fin.cons false i)
    let g1 : Rows j → F := fun i => g (Fin.cons true i)
    let A : (Fin k → F) → F := fun β => ∑ i, mono j (coin β) i * g0 i
    let B : (Fin k → F) → F := fun β => ∑ i, mono j (coin β) i * g1 i
    have hcj : ∀ β : Fin k → F, coin β j = β jj := fun β => by simp [coin, jj, show j < k by omega]
    have hsplit : ∀ β : Fin k → F, ∑ i, mono (j + 1) (coin β) i * g i = A β + β jj * B β := by
      intro β
      rw [sum_rows_succ]
      simp only [mono_cons, Bool.false_eq_true, ite_false, ite_true, one_mul, hcj, A, B, g0, g1,
        mul_sum, mul_assoc]
    -- the coin-independent parts depend only on coins below `j`
    have hcoin : ∀ (β : Fin k → F) (c : F) (n : ℕ), n < j →
        coin (Function.update β jj c) n = coin β n := by
      intro β c n hn
      unfold coin
      split_ifs with h1
      · rw [Function.update_of_ne]
        intro h2
        have := congrArg Fin.val h2
        simp [jj] at this
        omega
      · rfl
    have hA : ∀ β c, A (Function.update β jj c) = A β := fun β c => by
      simp only [A, mono_congr j (hcoin β c)]
    have hB : ∀ β c, B (Function.update β jj c) = B β := fun β c => by
      simp only [B, mono_congr j (hcoin β c)]
    have hboth : N * (univ.filter (fun β : Fin k → F => A β = 0 ∧ B β = 0)).card ≤
        j * N ^ k := by
      by_cases h0 : g0 = 0
      · have h1 : g1 ≠ 0 := by
          intro h1; apply h; funext x
          rw [← Fin.cons_self_tail x]
          cases x 0
          · exact congrFun h0 _
          · exact congrFun h1 _
        exact (Nat.mul_le_mul_left _ (card_filter_mono fun β hβ => hβ.2)).trans
          (card_mono_vanish_le j (by omega) g1 h1)
      · exact (Nat.mul_le_mul_left _ (card_filter_mono fun β hβ => hβ.1)).trans
          (card_mono_vanish_le j (by omega) g0 h0)
    -- off the common zeros, the coin `jj` is determined by the others
    have hlin : (univ.filter (fun β : Fin k → F =>
        ¬ (A β = 0 ∧ B β = 0) ∧ A β + β jj * B β = 0)).card * N ≤ N ^ k := by
      rw [← card_coord_zero (F := F) jj]
      refine Nat.mul_le_mul_right _ (card_le_card_of_injOn
        (fun β => Function.update β jj 0) ?_ ?_)
      · intro β _
        simp
      · intro β hβ β' hβ' heq
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hβ hβ'
        have hAe : A β = A β' := by rw [← hA β 0, ← hA β' 0]; exact congrArg A heq
        have hBe : B β = B β' := by rw [← hB β 0, ← hB β' 0]; exact congrArg B heq
        have hB0 : B β ≠ 0 := by
          intro hb
          apply hβ.1
          refine ⟨?_, hb⟩
          have := hβ.2
          rw [hb, mul_zero, add_zero] at this
          exact this
        have hc : β jj = β' jj := by
          have h2 := hβ'.2
          rw [← hAe, ← hBe] at h2
          have : (β jj - β' jj) * B β = 0 := by linear_combination hβ.2 - h2
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hB0)
        funext b
        by_cases hb : b = jj
        · subst hb; exact hc
        · have := congrFun heq b
          simpa [Function.update_of_ne hb] using this
    have hcount : (univ.filter (fun β : Fin k → F =>
        ∑ i, mono (j + 1) (coin β) i * g i = 0)).card ≤
        (univ.filter (fun β : Fin k → F => A β = 0 ∧ B β = 0)).card +
          (univ.filter (fun β : Fin k → F =>
            ¬ (A β = 0 ∧ B β = 0) ∧ A β + β jj * B β = 0)).card := by
      refine (card_filter_mono fun β hβ => ?_).trans (card_filter_or_le _ _)
      rw [hsplit] at hβ
      by_cases hab : A β = 0 ∧ B β = 0
      · exact Or.inl hab
      · exact Or.inr ⟨hab, hβ⟩
    calc N * (univ.filter (fun β : Fin k → F =>
          ∑ i, mono (j + 1) (coin β) i * g i = 0)).card
        ≤ N * (univ.filter (fun β : Fin k → F => A β = 0 ∧ B β = 0)).card +
            (univ.filter (fun β : Fin k → F =>
              ¬ (A β = 0 ∧ B β = 0) ∧ A β + β jj * B β = 0)).card * N := by
          rw [mul_comm _ N, ← mul_add]
          exact Nat.mul_le_mul_left _ hcount
      _ ≤ j * N ^ k + N ^ k := add_le_add hboth hlin
      _ = (j + 1) * N ^ k := by ring

/-- One point: `#{(x, β) | ∑ᵢ mono j β i · d i (x) = 0} ≤ (K - 1 + j) |F|^k` for a
nonzero level-`j` matrix `d`. -/
lemma card_point_le {K : ℕ} (j : ℕ) (hj : j ≤ k) (d : Rows j → Fin K → F) (hd : d ≠ 0) :
    (univ.filter (fun p : F × (Fin k → F) =>
      ∑ i, mono j (coin p.2) i * evalC (d i) p.1 = 0)).card ≤
        (K - 1 + j) * Fintype.card F ^ k := by
  classical
  set N := Fintype.card F
  obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hd
  have hsplit : (univ.filter (fun p : F × (Fin k → F) =>
      ∑ i, mono j (coin p.2) i * evalC (d i) p.1 = 0)).card ≤
      (univ.filter (fun p : F × (Fin k → F) => evalC (d i0) p.1 = 0)).card +
        (univ.filter (fun p : F × (Fin k → F) => evalC (d i0) p.1 ≠ 0 ∧
          ∑ i, mono j (coin p.2) i * evalC (d i) p.1 = 0)).card := by
    refine (card_filter_mono fun p hp => ?_).trans (card_filter_or_le _ _)
    by_cases h : evalC (d i0) p.1 = 0
    · exact Or.inl h
    · exact Or.inr ⟨h, hp⟩
  have h1 : (univ.filter (fun p : F × (Fin k → F) => evalC (d i0) p.1 = 0)).card ≤
      (K - 1) * N ^ k := by
    rw [card_filter_fst (fun x : F => evalC (d i0) x = 0)]
    simp only [Fintype.card_pi, prod_const, card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (card_roots_le univ (by simpa using hi0))
  have h2 : (univ.filter (fun p : F × (Fin k → F) => evalC (d i0) p.1 ≠ 0 ∧
      ∑ i, mono j (coin p.2) i * evalC (d i) p.1 = 0)).card ≤ j * N ^ k := by
    rw [card_filter_prod]
    have hx : ∀ x : F, N * (univ.filter (fun β : Fin k → F => evalC (d i0) x ≠ 0 ∧
        ∑ i, mono j (coin β) i * evalC (d i) x = 0)).card ≤ j * N ^ k := by
      intro x
      by_cases hx : evalC (d i0) x = 0
      · simp [hx]
      · have hg : (fun i => evalC (d i) x) ≠ 0 := fun h0 => hx (congrFun h0 i0)
        exact (Nat.mul_le_mul_left _ (card_filter_mono fun β hβ => hβ.2)).trans
          (card_mono_vanish_le j hj _ hg)
    have hN : 0 < N := Fintype.card_pos
    refine Nat.le_of_mul_le_mul_left ?_ hN
    rw [mul_sum]
    calc ∑ x : F, N * (univ.filter (fun β : Fin k → F => evalC (d i0) x ≠ 0 ∧
          ∑ i, mono j (coin β) i * evalC (d i) x = 0)).card
        ≤ ∑ _x : F, j * N ^ k := sum_le_sum fun x _ => hx x
      _ = N * (j * N ^ k) := by simp [N]
  calc _ ≤ _ := hsplit
    _ ≤ (K - 1) * N ^ k + j * N ^ k := add_le_add h1 h2
    _ = (K - 1 + j) * N ^ k := by ring

/-- **Pretender count.** For a nonzero level-`j` matrix `d` (`j ≤ k`), the samples
where every weighted row combination of `d` vanishes at its point number at most
`((K - 1 + k) |F|^k)^m`. -/
lemma card_ood_van_le {K : ℕ} (j : ℕ) (hj : j ≤ k) (d : Rows j → Fin K → F) (hd : d ≠ 0) :
    (univ.filter (fun ζ : Ood F m k => van (dwt j ζ) d (dpt ζ))).card ≤
      ((K - 1 + k) * Fintype.card F ^ k) ^ m := by
  classical
  have : univ.filter (fun ζ : Ood F m k => van (dwt j ζ) d (dpt ζ)) =
      Fintype.piFinset (fun _ : Fin m => univ.filter (fun p : F × (Fin k → F) =>
        ∑ i, mono j (coin p.2) i * evalC (d i) p.1 = 0)) := by
    ext ζ
    rw [mem_filter, Fintype.mem_piFinset]
    simp only [mem_univ, true_and, mem_filter]
    rfl
  rw [this, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
  refine Nat.pow_le_pow_left ((card_point_le j hj d hd).trans ?_) m
  exact Nat.mul_le_mul_right _ (by omega)

end Count

end Beep
