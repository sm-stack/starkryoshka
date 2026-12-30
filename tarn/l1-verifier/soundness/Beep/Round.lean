import Beep.Fold

/-!
# One BEEP round: combined out-of-domain claims, then `k` sumcheck folds

The verifier samples `ζ` from a finite space `Z`, giving evaluation points
`x ζ t` and, at each level `j`, row weights `Bw j ζ t`. The prover answers one
combined value `y t` per point: the `Bw k ζ t`-weighted sum of the rows of its
codeword at `x ζ t`. Each sumcheck step also carries a split message `s`: with
the level-`j+1` weights `Bw (j+1) = (1, cn j) ⊗ Bw j`, the half claims are
`e₀ = y - cn j · s` and `e₁ = s`, and folding with coin `r` gives the level-`j`
claim `e₀ + r (e₁ - e₀)`. No inversions are needed. A state is *doomed* if no
codeword of the word's list that is consistent with the combined answers
satisfies the claim.

`step_bound` bounds one fold of a doomed split state into a live one by four
events: two list codewords with equal half claims (pretender), a folded-list
codeword colliding with a fold of a list codeword (collision), the sumcheck
message agreeing with the true round polynomial at the coin, and the chain
event of `chain_bound`. `round_bound` sums `k` steps by induction.
-/

open Finset

namespace Beep

set_option linter.unusedSectionVars false

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n K m : ℕ}

/-- No list codeword consistent with the combined answers satisfies the claim. -/
def doom (D : Fin n → F) (K a : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Fin n → ι → F) (W : ι → Fin K → F) (v : F) (z : Fin m → F) (B : Fin m → ι → F)
    (y : Fin m → F) : Prop :=
  ∀ c ∈ lst D K a U, wOK B c z y → ip W c ≠ v

instance doom.decidable (D : Fin n → F) (K a : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Fin n → ι → F) (W : ι → Fin K → F) (v : F) (z : Fin m → F) (B : Fin m → ι → F)
    (y : Fin m → F) : Decidable (doom D K a U W v z B y) := by
  unfold doom; infer_instance

/-- List codewords consistent with the combined answers. -/
def consistentC (D : Fin n → F) (K a : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Fin n → ι → F) (B : Fin m → ι → F) (z : Fin m → F) (y : Fin m → F) :
    Finset (ι → Fin K → F) :=
  (lst D K a U).filter (fun c => wOK B c z y)

/-- Two codewords of the list have equal combined answers. -/
def pre (D : Fin n → F) (K a : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Fin n → ι → F) (B : Fin m → ι → F) (z : Fin m → F) : Prop :=
  ∃ c ∈ lst D K a U, ∃ c' ∈ lst D K a U, c ≠ c' ∧ van B (c - c') z

instance (D : Fin n → F) (K a : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Fin n → ι → F) (B : Fin m → ι → F) (z : Fin m → F) : Decidable (pre D K a U B z) := by
  unfold pre; infer_instance

lemma consistentC_card_le_one (D : Fin n → F) (K a : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Fin n → ι → F) (B : Fin m → ι → F) (z : Fin m → F) (y : Fin m → F)
    (hp : ¬ pre D K a U B z) : (consistentC D K a U B z y).card ≤ 1 := by
  refine card_le_one.mpr fun c hc c' hc' => ?_
  by_contra hne
  exact hp ⟨c, (mem_filter.mp hc).1, c', (mem_filter.mp hc').1, hne,
    van_sub (mem_filter.mp hc).2 (mem_filter.mp hc').2⟩

lemma card_pre_le {Z : Type*} [Fintype Z] (D : Fin n → F) (K a L : ℕ) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hL : ListBound D K a L ι) (U : Fin n → ι → F) (B : Z → Fin m → ι → F)
    (x : Z → Fin m → F) (V : ℕ)
    (hV : ∀ d : ι → Fin K → F, d ≠ 0 → (univ.filter (fun ζ => van (B ζ) d (x ζ))).card ≤ V) :
    (univ.filter (fun ζ => pre D K a U (B ζ) (x ζ))).card ≤ L * (L * V) := by
  refine (card_filter_exists_le _ _ ((lst D K a U).card * V) fun c _ =>
    card_filter_exists_le _ _ _ fun c' _ => ?_).trans ?_
  · by_cases h : c = c'
    · simp [h]
    · exact (card_filter_mono fun ζ hζ => hζ.2).trans (hV _ (sub_ne_zero.mpr h))
  · have := hL U
    gcongr

section Step

variable {k : ℕ}

/-- No list codeword consistent with the split answers satisfies the claim. -/
def doomS (D : Fin n → F) (K a : ℕ) (U : Fin n → Rows (k + 1) → F)
    (W : Rows (k + 1) → Fin K → F) (v : F) (z : Fin m → F) (B : Fin m → Rows k → F)
    (e : Fin m → Bool → F) : Prop :=
  ∀ c ∈ lst D K a U, sOK B c z e → ip W c ≠ v

instance (D : Fin n → F) (K a : ℕ) (U : Fin n → Rows (k + 1) → F)
    (W : Rows (k + 1) → Fin K → F) (v : F) (z : Fin m → F) (B : Fin m → Rows k → F)
    (e : Fin m → Bool → F) : Decidable (doomS D K a U W v z B e) := by
  unfold doomS; infer_instance

/-- The half claims from a combined claim `y`, split coin `β` and message `s`. -/
def splitE (y β s : Fin m → F) : Fin m → Bool → F :=
  fun t b => if b then s t else y t - β t * s t

lemma sOK_wOK {B' : Fin m → Rows (k + 1) → F} {B : Fin m → Rows k → F} {β : Fin m → F}
    (hB : ∀ t b i, B' t (Fin.cons b i) = (if b then β t else 1) * B t i)
    {c : Rows (k + 1) → Fin K → F} {z y s : Fin m → F} (h : sOK B c z (splitE y β s)) :
    wOK B' c z y := by
  intro t
  have h0 : ∑ i, B t i * evalC (c (Fin.cons false i)) (z t) = y t - β t * s t := h false t
  have h1 : ∑ i, B t i * evalC (c (Fin.cons true i)) (z t) = s t := h true t
  rw [sum_rows_succ]
  simp only [hB, Bool.false_eq_true, ite_false, ite_true, one_mul, mul_assoc, ← mul_sum, h0, h1]
  ring

lemma doom_split {B' : Fin m → Rows (k + 1) → F} {B : Fin m → Rows k → F} {β : Fin m → F}
    (hB : ∀ t b i, B' t (Fin.cons b i) = (if b then β t else 1) * B t i)
    {D : Fin n → F} {a : ℕ} {U : Fin n → Rows (k + 1) → F} {W : Rows (k + 1) → Fin K → F}
    {v : F} {z y : Fin m → F} (s : Fin m → F) (hd : doom D K a U W v z B' y) :
    doomS D K a U W v z B (splitE y β s) :=
  fun c hc hs => hd c hc (sOK_wOK hB hs)

/-- One sumcheck fold turns a doomed split state into a live one. -/
def stepBad (D : Fin n → F) (K a : ℕ) (U : Fin n → Rows (k + 1) → F)
    (W : Rows (k + 1) → Fin K → F) (v : F) (z : Fin m → F) (B : Fin m → Rows k → F)
    (e : Fin m → Bool → F) (s : Fin 3 → F) (r : F) : Prop :=
  doomS D K a U W v z B e ∧ evalC s 0 + evalC s 1 = v ∧
    ¬ doom D K a (foldW r U) (fold r W) (evalC s r) z B (foldE r e)

instance (D : Fin n → F) (K a : ℕ) (U : Fin n → Rows (k + 1) → F)
    (W : Rows (k + 1) → Fin K → F) (v : F) (z : Fin m → F) (B : Fin m → Rows k → F)
    (e : Fin m → Bool → F) (s : Fin 3 → F) (r : F) :
    Decidable (stepBad D K a U W v z B e s r) := by
  unfold stepBad; infer_instance

/-- Two codewords of the list have equal half claims. -/
def preS (D : Fin n → F) (K a : ℕ) (U : Fin n → Rows (k + 1) → F) (B : Fin m → Rows k → F)
    (z : Fin m → F) : Prop :=
  ∃ c ∈ lst D K a U, ∃ c' ∈ lst D K a U, c ≠ c' ∧ ∀ b, van B (half b c - half b c') z

instance (D : Fin n → F) (K a : ℕ) (U : Fin n → Rows (k + 1) → F) (B : Fin m → Rows k → F)
    (z : Fin m → F) : Decidable (preS D K a U B z) := by
  unfold preS; infer_instance

lemma card_preS_le {Z : Type*} [Fintype Z] (D : Fin n → F) (K a L : ℕ)
    (hL : ListBound D K a L (Rows (k + 1))) (U : Fin n → Rows (k + 1) → F)
    (B : Z → Fin m → Rows k → F) (x : Z → Fin m → F) (V : ℕ)
    (hV : ∀ d : Rows k → Fin K → F, d ≠ 0 →
      (univ.filter (fun ζ => van (B ζ) d (x ζ))).card ≤ V) :
    (univ.filter (fun ζ => preS D K a U (B ζ) (x ζ))).card ≤ L * (L * V) := by
  refine (card_filter_exists_le _ _ ((lst D K a U).card * V) fun c _ =>
    card_filter_exists_le _ _ _ fun c' _ => ?_).trans ?_
  · by_cases h : c = c'
    · simp [h]
    · have : ∃ b, half b c ≠ half b c' := by
        by_contra hc
        push Not at hc
        apply h
        funext j
        rw [← Fin.cons_self_tail j]
        exact congrFun (hc (j 0)) (Fin.tail j)
      obtain ⟨b, hb⟩ := this
      exact (card_filter_mono fun ζ hζ => hζ.2 b).trans (hV _ (sub_ne_zero.mpr hb))
  · have := hL U
    gcongr

/-- A folded-list codeword collides with the fold of a list codeword. -/
def col (D : Fin n → F) (K a : ℕ) (U : Fin n → Rows (k + 1) → F) (B : Fin m → Rows k → F)
    (z : Fin m → F) (r : F) : Prop :=
  ∃ c ∈ lst D K a U, ∃ g ∈ lst D K a (foldW r U), g ≠ fold r c ∧ van B (g - fold r c) z

instance (D : Fin n → F) (K a : ℕ) (U : Fin n → Rows (k + 1) → F) (B : Fin m → Rows k → F)
    (z : Fin m → F) (r : F) : Decidable (col D K a U B z r) := by
  unfold col; infer_instance

lemma card_col_le {Z : Type*} [Fintype Z] (D : Fin n → F) (K a L : ℕ)
    (hL1 : ListBound D K a L (Rows (k + 1))) (hL0 : ListBound D K a L (Rows k))
    (U : Fin n → Rows (k + 1) → F) (B : Z → Fin m → Rows k → F) (x : Z → Fin m → F) (V : ℕ)
    (hV : ∀ d : Rows k → Fin K → F, d ≠ 0 →
      (univ.filter (fun ζ => van (B ζ) d (x ζ))).card ≤ V) (r : F) :
    (univ.filter (fun ζ => col D K a U (B ζ) (x ζ) r)).card ≤ L * (L * V) := by
  refine (card_filter_exists_le _ _ ((lst D K a (foldW r U)).card * V) fun c _ =>
    card_filter_exists_le _ _ _ fun g _ => ?_).trans ?_
  · by_cases h : g = fold r c
    · simp [h]
    · exact (card_filter_mono fun ζ hζ => hζ.2).trans (hV _ (sub_ne_zero.mpr h))
  · have h1 := hL1 U
    have h0 := hL0 (foldW r U)
    gcongr

/-- Per-step count in `step_bound`, for `|Z| = Zc` samples and pretender count `V`. -/
def stepCount (N L V Zc n a e : ℕ) : ℕ :=
  2 * (N * (L * (L * V))) + Zc * (2 + (n - a + 1) + e)

/-- **One fold step.** For each fixed history, the bad `(ζ, r)` pairs number at
most `2 |F| L² V + |Z| (2 + (n - a + 1) + e)`. -/
theorem step_bound {Z : Type} [Fintype Z] (D : Fin n → F) (K a L e V : ℕ)
    (hL1 : ListBound D K a L (Rows (k + 1))) (hL0 : ListBound D K a L (Rows k))
    (he : Fintype.card F ^ 3 * (L ^ 3 * V) ≤ e ^ 3 * Fintype.card Z)
    (U : Fin n → Rows (k + 1) → F) (B : Z → Fin m → Rows k → F) (x : Z → Fin m → F)
    (hV : ∀ d : Rows k → Fin K → F, d ≠ 0 →
      (univ.filter (fun ζ => van (B ζ) d (x ζ))).card ≤ V)
    (es : Z → Fin m → Bool → F) (W : Z → Rows (k + 1) → Fin K → F) (v : Z → F)
    (s : Z → Fin 3 → F) :
    (univ.filter (fun q : Z × F =>
      stepBad D K a U (W q.1) (v q.1) (x q.1) (B q.1) (es q.1) (s q.1) q.2)).card ≤
      stepCount (Fintype.card F) L V (Fintype.card Z) n a e := by
  classical
  set N := Fintype.card F
  set Zc := Fintype.card Z with hZc
  -- the four events
  let SC : Z × F → Prop := fun q => ¬ preS D K a U (B q.1) (x q.1) ∧
    ∃ c ∈ consistent D K a U (B q.1) (x q.1) (es q.1), tcoef (W q.1) c ≠ s q.1 ∧
      evalC (s q.1 - tcoef (W q.1) c) q.2 = 0
  let CH : Z × F → Prop := fun q =>
    consistent D K a U (B q.1) (x q.1) (es q.1) = ∅ ∧
      q.2 ∈ badCoins D K a U (B q.1) (x q.1) (es q.1)
  have hcover : ∀ q : Z × F,
      stepBad D K a U (W q.1) (v q.1) (x q.1) (B q.1) (es q.1) (s q.1) q.2 →
        (preS D K a U (B q.1) (x q.1) ∨ col D K a U (B q.1) (x q.1) q.2) ∨ (SC q ∨ CH q) := by
    rintro ⟨ζ, r⟩ ⟨hd, hchk, hlive⟩
    simp only [doom, not_forall, not_not, exists_prop] at hlive
    obtain ⟨g, hg, hgd, hgv⟩ := hlive
    by_cases hc : consistent D K a U (B ζ) (x ζ) (es ζ) = ∅
    · right; right
      refine ⟨hc, ?_⟩
      simp only [badCoins, mem_filter, mem_univ, true_and]
      exact ⟨g, hg, hgd⟩
    obtain ⟨c, hcmem⟩ := nonempty_iff_ne_empty.mpr hc
    have hcl : c ∈ lst D K a U := (mem_filter.mp hcmem).1
    have hcd : sOK (B ζ) c (x ζ) (es ζ) := (mem_filter.mp hcmem).2
    by_cases hgc : g = fold r c
    · by_cases hp : preS D K a U (B ζ) (x ζ)
      · left; left; exact hp
      · right; left
        refine ⟨hp, c, hcmem, ?_, ?_⟩
        · intro heq
          apply hd c hcl hcd
          rw [← tcoef_sum, heq]; exact hchk
        · rw [evalC_sub, evalC_tcoef, ← hgc, hgv, sub_self]
    · left; right
      exact ⟨c, hcl, g, hg, hgc, van_sub hgd (sOK_fold hcd)⟩
  -- counts
  have hpre : (univ.filter (fun q : Z × F => preS D K a U (B q.1) (x q.1))).card ≤
      N * (L * (L * V)) := by
    rw [card_filter_fst (fun ζ => preS D K a U (B ζ) (x ζ)), mul_comm]
    exact Nat.mul_le_mul_left _ (card_preS_le D K a L hL1 U B x V hV)
  have hcol : (univ.filter (fun q : Z × F => col D K a U (B q.1) (x q.1) q.2)).card ≤
      N * (L * (L * V)) :=
    card_filter_prod_le' _ _ fun r => card_col_le D K a L hL1 hL0 U B x V hV r
  have hsc : (univ.filter SC).card ≤ Zc * 2 := by
    refine card_filter_prod_le SC 2 fun ζ => ?_
    by_cases hp : preS D K a U (B ζ) (x ζ)
    · simp [SC, hp]
    have hone : (consistent D K a U (B ζ) (x ζ) (es ζ)).card ≤ 1 := by
      refine card_le_one.mpr fun c hc c' hc' => ?_
      by_contra hne
      exact hp ⟨c, (mem_filter.mp hc).1, c', (mem_filter.mp hc').1, hne,
        fun b => van_sub ((mem_filter.mp hc).2 b) ((mem_filter.mp hc').2 b)⟩
    have h := card_filter_exists_le (consistent D K a U (B ζ) (x ζ) (es ζ))
      (fun c r => tcoef (W ζ) c ≠ s ζ ∧ evalC (s ζ - tcoef (W ζ) c) r = 0) 2 fun c _ => by
        by_cases h0 : tcoef (W ζ) c = s ζ
        · simp [h0]
        · have := card_roots_le (K := 3) univ (sub_ne_zero.mpr (Ne.symm h0))
          refine (card_filter_mono fun r hr => ?_).trans this
          simpa using hr.2
    refine (card_filter_mono fun r hr => ?_).trans (h.trans (by nlinarith))
    exact hr.2
  have hch : (univ.filter CH).card ≤ Zc * (n - a + 1) + Zc * e := by
    obtain ⟨X, hX3, hsum⟩ := chain_bound D K a L hL0 U B x es V hV
    rw [← hZc] at hX3 hsum
    have hX : X ≤ Zc * e := by
      have : X ^ 3 ≤ (Zc * e) ^ 3 := by
        calc X ^ 3 ≤ Zc ^ 2 * (N ^ 3 * (L ^ 3 * V)) := hX3
          _ ≤ Zc ^ 2 * (e ^ 3 * Zc) := Nat.mul_le_mul_left _ he
          _ = (Zc * e) ^ 3 := by ring
      exact (Nat.pow_le_pow_iff_left (by norm_num)).mp this
    rw [card_filter_prod]
    refine le_trans (le_of_eq ?_) (hsum.trans (by omega))
    refine sum_congr rfl fun ζ _ => ?_
    by_cases h : consistent D K a U (B ζ) (x ζ) (es ζ) = ∅
    · simp only [CH, h, true_and, if_true]
      congr 1
      ext r; simp
    · simp [CH, h]
  calc (univ.filter (fun q : Z × F =>
        stepBad D K a U (W q.1) (v q.1) (x q.1) (B q.1) (es q.1) (s q.1) q.2)).card
      ≤ (univ.filter (fun q : Z × F =>
          (preS D K a U (B q.1) (x q.1) ∨ col D K a U (B q.1) (x q.1) q.2) ∨
            (SC q ∨ CH q))).card :=
        card_filter_mono hcover
    _ ≤ ((univ.filter (fun q : Z × F => preS D K a U (B q.1) (x q.1))).card +
          (univ.filter (fun q : Z × F => col D K a U (B q.1) (x q.1) q.2)).card) +
        ((univ.filter SC).card + (univ.filter CH).card) := by
        refine (card_filter_or_le _ _).trans (add_le_add ?_ ?_)
        · exact card_filter_or_le _ _
        · exact card_filter_or_le _ _
    _ ≤ (N * (L * (L * V)) + N * (L * (L * V))) +
        (Zc * 2 + (Zc * (n - a + 1) + Zc * e)) := by gcongr
    _ = stepCount N L V Zc n a e := by unfold stepCount; ring

end Step

section Run

/-- Messages of one fold: the sumcheck polynomial and the split values. -/
abbrev Msg (F : Type) (m : ℕ) := (Fin 3 → F) × (Fin m → F)

/-- Whether every sumcheck check of a round passes. -/
def runOk (D : Fin n → F) : (k : ℕ) → (W : Rows k → Fin K → F) → (v : F) →
    (ms : Fin k → Fin 3 → F) → (ρ : Fin k → F) → Prop
  | 0, _, _, _, _ => True
  | k + 1, W, v, ms, ρ => evalC (ms 0) 0 + evalC (ms 0) 1 = v ∧
      runOk D k (fold (ρ 0) W) (evalC (ms 0) (ρ 0)) (Fin.tail ms) (Fin.tail ρ)

instance runOk.decidable (D : Fin n → F) :
    (k : ℕ) → (W : Rows k → Fin K → F) → (v : F) → (ms : Fin k → Fin 3 → F) →
      (ρ : Fin k → F) → Decidable (runOk D k W v ms ρ)
  | 0, _, _, _, _ => isTrue trivial
  | k + 1, W, v, ms, ρ => by
      unfold runOk
      have := runOk.decidable D k (fold (ρ 0) W) (evalC (ms 0) (ρ 0)) (Fin.tail ms) (Fin.tail ρ)
      infer_instance

/-- The final claim value of a round. -/
def runV : (k : ℕ) → (W : Rows k → Fin K → F) → (v : F) → (ms : Fin k → Fin 3 → F) →
    (ρ : Fin k → F) → F
  | 0, _, v, _, _ => v
  | k + 1, W, _, ms, ρ => runV k (fold (ρ 0) W) (evalC (ms 0) (ρ 0)) (Fin.tail ms) (Fin.tail ρ)

/-- The final combined answers of a round: split with coin `cn j` at level
`j + 1`, then fold. -/
def runY (cn : ℕ → Fin m → F) : (k : ℕ) → (y : Fin m → F) → (ss : Fin k → Fin m → F) →
    (ρ : Fin k → F) → Fin m → F
  | 0, y, _, _ => y
  | k + 1, y, ss, ρ => runY cn k (foldE (ρ 0) (splitE y (cn k) (ss 0))) (Fin.tail ss) (Fin.tail ρ)

/-- Fold all rows of a row-indexed object. -/
def foldAll {β : Type*} [AddCommGroup β] [Module F β] :
    (k : ℕ) → (ρ : Fin k → F) → (Rows k → β) → (Rows 0 → β)
  | 0, _, f => f
  | k + 1, ρ, f => foldAll k (Fin.tail ρ) (fold (ρ 0) f)

/-- Fold all rows of a word. -/
def foldAllW : (k : ℕ) → (ρ : Fin k → F) → (Fin n → Rows k → F) → (Fin n → Rows 0 → F)
  | 0, _, U => U
  | k + 1, ρ, U => foldAllW k (Fin.tail ρ) (foldW (ρ 0) U)

/-- A round turns a doomed state into a live one. -/
def roundBad (D : Fin n → F) (K a : ℕ) (k : ℕ) (U : Fin n → Rows k → F)
    (W : Rows k → Fin K → F) (v : F) (z : Fin m → F) (Bw : (j : ℕ) → Fin m → Rows j → F)
    (cn : ℕ → Fin m → F) (y : Fin m → F) (ms : Fin k → Msg F m) (ρ : Fin k → F) : Prop :=
  doom D K a U W v z (Bw k) y ∧ runOk D k W v (fun j => (ms j).1) ρ ∧
    ¬ doom D K a (foldAllW k ρ U) (foldAll k ρ W) (runV k W v (fun j => (ms j).1) ρ) z (Bw 0)
      (runY cn k y (fun j => (ms j).2) ρ)

instance (D : Fin n → F) (K a : ℕ) (k : ℕ) (U : Fin n → Rows k → F)
    (W : Rows k → Fin K → F) (v : F) (z : Fin m → F) (Bw : (j : ℕ) → Fin m → Rows j → F)
    (cn : ℕ → Fin m → F) (y : Fin m → F) (ms : Fin k → Msg F m) (ρ : Fin k → F) :
    Decidable (roundBad D K a k U W v z Bw cn y ms ρ) := by
  unfold roundBad; infer_instance

/-- Messages that only depend on earlier coins. -/
def Causal {k : ℕ} {β : Type*} (ms : (Fin k → F) → Fin k → β) : Prop :=
  ∀ ρ ρ' j, (∀ i : Fin k, i < j → ρ i = ρ' i) → ms ρ j = ms ρ' j

/-- **One round.** Over histories `θ`, samples `ζ` and coins `ρ`, the bad
outcomes satisfy `|F| · #bad ≤ |Θ| · k · stepCount · |F|^k`. -/
theorem round_bound {Z : Type} [Fintype Z] (D : Fin n → F) (K a L e V : ℕ) (k : ℕ)
    (hL : ∀ j ≤ k, ListBound D K a L (Rows j))
    (he : Fintype.card F ^ 3 * (L ^ 3 * V) ≤ e ^ 3 * Fintype.card Z)
    (x : Z → Fin m → F) (Bw : (j : ℕ) → Z → Fin m → Rows j → F) (cn : ℕ → Z → Fin m → F)
    (hB : ∀ j ζ t b i, Bw (j + 1) ζ t (Fin.cons b i) = (if b then cn j ζ t else 1) * Bw j ζ t i)
    (hV : ∀ j < k, ∀ d : Rows j → Fin K → F, d ≠ 0 →
      (univ.filter (fun ζ => van (Bw j ζ) d (x ζ))).card ≤ V)
    {Θ : Type} [Fintype Θ]
    (U : Θ → Fin n → Rows k → F) (y : Θ → Z → Fin m → F)
    (W : Θ → Z → Rows k → Fin K → F) (v : Θ → Z → F)
    (ms : Θ → Z → (Fin k → F) → Fin k → Msg F m)
    (hms : ∀ θ ζ, Causal (ms θ ζ)) :
    Fintype.card F * (univ.filter (fun ω : Θ × Z × (Fin k → F) =>
      roundBad D K a k (U ω.1) (W ω.1 ω.2.1) (v ω.1 ω.2.1) (x ω.2.1) (fun j => Bw j ω.2.1)
        (fun j => cn j ω.2.1) (y ω.1 ω.2.1) (ms ω.1 ω.2.1 ω.2.2) ω.2.2)).card ≤
      Fintype.card Θ * (k * (stepCount (Fintype.card F) L V (Fintype.card Z) n a e *
        Fintype.card F ^ k)) := by
  induction k generalizing Θ with
  | zero =>
    simp only [Nat.zero_mul, Nat.mul_zero]
    refine le_of_eq ?_
    simp only [mul_eq_zero, card_eq_zero]
    right
    ext ω
    simp [roundBad, runOk, foldAllW, foldAll, runV, runY]
  | succ k ih =>
    classical
    set N := Fintype.card F
    set S := stepCount N L V (Fintype.card Z) n a e
    -- first message is independent of the coins
    let m0 : Θ → Z → Msg F m := fun θ ζ => ms θ ζ 0 0
    have hm0 : ∀ θ ζ ρ, ms θ ζ ρ 0 = m0 θ ζ := fun θ ζ ρ =>
      hms θ ζ ρ 0 0 fun i hi => absurd hi (Fin.not_lt_zero i)
    -- the split answers of the first step
    let es : Θ → Z → Fin m → Bool → F := fun θ ζ => splitE (y θ ζ) (cn k ζ) (m0 θ ζ).2
    -- the sub-round after the first fold
    let U' : Θ × F → Fin n → Rows k → F := fun p => foldW p.2 (U p.1)
    let y' : Θ × F → Z → Fin m → F := fun p ζ => foldE p.2 (es p.1 ζ)
    let W' : Θ × F → Z → Rows k → Fin K → F := fun p ζ => fold p.2 (W p.1 ζ)
    let v' : Θ × F → Z → F := fun p ζ => evalC (m0 p.1 ζ).1 p.2
    let ms' : Θ × F → Z → (Fin k → F) → Fin k → Msg F m :=
      fun p ζ ρ j => ms p.1 ζ (Fin.cons p.2 ρ) j.succ
    have hms' : ∀ p ζ, Causal (ms' p ζ) := by
      intro p ζ ρ ρ' j h
      refine hms p.1 ζ _ _ _ fun i hi => ?_
      cases i using Fin.cases with
      | zero => rfl
      | succ i' =>
        simp only [Fin.cons_succ]
        exact h i' (Fin.succ_lt_succ_iff.mp hi)
    have hsub := ih (fun j hj => hL j (by omega)) (fun j hj => hV j (by omega)) U' y' W' v' ms'
      hms'
    -- cover the bad set
    let E1 : Θ × Z × (Fin (k + 1) → F) → Prop := fun ω =>
      stepBad D K a (U ω.1) (W ω.1 ω.2.1) (v ω.1 ω.2.1) (x ω.2.1) (Bw k ω.2.1) (es ω.1 ω.2.1)
        (m0 ω.1 ω.2.1).1 (ω.2.2 0)
    let E2 : Θ × Z × (Fin (k + 1) → F) → Prop := fun ω =>
      roundBad D K a k (U' (ω.1, ω.2.2 0)) (W' (ω.1, ω.2.2 0) ω.2.1)
        (v' (ω.1, ω.2.2 0) ω.2.1) (x ω.2.1) (fun j => Bw j ω.2.1) (fun j => cn j ω.2.1)
        (y' (ω.1, ω.2.2 0) ω.2.1) (ms' (ω.1, ω.2.2 0) ω.2.1 (Fin.tail ω.2.2)) (Fin.tail ω.2.2)
    have htail : ∀ θ ζ ρ, Fin.tail (ms θ ζ ρ) = ms' (θ, ρ 0) ζ (Fin.tail ρ) := by
      intro θ ζ ρ
      funext j
      simp only [Fin.tail, ms', Fin.cons_self_tail]
    have hcover : ∀ ω : Θ × Z × (Fin (k + 1) → F),
        roundBad D K a (k + 1) (U ω.1) (W ω.1 ω.2.1) (v ω.1 ω.2.1) (x ω.2.1)
          (fun j => Bw j ω.2.1) (fun j => cn j ω.2.1) (y ω.1 ω.2.1) (ms ω.1 ω.2.1 ω.2.2)
          ω.2.2 → E1 ω ∨ E2 ω := by
      rintro ⟨θ, ζ, ρ⟩ ⟨hd, hok, hlive⟩
      simp only [runOk, hm0] at hok
      obtain ⟨hchk, hrest⟩ := hok
      by_cases hd1 : doom D K a (foldW (ρ 0) (U θ)) (fold (ρ 0) (W θ ζ))
          (evalC (m0 θ ζ).1 (ρ 0)) (x ζ) (Bw k ζ) (foldE (ρ 0) (es θ ζ))
      · right
        refine ⟨hd1, ?_, ?_⟩
        · have : (fun j => (Fin.tail (ms θ ζ ρ) j).1) = fun j => (ms' (θ, ρ 0) ζ (Fin.tail ρ) j).1 := by
            rw [htail]
          rw [← this]; exact hrest
        · simp only [foldAllW, foldAll, runV, runY, hm0] at hlive
          rw [← htail]; exact hlive
      · left
        exact ⟨doom_split (hB k ζ) (m0 θ ζ).2 hd, hchk, hd1⟩
    -- count E1
    have hE1 : (univ.filter E1).card ≤ Fintype.card Θ * (S * N ^ k) := by
      let eq1 : Θ × (Z × F) × (Fin k → F) ≃ Θ × Z × (Fin (k + 1) → F) :=
        { toFun := fun p => (p.1, p.2.1.1, Fin.cons p.2.1.2 p.2.2)
          invFun := fun ω => (ω.1, (ω.2.1, ω.2.2 0), Fin.tail ω.2.2)
          left_inv := fun p => by simp
          right_inv := fun ω => by simp }
      rw [← card_filter_equiv eq1]
      refine card_filter_prod_le _ _ fun θ => ?_
      have h := step_bound D K a L e V (hL (k + 1) le_rfl) (hL k (by omega)) he (U θ)
        (Bw k) x (hV k (by omega)) (es θ) (W θ) (v θ) (fun ζ => (m0 θ ζ).1)
      have : (univ.filter (fun q : (Z × F) × (Fin k → F) => E1 (eq1 (θ, q)))).card =
          (univ.filter (fun q : Z × F =>
            stepBad D K a (U θ) (W θ q.1) (v θ q.1) (x q.1) (Bw k q.1) (es θ q.1)
              (m0 θ q.1).1 q.2)).card * N ^ k := by
        have hfst := card_filter_fst (β := Fin k → F) (fun q : Z × F =>
          stepBad D K a (U θ) (W θ q.1) (v θ q.1) (x q.1) (Bw k q.1) (es θ q.1)
            (m0 θ q.1).1 q.2)
        rw [Fintype.card_pi, prod_const, card_univ, Fintype.card_fin] at hfst
        rw [← hfst]
        congr 1
      rw [this]
      exact Nat.mul_le_mul_right _ h
    -- count E2 through the sub-round
    have hE2 : N * (univ.filter E2).card ≤
        Fintype.card (Θ × F) * (k * (S * N ^ k)) := by
      let eq2 : (Θ × F) × Z × (Fin k → F) ≃ Θ × Z × (Fin (k + 1) → F) :=
        { toFun := fun p => (p.1.1, p.2.1, Fin.cons p.1.2 p.2.2)
          invFun := fun ω => ((ω.1, ω.2.2 0), ω.2.1, Fin.tail ω.2.2)
          left_inv := fun p => by simp
          right_inv := fun ω => by simp }
      rw [← card_filter_equiv eq2]
      refine le_trans (le_of_eq ?_) hsub
      congr 2
    calc N * (univ.filter (fun ω : Θ × Z × (Fin (k + 1) → F) =>
          roundBad D K a (k + 1) (U ω.1) (W ω.1 ω.2.1) (v ω.1 ω.2.1) (x ω.2.1)
            (fun j => Bw j ω.2.1) (fun j => cn j ω.2.1) (y ω.1 ω.2.1) (ms ω.1 ω.2.1 ω.2.2)
            ω.2.2)).card
        ≤ N * ((univ.filter E1).card + (univ.filter E2).card) :=
          Nat.mul_le_mul_left _ ((card_filter_mono hcover).trans (card_filter_or_le _ _))
      _ = N * (univ.filter E1).card + N * (univ.filter E2).card := by ring
      _ ≤ N * (Fintype.card Θ * (S * N ^ k)) + Fintype.card (Θ × F) * (k * (S * N ^ k)) :=
          add_le_add (Nat.mul_le_mul_left _ hE1) hE2
      _ = Fintype.card Θ * ((k + 1) * (S * N ^ (k + 1))) := by
          rw [Fintype.card_prod]; ring

end Run

end Beep
