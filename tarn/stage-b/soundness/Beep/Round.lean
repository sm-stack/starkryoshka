import Beep.Fold

/-!
# One BEEP round: out-of-domain samples, then `k` sumcheck folds

The verifier samples `z : Fin m → F`; the prover answers every row at every
point (`y`). The round then runs `k` sumcheck steps, each folding one row bit
with a fresh coin. A state is *doomed* if no codeword of the word's list that
is consistent with the answers satisfies the claim.

`step_bound` bounds one fold of a doomed state into a live one by four events:
two codewords of the list colliding at `z` (pretender), a folded-list codeword
colliding with a fold of a list codeword (collision), the sumcheck message
agreeing with the true round polynomial at the coin, and the chain event of
`chain_bound`. `round_bound` sums `k` steps by induction.
-/

open Finset

namespace Beep

set_option linter.unusedSectionVars false

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n K m : ℕ}

/-- No consistent list codeword satisfies the claim. -/
def doom (D : Fin n → F) (K a : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Fin n → ι → F) (W : ι → Fin K → F) (v : F) (z : Fin m → F) (y : Fin m → ι → F) :
    Prop :=
  ∀ c ∈ lst D K a U, deepOK c z y → ip W c ≠ v

instance doom.decidable (D : Fin n → F) (K a : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Fin n → ι → F) (W : ι → Fin K → F) (v : F) (z : Fin m → F) (y : Fin m → ι → F) :
    Decidable (doom D K a U W v z y) := by
  unfold doom; infer_instance

section Step

variable {k : ℕ}

/-- One sumcheck fold turns a doomed state into a live one. -/
def stepBad (D : Fin n → F) (K a : ℕ) (U : Fin n → Rows (k + 1) → F)
    (W : Rows (k + 1) → Fin K → F) (v : F) (z : Fin m → F) (y : Fin m → Rows (k + 1) → F)
    (s : Fin 3 → F) (r : F) : Prop :=
  doom D K a U W v z y ∧ evalC s 0 + evalC s 1 = v ∧
    ¬ doom D K a (foldW r U) (fold r W) (evalC s r) z (foldY r y)

instance (D : Fin n → F) (K a : ℕ) (U : Fin n → Rows (k + 1) → F)
    (W : Rows (k + 1) → Fin K → F) (v : F) (z : Fin m → F) (y : Fin m → Rows (k + 1) → F)
    (s : Fin 3 → F) (r : F) : Decidable (stepBad D K a U W v z y s r) := by
  unfold stepBad; infer_instance

/-- Two codewords of the list collide at `z`. -/
def pre (D : Fin n → F) (K a : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Fin n → ι → F) (z : Fin m → F) : Prop :=
  ∃ c ∈ lst D K a U, ∃ c' ∈ lst D K a U, c ≠ c' ∧
    ∀ t i, evalC (c i) (z t) = evalC (c' i) (z t)

instance (D : Fin n → F) (K a : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Fin n → ι → F) (z : Fin m → F) : Decidable (pre D K a U z) := by
  unfold pre; infer_instance

lemma card_pre_le (D : Fin n → F) (K a L : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hL : ListBound D K a L ι) (U : Fin n → ι → F) :
    (univ.filter (fun z : Fin m → F => pre D K a U z)).card ≤ L * (L * (K - 1) ^ m) := by
  refine (card_filter_exists_le _ _ ((lst D K a U).card * (K - 1) ^ m) fun c _ =>
    card_filter_exists_le _ _ _ fun c' _ => ?_).trans ?_
  · by_cases h : c = c'
    · simp [h]
    · exact (card_filter_mono fun z hz => hz.2).trans (card_collide_le c c' h)
  · have := hL U
    gcongr

/-- A folded-list codeword collides with the fold of a list codeword. -/
def col (D : Fin n → F) (K a : ℕ) (U : Fin n → Rows (k + 1) → F) (z : Fin m → F) (r : F) :
    Prop :=
  ∃ c ∈ lst D K a U, ∃ g ∈ lst D K a (foldW r U), g ≠ fold r c ∧
    ∀ t i, evalC (g i) (z t) = evalC (fold r c i) (z t)

instance (D : Fin n → F) (K a : ℕ) (U : Fin n → Rows (k + 1) → F) (z : Fin m → F) (r : F) :
    Decidable (col D K a U z r) := by
  unfold col; infer_instance

lemma card_col_le (D : Fin n → F) (K a L : ℕ) (hL1 : ListBound D K a L (Rows (k + 1)))
    (hL0 : ListBound D K a L (Rows k)) (U : Fin n → Rows (k + 1) → F) (r : F) :
    (univ.filter (fun z : Fin m → F => col D K a U z r)).card ≤ L * (L * (K - 1) ^ m) := by
  refine (card_filter_exists_le _ _ ((lst D K a (foldW r U)).card * (K - 1) ^ m) fun c _ =>
    card_filter_exists_le _ _ _ fun g _ => ?_).trans ?_
  · by_cases h : g = fold r c
    · simp [h]
    · exact (card_filter_mono fun z hz => hz.2).trans (card_collide_le g (fold r c) h)
  · have h1 := hL1 U
    have h0 := hL0 (foldW r U)
    gcongr

/-- **One fold step.** For each fixed history `θ`, the bad `(z, r)` pairs number
at most `2 |F| L² (K-1)^m + |F|^m (2 + (n - a + 1) + e)`. -/
theorem step_bound (D : Fin n → F) (K a L e : ℕ) (hL1 : ListBound D K a L (Rows (k + 1)))
    (hL0 : ListBound D K a L (Rows k))
    (he : Fintype.card F ^ 3 * (L ^ 3 * (K - 1) ^ m) ≤ e ^ 3 * Fintype.card F ^ m)
    (U : Fin n → Rows (k + 1) → F) (y : (Fin m → F) → Fin m → Rows (k + 1) → F)
    (W : (Fin m → F) → Rows (k + 1) → Fin K → F) (v : (Fin m → F) → F)
    (s : (Fin m → F) → Fin 3 → F) :
    (univ.filter (fun q : (Fin m → F) × F =>
      stepBad D K a U (W q.1) (v q.1) q.1 (y q.1) (s q.1) q.2)).card ≤
      2 * (Fintype.card F * (L * (L * (K - 1) ^ m))) +
        Fintype.card F ^ m * (2 + (n - a + 1) + e) := by
  classical
  set N := Fintype.card F
  -- the four events
  let SC : (Fin m → F) × F → Prop := fun q => ¬ pre D K a U q.1 ∧
    ∃ c ∈ consistent D K a U q.1 (y q.1), tcoef (W q.1) c ≠ s q.1 ∧
      evalC (s q.1 - tcoef (W q.1) c) q.2 = 0
  let CH : (Fin m → F) × F → Prop := fun q =>
    consistent D K a U q.1 (y q.1) = ∅ ∧ q.2 ∈ badCoins D K a U q.1 (y q.1)
  have hcover : ∀ q : (Fin m → F) × F,
      stepBad D K a U (W q.1) (v q.1) q.1 (y q.1) (s q.1) q.2 →
        (pre D K a U q.1 ∨ col D K a U q.1 q.2) ∨ (SC q ∨ CH q) := by
    rintro ⟨z, r⟩ ⟨hd, hchk, hlive⟩
    simp only [doom, not_forall, not_not, exists_prop] at hlive
    obtain ⟨g, hg, hgd, hgv⟩ := hlive
    by_cases hc : consistent D K a U z (y z) = ∅
    · right; right
      refine ⟨hc, ?_⟩
      simp only [badCoins, mem_filter, mem_univ, true_and]
      exact ⟨g, hg, hgd⟩
    obtain ⟨c, hcmem⟩ := nonempty_iff_ne_empty.mpr hc
    have hcl : c ∈ lst D K a U := (mem_filter.mp hcmem).1
    have hcd : deepOK c z (y z) := (mem_filter.mp hcmem).2
    by_cases hgc : g = fold r c
    · by_cases hp : pre D K a U z
      · left; left; exact hp
      · right; left
        refine ⟨hp, c, hcmem, ?_, ?_⟩
        · intro heq
          apply hd c hcl hcd
          rw [← tcoef_sum, heq]; exact hchk
        · rw [evalC_sub, evalC_tcoef, ← hgc, hgv, sub_self]
    · left; right
      refine ⟨c, hcl, g, hg, hgc, fun t i => ?_⟩
      rw [hgd t i, deepOK_fold (r := r) hcd t i]
  -- counts
  have hpre : (univ.filter (fun q : (Fin m → F) × F => pre D K a U q.1)).card ≤
      N * (L * (L * (K - 1) ^ m)) := by
    rw [card_filter_fst, mul_comm]
    exact Nat.mul_le_mul_left _ (card_pre_le D K a L hL1 U)
  have hcol : (univ.filter (fun q : (Fin m → F) × F => col D K a U q.1 q.2)).card ≤
      N * (L * (L * (K - 1) ^ m)) :=
    card_filter_prod_le' _ _ fun r => card_col_le D K a L hL1 hL0 U r
  have hsc : (univ.filter SC).card ≤ N ^ m * 2 := by
    have := card_filter_prod_le (α := Fin m → F) (β := F) SC 2 fun z => ?_
    · simpa [Fintype.card_pi, N] using this
    by_cases hp : pre D K a U z
    · simp [SC, hp]
    have hone : (consistent D K a U z (y z)).card ≤ 1 := by
      refine card_le_one.mpr fun c hc c' hc' => ?_
      by_contra hne
      apply hp
      refine ⟨c, (mem_filter.mp hc).1, c', (mem_filter.mp hc').1, hne, fun t i => ?_⟩
      rw [(mem_filter.mp hc).2 t i, (mem_filter.mp hc').2 t i]
    have h := card_filter_exists_le (consistent D K a U z (y z))
      (fun c r => tcoef (W z) c ≠ s z ∧ evalC (s z - tcoef (W z) c) r = 0) 2 fun c _ => by
        by_cases h0 : tcoef (W z) c = s z
        · simp [h0]
        · have := card_roots_le (K := 3) univ (sub_ne_zero.mpr (Ne.symm h0))
          refine (card_filter_mono fun r hr => ?_).trans this
          simpa using hr.2
    refine (card_filter_mono fun r hr => ?_).trans (h.trans (by nlinarith))
    exact hr.2
  have hch : (univ.filter CH).card ≤ N ^ m * (n - a + 1) + N ^ m * e := by
    obtain ⟨X, hX3, hsum0⟩ := chain_bound (m := m) D K a L hL0 U y
    have hsum : (∑ z : Fin m → F, (if consistent D K a U z (y z) = ∅ then
        (badCoins D K a U z (y z)).card else 0)) ≤ N ^ m * (n - a + 1) + X := hsum0
    have hX : X ≤ N ^ m * e := by
      have : X ^ 3 ≤ (N ^ m * e) ^ 3 := by
        calc X ^ 3 ≤ (N ^ m) ^ 2 * (N ^ 3 * (L ^ 3 * (K - 1) ^ m)) := hX3
          _ ≤ (N ^ m) ^ 2 * (e ^ 3 * N ^ m) := Nat.mul_le_mul_left _ he
          _ = (N ^ m * e) ^ 3 := by ring
      exact (Nat.pow_le_pow_iff_left (by norm_num)).mp this
    rw [card_filter_prod]
    refine le_trans (le_of_eq ?_) (hsum.trans (by omega))
    refine sum_congr rfl fun z _ => ?_
    by_cases h : consistent D K a U z (y z) = ∅
    · simp only [CH, h, true_and, if_true]
      congr 1
      ext r; simp
    · simp [CH, h]
  calc (univ.filter (fun q : (Fin m → F) × F =>
        stepBad D K a U (W q.1) (v q.1) q.1 (y q.1) (s q.1) q.2)).card
      ≤ (univ.filter (fun q : (Fin m → F) × F =>
          (pre D K a U q.1 ∨ col D K a U q.1 q.2) ∨ (SC q ∨ CH q))).card :=
        card_filter_mono hcover
    _ ≤ ((univ.filter (fun q : (Fin m → F) × F => pre D K a U q.1)).card +
          (univ.filter (fun q : (Fin m → F) × F => col D K a U q.1 q.2)).card) +
        ((univ.filter SC).card + (univ.filter CH).card) := by
        refine (card_filter_or_le _ _).trans (add_le_add ?_ ?_)
        · exact card_filter_or_le _ _
        · exact card_filter_or_le _ _
    _ ≤ (N * (L * (L * (K - 1) ^ m)) + N * (L * (L * (K - 1) ^ m))) +
        (N ^ m * 2 + (N ^ m * (n - a + 1) + N ^ m * e)) := by gcongr
    _ = 2 * (N * (L * (L * (K - 1) ^ m))) + N ^ m * (2 + (n - a + 1) + e) := by ring

end Step

section Run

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

/-- Fold all rows of a row-indexed object. -/
def foldAll {β : Type*} [AddCommGroup β] [Module F β] :
    (k : ℕ) → (ρ : Fin k → F) → (Rows k → β) → (Rows 0 → β)
  | 0, _, f => f
  | k + 1, ρ, f => foldAll k (Fin.tail ρ) (fold (ρ 0) f)

/-- Fold all rows of a word. -/
def foldAllW : (k : ℕ) → (ρ : Fin k → F) → (Fin n → Rows k → F) → (Fin n → Rows 0 → F)
  | 0, _, U => U
  | k + 1, ρ, U => foldAllW k (Fin.tail ρ) (foldW (ρ 0) U)

/-- Fold all rows of out-of-domain answers. -/
def foldAllY : (k : ℕ) → (ρ : Fin k → F) → (Fin m → Rows k → F) → (Fin m → Rows 0 → F)
  | 0, _, y => y
  | k + 1, ρ, y => foldAllY k (Fin.tail ρ) (foldY (ρ 0) y)

/-- A round turns a doomed state into a live one. -/
def roundBad (D : Fin n → F) (K a : ℕ) (k : ℕ) (U : Fin n → Rows k → F)
    (W : Rows k → Fin K → F) (v : F) (z : Fin m → F) (y : Fin m → Rows k → F)
    (ms : Fin k → Fin 3 → F) (ρ : Fin k → F) : Prop :=
  doom D K a U W v z y ∧ runOk D k W v ms ρ ∧
    ¬ doom D K a (foldAllW k ρ U) (foldAll k ρ W) (runV k W v ms ρ) z (foldAllY k ρ y)

instance (D : Fin n → F) (K a : ℕ) (k : ℕ) (U : Fin n → Rows k → F)
    (W : Rows k → Fin K → F) (v : F) (z : Fin m → F) (y : Fin m → Rows k → F)
    (ms : Fin k → Fin 3 → F) (ρ : Fin k → F) : Decidable (roundBad D K a k U W v z y ms ρ) := by
  unfold roundBad; infer_instance

/-- Messages that only depend on earlier coins. -/
def Causal {k : ℕ} {β : Type*} (ms : (Fin k → F) → Fin k → β) : Prop :=
  ∀ ρ ρ' j, (∀ i : Fin k, i < j → ρ i = ρ' i) → ms ρ j = ms ρ' j

/-- Per-step count in `step_bound`. -/
def stepCount (N L K m n a e : ℕ) : ℕ :=
  2 * (N * (L * (L * (K - 1) ^ m))) + N ^ m * (2 + (n - a + 1) + e)

/-- **One round.** Over histories `θ`, out-of-domain points `z` and coins `ρ`,
the bad outcomes satisfy `|F| · #bad ≤ |Θ| · k · stepCount · |F|^k`. -/
theorem round_bound (D : Fin n → F) (K a L e : ℕ) (k : ℕ)
    (hL : ∀ j ≤ k, ListBound D K a L (Rows j))
    (he : Fintype.card F ^ 3 * (L ^ 3 * (K - 1) ^ m) ≤ e ^ 3 * Fintype.card F ^ m)
    {Θ : Type} [Fintype Θ]
    (U : Θ → Fin n → Rows k → F) (y : Θ → (Fin m → F) → Fin m → Rows k → F)
    (W : Θ → (Fin m → F) → Rows k → Fin K → F) (v : Θ → (Fin m → F) → F)
    (ms : Θ → (Fin m → F) → (Fin k → F) → Fin k → Fin 3 → F)
    (hms : ∀ θ z, Causal (ms θ z)) :
    Fintype.card F * (univ.filter (fun ω : Θ × (Fin m → F) × (Fin k → F) =>
      roundBad D K a k (U ω.1) (W ω.1 ω.2.1) (v ω.1 ω.2.1) ω.2.1 (y ω.1 ω.2.1)
        (ms ω.1 ω.2.1 ω.2.2) ω.2.2)).card ≤
      Fintype.card Θ * (k * (stepCount (Fintype.card F) L K m n a e * Fintype.card F ^ k)) := by
  induction k generalizing Θ with
  | zero =>
    simp only [Nat.zero_mul, Nat.mul_zero]
    refine le_of_eq ?_
    simp only [mul_eq_zero, card_eq_zero]
    right
    ext ω
    simp [roundBad, runOk, foldAllW, foldAll, runV, foldAllY]
  | succ k ih =>
    classical
    set N := Fintype.card F
    set S := stepCount N L K m n a e
    -- first message is independent of the coins
    let m0 : Θ → (Fin m → F) → Fin 3 → F := fun θ z => ms θ z 0 0
    have hm0 : ∀ θ z ρ, ms θ z ρ 0 = m0 θ z := fun θ z ρ =>
      hms θ z ρ 0 0 fun i hi => absurd hi (Fin.not_lt_zero i)
    -- the sub-round after the first fold
    let U' : Θ × F → Fin n → Rows k → F := fun p => foldW p.2 (U p.1)
    let y' : Θ × F → (Fin m → F) → Fin m → Rows k → F := fun p z => foldY p.2 (y p.1 z)
    let W' : Θ × F → (Fin m → F) → Rows k → Fin K → F := fun p z => fold p.2 (W p.1 z)
    let v' : Θ × F → (Fin m → F) → F := fun p z => evalC (m0 p.1 z) p.2
    let ms' : Θ × F → (Fin m → F) → (Fin k → F) → Fin k → Fin 3 → F :=
      fun p z ρ j => ms p.1 z (Fin.cons p.2 ρ) j.succ
    have hms' : ∀ p z, Causal (ms' p z) := by
      intro p z ρ ρ' j h
      refine hms p.1 z _ _ _ fun i hi => ?_
      cases i using Fin.cases with
      | zero => rfl
      | succ i' =>
        simp only [Fin.cons_succ]
        exact h i' (Fin.succ_lt_succ_iff.mp hi)
    have hsub := ih (fun j hj => hL j (by omega)) U' y' W' v' ms' hms'
    -- cover the bad set
    let E1 : Θ × (Fin m → F) × (Fin (k + 1) → F) → Prop := fun ω =>
      stepBad D K a (U ω.1) (W ω.1 ω.2.1) (v ω.1 ω.2.1) ω.2.1 (y ω.1 ω.2.1) (m0 ω.1 ω.2.1)
        (ω.2.2 0)
    let E2 : Θ × (Fin m → F) × (Fin (k + 1) → F) → Prop := fun ω =>
      roundBad D K a k (U' (ω.1, ω.2.2 0)) (W' (ω.1, ω.2.2 0) ω.2.1) (v' (ω.1, ω.2.2 0) ω.2.1)
        ω.2.1 (y' (ω.1, ω.2.2 0) ω.2.1) (ms' (ω.1, ω.2.2 0) ω.2.1 (Fin.tail ω.2.2))
        (Fin.tail ω.2.2)
    have htail : ∀ θ z ρ, Fin.tail (ms θ z ρ) = ms' (θ, ρ 0) z (Fin.tail ρ) := by
      intro θ z ρ
      funext j
      simp only [Fin.tail, ms', Fin.cons_self_tail]
    have hcover : ∀ ω : Θ × (Fin m → F) × (Fin (k + 1) → F),
        roundBad D K a (k + 1) (U ω.1) (W ω.1 ω.2.1) (v ω.1 ω.2.1) ω.2.1 (y ω.1 ω.2.1)
          (ms ω.1 ω.2.1 ω.2.2) ω.2.2 → E1 ω ∨ E2 ω := by
      rintro ⟨θ, z, ρ⟩ ⟨hd, hok, hlive⟩
      simp only [runOk, hm0] at hok
      obtain ⟨hchk, hrest⟩ := hok
      by_cases hd1 : doom D K a (foldW (ρ 0) (U θ)) (fold (ρ 0) (W θ z))
          (evalC (m0 θ z) (ρ 0)) z (foldY (ρ 0) (y θ z))
      · right
        refine ⟨hd1, ?_, ?_⟩
        · rw [← htail]; exact hrest
        · simp only [foldAllW, foldAll, runV, foldAllY, hm0] at hlive
          rw [← htail]; exact hlive
      · left
        exact ⟨hd, hchk, hd1⟩
    -- count E1
    have hE1 : (univ.filter E1).card ≤ Fintype.card Θ * (S * N ^ k) := by
      let eq1 : Θ × ((Fin m → F) × F) × (Fin k → F) ≃ Θ × (Fin m → F) × (Fin (k + 1) → F) :=
        { toFun := fun p => (p.1, p.2.1.1, Fin.cons p.2.1.2 p.2.2)
          invFun := fun ω => (ω.1, (ω.2.1, ω.2.2 0), Fin.tail ω.2.2)
          left_inv := fun p => by simp
          right_inv := fun ω => by simp }
      rw [← card_filter_equiv eq1]
      refine card_filter_prod_le _ _ fun θ => ?_
      have h := step_bound D K a L e (hL (k + 1) le_rfl) (hL k (by omega)) he (U θ) (y θ)
        (W θ) (v θ) (m0 θ)
      have : (univ.filter (fun q : ((Fin m → F) × F) × (Fin k → F) => E1 (eq1 (θ, q)))).card =
          (univ.filter (fun q : (Fin m → F) × F =>
            stepBad D K a (U θ) (W θ q.1) (v θ q.1) q.1 (y θ q.1) (m0 θ q.1) q.2)).card *
            N ^ k := by
        have hfst := card_filter_fst (β := Fin k → F) (fun q : (Fin m → F) × F =>
          stepBad D K a (U θ) (W θ q.1) (v θ q.1) q.1 (y θ q.1) (m0 θ q.1) q.2)
        rw [Fintype.card_pi, prod_const, card_univ, Fintype.card_fin] at hfst
        rw [← hfst]
        congr 1
      rw [this]
      exact Nat.mul_le_mul_right _ h
    -- count E2 through the sub-round
    have hE2 : N * (univ.filter E2).card ≤
        Fintype.card (Θ × F) * (k * (S * N ^ k)) := by
      let eq2 : (Θ × F) × (Fin m → F) × (Fin k → F) ≃ Θ × (Fin m → F) × (Fin (k + 1) → F) :=
        { toFun := fun p => (p.1.1, p.2.1, Fin.cons p.1.2 p.2.2)
          invFun := fun ω => ((ω.1, ω.2.2 0), ω.2.1, Fin.tail ω.2.2)
          left_inv := fun p => by simp
          right_inv := fun ω => by simp }
      rw [← card_filter_equiv eq2]
      refine le_trans (le_of_eq ?_) hsub
      congr 2
    calc N * (univ.filter (fun ω : Θ × (Fin m → F) × (Fin (k + 1) → F) =>
          roundBad D K a (k + 1) (U ω.1) (W ω.1 ω.2.1) (v ω.1 ω.2.1) ω.2.1 (y ω.1 ω.2.1)
            (ms ω.1 ω.2.1 ω.2.2) ω.2.2)).card
        ≤ N * ((univ.filter E1).card + (univ.filter E2).card) :=
          Nat.mul_le_mul_left _ ((card_filter_mono hcover).trans (card_filter_or_le _ _))
      _ = N * (univ.filter E1).card + N * (univ.filter E2).card := by ring
      _ ≤ N * (Fintype.card Θ * (S * N ^ k)) + Fintype.card (Θ × F) * (k * (S * N ^ k)) :=
          add_le_add (Nat.mul_le_mul_left _ hE1) hE2
      _ = Fintype.card Θ * ((k + 1) * (S * N ^ (k + 1))) := by
          rw [Fintype.card_prod]; ring

end Run

end Beep
