import Beep.Basic

/-!
# Folding the first row bit

A level-`k` matrix has rows `Fin k → Bool`. Folding with coin `r` maps rows
`Fin (k + 1) → Bool` to rows `Fin k → Bool` by `(1 - r) f₀ + r f₁`, the
multilinear partial evaluation of the first row variable.

The main result, `chain_bound`, is the BEEP folding argument without mutual
correlated agreement. Fix the word `U` and adaptive out-of-domain answers
`y z`. If no codeword of `U`'s list is consistent with `y z` at `z`, then for
all but `n - a + 1` coins plus a small cubic-mean excess, the folded word has
no consistent codeword either:

* two bad coins `r ≠ r'` interpolate a consistent pair `p`;
* if `n - a + 2` coins fold `p` into the folded lists, `p` is in `U`'s list
  (`agree_of_many`), a contradiction;
* otherwise three bad coins give a nonzero codeword vanishing at all of `z`,
  which happens for few `z` by the root bound.
-/

open Finset

namespace Beep

set_option linter.unusedSectionVars false

/-- Rows of a level-`k` matrix. -/
abbrev Rows (k : ℕ) := Fin k → Bool

section Fold

variable {F : Type*} [Field F] {k : ℕ}

/-- Fold the first row bit with coin `r`. -/
def fold {β : Type*} [AddCommGroup β] [Module F β] (r : F) (f : Rows (k + 1) → β) :
    Rows k → β :=
  fun i => f (Fin.cons false i) + r • (f (Fin.cons true i) - f (Fin.cons false i))

/-- Fold every point of a word. -/
def foldW {n : ℕ} (r : F) (U : Fin n → Rows (k + 1) → F) : Fin n → Rows k → F :=
  fun x => fold r (U x)

/-- Fold out-of-domain answers. -/
def foldY {m : ℕ} (r : F) (y : Fin m → Rows (k + 1) → F) : Fin m → Rows k → F :=
  fun t => fold r (y t)

lemma fold_zero {β : Type*} [AddCommGroup β] [Module F β] (f : Rows (k + 1) → β) :
    fold (0 : F) f = fun i => f (Fin.cons false i) := by
  funext i; simp [fold]

lemma fold_one {β : Type*} [AddCommGroup β] [Module F β] (f : Rows (k + 1) → β) :
    fold (1 : F) f = fun i => f (Fin.cons true i) := by
  funext i; simp [fold]

variable {K : ℕ}

lemma evalC_fold (r : F) (c : Rows (k + 1) → Fin K → F) (i : Rows k) (x : F) :
    evalC (fold r c i) x = fold r (fun j => evalC (c j) x) i := by
  simp only [fold, evalC_add, evalC_smul, evalC_sub, smul_eq_mul]

lemma enc_fold {n : ℕ} (D : Fin n → F) (r : F) (c : Rows (k + 1) → Fin K → F) :
    enc D (fold r c) = foldW r (enc D c) := by
  funext x i; simp only [enc, foldW, evalC_fold]; rfl

lemma deepOK_fold {m : ℕ} {r : F} {c : Rows (k + 1) → Fin K → F} {z : Fin m → F}
    {y : Fin m → Rows (k + 1) → F} (h : deepOK c z y) : deepOK (fold r c) z (foldY r y) := by
  intro t i
  rw [evalC_fold]
  simp only [fold, foldY, h t]

lemma sum_rows_succ {M : Type*} [AddCommMonoid M] (f : Rows (k + 1) → M) :
    ∑ i, f i = ∑ i, f (Fin.cons false i) + ∑ i, f (Fin.cons true i) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    add_comm]
  rfl

lemma ip_succ (W c : Rows (k + 1) → Fin K → F) :
    ip W c = ip (fun i => W (Fin.cons false i)) (fun i => c (Fin.cons false i)) +
      ip (fun i => W (Fin.cons true i)) (fun i => c (Fin.cons true i)) := by
  simp only [ip]; exact sum_rows_succ _

/-- Coefficients of the true round polynomial `X ↦ ⟪fold X W, fold X c⟫`. -/
def tcoef (W c : Rows (k + 1) → Fin K → F) : Fin 3 → F :=
  let W0 := fun i => W (Fin.cons false i)
  let c0 := fun i => c (Fin.cons false i)
  let dW := fun i => W (Fin.cons true i) - W (Fin.cons false i)
  let dc := fun i => c (Fin.cons true i) - c (Fin.cons false i)
  ![ip W0 c0, ip W0 dc + ip dW c0, ip dW dc]

lemma evalC_tcoef (W c : Rows (k + 1) → Fin K → F) (X : F) :
    evalC (tcoef W c) X = ip (fold X W) (fold X c) := by
  have h0 : tcoef W c 0 = ip (fun i => W (Fin.cons false i)) (fun i => c (Fin.cons false i)) :=
    rfl
  have h1 : tcoef W c 1 =
      ip (fun i => W (Fin.cons false i)) (fun i => c (Fin.cons true i) - c (Fin.cons false i)) +
      ip (fun i => W (Fin.cons true i) - W (Fin.cons false i)) (fun i => c (Fin.cons false i)) :=
    rfl
  have h2 : tcoef W c 2 = ip (fun i => W (Fin.cons true i) - W (Fin.cons false i))
      (fun i => c (Fin.cons true i) - c (Fin.cons false i)) := rfl
  have he : evalC (tcoef W c) X = tcoef W c 0 + tcoef W c 1 * X + tcoef W c 2 * X ^ 2 := by
    simp [evalC, Fin.sum_univ_three]
  rw [he, h0, h1, h2]
  simp only [ip, fold, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sum_mul,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma tcoef_sum (W c : Rows (k + 1) → Fin K → F) :
    evalC (tcoef W c) 0 + evalC (tcoef W c) 1 = ip W c := by
  rw [evalC_tcoef, evalC_tcoef, fold_zero, fold_zero, fold_one, fold_one, ip_succ]

/-- The pair with `fold r p = g` and `fold r' p = g'` (for `r ≠ r'`). -/
def interp (r r' : F) (g g' : Rows k → Fin K → F) : Rows (k + 1) → Fin K → F :=
  fun j =>
    if j 0 then (g - r • ((r' - r)⁻¹ • (g' - g)) + (r' - r)⁻¹ • (g' - g)) (Fin.tail j)
    else (g - r • ((r' - r)⁻¹ • (g' - g))) (Fin.tail j)

lemma fold_interp_left (r r' : F) (g g' : Rows k → Fin K → F) :
    fold r (interp r r' g g') = g := by
  funext i
  simp only [fold, interp, Fin.cons_zero, Fin.tail_cons, if_true, Bool.false_eq_true, if_false]
  simp

lemma fold_interp_right {r r' : F} (h : r ≠ r') (g g' : Rows k → Fin K → F) :
    fold r' (interp r r' g g') = g' := by
  funext i
  simp only [fold, interp, Fin.cons_zero, Fin.tail_cons, if_true, Bool.false_eq_true, if_false]
  have hr : r' - r ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  funext j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

lemma evalC_interp (r r' : F) (g g' : Rows k → Fin K → F) (j : Rows (k + 1)) (x : F) :
    evalC (interp r r' g g' j) x =
      evalC (g (Fin.tail j)) x - r * ((r' - r)⁻¹ * (evalC (g' (Fin.tail j)) x -
        evalC (g (Fin.tail j)) x)) +
      (if j 0 then (r' - r)⁻¹ * (evalC (g' (Fin.tail j)) x - evalC (g (Fin.tail j)) x) else 0) := by
  unfold interp
  split_ifs <;>
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, evalC_add, evalC_sub, evalC_smul,
      add_zero]

lemma deepOK_interp {m : ℕ} {r r' : F} (h : r ≠ r') {g g' : Rows k → Fin K → F}
    {z : Fin m → F} {y : Fin m → Rows (k + 1) → F}
    (hg : deepOK g z (foldY r y)) (hg' : deepOK g' z (foldY r' y)) :
    deepOK (interp r r' g g') z y := by
  intro t j
  have hr : r' - r ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have a0 := hg t (Fin.tail j)
  have a1 := hg' t (Fin.tail j)
  simp only [foldY, fold, smul_eq_mul] at a0 a1
  rw [evalC_interp, a0, a1]
  have e := Fin.cons_self_tail j
  set y0 := y t (Fin.cons false (Fin.tail j))
  set y1 := y t (Fin.cons true (Fin.tail j))
  have key : (r' - r)⁻¹ * (y0 + r' * (y1 - y0) - (y0 + r * (y1 - y0))) = y1 - y0 := by
    field_simp; ring
  rw [key]
  cases hj : j 0
  · have : y t j = y0 := by
      simp only [y0]; conv_lhs => rw [← e]
      rw [hj]
    rw [this]; simp
  · have : y t j = y1 := by
      simp only [y1]; conv_lhs => rw [← e]
      rw [hj]
    rw [this]; simp

end Fold

section Agree

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k n K : ℕ}

/-- A point where the word and the pair disagree survives at most one fold. -/
lemma fold_agree_unique (D : Fin n → F) (U : Fin n → Rows (k + 1) → F)
    (P : Rows (k + 1) → Fin K → F) (x : Fin n) (hx : x ∉ agreeSet D U P)
    {r r' : F} (hr : x ∈ agreeSet D (foldW r U) (fold r P))
    (hr' : x ∈ agreeSet D (foldW r' U) (fold r' P)) : r = r' := by
  by_contra hne
  apply hx
  simp only [agreeSet, mem_filter, mem_univ, true_and, enc_fold] at hr hr' ⊢
  funext j
  rw [← Fin.cons_self_tail j]
  have a := congrFun hr (Fin.tail j)
  have b := congrFun hr' (Fin.tail j)
  simp only [foldW, fold, smul_eq_mul] at a b
  have hd : r - r' ≠ 0 := sub_ne_zero.mpr hne
  set u0 := U x (Fin.cons false (Fin.tail j))
  set u1 := U x (Fin.cons true (Fin.tail j))
  set e0 := enc D P x (Fin.cons false (Fin.tail j))
  set e1 := enc D P x (Fin.cons true (Fin.tail j))
  have h1 : (r - r') * ((u1 - u0) - (e1 - e0)) = 0 := by linear_combination a - b
  have h2 : u1 - u0 = e1 - e0 := by
    have := (mul_eq_zero.mp h1).resolve_left hd
    linear_combination this
  have h3 : u0 = e0 := by linear_combination a - r * h2
  cases j 0
  · exact h3
  · linear_combination h2 + h3

/-- If `n - a + 2` coins fold the pair into agreement `a`, the pair itself has
agreement `a` with the word. -/
lemma agree_of_many (D : Fin n → F) (U : Fin n → Rows (k + 1) → F)
    (P : Rows (k + 1) → Fin K → F) (a : ℕ) (R : Finset F) (hR : n - a + 2 ≤ R.card)
    (hag : ∀ r ∈ R, a ≤ (agreeSet D (foldW r U) (fold r P)).card) :
    a ≤ (agreeSet D U P).card := by
  have hne : R.Nonempty := card_pos.mp (by omega)
  obtain ⟨r0, hr0⟩ := hne
  have han : a ≤ n := (hag r0 hr0).trans ((card_le_univ _).trans (by simp))
  set A := agreeSet D U P
  set Bad := Aᶜ
  -- each bad point lies in at most one folded agreement set
  have hone : ∀ x ∈ Bad, (R.filter (fun r => x ∈ agreeSet D (foldW r U) (fold r P))).card ≤ 1 := by
    intro x hx
    rw [mem_compl] at hx
    refine card_le_one.mpr fun r hr r' hr' => ?_
    rw [mem_filter] at hr hr'
    exact fold_agree_unique D U P x hx hr.2 hr'.2
  -- double counting of (bad point, coin) disagreements
  have hcount : Bad.card * (R.card - 1) ≤ R.card * (n - a) := by
    have lhs : Bad.card * (R.card - 1) ≤
        ∑ x ∈ Bad, (R.filter (fun r => x ∉ agreeSet D (foldW r U) (fold r P))).card := by
      rw [card_eq_sum_ones Bad, sum_mul]
      refine sum_le_sum fun x hx => ?_
      have := card_filter_add_card_filter_not
        (s := R) (fun r => x ∈ agreeSet D (foldW r U) (fold r P))
      have h1 := hone x hx
      omega
    have swap : ∑ x ∈ Bad, (R.filter (fun r => x ∉ agreeSet D (foldW r U) (fold r P))).card =
        ∑ r ∈ R, (Bad.filter (fun x => x ∉ agreeSet D (foldW r U) (fold r P))).card := by
      simp only [card_eq_sum_ones, sum_filter]
      exact sum_comm
    have rhs : ∑ r ∈ R, (Bad.filter (fun x => x ∉ agreeSet D (foldW r U) (fold r P))).card ≤
        R.card * (n - a) := by
      rw [card_eq_sum_ones R, sum_mul]
      refine sum_le_sum fun r hr => ?_
      have h1 : (Bad.filter (fun x => x ∉ agreeSet D (foldW r U) (fold r P))).card ≤
          (agreeSet D (foldW r U) (fold r P))ᶜ.card :=
        card_le_card fun x hx => by
          rw [mem_filter] at hx; rw [mem_compl]; exact hx.2
      rw [card_compl, Fintype.card_fin] at h1
      have := hag r hr
      omega
    omega
  have hbad : Bad.card ≤ n - a := by
    by_contra hc
    push Not at hc
    obtain ⟨e, he⟩ : ∃ e, R.card = n - a + 2 + e := ⟨R.card - (n - a + 2), by omega⟩
    rw [he] at hcount
    have : (n - a + 1) * (n - a + 2 + e - 1) ≤ Bad.card * (n - a + 2 + e - 1) :=
      Nat.mul_le_mul_right _ hc
    have h2 : n - a + 2 + e - 1 = n - a + 1 + e := by omega
    rw [h2] at this hcount
    nlinarith
  have : Bad.card = n - A.card := by rw [card_compl, Fintype.card_fin]
  have hA : A.card ≤ n := (card_le_univ _).trans (by simp)
  omega

end Agree

section Chain

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k n K m : ℕ}

/-- Codewords of the word's list that are consistent with the answers. -/
def consistent (D : Fin n → F) (K a : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Fin n → ι → F) (z : Fin m → F) (y : Fin m → ι → F) : Finset (ι → Fin K → F) :=
  (lst D K a U).filter (fun c => deepOK c z y)

/-- Coins whose folded word has a consistent codeword. -/
def badCoins (D : Fin n → F) (K a : ℕ) (U : Fin n → Rows (k + 1) → F) (z : Fin m → F)
    (y : Fin m → Rows (k + 1) → F) : Finset F :=
  univ.filter (fun r => ∃ g ∈ lst D K a (foldW r U), deepOK g z (foldY r y))

/-- The codeword that is zero exactly when the third fold is collinear. -/
def comb (q : F × F × F) (g g' g'' : Rows k → Fin K → F) : Rows k → Fin K → F :=
  g'' - fold q.2.2 (interp q.1 q.2.1 g g')

/-- Coin triples witnessing a non-collinear consistent configuration at `z`. -/
def trip (D : Fin n → F) (K a : ℕ) (U : Fin n → Rows (k + 1) → F) (z : Fin m → F) :
    Finset (F × F × F) :=
  univ.filter (fun q => q.1 ≠ q.2.1 ∧
    ∃ g ∈ lst D K a (foldW q.1 U), ∃ g' ∈ lst D K a (foldW q.2.1 U),
      ∃ g'' ∈ lst D K a (foldW q.2.2 U),
        comb q g g' g'' ≠ 0 ∧ ∀ t i, evalC (comb q g g' g'' i) (z t) = 0)

lemma card_filter_exists_le {α γ : Type*} [Fintype α] (s : Finset γ) (P : γ → α → Prop)
    [∀ g, DecidablePred (P g)] (e : ℕ) (h : ∀ g ∈ s, (univ.filter (P g)).card ≤ e) :
    (univ.filter (fun a => ∃ g ∈ s, P g a)).card ≤ s.card * e := by
  classical
  calc (univ.filter (fun a => ∃ g ∈ s, P g a)).card
      ≤ (s.biUnion fun g => univ.filter (P g)).card :=
        card_le_card fun a ha => by
          simp only [mem_filter, mem_univ, true_and] at ha
          obtain ⟨g, hg, hp⟩ := ha
          exact mem_biUnion.mpr ⟨g, hg, by simpa using hp⟩
    _ ≤ ∑ g ∈ s, (univ.filter (P g)).card := card_biUnion_le
    _ ≤ ∑ _g ∈ s, e := sum_le_sum h
    _ = s.card * e := by simp

/-- Few `z` admit a fixed coin triple. -/
lemma card_trip_le (D : Fin n → F) (K a L : ℕ) (hL : ListBound D K a L (Rows k))
    (U : Fin n → Rows (k + 1) → F) (q : F × F × F) :
    (univ.filter (fun z : Fin m → F => q ∈ trip D K a U z)).card ≤ L ^ 3 * (K - 1) ^ m := by
  have key : (univ.filter (fun z : Fin m → F => q ∈ trip D K a U z)).card ≤
      (lst D K a (foldW q.1 U)).card * ((lst D K a (foldW q.2.1 U)).card *
        ((lst D K a (foldW q.2.2 U)).card * (K - 1) ^ m)) := by
    refine (card_filter_mono (Q := fun z => ∃ g ∈ lst D K a (foldW q.1 U),
      ∃ g' ∈ lst D K a (foldW q.2.1 U), ∃ g'' ∈ lst D K a (foldW q.2.2 U),
        comb q g g' g'' ≠ 0 ∧ ∀ t i, evalC (comb q g g' g'' i) (z t) = 0) ?_).trans ?_
    · intro z hz
      simp only [trip, mem_filter, mem_univ, true_and] at hz
      exact hz.2
    refine card_filter_exists_le _ _ _ fun g _ => ?_
    refine card_filter_exists_le _ _ _ fun g' _ => ?_
    refine card_filter_exists_le _ _ _ fun g'' _ => ?_
    by_cases h0 : comb q g g' g'' = 0
    · simp [h0]
    · refine (card_filter_mono ?_).trans (card_vanishRows_le (m := m) _ h0)
      intro z hz; exact hz.2
  refine key.trans ?_
  have h1 := hL (foldW q.1 U)
  have h2 := hL (foldW q.2.1 U)
  have h3 := hL (foldW q.2.2 U)
  calc _ ≤ L * (L * (L * (K - 1) ^ m)) := by gcongr
    _ = L ^ 3 * (K - 1) ^ m := by ring

/-- The key combinatorial step: with no consistent codeword, `b` bad coins give
at least `(b - (n - a + 1)) ^ 3` triples. -/
lemma cube_le_trip (D : Fin n → F) (K a : ℕ) (U : Fin n → Rows (k + 1) → F)
    (z : Fin m → F) (y : Fin m → Rows (k + 1) → F)
    (hempty : consistent D K a U z y = ∅) :
    ((badCoins D K a U z y).card - (n - a + 1)) ^ 3 ≤ (trip D K a U z).card := by
  classical
  set B := badCoins D K a U z y
  set b := B.card
  set d := n - a
  -- witnesses
  have hw : ∀ r ∈ B, ∃ g ∈ lst D K a (foldW r U), deepOK g z (foldY r y) := by
    intro r hr; simpa [B, badCoins] using hr
  let w : F → Rows k → Fin K → F := fun r =>
    if h : ∃ g ∈ lst D K a (foldW r U), deepOK g z (foldY r y) then h.choose else 0
  have hwmem : ∀ r ∈ B, w r ∈ lst D K a (foldW r U) ∧ deepOK (w r) z (foldY r y) := by
    intro r hr
    have h := hw r hr
    simp only [w, dif_pos h]
    exact h.choose_spec
  -- collinear coins for a pair
  let coll : F → F → Finset F := fun r r' =>
    B.filter (fun r'' => w r'' = fold r'' (interp r r' (w r) (w r')))
  have hcoll : ∀ r ∈ B, ∀ r' ∈ B, r ≠ r' → (coll r r').card ≤ d + 1 := by
    intro r hr r' hr' hne
    set p := interp r r' (w r) (w r')
    have hsub : coll r r' ⊆ univ.filter
        (fun r'' => a ≤ (agreeSet D (foldW r'' U) (fold r'' p)).card) := by
      intro r'' h
      simp only [coll, mem_filter] at h
      have := (hwmem r'' h.1).1
      simp only [lst, mem_filter, mem_univ, true_and] at this
      simp only [mem_filter, mem_univ, true_and]
      rw [← h.2]; exact this
    refine (card_le_card hsub).trans ?_
    by_contra hc
    push Not at hc
    have hag := agree_of_many D U p a
      (univ.filter (fun r'' => a ≤ (agreeSet D (foldW r'' U) (fold r'' p)).card)) (by omega)
      (fun r'' hr'' => by simpa using hr'')
    have hp : p ∈ consistent D K a U z y := by
      simp only [consistent, lst, mem_filter, mem_univ, true_and]
      exact ⟨hag, deepOK_interp hne (hwmem r hr).2 (hwmem r' hr').2⟩
    rw [hempty] at hp
    simp at hp
  -- the injected set of triples
  let S : Finset (F × F × F) :=
    (B ×ˢ B ×ˢ B).filter (fun q => q.1 ≠ q.2.1 ∧ q.2.2 ∉ coll q.1 q.2.1)
  have hS : S ⊆ trip D K a U z := by
    intro q hq
    simp only [S, mem_filter, mem_product] at hq
    obtain ⟨⟨h1, h2, h3⟩, hne, hnc⟩ := hq
    simp only [trip, mem_filter, mem_univ, true_and]
    refine ⟨hne, w q.1, (hwmem _ h1).1, w q.2.1, (hwmem _ h2).1, w q.2.2, (hwmem _ h3).1, ?_, ?_⟩
    · intro h0
      apply hnc
      simp only [coll, mem_filter]
      refine ⟨h3, ?_⟩
      simpa [comb, sub_eq_zero] using h0
    · intro t i
      simp only [comb, Pi.sub_apply, evalC_sub]
      have hp := deepOK_fold (r := q.2.2)
        (deepOK_interp hne (hwmem _ h1).2 (hwmem _ h2).2)
      rw [(hwmem _ h3).2 t i, hp t i, sub_self]
  have hcard : b * ((b - 1) * (b - (d + 1))) ≤ S.card := by
    have : S.card = ∑ r ∈ B, ∑ r' ∈ B, if r ≠ r' then
        (B.filter (fun r'' => r'' ∉ coll r r')).card else 0 := by
      simp only [S, card_eq_sum_ones, sum_filter, sum_product]
      refine sum_congr rfl fun r _ => sum_congr rfl fun r' _ => ?_
      by_cases h : r ≠ r' <;> simp [h]
    rw [this]
    have hb : b = ∑ _r ∈ B, 1 := by simp [b]
    rw [hb, sum_mul]
    refine sum_le_sum fun r hr => ?_
    rw [one_mul, ← hb]
    have hinner : ∀ r' ∈ B, r ≠ r' → b - (d + 1) ≤ (B.filter (fun r'' => r'' ∉ coll r r')).card := by
      intro r' hr' hne
      have h1 := card_filter_add_card_filter_not (s := B) (fun r'' => r'' ∈ coll r r')
      have h2 : (B.filter (fun r'' => r'' ∈ coll r r')).card ≤ d + 1 :=
        (card_le_card (fun x hx => (mem_filter.mp hx).2)).trans (hcoll r hr r' hr' hne)
      omega
    calc (b - 1) * (b - (d + 1)) = ∑ r' ∈ B.erase r, (b - (d + 1)) := by
          rw [sum_const, card_erase_of_mem hr, smul_eq_mul]
      _ ≤ ∑ r' ∈ B.erase r, (B.filter (fun r'' => r'' ∉ coll r r')).card :=
          sum_le_sum fun r' hr' => hinner r' (mem_of_mem_erase hr') (Ne.symm (ne_of_mem_erase hr'))
      _ = ∑ r' ∈ B, if r ≠ r' then (B.filter (fun r'' => r'' ∉ coll r r')).card else 0 := by
          rw [← sum_filter]
          congr 1
          ext r'; simp [and_comm, eq_comm]
  have hcube : (b - (d + 1)) ^ 3 ≤ b * ((b - 1) * (b - (d + 1))) := by
    rw [pow_three]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
  exact hcube.trans (hcard.trans (card_le_card hS))

/-- **BEEP folding without MCA.** Summed over `z`, the coins that turn an
inconsistent word into a consistent folded word number at most
`|F|^m (n - a + 1) + X`, where `X ^ 3 ≤ |F|^(2m) |F|^3 L^3 (K-1)^m`. -/
theorem chain_bound (D : Fin n → F) (K a L : ℕ) (hL : ListBound D K a L (Rows k))
    (U : Fin n → Rows (k + 1) → F) (y : (Fin m → F) → Fin m → Rows (k + 1) → F) :
    ∃ X : ℕ, X ^ 3 ≤ (Fintype.card F ^ m) ^ 2 *
        (Fintype.card F ^ 3 * (L ^ 3 * (K - 1) ^ m)) ∧
      ∑ z : Fin m → F, (if consistent D K a U z (y z) = ∅ then
        (badCoins D K a U z (y z)).card else 0) ≤ Fintype.card F ^ m * (n - a + 1) + X := by
  classical
  let x : (Fin m → F) → ℕ := fun z =>
    if consistent D K a U z (y z) = ∅ then (badCoins D K a U z (y z)).card - (n - a + 1) else 0
  refine ⟨∑ z, x z, ?_, ?_⟩
  · have hj := pow_sum_le_card_mul_sum_pow (s := (univ : Finset (Fin m → F))) (f := x)
      (fun _ _ => Nat.zero_le _) 2
    rw [card_univ, Fintype.card_pi, prod_const, card_univ, Fintype.card_fin] at hj
    refine hj.trans (Nat.mul_le_mul_left _ ?_)
    calc ∑ z, x z ^ 3 ≤ ∑ z : Fin m → F, (trip D K a U z).card := by
          refine sum_le_sum fun z _ => ?_
          simp only [x]
          split_ifs with h
          · exact cube_le_trip D K a U z (y z) h
          · simp
      _ = ∑ q : F × F × F, (univ.filter (fun z : Fin m → F => q ∈ trip D K a U z)).card := by
          simp only [card_eq_sum_ones, sum_filter]
          rw [sum_comm]
          simp
      _ ≤ ∑ _q : F × F × F, L ^ 3 * (K - 1) ^ m :=
          sum_le_sum fun q _ => card_trip_le D K a L hL U q
      _ = Fintype.card F ^ 3 * (L ^ 3 * (K - 1) ^ m) := by
          rw [sum_const, card_univ, smul_eq_mul, Fintype.card_prod, Fintype.card_prod]
          ring
  · calc ∑ z : Fin m → F, (if consistent D K a U z (y z) = ∅ then
          (badCoins D K a U z (y z)).card else 0)
        ≤ ∑ z : Fin m → F, ((n - a + 1) + x z) := by
          refine sum_le_sum fun z _ => ?_
          simp only [x]
          split_ifs <;> omega
      _ = Fintype.card F ^ m * (n - a + 1) + ∑ z, x z := by
          rw [sum_add_distrib, sum_const, card_univ, Fintype.card_pi, prod_const, card_univ,
            Fintype.card_fin, smul_eq_mul]

end Chain

end Beep
