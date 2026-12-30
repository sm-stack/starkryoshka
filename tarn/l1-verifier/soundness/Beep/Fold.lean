import Beep.Basic

/-!
# Folding the first row bit

A level-`k` matrix has rows `Fin k → Bool`. Folding with coin `r` maps rows
`Fin (k + 1) → Bool` to rows `Fin k → Bool` by `(1 - r) f₀ + r f₁`, the
multilinear partial evaluation of the first row variable.

The main result, `chain_bound`, is the BEEP folding argument without mutual
correlated agreement, for combined-row out-of-domain answers. At each point
`t` the prover has split its combined claim on the level-`k+1` matrix into the
two half claims `e t false`, `e t true` on the halves of the rows, weighted by
the level-`k` row weights `B t`. Folding with coin `r` turns them into the
single claim `foldE r e` on the folded matrix. Fix the word `U` and adaptive
answers over an out-of-domain sample space `Z`. If no codeword of `U`'s list
is consistent with the split answers, then for all but `n - a + 1` coins plus
a small cubic-mean excess, the folded word has no consistent codeword either:

* two bad coins `r ≠ r'` interpolate a pair `p` consistent with both halves
  (the half claims are linear in the coin);
* if `n - a + 2` coins fold `p` into the folded lists, `p` is in `U`'s list
  (`agree_of_many`), a contradiction;
* otherwise three bad coins give a nonzero codeword whose weighted row
  combinations vanish at every point, which happens for few samples (`hV`).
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

/-- The half of a matrix with first row bit `b`. -/
def half (b : Bool) (c : Rows (k + 1) → Fin K → F) : Rows k → Fin K → F :=
  fun i => c (Fin.cons b i)

/-- Split out-of-domain consistency of a level-`k+1` matrix: the half with first
row bit `b` satisfies the `B`-weighted claims `e t b`. -/
def sOK {m : ℕ} (B : Fin m → Rows k → F) (c : Rows (k + 1) → Fin K → F) (z : Fin m → F)
    (e : Fin m → Bool → F) : Prop :=
  ∀ b, wOK B (half b c) z (fun t => e t b)

/-- The half claims folded with coin `r`. -/
def foldE {m : ℕ} (r : F) (e : Fin m → Bool → F) : Fin m → F :=
  fun t => e t false + r * (e t true - e t false)

lemma sum_lin {ι : Type*} [Fintype ι] (B X Y : ι → F) (α β : F) :
    ∑ i, B i * (α * X i + β * Y i) = α * ∑ i, B i * X i + β * ∑ i, B i * Y i := by
  simp only [mul_add, sum_add_distrib, mul_sum]
  congr 1 <;> refine sum_congr rfl fun i _ => by ring

lemma sOK_fold {m : ℕ} {r : F} {B : Fin m → Rows k → F} {c : Rows (k + 1) → Fin K → F}
    {z : Fin m → F} {e : Fin m → Bool → F} (h : sOK B c z e) :
    wOK B (fold r c) z (foldE r e) := by
  intro t
  have h0 : ∑ i, B t i * evalC (c (Fin.cons false i)) (z t) = e t false := h false t
  have h1 : ∑ i, B t i * evalC (c (Fin.cons true i)) (z t) = e t true := h true t
  have hf : ∀ i, evalC (fold r c i) (z t) =
      (1 - r) * evalC (c (Fin.cons false i)) (z t) + r * evalC (c (Fin.cons true i)) (z t) := by
    intro i
    simp only [fold, evalC_add, evalC_smul, evalC_sub]
    ring
  simp only [hf]
  rw [sum_lin, h0, h1, foldE]
  ring

lemma sOK_interp {m : ℕ} {r r' : F} (hr : r ≠ r') {B : Fin m → Rows k → F}
    {g g' : Rows k → Fin K → F} {z : Fin m → F} {e : Fin m → Bool → F}
    (hg : wOK B g z (foldE r e)) (hg' : wOK B g' z (foldE r' e)) :
    sOK B (interp r r' g g') z e := by
  have hd : r' - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  intro b t
  have hc : (r' - r)⁻¹ * (r' - r) = 1 := inv_mul_cancel₀ hd
  have hf : ∀ i, evalC (half b (interp r r' g g') i) (z t) =
      (1 + r * (r' - r)⁻¹ - (if b then (r' - r)⁻¹ else 0)) * evalC (g i) (z t) +
        ((if b then (r' - r)⁻¹ else 0) - r * (r' - r)⁻¹) * evalC (g' i) (z t) := by
    intro i
    simp only [half, evalC_interp, Fin.cons_zero, Fin.tail_cons]
    cases b <;> simp <;> ring
  show ∑ i, B t i * evalC (half b (interp r r' g g') i) (z t) = e t b
  simp only [hf]
  rw [sum_lin, hg t, hg' t]
  simp only [foldE]
  cases b
  · simp only [Bool.false_eq_true, if_false]
    linear_combination (-(r * (e t true - e t false))) * hc
  · simp only [if_true]
    linear_combination ((e t true - e t false) * (1 - r)) * hc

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

instance sOK.decidable (B : Fin m → Rows k → F) (c : Rows (k + 1) → Fin K → F) (z : Fin m → F)
    (e : Fin m → Bool → F) : Decidable (sOK B c z e) := by
  unfold sOK; infer_instance

/-- Codewords of the word's list that are consistent with the split answers. -/
def consistent (D : Fin n → F) (K a : ℕ) (U : Fin n → Rows (k + 1) → F)
    (B : Fin m → Rows k → F) (z : Fin m → F) (e : Fin m → Bool → F) :
    Finset (Rows (k + 1) → Fin K → F) :=
  (lst D K a U).filter (fun c => sOK B c z e)

/-- Coins whose folded word has a codeword consistent with the folded claims. -/
def badCoins (D : Fin n → F) (K a : ℕ) (U : Fin n → Rows (k + 1) → F)
    (B : Fin m → Rows k → F) (z : Fin m → F) (e : Fin m → Bool → F) : Finset F :=
  univ.filter (fun r => ∃ g ∈ lst D K a (foldW r U), wOK B g z (foldE r e))

/-- The codeword that is zero exactly when the third fold is collinear. -/
def comb (q : F × F × F) (g g' g'' : Rows k → Fin K → F) : Rows k → Fin K → F :=
  g'' - fold q.2.2 (interp q.1 q.2.1 g g')

/-- Coin triples witnessing a non-collinear consistent configuration. -/
def trip (D : Fin n → F) (K a : ℕ) (U : Fin n → Rows (k + 1) → F) (B : Fin m → Rows k → F)
    (z : Fin m → F) : Finset (F × F × F) :=
  univ.filter (fun q => q.1 ≠ q.2.1 ∧
    ∃ g ∈ lst D K a (foldW q.1 U), ∃ g' ∈ lst D K a (foldW q.2.1 U),
      ∃ g'' ∈ lst D K a (foldW q.2.2 U),
        comb q g g' g'' ≠ 0 ∧ van B (comb q g g' g'') z)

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

/-- Few samples admit a fixed coin triple. -/
lemma card_trip_le {Z : Type*} [Fintype Z] (D : Fin n → F) (K a L : ℕ)
    (hL : ListBound D K a L (Rows k)) (U : Fin n → Rows (k + 1) → F)
    (B : Z → Fin m → Rows k → F) (x : Z → Fin m → F) (V : ℕ)
    (hV : ∀ d : Rows k → Fin K → F, d ≠ 0 →
      (univ.filter (fun ζ => van (B ζ) d (x ζ))).card ≤ V)
    (q : F × F × F) :
    (univ.filter (fun ζ => q ∈ trip D K a U (B ζ) (x ζ))).card ≤ L ^ 3 * V := by
  have key : (univ.filter (fun ζ => q ∈ trip D K a U (B ζ) (x ζ))).card ≤
      (lst D K a (foldW q.1 U)).card * ((lst D K a (foldW q.2.1 U)).card *
        ((lst D K a (foldW q.2.2 U)).card * V)) := by
    refine (card_filter_mono (Q := fun ζ => ∃ g ∈ lst D K a (foldW q.1 U),
      ∃ g' ∈ lst D K a (foldW q.2.1 U), ∃ g'' ∈ lst D K a (foldW q.2.2 U),
        comb q g g' g'' ≠ 0 ∧ van (B ζ) (comb q g g' g'') (x ζ)) ?_).trans ?_
    · intro ζ hζ
      simp only [trip, mem_filter, mem_univ, true_and] at hζ
      exact hζ.2
    refine card_filter_exists_le _ _ _ fun g _ => ?_
    refine card_filter_exists_le _ _ _ fun g' _ => ?_
    refine card_filter_exists_le _ _ _ fun g'' _ => ?_
    by_cases h0 : comb q g g' g'' = 0
    · simp [h0]
    · refine (card_filter_mono ?_).trans (hV _ h0)
      intro ζ hζ; exact hζ.2
  refine key.trans ?_
  have h1 := hL (foldW q.1 U)
  have h2 := hL (foldW q.2.1 U)
  have h3 := hL (foldW q.2.2 U)
  calc _ ≤ L * (L * (L * V)) := by gcongr
    _ = L ^ 3 * V := by ring

/-- The key combinatorial step: with no consistent codeword, `b` bad coins give
at least `(b - (n - a + 1)) ^ 3` triples. -/
lemma cube_le_trip (D : Fin n → F) (K a : ℕ) (U : Fin n → Rows (k + 1) → F)
    (B : Fin m → Rows k → F) (z : Fin m → F) (e : Fin m → Bool → F)
    (hempty : consistent D K a U B z e = ∅) :
    ((badCoins D K a U B z e).card - (n - a + 1)) ^ 3 ≤ (trip D K a U B z).card := by
  classical
  set Bc := badCoins D K a U B z e
  set b := Bc.card
  set d := n - a
  -- witnesses
  have hw : ∀ r ∈ Bc, ∃ g ∈ lst D K a (foldW r U), wOK B g z (foldE r e) := by
    intro r hr; simpa [Bc, badCoins] using hr
  let w : F → Rows k → Fin K → F := fun r =>
    if h : ∃ g ∈ lst D K a (foldW r U), wOK B g z (foldE r e) then h.choose else 0
  have hwmem : ∀ r ∈ Bc, w r ∈ lst D K a (foldW r U) ∧ wOK B (w r) z (foldE r e) := by
    intro r hr
    have h := hw r hr
    simp only [w, dif_pos h]
    exact h.choose_spec
  -- collinear coins for a pair
  let coll : F → F → Finset F := fun r r' =>
    Bc.filter (fun r'' => w r'' = fold r'' (interp r r' (w r) (w r')))
  have hcoll : ∀ r ∈ Bc, ∀ r' ∈ Bc, r ≠ r' → (coll r r').card ≤ d + 1 := by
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
    have hp : p ∈ consistent D K a U B z e := by
      simp only [consistent, lst, mem_filter, mem_univ, true_and]
      exact ⟨hag, sOK_interp hne (hwmem r hr).2 (hwmem r' hr').2⟩
    rw [hempty] at hp
    simp at hp
  -- the injected set of triples
  let S : Finset (F × F × F) :=
    (Bc ×ˢ Bc ×ˢ Bc).filter (fun q => q.1 ≠ q.2.1 ∧ q.2.2 ∉ coll q.1 q.2.1)
  have hS : S ⊆ trip D K a U B z := by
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
    · exact van_sub (hwmem _ h3).2 (sOK_fold (sOK_interp hne (hwmem _ h1).2 (hwmem _ h2).2))
  have hcard : b * ((b - 1) * (b - (d + 1))) ≤ S.card := by
    have : S.card = ∑ r ∈ Bc, ∑ r' ∈ Bc, if r ≠ r' then
        (Bc.filter (fun r'' => r'' ∉ coll r r')).card else 0 := by
      simp only [S, card_eq_sum_ones, sum_filter, sum_product]
      refine sum_congr rfl fun r _ => sum_congr rfl fun r' _ => ?_
      by_cases h : r ≠ r' <;> simp [h]
    rw [this]
    have hb : b = ∑ _r ∈ Bc, 1 := by simp [b]
    rw [hb, sum_mul]
    refine sum_le_sum fun r hr => ?_
    rw [one_mul, ← hb]
    have hinner : ∀ r' ∈ Bc, r ≠ r' →
        b - (d + 1) ≤ (Bc.filter (fun r'' => r'' ∉ coll r r')).card := by
      intro r' hr' hne
      have h1 := card_filter_add_card_filter_not (s := Bc) (fun r'' => r'' ∈ coll r r')
      have h2 : (Bc.filter (fun r'' => r'' ∈ coll r r')).card ≤ d + 1 :=
        (card_le_card (fun x hx => (mem_filter.mp hx).2)).trans (hcoll r hr r' hr' hne)
      omega
    calc (b - 1) * (b - (d + 1)) = ∑ r' ∈ Bc.erase r, (b - (d + 1)) := by
          rw [sum_const, card_erase_of_mem hr, smul_eq_mul]
      _ ≤ ∑ r' ∈ Bc.erase r, (Bc.filter (fun r'' => r'' ∉ coll r r')).card :=
          sum_le_sum fun r' hr' => hinner r' (mem_of_mem_erase hr') (Ne.symm (ne_of_mem_erase hr'))
      _ = ∑ r' ∈ Bc, if r ≠ r' then (Bc.filter (fun r'' => r'' ∉ coll r r')).card else 0 := by
          rw [← sum_filter]
          congr 1
          ext r'; simp [and_comm, eq_comm]
  have hcube : (b - (d + 1)) ^ 3 ≤ b * ((b - 1) * (b - (d + 1))) := by
    rw [pow_three]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
  exact hcube.trans (hcard.trans (card_le_card hS))

/-- **BEEP folding without MCA.** Summed over the samples `ζ`, the coins that turn
an inconsistent word into a consistent folded word number at most
`|Z| (n - a + 1) + X`, where `X ^ 3 ≤ |Z|^2 |F|^3 L^3 V`. -/
theorem chain_bound {Z : Type*} [Fintype Z] (D : Fin n → F) (K a L : ℕ)
    (hL : ListBound D K a L (Rows k)) (U : Fin n → Rows (k + 1) → F)
    (B : Z → Fin m → Rows k → F) (x : Z → Fin m → F) (e : Z → Fin m → Bool → F) (V : ℕ)
    (hV : ∀ d : Rows k → Fin K → F, d ≠ 0 →
      (univ.filter (fun ζ => van (B ζ) d (x ζ))).card ≤ V) :
    ∃ X : ℕ, X ^ 3 ≤ Fintype.card Z ^ 2 * (Fintype.card F ^ 3 * (L ^ 3 * V)) ∧
      ∑ ζ, (if consistent D K a U (B ζ) (x ζ) (e ζ) = ∅ then
        (badCoins D K a U (B ζ) (x ζ) (e ζ)).card else 0) ≤
          Fintype.card Z * (n - a + 1) + X := by
  classical
  let y : Z → ℕ := fun ζ =>
    if consistent D K a U (B ζ) (x ζ) (e ζ) = ∅ then
      (badCoins D K a U (B ζ) (x ζ) (e ζ)).card - (n - a + 1) else 0
  refine ⟨∑ ζ, y ζ, ?_, ?_⟩
  · have hj := pow_sum_le_card_mul_sum_pow (s := (univ : Finset Z)) (f := y)
      (fun _ _ => Nat.zero_le _) 2
    rw [card_univ] at hj
    refine hj.trans (Nat.mul_le_mul_left _ ?_)
    calc ∑ ζ, y ζ ^ 3 ≤ ∑ ζ, (trip D K a U (B ζ) (x ζ)).card := by
          refine sum_le_sum fun ζ _ => ?_
          simp only [y]
          split_ifs with h
          · exact cube_le_trip D K a U (B ζ) (x ζ) (e ζ) h
          · simp
      _ = ∑ q : F × F × F, (univ.filter (fun ζ => q ∈ trip D K a U (B ζ) (x ζ))).card := by
          simp only [card_eq_sum_ones, sum_filter]
          rw [sum_comm]
          simp
      _ ≤ ∑ _q : F × F × F, L ^ 3 * V :=
          sum_le_sum fun q _ => card_trip_le D K a L hL U B x V hV q
      _ = Fintype.card F ^ 3 * (L ^ 3 * V) := by
          rw [sum_const, card_univ, smul_eq_mul, Fintype.card_prod, Fintype.card_prod]
          ring
  · calc ∑ ζ, (if consistent D K a U (B ζ) (x ζ) (e ζ) = ∅ then
          (badCoins D K a U (B ζ) (x ζ) (e ζ)).card else 0)
        ≤ ∑ ζ, ((n - a + 1) + y ζ) := by
          refine sum_le_sum fun ζ _ => ?_
          simp only [y]
          split_ifs <;> omega
      _ = Fintype.card Z * (n - a + 1) + ∑ ζ, y ζ := by
          rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul]

end Chain

end Beep
