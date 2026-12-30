import Beep.Basic

/-!
# Stage B PIOP: constraint batching, zerocheck and claim batching

The Stage B verifier (`crates/stage-b-core-pcs/src/verifier.rs`) runs:

1. `α`: batch `C` constraints as `∑ j α^j C_j`;
2. `ρ ∈ F^ℓ`: the zerocheck claim `∑_x eq(ρ, x) G(x) = 0` over `x ∈ {0,1}^ℓ`;
3. `ℓ` rounds: the prover sends the coefficients of `X, …, X^D` of the round
   polynomial `s`; the constant is fixed by `(1 - ρ_j) s(0) + ρ_j s(1) = claim`
   and the next claim is `s(r_j)`;
4. the terminal check `Term α r o = claim` on the claimed openings `o`;
5. `δ`: openings and the linear statement claims are batched with powers of `δ`.

Each step is bounded by a root count: `C - 1`, `ℓ`, `ℓ D` and `N - 1`.
-/

open Finset

namespace Beep

set_option linter.unusedSectionVars false

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

section Batch

/-- A nonzero vector batched with powers of a uniform coin vanishes for at most
`N - 1` coins. -/
lemma card_batch_le {N : ℕ} {e : Fin N → F} (h : e ≠ 0) :
    (univ.filter (fun γ : F => ∑ s : Fin N, γ ^ (s : ℕ) * e s = 0)).card ≤ N - 1 := by
  refine (card_filter_mono fun γ hγ => ?_).trans (card_roots_le univ h)
  simpa [evalC, mul_comm] using hγ

end Batch

section Eq

/-- `eq(ρ, x)` for a boolean point `x`. -/
def eqB {ℓ : ℕ} (ρ : Fin ℓ → F) (x : Fin ℓ → Bool) : F :=
  ∏ i, if x i then ρ i else 1 - ρ i

lemma eqB_cons {ℓ : ℕ} (a : F) (ρ : Fin ℓ → F) (b : Bool) (x : Fin ℓ → Bool) :
    eqB (Fin.cons a ρ : Fin (ℓ + 1) → F) (Fin.cons b x : Fin (ℓ + 1) → Bool) =
      (if b then a else 1 - a) * eqB ρ x := by
  simp [eqB, Fin.prod_univ_succ]

lemma sum_bool_succ {ℓ : ℕ} {M : Type*} [AddCommMonoid M] (f : (Fin (ℓ + 1) → Bool) → M) :
    ∑ x, f x = ∑ x, f (Fin.cons false x) + ∑ x, f (Fin.cons true x) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    add_comm]
  rfl

/-- The `eq`-weighted sum of a nonzero boolean table vanishes for at most
`ℓ |F|^(ℓ-1)` points (`|F| · count ≤ ℓ |F|^ℓ`). -/
lemma card_eq_vanish_le : ∀ (ℓ : ℕ) (g : (Fin ℓ → Bool) → F), g ≠ 0 →
    Fintype.card F * (univ.filter (fun ρ : Fin ℓ → F => ∑ x, eqB ρ x * g x = 0)).card ≤
      ℓ * Fintype.card F ^ ℓ
  | 0, g, h => by
    have hg : g default ≠ 0 := by
      intro h0; apply h; funext x; rw [Subsingleton.elim x default]; exact h0
    have : ∀ ρ : Fin 0 → F, ∑ x, eqB ρ x * g x ≠ 0 := by
      intro ρ
      rw [Fintype.sum_unique]
      have h1 : ∀ x : Fin 0 → Bool, eqB ρ x = 1 := fun x => by simp [eqB]
      have h2 : ∀ x : Fin 0 → Bool, g x = g default := fun x => by rw [Subsingleton.elim x default]
      rw [h1, one_mul, h2]; exact hg
    rw [filter_false_of_mem (fun ρ _ => this ρ)]
    simp
  | ℓ + 1, g, h => by
    classical
    set N := Fintype.card F
    let g0 : (Fin ℓ → Bool) → F := fun x => g (Fin.cons false x)
    let g1 : (Fin ℓ → Bool) → F := fun x => g (Fin.cons true x)
    let A : (Fin ℓ → F) → F := fun ρ => ∑ x, eqB ρ x * g0 x
    let B : (Fin ℓ → F) → F := fun ρ => ∑ x, eqB ρ x * g1 x
    have hsplit : ∀ a ρ, ∑ x, eqB (Fin.cons a ρ : Fin (ℓ + 1) → F) x * g x =
        (1 - a) * A ρ + a * B ρ := by
      intro a ρ
      rw [sum_bool_succ]
      simp only [eqB_cons, A, B, g0, g1, mul_sum, if_false, if_true, Bool.false_eq_true]
      congr 1 <;> refine sum_congr rfl fun x _ => by ring
    -- tail points where both halves vanish
    have hboth : N * (univ.filter (fun ρ : Fin ℓ → F => A ρ = 0 ∧ B ρ = 0)).card ≤
        ℓ * N ^ ℓ := by
      by_cases h0 : g0 = 0
      · have h1 : g1 ≠ 0 := by
          intro h1; apply h; funext x
          rw [← Fin.cons_self_tail x]
          cases x 0
          · exact congrFun h0 _
          · exact congrFun h1 _
        exact (Nat.mul_le_mul_left _ (card_filter_mono fun ρ hρ => hρ.2)).trans
          (card_eq_vanish_le ℓ g1 h1)
      · exact (Nat.mul_le_mul_left _ (card_filter_mono fun ρ hρ => hρ.1)).trans
          (card_eq_vanish_le ℓ g0 h0)
    -- count over (a, tail)
    let e : F × (Fin ℓ → F) ≃ (Fin (ℓ + 1) → F) := Fin.consEquiv fun _ => F
    have hcount : (univ.filter (fun ρ : Fin (ℓ + 1) → F => ∑ x, eqB ρ x * g x = 0)).card ≤
        N * (univ.filter (fun ρ : Fin ℓ → F => A ρ = 0 ∧ B ρ = 0)).card + N ^ ℓ := by
      rw [← card_filter_equiv e]
      have : (univ.filter (fun q : F × (Fin ℓ → F) =>
          ∑ x, eqB (e q) x * g x = 0)).card ≤
          (univ.filter (fun q : F × (Fin ℓ → F) => A q.2 = 0 ∧ B q.2 = 0)).card +
          (univ.filter (fun q : F × (Fin ℓ → F) =>
            ¬ (A q.2 = 0 ∧ B q.2 = 0) ∧ (1 - q.1) * A q.2 + q.1 * B q.2 = 0)).card := by
        refine (card_filter_mono fun q hq => ?_).trans (card_filter_or_le _ _)
        have := hsplit q.1 q.2
        simp only [e, Fin.consEquiv_apply] at hq
        rw [hq] at this
        by_cases hab : A q.2 = 0 ∧ B q.2 = 0
        · exact Or.inl hab
        · exact Or.inr ⟨hab, this.symm⟩
      refine this.trans (add_le_add ?_ ?_)
      · rw [card_filter_prod]; simp [N]
      · refine (card_filter_prod_le' _ 1 fun ρ => ?_).trans (by simp [N, Fintype.card_pi])
        by_cases hab : A ρ = 0 ∧ B ρ = 0
        · simp [hab]
        · -- a linear function of `a` that is not identically zero has one root
          refine card_le_one.mpr fun a ha a' ha' => ?_
          simp only [mem_filter, mem_univ, true_and] at ha ha'
          by_contra hne
          apply hab
          have h1 := ha.2
          have h2 := ha'.2
          have hd : a - a' ≠ 0 := sub_ne_zero.mpr hne
          have hBA : B ρ - A ρ = 0 := by
            have : (a - a') * (B ρ - A ρ) = 0 := by linear_combination h1 - h2
            exact (mul_eq_zero.mp this).resolve_left hd
          have hA : A ρ = 0 := by linear_combination h1 - a * hBA
          exact ⟨hA, by linear_combination hBA + hA⟩
    calc N * (univ.filter (fun ρ : Fin (ℓ + 1) → F => ∑ x, eqB ρ x * g x = 0)).card
        ≤ N * (N * (univ.filter (fun ρ : Fin ℓ → F => A ρ = 0 ∧ B ρ = 0)).card + N ^ ℓ) :=
          Nat.mul_le_mul_left _ hcount
      _ = N * (N * (univ.filter (fun ρ : Fin ℓ → F => A ρ = 0 ∧ B ρ = 0)).card) + N ^ (ℓ + 1) := by
          ring
      _ ≤ N * (ℓ * N ^ ℓ) + N ^ (ℓ + 1) := by gcongr
      _ = (ℓ + 1) * N ^ (ℓ + 1) := by ring

end Eq

section Zerocheck

variable {D : ℕ}

/-- The round polynomial with constant fixed by the `eq`-weighted claim. -/
def roundPoly (ρj claim : F) (msg : Fin D → F) : Fin (D + 1) → F :=
  Fin.cons (claim - ρj * ∑ c, msg c) msg

/-- Coefficients of `X ↦ G (Fin.cons X x)` for every boolean tail `x`. -/
def SliceDeg {ℓ : ℕ} (G : (Fin (ℓ + 1) → F) → F) (D : ℕ) : Prop :=
  ∀ pt : Fin ℓ → F, ∃ coef : Fin (D + 1) → F, ∀ X, G (Fin.cons X pt) = evalC coef X

/-- Every variable of `G` has degree at most `D`. -/
def Deg : (ℓ : ℕ) → ((Fin ℓ → F) → F) → ℕ → Prop
  | 0, _, _ => True
  | ℓ + 1, G, D => SliceDeg G D ∧ ∀ a, Deg ℓ (fun pt => G (Fin.cons a pt)) D

/-- Boolean points as field points. -/
def boolPt {ℓ : ℕ} (x : Fin ℓ → Bool) : Fin ℓ → F := fun i => if x i then 1 else 0

/-- The zerocheck sumcheck. Returns whether the final claim equals `G r`. -/
def zcFinal : (ℓ : ℕ) → (ρ : Fin ℓ → F) → (claim : F) → (msgs : Fin ℓ → Fin D → F) →
    (r : Fin ℓ → F) → F
  | 0, _, claim, _, _ => claim
  | ℓ + 1, ρ, claim, msgs, r =>
      zcFinal ℓ (Fin.tail ρ) (evalC (roundPoly (ρ 0) claim (msgs 0)) (r 0)) (Fin.tail msgs)
        (Fin.tail r)

/-- Messages only depending on earlier coins. -/
def CausalZ {ℓ : ℕ} {β : Type*} (msgs : (Fin ℓ → F) → Fin ℓ → β) : Prop :=
  ∀ r r' j, (∀ i : Fin ℓ, i < j → r i = r' i) → msgs r j = msgs r' j

lemma eval_roundPoly_weighted (ρj claim : F) (msg : Fin D → F) :
    (1 - ρj) * evalC (roundPoly ρj claim msg) 0 + ρj * evalC (roundPoly ρj claim msg) 1 =
      claim := by
  simp only [evalC, roundPoly, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero,
    pow_zero, mul_one, Fin.val_succ, zero_pow (Nat.succ_ne_zero _), mul_zero, sum_const_zero,
    add_zero, one_pow]
  ring

/-- **Zerocheck sumcheck.** If the claim is not the true `eq`-weighted sum,
the final claim equals `G r` for at most `ℓ D |F|^(ℓ-1)` coin vectors. -/
theorem zc_sound : ∀ (ℓ : ℕ) (G : (Fin ℓ → F) → F), Deg ℓ G D → ∀ (ρ : Fin ℓ → F) (claim : F)
    (msgs : (Fin ℓ → F) → Fin ℓ → Fin D → F), CausalZ msgs →
    claim ≠ ∑ x, eqB ρ x * G (boolPt x) →
    Fintype.card F * (univ.filter (fun r : Fin ℓ → F =>
      zcFinal ℓ ρ claim (msgs r) r = G r)).card ≤ ℓ * D * Fintype.card F ^ ℓ
  | 0, G, _, ρ, claim, msgs, _, h => by
    have : ∀ r : Fin 0 → F, zcFinal 0 ρ claim (msgs r) r ≠ G r := by
      intro r
      rw [Fintype.sum_unique] at h
      have h1 : ∀ x : Fin 0 → Bool, eqB ρ x = 1 := fun x => by simp [eqB]
      have hr : ∀ x : Fin 0 → Bool, G (boolPt x) = G r := fun x => by
        rw [Subsingleton.elim (boolPt x) r]
      rw [h1, one_mul, hr] at h
      exact h
    rw [filter_false_of_mem (fun r _ => this r)]
    simp
  | ℓ + 1, G, hG, ρ, claim, msgs, hmsgs, h => by
    classical
    set N := Fintype.card F
    obtain ⟨hslice, hrest⟩ := hG
    let m0 : Fin D → F := msgs 0 0
    have hm0 : ∀ r, msgs r 0 = m0 := fun r =>
      hmsgs r 0 0 fun i hi => absurd hi (Fin.not_lt_zero i)
    -- the true round polynomial
    choose coef hcoef using hslice
    let tcoef : Fin (D + 1) → F := ∑ x : Fin ℓ → Bool, eqB (Fin.tail ρ) x • coef (boolPt x)
    have htrue : ∀ X, evalC tcoef X =
        ∑ x : Fin ℓ → Bool, eqB (Fin.tail ρ) x * G (Fin.cons X (boolPt x)) := by
      intro X
      simp only [tcoef, evalC_sum, evalC_smul, hcoef]
    have hsum : ∑ x, eqB ρ x * G (boolPt x) =
        (1 - ρ 0) * evalC tcoef 0 + ρ 0 * evalC tcoef 1 := by
      rw [htrue, htrue, sum_bool_succ, mul_sum, mul_sum]
      have e0 : ∀ x : Fin ℓ → Bool, boolPt (Fin.cons false x : Fin (ℓ + 1) → Bool) =
          (Fin.cons 0 (boolPt x) : Fin (ℓ + 1) → F) := by
        intro x; funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp [boolPt]
      have e1 : ∀ x : Fin ℓ → Bool, boolPt (Fin.cons true x : Fin (ℓ + 1) → Bool) =
          (Fin.cons 1 (boolPt x) : Fin (ℓ + 1) → F) := by
        intro x; funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp [boolPt]
      have hρ := Fin.cons_self_tail ρ
      congr 1 <;> refine sum_congr rfl fun x _ => ?_
      · rw [e0, ← hρ, eqB_cons]; simp; ring
      · rw [e1, ← hρ, eqB_cons]; simp; ring
    have hne : roundPoly (ρ 0) claim m0 ≠ tcoef := by
      intro heq
      apply h
      rw [hsum, ← heq, eval_roundPoly_weighted]
    -- split the coins as (r0, tail)
    let e : F × (Fin ℓ → F) ≃ (Fin (ℓ + 1) → F) := Fin.consEquiv fun _ => F
    let msgs' : F → (Fin ℓ → F) → Fin ℓ → Fin D → F := fun a r j => msgs (Fin.cons a r) j.succ
    have hmsgs' : ∀ a, CausalZ (msgs' a) := by
      intro a r r' j hj
      refine hmsgs _ _ _ fun i hi => ?_
      cases i using Fin.cases with
      | zero => rfl
      | succ i' => simp only [Fin.cons_succ]; exact hj i' (Fin.succ_lt_succ_iff.mp hi)
    have hcover : ∀ q : F × (Fin ℓ → F), zcFinal (ℓ + 1) ρ claim (msgs (e q)) (e q) = G (e q) →
        evalC (roundPoly (ρ 0) claim m0 - tcoef) q.1 = 0 ∨
          (evalC (roundPoly (ρ 0) claim m0) q.1 ≠ evalC tcoef q.1 ∧
            zcFinal ℓ (Fin.tail ρ) (evalC (roundPoly (ρ 0) claim m0) q.1) (msgs' q.1 q.2) q.2 =
              G (Fin.cons q.1 q.2)) := by
      rintro ⟨a, r⟩ hq
      simp only [e, Fin.consEquiv_apply, zcFinal, Fin.cons_zero, Fin.tail_cons, hm0] at hq
      by_cases hz : evalC (roundPoly (ρ 0) claim m0) a = evalC tcoef a
      · left; rw [evalC_sub, hz, sub_self]
      · right
        refine ⟨hz, ?_⟩
        have : Fin.tail (msgs (Fin.cons a r)) = msgs' a r := rfl
        rw [← this]; exact hq
    have hsub : ∀ a, evalC (roundPoly (ρ 0) claim m0) a ≠ evalC tcoef a →
        N * (univ.filter (fun r : Fin ℓ → F =>
          zcFinal ℓ (Fin.tail ρ) (evalC (roundPoly (ρ 0) claim m0) a) (msgs' a r) r =
            G (Fin.cons a r))).card ≤ ℓ * D * N ^ ℓ := by
      intro a ha
      refine zc_sound ℓ (fun pt => G (Fin.cons a pt)) (hrest a) (Fin.tail ρ) _ (msgs' a)
        (hmsgs' a) ?_
      rw [← htrue]; exact ha
    rw [← card_filter_equiv e]
    have hA : (univ.filter (fun q : F × (Fin ℓ → F) =>
        evalC (roundPoly (ρ 0) claim m0 - tcoef) q.1 = 0)).card ≤ D * N ^ ℓ := by
      rw [card_filter_fst (β := Fin ℓ → F)
        (fun a : F => evalC (roundPoly (ρ 0) claim m0 - tcoef) a = 0)]
      have := card_roots_le univ (sub_ne_zero.mpr hne)
      simp only [Nat.add_sub_cancel] at this
      simpa [Fintype.card_pi, N] using Nat.mul_le_mul_right _ this
    have hB : N * (univ.filter (fun q : F × (Fin ℓ → F) =>
        evalC (roundPoly (ρ 0) claim m0) q.1 ≠ evalC tcoef q.1 ∧
          zcFinal ℓ (Fin.tail ρ) (evalC (roundPoly (ρ 0) claim m0) q.1) (msgs' q.1 q.2) q.2 =
            G (Fin.cons q.1 q.2))).card ≤ N * (ℓ * D * N ^ ℓ) := by
      rw [card_filter_prod, mul_sum]
      calc ∑ a, N * (univ.filter (fun r : Fin ℓ → F =>
            evalC (roundPoly (ρ 0) claim m0) a ≠ evalC tcoef a ∧
              zcFinal ℓ (Fin.tail ρ) (evalC (roundPoly (ρ 0) claim m0) a) (msgs' a r) r =
                G (Fin.cons a r))).card
          ≤ ∑ _a : F, ℓ * D * N ^ ℓ := by
            refine sum_le_sum fun a _ => ?_
            by_cases ha : evalC (roundPoly (ρ 0) claim m0) a = evalC tcoef a
            · simp [ha]
            · exact (Nat.mul_le_mul_left _ (card_filter_mono fun r hr => hr.2)).trans (hsub a ha)
        _ = N * (ℓ * D * N ^ ℓ) := by simp [N]
    calc N * (univ.filter (fun q : F × (Fin ℓ → F) =>
          zcFinal (ℓ + 1) ρ claim (msgs (e q)) (e q) = G (e q))).card
        ≤ N * ((univ.filter (fun q : F × (Fin ℓ → F) =>
            evalC (roundPoly (ρ 0) claim m0 - tcoef) q.1 = 0)).card +
          (univ.filter (fun q : F × (Fin ℓ → F) =>
            evalC (roundPoly (ρ 0) claim m0) q.1 ≠ evalC tcoef q.1 ∧
              zcFinal ℓ (Fin.tail ρ) (evalC (roundPoly (ρ 0) claim m0) q.1) (msgs' q.1 q.2) q.2 =
                G (Fin.cons q.1 q.2))).card) :=
          Nat.mul_le_mul_left _ ((card_filter_mono hcover).trans (card_filter_or_le _ _))
      _ ≤ N * (D * N ^ ℓ) + N * (ℓ * D * N ^ ℓ) := by rw [mul_add]; exact add_le_add (by gcongr) hB
      _ = (ℓ + 1) * D * N ^ (ℓ + 1) := by ring

end Zerocheck

end Beep
