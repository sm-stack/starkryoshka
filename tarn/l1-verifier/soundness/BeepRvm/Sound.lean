import BeepRvm.Protocol

/-!
# Soundness of the Stage B game

Five events cover every accepting outcome on a false statement:

* `E1`: the PIOP accepts a claim satisfied by a consistent list codeword;
* `E2`: round 0 turns a doomed state into a live one (`round_bound`);
* `E3`: the round-1 commitment revives the state (pretender, queries with
  proof of work, or the `γ` batching);
* `E4`: round 1 turns a doomed state into a live one (`round_bound`);
* `E5`: the final polynomial passes the queries with proof of work.
-/

open Finset

namespace BeepRvm

open Beep

set_option linter.unusedSectionVars false

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {P : Shape}

section Lin

lemma ip_sum_left {ι β : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ} (s : Finset β)
    (f : β → ι → Fin K → F) (c : ι → Fin K → F) :
    ip (∑ b ∈ s, f b) c = ∑ b ∈ s, ip (f b) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ip]
  | insert b s hb ih => rw [sum_insert hb, sum_insert hb, ip_add_left, ih]

lemma ip_smul_left' {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ} (a : F) (W c : ι → Fin K → F) :
    ip (a • W) c = a * ip W c := ip_smul_left W c a

end Lin


/-- The batched claim difference is the `δ`-batch of the differences. -/
lemma ip_W0_sub (M : Model F P) (c : Rows P.k0 → Fin P.K0 → F) (θ : PiopCoins F P)
    (o : Fin P.No → F) :
    ip (W0 M θ) c - v0 M θ.2.2.2 o = ∑ s : Fin (P.No + P.Nc), θ.2.2.2 ^ (s : ℕ) *
      Fin.append (fun i => ip (M.Op θ.2.2.1 i) c - o i)
        (fun j => ip (M.ClaimW j) c - M.claimVal j) s := by
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd, W0, v0,
    ip_add_left, ip_sum_left, ip_smul_left', mul_sub, sum_sub_distrib]
  ring

/-- **PIOP soundness** for one invalid codeword, over the PIOP coins:
`|F| · #bad ≤ (C - 1 + ℓ + ℓ D + (No + Nc - 1)) |F|^(2ℓ+2)`. -/
theorem piop_bound (M : Model F P) (Pr : Prover F P) (z : OodS F P)
    (c : Rows P.k0 → Fin P.K0 → F) (hc : ¬ Valid M c) :
    Fintype.card F * (univ.filter (fun θ : PiopCoins F P => piopOk M Pr z θ ∧
      ip (W0 M θ) c = v0 M θ.2.2.2 (Pr.opens z θ.1 θ.2.1 θ.2.2.1))).card ≤
      (P.C - 1 + P.ℓ + P.ℓ * P.Dz + (P.No + P.Nc - 1)) *
        (Fintype.card F * (Fintype.card F ^ P.ℓ * (Fintype.card F ^ P.ℓ * Fintype.card F))) := by
  classical
  set N := Fintype.card F
  let o : PiopCoins F P → Fin P.No → F := fun θ => Pr.opens z θ.1 θ.2.1 θ.2.2.1
  let d : PiopCoins F P → Fin (P.No + P.Nc) → F := fun θ =>
    Fin.append (fun i => ip (M.Op θ.2.2.1 i) c - o θ i)
      (fun j => ip (M.ClaimW j) c - M.claimVal j)
  let g : F → (Fin P.ℓ → Bool) → F := fun α x => ∑ j : Fin P.C, α ^ (j : ℕ) * M.Cons c x j
  let G : F → (Fin P.ℓ → F) → F := fun α r => M.Term α r (fun i => ip (M.Op r i) c)
  -- a fixed failing constraint row, if any
  let bad0 : Prop := ∃ x j, M.Cons c x j ≠ 0
  let x0 : Fin P.ℓ → Bool := if h : bad0 then h.choose else fun _ => false
  have hx0 : bad0 → (fun j => M.Cons c x0 j) ≠ 0 := by
    intro h
    simp only [x0, dif_pos h]
    obtain ⟨j, hj⟩ := h.choose_spec
    exact fun h0 => hj (congrFun h0 j)
  let EB : PiopCoins F P → Prop := fun θ =>
    d θ ≠ 0 ∧ ∑ s : Fin (P.No + P.Nc), θ.2.2.2 ^ (s : ℕ) * d θ s = 0
  let EA : PiopCoins F P → Prop := fun θ =>
    bad0 ∧ ∑ j : Fin P.C, θ.1 ^ (j : ℕ) * M.Cons c x0 j = 0
  let ER : PiopCoins F P → Prop := fun θ =>
    g θ.1 ≠ 0 ∧ ∑ x, eqB θ.2.1 x * g θ.1 x = 0
  let EZ : PiopCoins F P → Prop := fun θ =>
    ∑ x, eqB θ.2.1 x * g θ.1 x ≠ 0 ∧
      zcFinal P.ℓ θ.2.1 0 (Pr.zc z θ.1 θ.2.1 θ.2.2.1) θ.2.2.1 = G θ.1 θ.2.2.1
  have hG : ∀ α x, G α (boolPt x) = g α x := fun α x => M.hBool c α x
  have hcover : ∀ θ, (piopOk M Pr z θ ∧ ip (W0 M θ) c = v0 M θ.2.2.2 (o θ)) →
      (EB θ ∨ EA θ) ∨ (ER θ ∨ EZ θ) := by
    rintro θ ⟨hok, hv⟩
    have hsum : ∑ s : Fin (P.No + P.Nc), θ.2.2.2 ^ (s : ℕ) * d θ s = 0 := by
      rw [← ip_W0_sub, hv, sub_self]
    by_cases hcl : ∀ j, ip (M.ClaimW j) c = M.claimVal j
    · have hb : bad0 := by
        by_contra hb
        apply hc
        refine ⟨fun x j => ?_, hcl⟩
        by_contra h0
        exact hb ⟨x, j, h0⟩
      by_cases ha : ∑ j : Fin P.C, θ.1 ^ (j : ℕ) * M.Cons c x0 j = 0
      · left; right; exact ⟨hb, ha⟩
      have hg0 : g θ.1 ≠ 0 := fun h0 => ha (by simpa [g] using congrFun h0 x0)
      by_cases hr : ∑ x, eqB θ.2.1 x * g θ.1 x = 0
      · right; left; exact ⟨hg0, hr⟩
      by_cases hz : zcFinal P.ℓ θ.2.1 0 (Pr.zc z θ.1 θ.2.1 θ.2.2.1) θ.2.2.1 = G θ.1 θ.2.2.1
      · right; right; exact ⟨hr, hz⟩
      · left; left
        refine ⟨fun h0 => hz ?_, hsum⟩
        have hopen : o θ = fun i => ip (M.Op θ.2.2.1 i) c := by
          funext i
          have := congrFun h0 (Fin.castAdd P.Nc i)
          simp only [d, Fin.append_left, Pi.zero_apply, sub_eq_zero] at this
          exact this.symm
        rw [show zcFinal P.ℓ θ.2.1 0 (Pr.zc z θ.1 θ.2.1 θ.2.2.1) θ.2.2.1 =
          M.Term θ.1 θ.2.2.1 (o θ) from hok, hopen]
    · push Not at hcl
      obtain ⟨j, hj⟩ := hcl
      left; left
      refine ⟨fun h0 => hj ?_, hsum⟩
      have := congrFun h0 (Fin.natAdd P.No j)
      simpa [d, Fin.append_right, sub_eq_zero] using this
  -- counts
  have cB : (univ.filter EB).card ≤ N * (N ^ P.ℓ * (N ^ P.ℓ * (P.No + P.Nc - 1))) := by
    have h := card_filter_prod_le EB (Fintype.card (Fin P.ℓ → F) *
      (Fintype.card (Fin P.ℓ → F) * (P.No + P.Nc - 1))) fun α =>
      card_filter_prod_le _ _ fun ρ => card_filter_prod_le _ _ fun r => by
        by_cases h0 : d (α, ρ, r, 0) = 0
        · have : ∀ δ : F, d (α, ρ, r, δ) = 0 := fun δ => h0
          simp [EB, this]
        · have hd : ∀ δ : F, d (α, ρ, r, δ) = d (α, ρ, r, 0) := fun δ => rfl
          refine (card_filter_mono fun δ hδ => ?_).trans (card_batch_le h0)
          have := hδ.2
          rw [hd] at this
          exact this
    simpa [Fintype.card_pi, N] using h
  have cA : (univ.filter EA).card ≤ (P.C - 1) * (N ^ P.ℓ * (N ^ P.ℓ * N)) := by
    rw [card_filter_fst (β := (Fin P.ℓ → F) × (Fin P.ℓ → F) × F)
      (fun α : F => bad0 ∧ ∑ j : Fin P.C, α ^ (j : ℕ) * M.Cons c x0 j = 0)]
    simp only [Fintype.card_prod, Fintype.card_pi, prod_const, card_univ, Fintype.card_fin]
    refine Nat.mul_le_mul_right _ ?_
    by_cases hb : bad0
    · exact (card_filter_mono fun α hα => hα.2).trans (card_batch_le (hx0 hb))
    · simp [hb]
  have cR : N * (univ.filter ER).card ≤ P.ℓ * (N * (N ^ P.ℓ * (N ^ P.ℓ * N))) := by
    rw [card_filter_prod, mul_sum]
    calc ∑ α : F, N * (univ.filter (fun q : (Fin P.ℓ → F) × (Fin P.ℓ → F) × F =>
          ER (α, q))).card
        ≤ ∑ _α : F, P.ℓ * N ^ P.ℓ * (N ^ P.ℓ * N) := by
          refine sum_le_sum fun α _ => ?_
          rw [card_filter_fst (β := (Fin P.ℓ → F) × F)
            (fun ρ : Fin P.ℓ → F => g α ≠ 0 ∧ ∑ x, eqB ρ x * g α x = 0)]
          simp only [Fintype.card_prod, Fintype.card_pi, prod_const, card_univ, Fintype.card_fin]
          rw [← mul_assoc]
          refine Nat.mul_le_mul_right _ ?_
          by_cases hg : g α = 0
          · simp [hg]
          · exact (Nat.mul_le_mul_left _ (card_filter_mono fun ρ hρ => hρ.2)).trans
              (card_eq_vanish_le P.ℓ (g α) hg)
      _ = P.ℓ * (N * (N ^ P.ℓ * (N ^ P.ℓ * N))) := by simp [N]; ring
  have cZ : N * (univ.filter EZ).card ≤ P.ℓ * P.Dz * (N * (N ^ P.ℓ * (N ^ P.ℓ * N))) := by
    rw [card_filter_prod, mul_sum]
    calc ∑ α : F, N * (univ.filter (fun q : (Fin P.ℓ → F) × (Fin P.ℓ → F) × F =>
          EZ (α, q))).card
        ≤ ∑ _α : F, ∑ _ρ : Fin P.ℓ → F, P.ℓ * P.Dz * N ^ P.ℓ * N := by
          refine sum_le_sum fun α _ => ?_
          rw [card_filter_prod, mul_sum]
          refine sum_le_sum fun ρ _ => ?_
          rw [card_filter_fst (β := F) (fun r : Fin P.ℓ → F => EZ (α, ρ, r, 0))]
          have key : N * (univ.filter (fun r : Fin P.ℓ → F => EZ (α, ρ, r, 0))).card ≤
              P.ℓ * P.Dz * N ^ P.ℓ := by
            by_cases h0 : ∑ x, eqB ρ x * g α x = 0
            · simp [EZ, h0]
            · refine (Nat.mul_le_mul_left _ (card_filter_mono fun r hr => hr.2)).trans ?_
              refine zc_sound P.ℓ (G α) (M.hDeg c α) ρ 0 (Pr.zc z α ρ) (Pr.hzc z α ρ) ?_
              simp only [hG]; exact Ne.symm h0
          calc N * ((univ.filter (fun r : Fin P.ℓ → F => EZ (α, ρ, r, 0))).card *
                Fintype.card F)
              = N * (univ.filter (fun r : Fin P.ℓ → F => EZ (α, ρ, r, 0))).card * N := by ring
            _ ≤ P.ℓ * P.Dz * N ^ P.ℓ * N := Nat.mul_le_mul_right _ key
      _ = P.ℓ * P.Dz * (N * (N ^ P.ℓ * (N ^ P.ℓ * N))) := by simp [N]; ring
  calc N * (univ.filter (fun θ : PiopCoins F P => piopOk M Pr z θ ∧
        ip (W0 M θ) c = v0 M θ.2.2.2 (Pr.opens z θ.1 θ.2.1 θ.2.2.1))).card
      ≤ N * (((univ.filter EB).card + (univ.filter EA).card) +
          ((univ.filter ER).card + (univ.filter EZ).card)) := by
        refine Nat.mul_le_mul_left _ ((card_filter_mono hcover).trans ?_)
        refine (card_filter_or_le _ _).trans (add_le_add ?_ ?_) <;> exact card_filter_or_le _ _
    _ = N * (univ.filter EB).card + N * (univ.filter EA).card +
          (N * (univ.filter ER).card + N * (univ.filter EZ).card) := by ring
    _ ≤ N * (N * (N ^ P.ℓ * (N ^ P.ℓ * (P.No + P.Nc - 1)))) +
          N * ((P.C - 1) * (N ^ P.ℓ * (N ^ P.ℓ * N))) +
          (P.ℓ * (N * (N ^ P.ℓ * (N ^ P.ℓ * N))) +
            P.ℓ * P.Dz * (N * (N ^ P.ℓ * (N ^ P.ℓ * N)))) := by gcongr
    _ = (P.C - 1 + P.ℓ + P.ℓ * P.Dz + (P.No + P.Nc - 1)) *
          (N * (N ^ P.ℓ * (N ^ P.ℓ * N))) := by ring

end BeepRvm
