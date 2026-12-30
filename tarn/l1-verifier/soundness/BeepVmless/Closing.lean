import BeepRvm.Union

/-!
The closing sumcheck. Each message supplies the constant and quadratic
coefficients. The claim fixes the linear coefficient. The final product
is computed from the two tables folded at the very same seven coins.
-/
open Finset Beep

namespace BeepVmless

set_option maxHeartbeats 800000

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

abbrev Table (F : Type) (k : ℕ) := Rows k → Fin 1 → F
abbrev Messages (F : Type) (k : ℕ) := Fin k → Fin 2 → F

def quad (v : F) (m : Fin 2 → F) : Fin 3 → F :=
  ![m 0, v - 2 * m 0 - m 1, m 1]

omit [Fintype F] [DecidableEq F] in
lemma quad_sum (v : F) (m : Fin 2 → F) :
    evalC (quad v m) 0 + evalC (quad v m) 1 = v := by
  simp [evalC, Fin.sum_univ_three, quad]
  ring

def closing : (k : ℕ) → F → Messages F k → (Fin k → F) → F
  | 0, v, _, _ => v
  | k+1, v, m, r =>
    closing k (evalC (quad v (m 0)) (r 0)) (Fin.tail m) (Fin.tail r)

def closes (k : ℕ) (W c : Table F k) (v : F) (m : Messages F k) (r : Fin k → F) : Prop :=
  closing k v m r = ip (foldAll k r W) (foldAll k r c)

instance {k : ℕ} (W c : Table F k) (v : F) (m : Messages F k) (r : Fin k → F) :
    Decidable (closes k W c v m r) := by unfold closes; infer_instance

/-- Each inconsistent step either hits a root of a nonzero quadratic,
or passes an inconsistent claim to the shorter game. -/
theorem closing_sound : ∀ (k : ℕ) (W c : Table F k) (v : F)
    (msgs : (Fin k → F) → Messages F k), CausalZ msgs → v ≠ ip W c →
    Fintype.card F * (univ.filter (fun r => closes k W c v (msgs r) r)).card ≤
      k * 2 * Fintype.card F ^ k
  | 0, W, c, v, msgs, _, hv => by
    simp [closes, closing, foldAll, hv]
  | k+1, W, c, v, msgs, hmsgs, hv => by
    classical
    set N := Fintype.card F
    let p := quad v (msgs 0 0)
    have hm : ∀ r, quad v (msgs r 0) = p := fun r =>
      congrArg _ (hmsgs r 0 0 fun i hi => absurd hi (Fin.not_lt_zero i))
    have hp : p ≠ tcoef W c := by
      intro h
      apply hv
      rw [← quad_sum v (msgs 0 0), show quad v (msgs 0 0) = tcoef W c from h, tcoef_sum]
    let e : F × (Fin k → F) ≃ (Fin (k+1) → F) := Fin.consEquiv fun _ => F
    let next := fun (a : F) (r : Fin k → F) => Fin.tail (msgs (Fin.cons a r))
    have hn : ∀ a, CausalZ (next a) := by
      intro a r r' j hj
      apply hmsgs (Fin.cons a r) (Fin.cons a r') j.succ
      intro i hi
      cases i using Fin.cases with
      | zero => rfl
      | succ i => simp only [Fin.cons_succ]; exact hj i (Fin.succ_lt_succ_iff.mp hi)
    let hit := fun a => evalC (p - tcoef W c) a = 0
    let later := fun q : F × (Fin k → F) =>
      ¬ hit q.1 ∧ closes k (fold q.1 W) (fold q.1 c) (evalC p q.1) (next q.1 q.2) q.2
    have ha : (univ.filter (fun q : F × (Fin k → F) => hit q.1)).card ≤ 2 * N ^ k := by
      rw [card_filter_fst (β := Fin k → F) hit]
      have := card_roots_le univ (sub_ne_zero.mpr hp)
      simpa [Fintype.card_pi, N, hit] using Nat.mul_le_mul_right (Fintype.card (Fin k → F)) this
    have hb : N * (univ.filter later).card ≤ N * (k * 2 * N ^ k) := by
      rw [card_filter_prod, mul_sum]
      calc _ ≤ ∑ _a : F, k * 2 * N ^ k := by
              refine sum_le_sum fun a _ => ?_
              by_cases h : hit a
              · simp [later, h]
              · have hne : evalC p a ≠ ip (fold a W) (fold a c) := by
                  simpa only [hit, evalC_sub, evalC_tcoef, sub_eq_zero] using h
                refine le_trans ?_ (closing_sound k _ _ _ (next a) (hn a) hne)
                exact Nat.mul_le_mul_left _ (card_filter_mono fun _ hq => hq.2)
        _ = _ := by simp [N]
    have cover : ∀ q : F × (Fin k → F), closes (k+1) W c v (msgs (e q)) (e q) →
        hit q.1 ∨ later q := by
      rintro ⟨a,r⟩ h
      by_cases hx : hit a
      · exact Or.inl hx
      refine Or.inr ⟨hx, ?_⟩
      simp only [e, Fin.consEquiv_apply, closes, closing, foldAll, Fin.cons_zero,
        Fin.tail_cons, hm] at h
      exact h
    rw [← card_filter_equiv e]
    refine (Nat.mul_le_mul_left N ((card_filter_mono cover).trans
      (card_filter_or_le _ _))).trans ?_
    rw [mul_add]
    exact (add_le_add (Nat.mul_le_mul_left N ha) hb).trans (le_of_eq (by ring))

/-- A strategy sees the entire old game and the final batch coin, then
only the earlier coins of the seven new rounds. -/
structure CloseProver (F : Type) where
  send : F → (Fin 7 → F) → Messages F 7
  causal : ∀ g, CausalZ (send g)

abbrev Extra (F : Type) := F × (Fin 7 → F)

def finish (p : CloseProver F) (W : F → Table F 7) (c : Table F 7) (v : F → F)
    (q : Extra F) : Prop := closes 7 (W q.1) c (v q.1) (p.send q.1 q.2) q.2

instance (p : CloseProver F) (W : F → Table F 7) (c : Table F 7) (v : F → F)
    (q : Extra F) : Decidable (finish p W c v q) := by unfold finish; infer_instance

lemma finish_bound {d : ℕ} (e : Fin d → F) (he : e ≠ 0) (p : CloseProver F)
    (W : F → Table F 7) (c : Table F 7) (v : F → F)
    (hb : ∀ g, ip (W g) c - v g = ∑ j : Fin d, g ^ (j : ℕ) * e j) :
    (univ.filter (finish p W c v)).card ≤ (d - 1 + 14) * Fintype.card F ^ 7 := by
  classical
  let N := Fintype.card F
  let hit := fun g : F => ∑ j : Fin d, g ^ (j : ℕ) * e j = 0
  let later := fun q : Extra F => ¬ hit q.1 ∧ finish p W c v q
  have ha : (univ.filter (fun q : Extra F => hit q.1)).card ≤ (d - 1) * N ^ 7 := by
    rw [card_filter_fst (β := Fin 7 → F) hit]
    simpa [hit, N, Fintype.card_pi] using Nat.mul_le_mul_right (Fintype.card (Fin 7 → F))
      (card_batch_le he)
  have hl : (univ.filter later).card ≤ 14 * N ^ 7 := by
    apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := F))
    rw [card_filter_prod, mul_sum]
    calc _ ≤ ∑ _g : F, 14 * N ^ 7 := by
           refine sum_le_sum fun g _ => ?_
           by_cases h : hit g
           · simp [later, h]
           have hn : v g ≠ ip (W g) c := fun hv => h ((hb g).symm.trans (sub_eq_zero.mpr hv.symm))
           refine le_trans ?_ (closing_sound 7 (W g) c (v g) (p.send g) (p.causal g) hn)
           exact Nat.mul_le_mul_left _ (card_filter_mono fun _ hq => hq.2)
      _ = _ := by simp
  have cover : ∀ q, finish p W c v q → hit q.1 ∨ later q := by
    intro q h
    by_cases hx : hit q.1
    · exact Or.inl hx
    · exact Or.inr ⟨hx,h⟩
  rw [add_mul]
  exact (card_filter_mono cover).trans ((card_filter_or_le _ _).trans (add_le_add ha hl))

end BeepVmless
