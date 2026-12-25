import Refine.Lanes

/-!
# Ranks of distinct keys (Phase B7b, Mathlib-free)

The `c` drawn keys are distinct and the other slots hold `unused`, above all
keys. The rank of a key, the slots at most it, is between `1` and `c`,
strictly increasing in the key, and so a bijection onto `[1, c]`.
-/

namespace Refine.Raw

open Refine.Exec

/-- An injective map of `[0, n)` into itself is onto. -/
theorem surj_of_inj : ∀ (n : Nat) (f : Nat → Nat), (∀ i, i < n → f i < n) →
    (∀ i j, i < n → j < n → f i = f j → i = j) → ∀ r, r < n → ∃ i, i < n ∧ f i = r
  | 0, _, _, _, r, hr => absurd hr (Nat.not_lt_zero _)
  | n + 1, f, hf, hinj, r, hr => by
    by_cases hm : ∃ m, m < n + 1 ∧ f m = n
    · obtain ⟨m, hm, hfm⟩ := hm
      let g := fun i => if i = m then f n else f i
      have hg : ∀ i, i < n → g i < n := by
        intro i hi
        show (if i = m then f n else f i) < n
        split
        · rename_i h
          have := hf n (by omega)
          have : f n ≠ n := fun e => by have := hinj n m (by omega) hm (e.trans hfm.symm); omega
          omega
        · rename_i h
          have := hf i (by omega)
          have : f i ≠ n := fun e => h (hinj i m (by omega) hm (e.trans hfm.symm))
          omega
      have hginj : ∀ i j, i < n → j < n → g i = g j → i = j := by
        intro i j hi hj e
        simp only [g] at e
        split at e <;> split at e
        · omega
        · rename_i h1 h2; have := hinj n j (by omega) (by omega) e; omega
        · rename_i h1 h2; have := hinj i n (by omega) (by omega) e; omega
        · exact hinj i j (by omega) (by omega) e
      by_cases hrn : r = n
      · exact ⟨m, hm, hfm.trans hrn.symm⟩
      · obtain ⟨i, hi, e⟩ := surj_of_inj n g hg hginj r (by omega)
        simp only [g] at e
        split at e
        · exact ⟨n, by omega, e⟩
        · exact ⟨i, by omega, e⟩
    · exfalso
      have hlt : ∀ i, i < n + 1 → f i < n := by
        intro i hi
        have := hf i hi
        have : f i ≠ n := fun e => hm ⟨i, hi, e⟩
        omega
      obtain ⟨i, hi, e⟩ := surj_of_inj n f (fun i hi => hlt i (by omega))
        (fun i j hi hj e => hinj i j (by omega) (by omega) e) (f n) (hlt n (by omega))
      have := hinj i n (by omega) (by omega) e
      omega

theorem cntLe_mono (a : Nat → Nat) {K K' : Nat} (h : K ≤ K') : ∀ n, cntLe a K n ≤ cntLe a K' n
  | 0 => Nat.le_refl _
  | n + 1 => by
    have := cntLe_mono a h n
    simp only [cntLe]
    split <;> split <;> omega

theorem cntLe_strict (a : Nat → Nat) {K K' : Nat} (h : K ≤ K') :
    ∀ n i, i < n → a i ≤ K' → ¬ a i ≤ K → cntLe a K n < cntLe a K' n
  | 0, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, i, hi, h1, h2 => by
    have hm := cntLe_mono a h n
    simp only [cntLe]
    by_cases hin : i = n
    · subst hin; simp only [h1, h2, ite_true, ite_false]; omega
    · have := cntLe_strict a h n i (by omega) h1 h2
      split <;> split <;> omega

theorem cntLe_pos (a : Nat → Nat) (K : Nat) : ∀ n i, i < n → a i ≤ K → 1 ≤ cntLe a K n
  | 0, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, i, hi, h => by
    simp only [cntLe]
    by_cases hin : i = n
    · subst hin; split <;> omega
    · have := cntLe_pos a K n i (by omega) h; split <;> omega

theorem cntLe_extend (a : Nat → Nat) (K n : Nat) (h : ∀ i, n ≤ i → ¬ a i ≤ K) :
    ∀ m, n ≤ m → cntLe a K m = cntLe a K n
  | 0, hm => by rw [show n = 0 by omega]
  | m + 1, hm => by
    by_cases hnm : n = m + 1
    · rw [hnm]
    · have := cntLe_extend a K n h m (by omega)
      simp only [cntLe]
      rw [if_f (h m (by omega))]; omega

/-- The slots of the sort: `c` keys, then `unused`. -/
def slots (c : Nat) (K : Nat → Nat) (i : Nat) : Nat := if i < c then K i else 0x1fffffff

/-- The setting of the sort. -/
structure Keys (c : Nat) (K : Nat → Nat) : Prop where
  le16 : c ≤ 16
  small : ∀ j, j < c → K j < 2 ^ 27
  inj : ∀ i j, i < c → j < c → K i = K j → i = j

/-- The rank of key `j`. -/
def rk (c : Nat) (K : Nat → Nat) (j : Nat) : Nat := cntLe (slots c K) (K j) 16

namespace Keys

variable {c : Nat} {K : Nat → Nat} (hk : Keys c K)
include hk

theorem slots_lt : ∀ i, i < 16 → slots c K i < 2 ^ 29 := by
  intro i _; unfold slots; split
  · have := hk.small i (by assumption); omega
  · decide

theorem rk_c {j : Nat} (hj : j < c) : rk c K j = cntLe (slots c K) (K j) c :=
  cntLe_extend _ _ _ (fun i hi => by
    unfold slots; rw [if_f (by omega)]; have := hk.small j hj; omega) 16 hk.le16

theorem rk_pos {j : Nat} (hj : j < c) : 1 ≤ rk c K j :=
  cntLe_pos _ _ 16 j (by have := hk.le16; omega) (by unfold slots; rw [if_t hj]; exact Nat.le_refl _)

theorem rk_le {j : Nat} (hj : j < c) : rk c K j ≤ c := by
  rw [hk.rk_c hj]; exact cntLe_le _ _ _

theorem rk_lt {i j : Nat} (hi : i < c) (hj : j < c) (h : K i < K j) : rk c K i < rk c K j := by
  rw [hk.rk_c hi, hk.rk_c hj]
  exact cntLe_strict _ (Nat.le_of_lt h) c j hj (by unfold slots; rw [if_t hj]; exact Nat.le_refl _)
    (by unfold slots; rw [if_t hj]; omega)

theorem rk_inj {i j : Nat} (hi : i < c) (hj : j < c) (h : rk c K i = rk c K j) : i = j := by
  by_cases e : K i = K j
  · exact hk.inj i j hi hj e
  · rcases Nat.lt_or_gt_of_ne e with l | l
    · have := hk.rk_lt hi hj l; omega
    · have := hk.rk_lt hj hi l; omega

/-- Order of ranks is order of keys. -/
theorem lt_of_rk {i j : Nat} (hi : i < c) (hj : j < c) (h : rk c K i < rk c K j) : K i < K j := by
  rcases Nat.lt_or_ge (K i) (K j) with l | l
  · exact l
  · rcases Nat.eq_or_lt_of_le l with e | e
    · obtain rfl := hk.inj i j hi hj e.symm; exact absurd h (Nat.lt_irrefl _)
    · have := hk.rk_lt hj hi e; omega

theorem rk_onto {r : Nat} (hr : r < c) : ∃ j, j < c ∧ rk c K j = r + 1 := by
  obtain ⟨j, hj, e⟩ := surj_of_inj c (fun j => rk c K j - 1)
    (fun j hj => by have := hk.rk_le hj; have := hk.rk_pos hj; omega)
    (fun i j hi hj e => hk.rk_inj hi hj (by
      have := hk.rk_pos hi; have := hk.rk_pos hj; omega)) r hr
  exact ⟨j, hj, by have := hk.rk_pos hj; omega⟩

end Keys

end Refine.Raw
