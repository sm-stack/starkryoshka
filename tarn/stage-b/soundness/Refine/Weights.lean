import Refine.Exec
import Queries

/-!
# `weights`, raw (Phase B7b, Mathlib-free)

The table `eq` over five coins is `eqE r 5`, built by doubling: entry `i`
of round `b + 1` is `sub e (times e r_b)` below `2^b` and `times e r_b`
above, `e` being entry `i mod 2^b` of round `b`. Then the first
`32 >>> first` entries are reduced and split into lane words in `wt`.
-/

namespace Refine.Raw

open Tarn Tarn.Surface Refine.Exec

/-- The `eq` table after `b` doublings with coins `r`. -/
def eqE (r : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => StageB.one
  | b + 1, i => if i < 2 ^ b then StageB.sub (eqE r b i) (StageB.times (eqE r b i) (r b))
      else StageB.times (eqE r b (i - 2 ^ b)) (r b)

/-- The coin of doubling `b`. -/
def wcoin (s : Array Nat) (first b : Nat) : Nat := s[wadd (StageB.S.coins 0) (wand (wadd first b) 15)]!

/-- The reduced entry `i`. -/
def eqR (s : Array Nat) (first i : Nat) : Nat := StageB.times1 (eqE (wcoin s first) 5 i) 1

theorem wand31 {x : Nat} (h : x < 32) : wand x 31 = x := by
  rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl]; exact Nat.and_two_pow_sub_one_of_lt_two_pow h

theorem wand_le (x m : Nat) : wand x m ≤ m := Nat.and_le_right

theorem weights_spec {s s' : Array Nat} {first : Nat} {cd : Call}
    (e : StageB.weights s first cd = .ok s') :
    s.size = 370 ∧ s'.size = 370 ∧ wand (wshr first 32) 63 ≤ 32 ∧
      (∀ i, i < 32 → s'[274 + i]! =
        if i < wand (wshr first 32) 63 then eqR s first i else eqE (wcoin s first) 5 i) ∧
      (∀ i, i < wand (wshr first 32) 63 →
        s'[306 + i]! = StageB.lane0 (wshr 160 (eqR s first i)) (wand (wshr 80 (eqR s first i)) StageB.low) ∧
        s'[338 + i]! = StageB.lane2 (wand (eqR s first i) StageB.low) (wand (wshr 80 (eqR s first i)) StageB.low)) ∧
      ∀ k, k < 274 → s'[k]! = s[k]! := by
  unfold StageB.weights at e
  obtain ⟨hsz, e0⟩ := run_guard_ok e
  have hsz : s.size = 370 := by simpa [StageB.S.size] using hsz
  obtain ⟨x, hx, e1⟩ := run_bind_ok e0
  obtain ⟨y, hy, e2⟩ := run_bind_ok e1
  have ef := run_pure_ok e2
  clear e e0 e1 e2
  subst ef
  have hnf : wand (wshr first 32) 63 ≤ 32 := by
    unfold wshr
    split
    · exact Nat.le_trans Nat.and_le_left (Nat.div_le_self _ _)
    · exact Nat.le_trans Nat.and_le_left (by decide)
  -- the doublings
  have L1 : x.1.size = 370 ∧ x.2 = 2 ^ 5 ∧ (∀ i, i < 2 ^ 5 → x.1[274 + i]! = eqE (wcoin s first) 5 i) ∧
      ∀ k, (k < 274 ∨ 306 ≤ k) → x.1[k]! = s[k]! := by
    refine forIn_inv0 (fun b st => st.1.size = 370 ∧ st.2 = 2 ^ b ∧
        (∀ i, i < 2 ^ b → st.1[274 + i]! = eqE (wcoin s first) b i) ∧
        ∀ k, (k < 274 ∨ 306 ≤ k) → st.1[k]! = s[k]!) ⟨?_, rfl, ?_, ?_⟩ ?_ hx
    · exact (Exec.size_set _ _ _).trans hsz
    · intro i hi
      rw [show i = 0 by omega]
      exact get_set_eq _ _ _ (by rw [hsz]; decide)
    · intro k hk
      exact get_set_ne _ _ _ _ (by show 274 + 0 ≠ k; omega)
    intro b ⟨st, size⟩ r hb ⟨h1, h2, h3, h4⟩ hr
    simp only at h1 h2 h3 h4
    have hs16 : size ≤ 16 := h2 ▸ Nat.pow_le_pow_right (n := 2) (by decide) (show b ≤ 4 by omega)
    have hs1 : 1 ≤ size := h2 ▸ Nat.one_le_two_pow
    have hsucc : 2 ^ (b + 1) = 2 * size := by rw [Nat.pow_succ, h2]; omega
    obtain ⟨z, hz, er⟩ := run_bind_ok hr
    have er := run_pure_ok er
    subst er
    have hcoin : StdDo.uncheckedRead st (wadd (StageB.S.coins 0) (wand (wadd first b) 15)) = wcoin s first b := by
      rw [read_eq]; unfold wcoin
      have := wand_le (wadd first b) 15
      have hc : wadd (StageB.S.coins 0) (wand (wadd first b) 15) = 105 + wand (wadd first b) 15 :=
        wadd_small (by show 105 + 0 + _ < _; omega)
      rw [hc]; exact h4 _ (by omega)
    rw [hcoin] at hz
    have h31 : wand size 31 = size := wand31 (by omega)
    rw [h31] at hz
    -- the inner loop
    have L := forIn_inv0 (fun k st' => st'.size = 370 ∧
        (∀ i, i < k → st'[274 + i]! = StageB.sub (eqE (wcoin s first) b i)
            (StageB.times (eqE (wcoin s first) b i) (wcoin s first b)) ∧
          st'[274 + (i + size)]! = StageB.times (eqE (wcoin s first) b i) (wcoin s first b)) ∧
        (∀ i, k ≤ i → i < size → st'[274 + i]! = eqE (wcoin s first) b i) ∧
        ∀ k, (k < 274 ∨ 306 ≤ k) → st'[k]! = s[k]!)
      ⟨h1, fun i h => absurd h (Nat.not_lt_zero _), fun i _ hi => h3 i (h2 ▸ hi), h4⟩ ?_ hz
    · obtain ⟨g1, g2, -, g4⟩ := L
      refine ⟨_, rfl, g1, ?_, ?_, g4⟩
      · show wshl 1 size = 2 ^ (b + 1)
        unfold wshl; rw [if_t (by decide), hsucc]; omega
      · intro i hi
        show z[274 + i]! = eqE (wcoin s first) (b + 1) i
        unfold eqE
        rw [h2.symm]
        by_cases hlt : i < size
        · rw [if_t hlt]; exact (g2 i hlt).1
        · rw [if_f hlt]
          have := (g2 (i - size) (by omega)).2
          rwa [show i - size + size = i by omega] at this
    intro k st' r' hk ⟨g1, g2, g3, g4⟩ hr'
    have hr' := run_pure_ok hr'
    subst hr'
    have hv : StdDo.uncheckedRead st' (wadd (StageB.S.eq 0) (wmod k 16)) = eqE (wcoin s first) b k := by
      rw [read_eq, show wmod k 16 = k from by unfold wmod; rw [if_f (by decide)]; omega,
        show wadd (StageB.S.eq 0) k = 274 + k from wadd_small (by show 274 + 0 + k < _; omega)]
      exact g3 k (Nat.le_refl _) hk
    have p1 : wadd (StageB.S.eq 0) (wand (wadd k size) 31) = 274 + (k + size) := by
      rw [show wadd k size = k + size from wadd_small (by omega), wand31 (by omega)]
      exact wadd_small (by show 274 + 0 + _ < _; omega)
    have p2 : wadd (StageB.S.eq 0) (wmod k 16) = 274 + k := by
      rw [show wmod k 16 = k from by unfold wmod; rw [if_f (by decide)]; omega]
      exact wadd_small (by show 274 + 0 + k < _; omega)
    refine ⟨_, rfl, ?_⟩
    rw [hv, p1, p2]
    refine ⟨by rw [Exec.size_set, Exec.size_set]; exact g1, ?_, ?_, ?_⟩
    · intro i hi
      by_cases e : i = k
      · subst e
        refine ⟨get_set_eq _ _ _ (by rw [Exec.size_set]; omega), ?_⟩
        rw [get_set_ne _ _ _ _ (by omega), get_set_eq _ _ _ (by omega)]
      · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega),
          get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega)]
        exact g2 i (by omega)
    · intro i hi1 hi2
      rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega)]
      exact g3 i (by omega) hi2
    · intro k' hk'
      rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega)]
      exact g4 k' hk'
  obtain ⟨a1, -, a3, a4⟩ := L1
  -- the reductions
  have L2 := forIn_inv0 (fun i st => st.size = 370 ∧
      (∀ j, j < i → st[274 + j]! = eqR s first j ∧
        st[306 + j]! = StageB.lane0 (wshr 160 (eqR s first j)) (wand (wshr 80 (eqR s first j)) StageB.low) ∧
        st[338 + j]! = StageB.lane2 (wand (eqR s first j) StageB.low) (wand (wshr 80 (eqR s first j)) StageB.low)) ∧
      (∀ j, i ≤ j → j < 32 → st[274 + j]! = eqE (wcoin s first) 5 j) ∧
      ∀ k, k < 274 → st[k]! = s[k]!)
    ⟨a1, fun j h => absurd h (Nat.not_lt_zero _), fun j _ hj => a3 j (by omega),
      fun k hk => a4 k (Or.inl hk)⟩ ?_ hy
  · obtain ⟨g1, g2, g3, g4⟩ := L2
    refine ⟨hsz, g1, hnf, ?_, fun i hi => (g2 i hi).2, g4⟩
    intro i hi
    by_cases h : i < wand (wshr first 32) 63
    · rw [if_t h]; exact (g2 i h).1
    · rw [if_f h]; exact g3 i (by omega) hi
  intro i st r hi ⟨g1, g2, g3, g4⟩ hr
  have hr := run_pure_ok hr
  subst hr
  have q1 : StageB.S.eq (wand i 31) = 274 + i := by
    rw [wand31 (by omega)]; exact wadd_small (by omega)
  have q2 : StageB.S.wt (wand i 31) = 306 + i := by
    rw [wand31 (by omega)]; exact wadd_small (by omega)
  have q3 : StageB.S.wt (wadd 32 (wand i 31)) = 338 + i := by
    rw [wand31 (by omega), show wadd 32 i = 32 + i from wadd_small (by omega)]
    exact (wadd_small (by omega)).trans (by omega)
  have hv : StdDo.uncheckedRead st (StageB.S.eq (wand i 31)) = eqE (wcoin s first) 5 i := by
    rw [read_eq, q1]; exact g3 i (Nat.le_refl _) (by omega)
  refine ⟨_, rfl, ?_⟩
  rw [hv, q1, q2, q3]
  refine ⟨by rw [Exec.size_set, Exec.size_set, Exec.size_set]; exact g1, ?_, ?_, ?_⟩
  · intro j hj
    by_cases e : j = i
    · subst e
      refine ⟨?_, ?_, ?_⟩
      · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega),
          get_set_eq _ _ _ (by omega)]; rfl
      · rw [get_set_ne _ _ _ _ (by omega), get_set_eq _ _ _ (by rw [Exec.size_set]; omega)]; rfl
      · rw [get_set_eq _ _ _ (by rw [Exec.size_set, Exec.size_set]; omega)]; rfl
    · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega),
        get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega),
        get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega)]
      exact g2 j (by omega)
  · intro j hj1 hj2
    rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega)]
    exact g3 j (by omega) hj2
  · intro k hk
    rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega)]
    exact g4 k hk

end Refine.Raw
