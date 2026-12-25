import Refine.Merkle

/-!
# The cursor after `ascend` (Phase B7c, Mathlib-free)

`ascend_spec` is cursor-free. `ascend_cursor` bounds the call-data cursor
`ascend` leaves: the first phase reads `32 n alone` bytes, and each of at
most 31 levels of the second phase reads at most 32 bytes per entry, at
most 15 entries. So the cursor moves forward by less than `2^15`.
-/

namespace Refine.Raw

open Tarn Tarn.Surface Refine.Exec

theorem wiszero_bit {skip : Nat} (h : skip ≤ 1) (x : Nat) :
    wand (wiszero skip) x ≤ 1 ∧ (skip = 1 → wand (wiszero skip) x = 0) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with rfl | rfl
  · refine ⟨Nat.le_trans Nat.and_le_left (by decide), fun h => absurd h (by decide)⟩
  · have : wiszero 1 = 0 := by decide
    rw [this]; exact ⟨by simp [wand], fun _ => by simp [wand]⟩

theorem get_set_le (s : Array Nat) (i v : Nat) : (s.set! i v)[i]! ≤ v := by
  rw [get_set]; split
  · exact Nat.le_refl _
  · rename_i h
    have h' : ¬ i < s.size := fun h' => h ⟨rfl, h'⟩
    simp [getElem!_def, h']

theorem cursor_step {skip x pos P k : Nat} (hs : skip ≤ 1) (hp : pos ≤ P + 32 * k)
    (hP : P + 32 * k + 32 < 2 ^ 200) :
    wand (wiszero skip) x ≤ 1 ∧
      wadd pos (wmul 32 (wsub (wsub 1 (wand (wiszero skip) x)) skip)) ≤ P + 32 * (k + 1) := by
  obtain ⟨h1, h2⟩ := wiszero_bit hs x
  refine ⟨h1, ?_⟩
  generalize wand (wiszero skip) x = q at h1 h2
  have hv : wsub (wsub 1 q) skip ≤ 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hs with rfl | rfl <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1 with rfl | rfl
    · decide
    · decide
    · decide
    · exact absurd (h2 rfl) (by decide)
  generalize wsub (wsub 1 q) skip = v at hv
  have hm : wmul 32 v = 32 * v := by unfold wmul; exact Nat.mod_eq_of_lt (by omega)
  rw [hm, wadd_small (by omega)]; omega

/-- **The cursor of `ascend`.** -/
theorem ascend_cursor {s s' : Array Nat} {round start : Nat} {cd : Call}
    (hn1 : 1 ≤ s[195]!) (hn14 : s[195]! ≤ 14)
    (hinc : ∀ j, j + 1 < s[195]! → s[212 + j]! < s[212 + (j + 1)]!)
    (hstart : start < 2 ^ 199)
    (e : StageB.ascend s round start cd = .ok s') : s'[101]! ≤ start + 29216 := by
  unfold StageB.ascend at e
  rw [withCall_run] at e
  obtain ⟨hsz, e0⟩ := run_guard_ok e
  have hsz : s.size = 370 := by simpa [StageB.S.size] using hsz
  obtain ⟨g, hg, e1⟩ := run_bind_ok e0
  obtain ⟨a, ha, e2⟩ := run_bind_ok e1
  obtain ⟨z, hz, e3⟩ := run_bind_ok e2
  obtain ⟨w, hw, e4⟩ := run_bind_ok e3
  have ef := run_pure_ok e4
  clear e e0 e1 e2 e3 e4
  subst ef
  rw [show s[195]! = StdDo.uncheckedRead s StageB.S.count from rfl] at hn1 hn14 hinc
  generalize StdDo.uncheckedRead s StageB.S.count = n0 at *
  rw [show wand (wsub n0 1) 15 = n0 - 1 by
    rw [show wsub n0 1 = n0 - 1 by unfold wsub; omega, mand15 (n0 - 1) (by omega)]] at hg
  have G := forIn_inv0 (fun i g => 1 ≤ g ∧ g ≤ 16777216 ∧ ∀ j, j < i → g ≤ s[212 + j]! ^^^ s[212 + (j + 1)]!)
    ⟨by decide, by decide, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?gstep hg
  case gstep =>
    intro i g r hi ⟨g1, g2, g3⟩ hr
    have hr := run_pure_ok hr
    subst hr
    refine ⟨_, rfl, ?_⟩
    have q1 : wadd (StageB.S.idx 0) (wand i 15) = 212 + i := by
      rw [mand15 i (by omega)]; exact slot0 212 i (by omega)
    have q2 : wadd (StageB.S.idx 0) (wand (wadd i 1) 15) = 212 + (i + 1) := by
      rw [wadd_small (a := i) (b := 1) (by omega), mand15 (i + 1) (by omega)]; exact slot0 212 _ (by omega)
    try dsimp only
    rw [read_eq, read_eq, q1, q2, show ∀ x y, wxor x y = x ^^^ y from fun _ _ => rfl]
    have hx0 := hinc i (by omega)
    have hne : 1 ≤ s[212 + i]! ^^^ s[212 + (i + 1)]! := by
      rcases Nat.lt_or_ge (s[212 + i]! ^^^ s[212 + (i + 1)]!) 1 with h | h
      · have := eq_of_xor_zero (by omega : s[212 + i]! ^^^ s[212 + (i + 1)]! = 0); omega
      · exact h
    unfold choose wlt
    by_cases c : s[212 + i]! ^^^ s[212 + (i + 1)]! < g
    · rw [if_t c, if_f (by decide)]
      refine ⟨hne, by omega, fun j hj => ?_⟩
      by_cases e : j = i
      · rw [e]; exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_of_lt c) (g3 j (by omega))
    · rw [if_f c, if_t rfl]
      refine ⟨g1, g2, fun j hj => ?_⟩
      by_cases e : j = i
      · rw [e]; omega
      · exact g3 j (by omega)
  obtain ⟨G1, G2, -⟩ := G
  obtain ⟨-, -, A3⟩ := logTwo_spec G1 (by omega) ha
  -- the second phase
  have hT := forIn_inv0 (fun t q => q.2.2.1 ≤ start + 14336 + 480 * t) ?init ?ostep hw
  case init =>
    show wadd start (wmul (wmul 32 n0) a) ≤ start + 14336 + 480 * 0
    have h1 : wmul 32 n0 = 32 * n0 := by unfold wmul; exact Nat.mod_eq_of_lt (by omega)
    have h2 : wmul (32 * n0) a = 32 * n0 * a := by unfold wmul; exact Nat.mod_eq_of_lt (by
      have : 32 * n0 * a ≤ 32 * 14 * 32 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hn14) (by omega)
      omega)
    have : 32 * n0 * a ≤ 32 * 14 * 31 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hn14) (by omega)
    rw [h1, h2, wadd_small (by omega)]; omega
  case ostep =>
    intro t ⟨st, m, pos, hdr⟩ r ht ho hr
    simp only at ho
    obtain ⟨w2, hw2, hr⟩ := run_bind_ok hr
    have hr := run_pure_ok hr
    subst hr
    refine ⟨_, rfl, ?_⟩
    have ht31 : t < 32 := Nat.lt_of_lt_of_le ht (Nat.le_trans Nat.and_le_right (by decide))
    have hI := forIn_inv0 (fun k q => q.2.2.1 ≤ 1 ∧ q.2.1 ≤ pos + 32 * k) ⟨Nat.zero_le _, Nat.le_refl _⟩
      ?istep hw2
    case istep =>
      intro k ⟨st', pos', skip, written, index⟩ r hk hi hr
      simp only at hi
      obtain ⟨d, hd, hr⟩ := run_bind_ok hr
      have hr := run_pure_ok hr
      subst hr
      refine ⟨_, rfl, ?_⟩
      have hk15 : k < 16 := Nat.lt_of_lt_of_le hk (Nat.le_trans Nat.and_le_right (by decide))
      try dsimp only
      exact cursor_step hi.1 hi.2 (by omega)
    have hk15 : wand (st, m, pos, hdr).2.1 15 ≤ 15 := Nat.and_le_right
    try dsimp only
    have := hI.2
    omega
  obtain ⟨st, m, pos, hdr⟩ := w
  simp only at hT
  have hl : wand (wsub (wsub 22 round) a) 31 ≤ 31 := Nat.and_le_right
  try dsimp only
  simp only [show StageB.S.ok = 98 from rfl, show StageB.S.cursor = 101 from rfl, read_eq]
  exact Nat.le_trans (get_set_le _ _ _) (by omega)

end Refine.Raw
