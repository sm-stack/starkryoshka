import Refine.AirW4

/-!
# `airCheck` over words (Phase B7c, Leg C, Mathlib-free)

`airFields_word` (the copy of `c[98 .. 293]`) and `airCheck_word`: the
verdict `airCheck` leaves in slot 98 is `c[98] &&& weq` of the canonical
forms of the batched constraint word and the claim `c[100]`, the
constraint word being `queryW` after `chainW` after `permW`, over the
arrays after `airFields`, `selectors` and `airPerm`.
-/

namespace Refine.AirW

open Tarn Tarn.Surface Refine.Exec

attribute [local irreducible] StageB.times StageB.sub StageB.wsub StageB.times1 StageB.sum2 StageB.square

theorem and255 {k : Nat} (h : k < 256) : wand k 255 = k := by
  rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl]; exact Nat.and_two_pow_sub_one_of_lt_two_pow h

theorem airFields_word {s c s' : Array Nat} {cd : Call} (hs : s.size = 402)
    (e : StageB.Air.airFields s c cd = .ok s') :
    s'.size = 402 ∧ (∀ i, (i < 98 ∨ 294 ≤ i) → s'[i]! = s[i]!) ∧ ∀ j, j < 196 → s'[98 + j]! = c[98 + j]! := by
  unfold StageB.Air.airFields at e
  obtain ⟨y, hy, e1⟩ := run_bind_ok e
  have e1 := run_pure_ok e1
  subst e1
  have L := forIn_inv0 (fun i (st : Array Nat) => st.size = 402 ∧ (∀ k, (k < 98 ∨ 98 + 4 * i ≤ k) → st[k]! = s[k]!) ∧
      ∀ j, j < 4 * i → st[98 + j]! = c[98 + j]!)
    ⟨hs, fun _ _ => rfl, fun _ h => absurd h (by omega)⟩ ?_ hy
  · obtain ⟨g1, g2, g3⟩ := L
    exact ⟨g1, fun i hi => g2 i (by omega), g3⟩
  intro i st q hi ⟨g1, g2, g3⟩ hq
  have hq := run_pure_ok hq
  have w0 : wmul 4 i = 4 * i := wmul_small (by omega)
  have ok : StageB.C.ok = 98 := rfl
  have wt : ∀ t, t < 4 → wadd (wadd StageB.C.ok t) (wand (wmul 4 i) 255) = 98 + (4 * i + t) := by
    intro t ht
    rw [ok, w0, and255 (by omega), wadd_small (a := 98) (b := t) (by omega),
      wadd_small (a := 98 + t) (b := 4 * i) (by omega)]; omega
  simp only [read_eq] at hq
  rw [wt 0 (by decide), wt 1 (by decide), wt 2 (by decide), wt 3 (by decide)] at hq
  subst hq
  have z : ∀ (t : Array Nat), t.size = 402 → ∀ k, k < 4 → 98 + (4 * i + k) < t.size := fun t ht k hk => by
    rw [ht]; omega
  refine ⟨_, rfl, by simp only [Exec.size_set, g1], fun k hk => ?_, fun j hj => ?_⟩
  · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega),
      get_set_ne _ _ _ _ (by omega)]; exact g2 k (by omega)
  · by_cases hj' : j < 4 * i
    · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega),
        get_set_ne _ _ _ _ (by omega)]; exact g3 j hj'
    · have s1 : (st.set! (98 + (4 * i + 0)) c[98 + (4 * i + 0)]!).size = 402 := by rw [Exec.size_set, g1]
      have s2 : ((st.set! (98 + (4 * i + 0)) c[98 + (4 * i + 0)]!).set! (98 + (4 * i + 1))
          c[98 + (4 * i + 1)]!).size = 402 := by rw [Exec.size_set, s1]
      have s3 : (((st.set! (98 + (4 * i + 0)) c[98 + (4 * i + 0)]!).set! (98 + (4 * i + 1))
          c[98 + (4 * i + 1)]!).set! (98 + (4 * i + 2)) c[98 + (4 * i + 2)]!).size = 402 := by rw [Exec.size_set, s2]
      rcases (by omega : j = 4 * i + 0 ∨ j = 4 * i + 1 ∨ j = 4 * i + 2 ∨ j = 4 * i + 3) with h | h | h | h <;>
        subst h
      · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega),
          get_set_eq _ _ _ (z _ g1 0 (by decide))]
      · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_eq _ _ _ (z _ s1 1 (by decide))]
      · rw [get_set_ne _ _ _ _ (by omega), get_set_eq _ _ _ (z _ s2 2 (by decide))]
      · rw [get_set_eq _ _ _ (z _ s3 3 (by decide))]

/-- **`airCheck` over words.** -/
theorem airCheck_word {c r : Array Nat} {cd : Call} (hmode : c[101]! ≤ 1)
    (e : StageB.Air.airCheck (Array.replicate 402 0) c cd = .ok r) :
    ∃ s0 s1 s2 : Array Nat, s0.size = 402 ∧ (∀ j, j < 196 → s0[98 + j]! = c[98 + j]!) ∧
      s1.size = 402 ∧ (∀ i, 72 ≤ i → (i < 293 ∨ 329 ≤ i) → s1[i]! = s0[i]!) ∧
      (∀ k, k < 12 → s1[317 + k]! = selW s0 c[101]! k) ∧
      s2.size = 402 ∧ (∀ i, (i < 329 ∨ 346 ≤ i) → s2[i]! = s1[i]!) ∧
      r[98]! = wand c[98]! (weq (StageB.times1 (queryW s2 (chainW s2 (permW s1) c[101]!) c[101]!) 1)
        (StageB.times1 c[100]! 1)) := by
  unfold StageB.Air.airCheck at e
  obtain ⟨x0, h0, e⟩ := run_bind_ok e
  have h0 := once h0
  obtain ⟨f1, f2, f3⟩ := airFields_word (by simp) h0
  have md : StdDo.uncheckedRead x0 StageB.C.mode = c[101]! := by
    rw [read_eq, show StageB.C.mode = 98 + 3 from rfl, f3 3 (by decide)]
  obtain ⟨x1, h1, e⟩ := run_bind_ok e
  have h1 := once h1
  obtain ⟨g1, g2, g3⟩ := selectors_word f1 (by rw [md]; exact hmode) h1
  rw [md] at g3
  obtain ⟨x2, h2, e⟩ := run_bind_ok e
  obtain ⟨p1, p2, p3⟩ := airPerm_word g1 h2
  obtain ⟨b, hb, e⟩ := run_bind_ok e
  have hb := airChain_word hb
  obtain ⟨x3, h3, e⟩ := run_bind_ok e
  have h3 := once h3
  obtain ⟨q1, q2, q3⟩ := airQuery_word p1 h3
  have e := run_pure_ok e
  subst e
  rw [md] at hb q3
  refine ⟨x0, x1, x2, f1, f3, g1, g2, g3, p1, p2, ?_⟩
  have r98 : x3[98]! = c[98]! := by
    rw [q2 98 (by omega), p2 98 (by omega), g2 98 (by omega) (by omega), f3 0 (by decide)]
  have r100 : x3[100]! = c[100]! := by
    rw [q2 100 (by omega), p2 100 (by omega), g2 100 (by omega) (by omega), f3 2 (by decide)]
  rw [show StageB.C.ok = 98 from rfl, get_set_eq _ _ _ (by rw [q1]; decide), read_eq, read_eq, read_eq,
    st_lit 16 (by decide), show StageB.C.claim = 100 from rfl, r98, r100, q3, hb, read_eq, st_lit 16 (by decide), p3]
  rfl

end Refine.AirW
