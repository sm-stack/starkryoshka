import Refine.ClaimRaw
import Refine.AirW4

/-! `claimFields` copies the words `98 .. 205`. -/

namespace Refine

open Tarn Tarn.Surface Refine.Exec Refine.AirW

theorem and127 {k : Nat} (h : k < 128) : wand k 127 = k := by
  rw [show (127 : Nat) = 2 ^ 7 - 1 from rfl]; exact Nat.and_two_pow_sub_one_of_lt_two_pow h

theorem claimFields_get {s c s' : Array Nat} {cd : Call} (hs : s.size = 402)
    (e : StageB.Claim.claimFields s c cd = .ok s') : ∀ j, j < 108 → s'[98 + j]! = c[98 + j]! := by
  unfold StageB.Claim.claimFields at e
  obtain ⟨x, hx, e1⟩ := run_bind_ok e
  have ef := run_pure_ok e1
  subst ef
  have L := forIn_inv0 (fun i (st : Array Nat) => st.size = 402 ∧ ∀ j, j < 4 * i → st[98 + j]! = c[98 + j]!)
    ⟨hs, fun _ h => absurd h (by omega)⟩ ?_ hx
  · exact L.2
  intro i st q hi ⟨g1, g3⟩ hq
  have hq := run_pure_ok hq
  have w0 : wmul 4 i = 4 * i := wmul_small (by omega)
  have ok : StageB.C.ok = 98 := rfl
  have wt : ∀ t, t < 4 → wadd (wadd StageB.C.ok t) (wand (wmul 4 i) 127) = 98 + (4 * i + t) := by
    intro t ht
    rw [ok, w0, and127 (by omega), wadd_small (a := 98) (b := t) (by omega),
      wadd_small (a := 98 + t) (b := 4 * i) (by omega)]; omega
  simp only [read_eq] at hq
  rw [wt 0 (by decide), wt 1 (by decide), wt 2 (by decide), wt 3 (by decide)] at hq
  subst hq
  have z : ∀ (t : Array Nat), t.size = 402 → ∀ k, k < 4 → 98 + (4 * i + k) < t.size := fun t ht k hk => by
    rw [ht]; omega
  refine ⟨_, rfl, by simp only [Exec.size_set, g1], fun j hj => ?_⟩
  by_cases hj' : j < 4 * i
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

end Refine
