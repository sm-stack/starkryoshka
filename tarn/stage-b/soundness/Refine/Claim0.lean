import Refine.Horner2
import Refine.Exec
import Refine.Lim
import Claims

/-!
# The claim value: the openings in `δ` (Phase B7c)

`openingSum_spec`: `Claim.openingSum c d start` appends the 89 openings of
`c`, highest first, to a Horner sum in `d`: the result is canonical and is
`start d^89 + ∑_{i<89} o_i d^i` in `F`.
-/

namespace Refine

open Tarn Tarn.Surface Refine.Exec StageB.Bounds Finset

theorem open_index {i : ℕ} (hi : i < 89) : Tarn.wsub (StageB.C.opens 88) i = 204 + (88 - i) := by
  rw [show StageB.C.opens 88 = 292 from rfl]; unfold Tarn.wsub; omega

theorem openingSum_spec {c : Array ℕ} {d start v : ℕ} {cd : Call}
    (hd : Lim 0xffffffff00000001 d) (hs : Lim 0x40000000000000000 start)
    (ho : ∀ i < 89, l0 c[204 + i]! < 2 ^ 80)
    (e : StageB.Claim.openingSum c d start cd = .ok v) :
    Lim 0xffffffff00000001 v ∧
      toF v = toF start * toF d ^ 89 + ∑ i ∈ range 89, toF c[204 + i]! * toF d ^ i := by
  unfold StageB.Claim.openingSum StdDo.run at e
  delta StdDo.Action at e
  simp only [bind, pure, StdDo.run, Pure.runIf, seq_run, ret_run, throw, throwThe, forIn,
    forLoop_run, finish_run, bind_ok_step, keccakPacked_run, loadWord_eq, read_eq,
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at e
  obtain ⟨⟨a0, a1, a2⟩, hv, e⟩ := bind_eq_ok.1 e
  simp only [Except.ok.injEq] at e
  subst e
  have := loopExc_inv 89 _ (fun i (a : ℕ × ℕ × ℕ) => a.1 < 0x40000000000000000 ∧
      a.2.1 < 0x40000000000000000 ∧ a.2.2 < 0x40000000000000000 ∧ (0 < i → a.1 < 0xffffffff00000001 ∧
        a.2.1 < 0xffffffff00000001 ∧ a.2.2 < 0xffffffff00000001) ∧
      lift3 a.1 a.2.1 a.2.2 = toF start * toF d ^ i + ∑ k ∈ range i, toF c[204 + (89 - i + k)]! * toF d ^ k) ?_ 89
    _ le_rfl ⟨hs.1, hs.2.1, hs.2.2, fun h => absurd h (Nat.lt_irrefl 0), by simp [toF]; rfl⟩ (a0, a1, a2) hv
  · obtain ⟨-, -, -, b, hl⟩ := this
    obtain ⟨b0, b1, b2⟩ := b (by decide)
    simp only at b0 b1 b2 hl
    have ej : StageB.join a0 a1 a2 = reg a0 a1 a2 := by
      rw [show StageB.join a0 a1 a2 = Tarn.wor (Tarn.wor (Tarn.wshl 160 a0) (Tarn.wshl 80 a1)) a2 from rfl,
        or3 (by omega) (by omega) (by omega)]
    refine ⟨ej ▸ lim_reg b0 b1 b2 (by norm_num), ?_⟩
    rw [toF_join (by omega) (by omega) (by omega), hl]
    simp only [Nat.sub_self, Nat.zero_add]
  · intro i st hi hI r hr
    subst hr
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · cases ht
    simp only [Except.ok.injEq, ForInStep.yield.injEq] at ht
    subst ht
    have hidx : 0 + (89 - min (89 - i) 89) * 1 = i := by omega
    rw [hidx, open_index hi]
    obtain ⟨b0, b1, b2, -, hl⟩ := hI
    have step := horner_add (a0 := st.1) (a1 := st.2.1) (a2 := st.2.2) (r := c[204 + (88 - i)]!) b0 b1 b2
      hd (ho (88 - i) (by omega))
    simp only [] at step
    obtain ⟨c0, c1, c2, step⟩ := step
    dsimp only
    refine ⟨by omega, by omega, by omega, fun _ => ⟨c0, c1, c2⟩, ?_⟩
    rw [step, hl, sum_range_succ', add_mul, sum_mul]
    have hs : ∑ k ∈ range i, toF c[204 + (89 - (i + 1) + (k + 1))]! * toF d ^ (k + 1) =
        ∑ k ∈ range i, toF c[204 + (89 - i + k)]! * toF d ^ k * toF d :=
      sum_congr rfl fun k _ => by rw [show 89 - (i + 1) + (k + 1) = 89 - i + k by omega, pow_succ]; ring
    rw [hs, show 89 - (i + 1) + 0 = 88 - i by omega, pow_zero, mul_one, pow_succ]
    ring

/-- Whether pin `u` of the mode is a claim. -/
def pinOn (mode u : ℕ) : Bool := StageB.pins[(87 * mode + u) % 174]! != 0

/-- The pin Horner sum after `i` turns. -/
noncomputable def pinH (c : Array ℕ) (mode : ℕ) (d : F) (start : F) : ℕ → F
  | 0 => start
  | i + 1 => if pinOn mode (86 - i) then pinH c mode d start i * d + toF c[116 + (86 - i)]! else
      pinH c mode d start i

theorem pinSum_spec {c : Array ℕ} {mode d start v : ℕ} {cd : Call} (hm : mode < 2)
    (hd : Lim 0xffffffff00000001 d) (hs : Lim 0xffffffff00000001 start)
    (hc : ∀ u < 87, Lim 0x10000000000000000 c[116 + u]!)
    (e : StageB.Claim.pinSum c mode d start cd = .ok v) :
    Lim 0x20000000000000000 v ∧ toF v = pinH c mode (toF d) (toF start) 87 := by
  unfold StageB.Claim.pinSum StdDo.run at e
  delta StdDo.Action at e
  simp only [bind, pure, StdDo.run, Pure.runIf, seq_run, ret_run, throw, throwThe, forIn,
    forLoop_run, finish_run, bind_ok_step, keccakPacked_run, loadWord_eq, read_eq,
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at e
  obtain ⟨a, hv, e⟩ := bind_eq_ok.1 e
  simp only [Except.ok.injEq] at e
  subst e
  have := loopExc_inv 87 _ (fun i (a : ℕ) => Lim 0x20000000000000000 a ∧
      toF a = pinH c mode (toF d) (toF start) i) ?_ 87 _ le_rfl
    ⟨hs.mono (by norm_num), rfl⟩ a hv
  · exact this
  · intro i st hi hI r hr
    have hidx : 0 + (87 - min (87 - i) 87) * 1 = i := by omega
    rw [hidx] at hr
    have h1 : Tarn.wsub 86 i = 86 - i := by unfold Tarn.wsub; omega
    have h2 : Tarn.wadd (Tarn.wmul 87 mode) (86 - i) = 87 * mode + (86 - i) := by
      unfold Tarn.wmul; rw [Nat.mod_eq_of_lt (by omega)]; exact wadd_small (by omega)
    have h3 : Tarn.wadd (StageB.C.words 1) (86 - i) = 116 + (86 - i) := by
      rw [show StageB.C.words 1 = 116 from rfl]; exact wadd_small (by omega)
    rw [h1, h2, h3] at hr
    have hp : StageB.Claim.pinAt (87 * mode + (86 - i)) cd = .ok StageB.pins[(87 * mode + (86 - i)) % 174]! := rfl
    rw [hp] at hr
    simp only [Except.bind] at hr
    obtain ⟨l, t⟩ := hI
    have ps : pinH c mode (toF d) (toF start) (i + 1) = if pinOn mode (86 - i) then
        pinH c mode (toF d) (toF start) i * toF d + toF c[116 + (86 - i)]! else pinH c mode (toF d) (toF start) i := rfl
    unfold pinOn at ps
    split at hr
    · rename_i hc0
      rw [if_pos hc0] at ps
      subst hr
      refine ⟨fun t ht => (by cases ht), fun t' ht => ?_⟩
      simp only [Except.ok.injEq, ForInStep.yield.injEq] at ht
      subst ht
      have hm := lim_times (l.wide (by norm_num)) (hd.wide (by norm_num))
      have ha := lim_wadd hm.1 (hc (86 - i) (by omega)) (by norm_num)
      refine ⟨ha.1.mono (by norm_num), ?_⟩
      rw [ps, ha.2, hm.2, t]
    · rename_i hc0
      rw [if_neg hc0] at ps
      subst hr
      refine ⟨fun t ht => (by cases ht), fun t' ht => ?_⟩
      simp only [Except.ok.injEq, ForInStep.yield.injEq] at ht
      subst ht
      exact ⟨l, by rw [ps, t]⟩

end Refine
