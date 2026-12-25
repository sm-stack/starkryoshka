import Refine.Transcript

/-!
# The final polynomial at an extension point (Phase B7b)

`StageB.Final.at3 s z` evaluates the packed final polynomial by 128 Horner
steps, coefficient `j` in the lane words `2 j` and `2 j + 1` of `s`.
`at3_spec`: for coefficients with limbs below `2^64` and a canonical `z`,
the result is a canonical register whose element is
`∑ j < 128, c_j z^j` (`horner_step` per turn).
-/

namespace Refine

open Tarn Tarn.Surface Refine.Exec StageB.Bounds Finset

/-- The element of coefficient `j`. -/
noncomputable def coef (c0 c1 c2 : ℕ → ℕ) (j : ℕ) : F := lift3 (c0 j) (c1 j) (c2 j)

theorem at3_index {i : ℕ} (hi : i < 128) :
    Tarn.wadd (StageB.E.pack 0) (Tarn.wand (Tarn.wsub 254 (Tarn.wmul 2 i)) 255) = 2 * (127 - i) := by
  have h2 : Tarn.wmul 2 i = 2 * i := by unfold Tarn.wmul; exact Nat.mod_eq_of_lt (by omega)
  have h3 : Tarn.wsub 254 (2 * i) = 254 - 2 * i := by unfold Tarn.wsub; omega
  rw [h2, h3, show (255 : ℕ) = 2 ^ 8 - 1 from rfl, wand_mask, Nat.mod_eq_of_lt (by omega),
    show StageB.E.pack 0 = 0 from rfl, wadd_small (by omega)]
  omega

/-- **Horner evaluation of the final polynomial.** -/
theorem at3_spec {s : Array ℕ} {z r : ℕ} {cd : Call} (c0 c1 c2 : ℕ → ℕ)
    (hc : ∀ j < 128, c0 j < 0x10000000000000000 ∧ c1 j < 0x10000000000000000 ∧
      c2 j < 0x10000000000000000 ∧ s[2 * j]! = StageB.lane0 (c0 j) (c1 j) ∧
      s[2 * j + 1]! = StageB.lane2 (c2 j) (c1 j))
    (hz : Lim 0xffffffff00000001 z) (e : StageB.Final.at3 s z cd = .ok r) :
    Lim 0xffffffff00000001 r ∧ toF r = ∑ j ∈ range 128, coef c0 c1 c2 j * toF z ^ j := by
  unfold StageB.Final.at3 StdDo.run at e
  delta StdDo.Action at e
  simp only [bind, pure, StdDo.run, Pure.runIf, seq_run, ret_run, throw, throwThe, forIn,
    forLoop_run, finish_run, bind_ok_step, keccakPacked_run, loadWord_eq, read_eq,
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at e
  obtain ⟨⟨a0, a1, a2⟩, hv, e⟩ := bind_eq_ok.1 e
  simp only [Except.ok.injEq] at e
  subst e
  have := loopExc_inv 128 _ (fun i (a : ℕ × ℕ × ℕ) => a.1 < 0xffffffff00000001 ∧
      a.2.1 < 0xffffffff00000001 ∧ a.2.2 < 0xffffffff00000001 ∧
      lift3 a.1 a.2.1 a.2.2 = ∑ j ∈ range i, coef c0 c1 c2 (128 - i + j) * toF z ^ j) ?_ 128
    (0, 0, 0) le_rfl ⟨by norm_num, by norm_num, by norm_num, by simp [lift3]⟩ (a0, a1, a2) hv
  · obtain ⟨b0, b1, b2, hl⟩ := this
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
    have hidx : 0 + (128 - min (128 - i) 128) * 1 = i := by omega
    rw [hidx, at3_index hi]
    obtain ⟨b0, b1, b2, hl⟩ := hI
    obtain ⟨d0, d1, d2, w0, w1⟩ := hc (127 - i) (by omega)
    rw [show 2 * (127 - i) + 1 = 2 * (127 - i) + 1 from rfl] at w1
    rw [show Tarn.wadd (2 * (127 - i)) 1 = 2 * (127 - i) + 1 from wadd_small (by omega), w0, w1]
    have step := horner_step (a0 := st.1) (a1 := st.2.1) (a2 := st.2.2) b0 b1 b2 d0 d1 d2 hz.1 hz.2.1 hz.2.2
    dsimp only at step
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [wmod_p]; exact Nat.mod_lt _ (by decide)
    · simp only [wmod_p]; exact Nat.mod_lt _ (by decide)
    · simp only [wmod_p]; exact Nat.mod_lt _ (by decide)
    · simp only
      rw [step, hl, sum_range_succ', sum_mul]
      have hs : ∑ j ∈ range i, coef c0 c1 c2 (128 - (i + 1) + (j + 1)) * toF z ^ (j + 1) =
          ∑ j ∈ range i, coef c0 c1 c2 (128 - i + j) * toF z ^ j * toF z :=
        sum_congr rfl fun j _ => by rw [show 128 - (i + 1) + (j + 1) = 128 - i + j by omega, pow_succ]; ring
      rw [hs, show 128 - (i + 1) + 0 = 127 - i by omega, pow_zero, mul_one]
      unfold coef; ring

theorem land01 {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) :
    Tarn.wand a b ≤ 1 ∧ (Tarn.wand a b = 1 ↔ a = 1 ∧ b = 1) := by
  unfold Tarn.wand
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
    decide

theorem weq_le (a b : ℕ) : Tarn.weq a b ≤ 1 := by unfold Tarn.weq; split <;> omega

theorem weq_one {a b : ℕ} (h : Tarn.weq a b = 1) : a = b := by
  unfold Tarn.weq at h; split at h <;> first | assumption | omega

theorem lor01 {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) : Tarn.wor a b ≤ 1 := by
  unfold Tarn.wor
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
    decide

theorem wlt_le (a b : ℕ) : Tarn.wlt a b ≤ 1 := by unfold Tarn.wlt; split <;> omega

/-- **The final polynomial meets the folded round-one answers**: when the
flag of `checks` is set, `at3` at each point `z1 k` returns the element of
`y1v k`. -/
theorem checks_z1 {s t : Array ℕ} {cd : Call} {g r : ℕ}
    (hy : ∀ j < 4, Wide t[StageB.P.y1v j]!) (e : StageB.Final.checks s t cd = .ok (g, r)) (hg : g = 1) :
    ∀ j < 4, ∃ f, StageB.Final.at3 s t[StageB.P.z1 j]! cd = .ok f ∧ toF f = toF t[StageB.P.y1v j]! := by
  unfold StageB.Final.checks StdDo.run at e
  delta StdDo.Action at e
  simp only [bind, pure, StdDo.run, seq_run, ret_run, forIn,
    forLoop_run, finish_run, bind_ok_step, read_eq,
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at e
  obtain ⟨v, hv, e⟩ := bind_eq_ok.1 e
  obtain ⟨w, hw, e⟩ := bind_eq_ok.1 e
  obtain ⟨_, -, e⟩ := bind_eq_ok.1 e
  obtain ⟨_, -, e⟩ := bind_eq_ok.1 e
  simp only [Except.ok.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, -⟩ := e
  -- Loop 1: the four points.
  have h1 := loopExc_inv 4 _ (fun i (g : ℕ) => g ≤ 1 ∧ (g = 1 → ∀ j < i, ∃ f,
      StageB.Final.at3 s t[StageB.P.z1 j]! cd = .ok f ∧ f = StageB.times1 t[StageB.P.y1v j]! 1)) ?_ 4 1
    le_rfl ⟨le_rfl, fun _ j hj => absurd hj (by omega)⟩ v hv
  -- Loop 2: the leaf values; it only clears the flag.
  · have h2 := loopExc_inv 10 _ (fun _ (g : ℕ) => g ≤ 1 ∧ (g = 1 → v = 1)) ?_ 10 v le_rfl
      ⟨h1.1, id⟩ w hw
    · intro j hj
      obtain ⟨f, hf, he⟩ := h1.2 (h2.2 hg) j hj
      exact ⟨f, hf, by rw [he, toF_times1 (hy j hj) (by norm_num), Nat.cast_one, mul_one]⟩
    · intro i st hi hI r hr
      subst hr
      refine ⟨fun t ht => ?_, fun t ht => ?_⟩
      · cases ht
      simp only [Except.ok.injEq, ForInStep.yield.injEq] at ht
      subst ht
      have hb : Tarn.wor (Tarn.weq s[StageB.E.vals (0 + (10 - min (10 - i) 10) * 1)]!
          (StageB.times1 t[StageB.P.val1 (0 + (10 - min (10 - i) 10) * 1)]! 1))
          (Tarn.wsub 1 (Tarn.wlt (0 + (10 - min (10 - i) 10) * 1) t[StageB.P.count]!)) ≤ 1 :=
        lor01 (weq_le _ _) (by
          have := wlt_le (0 + (10 - min (10 - i) 10) * 1) t[StageB.P.count]!
          unfold Tarn.wsub; omega)
      obtain ⟨l, hl⟩ := land01 hI.1 hb
      exact ⟨l, fun h => hI.2 ((hl.1 h).1)⟩
  · intro i st hi hI r hr
    subst hr
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · obtain ⟨_, _, ht⟩ := bind_eq_ok.1 ht; cases ht
    obtain ⟨f, hf, ht⟩ := bind_eq_ok.1 ht
    simp only [Except.ok.injEq, ForInStep.yield.injEq] at ht
    subst ht
    have hidx : 0 + (4 - min (4 - i) 4) * 1 = i := by omega
    rw [hidx] at hf ⊢
    obtain ⟨l, hl⟩ := land01 hI.1 (weq_le f (StageB.times1 t[StageB.P.y1v i]! 1))
    refine ⟨l, fun h j hj => ?_⟩
    obtain ⟨h0, h1⟩ := hl.1 h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact hI.2 h0 j hj
    · exact ⟨f, hf, weq_one h1⟩

end Refine
