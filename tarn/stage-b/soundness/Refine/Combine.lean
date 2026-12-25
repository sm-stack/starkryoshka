import Refine.Transcript

/-!
# Batching of the round-one claim (Phase B7b)

`StageB.combine` draws `γ` under `"beep/gamma"` and folds into the claim the
four round-zero answers at `γ^(1+t)` and the fourteen round-zero query values
at `γ^(5+k)`: `combine_spec` gives the result in `F`, which is `V.v1v` of
`Beep.view` once the answers and values are the model's (`B7c`).
-/

namespace Refine

open Tarn Tarn.Surface Refine.Exec StageB.Bounds Finset

/-- **An accumulation loop** `c += pw * g i; pw *= γ` over `n` turns. -/
theorem acc_loop (n : ℕ) (g : ℕ → ℕ) {γ B c0 pw0 c pw : ℕ} (hγ : Lim 0xffffffff00000001 γ)
    (hg : ∀ i < n, Wide (g i)) (hB : B + n * 0xffffffff00000001 ≤ 0x100000000000000000000)
    (hc0 : Lim B c0) (hpw : Lim 0xffffffff00000001 pw0)
    (e : Tarn.loopExc (fun r st => Except.ok (ForInStep.yield
      (Tarn.wadd st.1 (StageB.mul st.2 (g (0 + (n - min r n) * 1))), StageB.mul st.2 γ))) n (c0, pw0) =
      (.ok (c, pw) : Except (List ℕ) (ℕ × ℕ))) :
    Lim (B + n * 0xffffffff00000001) c ∧
      toF c = toF c0 + ∑ i ∈ range n, toF pw0 * toF γ ^ i * toF (g i) ∧
      Lim 0xffffffff00000001 pw ∧ toF pw = toF pw0 * toF γ ^ n := by
  have := loopExc_inv n _ (fun i (st : ℕ × ℕ) => Lim (B + i * 0xffffffff00000001) st.1 ∧
      toF st.1 = toF c0 + ∑ j ∈ range i, toF pw0 * toF γ ^ j * toF (g j) ∧
      Lim 0xffffffff00000001 st.2 ∧ toF st.2 = toF pw0 * toF γ ^ i) ?_ n (c0, pw0) le_rfl
    ⟨by simpa using hc0, by simp, hpw, by simp⟩ (c, pw) e
  · exact this
  · intro i st hi hI r hr
    subst hr
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · cases ht
    simp only [Except.ok.injEq, ForInStep.yield.injEq] at ht
    subst ht
    obtain ⟨l1, t1, l2, t2⟩ := hI
    have hidx : 0 + (n - min (n - i) n) * 1 = i := by omega
    rw [hidx]
    obtain ⟨lm, tm⟩ := lim_mul (l2.wide (by norm_num)) (hg i hi)
    obtain ⟨la, ta⟩ := lim_wadd l1 lm (by omega)
    obtain ⟨lp, tp⟩ := lim_mul (l2.wide (by norm_num)) (hγ.wide (by norm_num))
    refine ⟨la.mono (by omega), ?_, lp, ?_⟩
    · simp only; rw [ta, t1, tm, t2, sum_range_succ]; ring
    · simp only; rw [tp, t2]; ring

/-- The label of the batching coin, `"beep/gamma"` with its length byte. -/
abbrev gammaLabel : ℕ := 12553920542013277927730529

/-- **Round-one batching.** -/
theorem combine_spec {s s' : Array ℕ} {cd : Call} (hcl : Lim 0x40000000000000000 s[100]!)
    (hy0 : ∀ t < 4, Wide s[143 + t]!) (hval : ∀ j < 16, Wide s[244 + j]!)
    (e : StageB.combine s cd = .ok s') :
    let γ := toF s'[102]!
    s.size = 370 ∧ s'.size = 370 ∧ Lim 0xffffffff00000001 s'[102]! ∧
      (∃ h, StageB.challenge s[99]! gammaLabel 0 cd = .ok (h, s'[102]!)) ∧
      Lim 0x200000000000000000 s'[100]! ∧
      toF s'[100]! = toF s[100]! + ∑ t ∈ range 4, γ ^ (1 + t) * toF s[143 + t]! +
        ∑ k ∈ range 14, γ ^ (5 + k) * toF s[244 + s[179 + k]! % 16]! ∧
      ∀ k, k ≠ 99 → k ≠ 100 → k ≠ 102 → s'[k]! = s[k]! := by
  unfold StageB.combine Pure.withCall StdDo.run at e
  delta StdDo.Action at e
  simp only [bind, pure, StdDo.run, Pure.runIf, seq_run, ret_run, throw, throwThe, forIn,
    forLoop_run, finish_run, bind_ok_step, keccakPacked_run, loadWord_eq, read_eq] at e
  split at e
  · obtain ⟨_, he, _⟩ := bind_eq_ok.1 e
    delta StdDo.instMonadExceptOfListNatAction Core.fail at he
    cases he
  rename_i hsz
  have hsz' : s.size = 370 := by simpa [StageB.S.size] using hsz
  obtain ⟨⟨h, γ⟩, hx, e⟩ := bind_eq_ok.1 e
  obtain ⟨⟨c1, p1⟩, hv, e⟩ := bind_eq_ok.1 e
  obtain ⟨⟨c2, p2⟩, hw, e⟩ := bind_eq_ok.1 e
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at hv hw
  simp only [Except.ok.injEq] at e
  subst e
  obtain ⟨hγ, hγv, -⟩ := challenge_coin hx
  obtain ⟨lc1, tc1, lp1, tp1⟩ := acc_loop 4 (fun i => s[StageB.S.y0 i]!) hγ
    (fun i hi => by
      have : StageB.S.y0 i = 143 + i := by unfold StageB.S.y0; exact wadd_small (by omega)
      rw [this]; exact hy0 i hi) (by norm_num) hcl hγ hv
  have hg2 : ∀ k < 14, s[Tarn.wadd (StageB.S.val 0) (Tarn.wand s[StageB.S.place k]! 15)]! =
      s[244 + s[179 + k]! % 16]! := fun k hk => by
    have e1 : StageB.S.place k = 179 + k := by unfold StageB.S.place; exact wadd_small (by omega)
    rw [e1, show (15 : ℕ) = 2 ^ 4 - 1 from rfl, wand_mask,
      show StageB.S.val 0 = 244 from rfl, wadd_small (by omega)]
    rfl
  obtain ⟨lc2, tc2, -, -⟩ := acc_loop 14 (fun k => s[Tarn.wadd (StageB.S.val 0) (Tarn.wand s[StageB.S.place k]! 15)]!)
    hγ (fun k hk => by
      simp only [hg2 k hk]; exact hval _ (Nat.mod_lt _ (by norm_num))) (by norm_num) lc1 lp1 hw
  simp only [show StageB.S.gamma = 102 from rfl, show StageB.S.claim = 100 from rfl,
    show StageB.S.h = 99 from rfl]
  have z1 : (s.set! 102 γ).size = 370 := by rw [Exec.size_set, hsz']
  have z2 : ((s.set! 102 γ).set! 100 c2).size = 370 := by rw [Exec.size_set, z1]
  have g102 : (((s.set! 102 γ).set! 100 c2).set! 99 h)[102]! = γ := by
    rw [get_set_ne _ 99 _ 102 (by omega), get_set_ne _ 100 _ 102 (by omega),
      get_set_eq _ 102 _ (by rw [hsz']; omega)]
  have g100 : (((s.set! 102 γ).set! 100 c2).set! 99 h)[100]! = c2 := by
    rw [get_set_ne _ 99 _ 100 (by omega), get_set_eq _ 100 _ (by rw [z1]; omega)]
  rw [g102, g100]
  refine ⟨hsz', by rw [Exec.size_set, z2], hγ, ⟨h, hx⟩, lc2.mono (by norm_num), ?_, fun k h1 h2 h3 => ?_⟩
  · rw [tc2, tc1, tp1]
    have s1 : ∑ i ∈ range 4, toF γ * toF γ ^ i * toF s[StageB.S.y0 i]! =
        ∑ t ∈ range 4, toF γ ^ (1 + t) * toF s[143 + t]! := sum_congr rfl fun t ht => by
      have : StageB.S.y0 t = 143 + t := by
        unfold StageB.S.y0; exact wadd_small (by have := mem_range.1 ht; omega)
      rw [this]; ring
    have s2 : ∑ i ∈ range 14, toF γ * toF γ ^ 4 * toF γ ^ i *
        toF s[Tarn.wadd (StageB.S.val 0) (Tarn.wand s[StageB.S.place i]! 15)]! =
        ∑ k ∈ range 14, toF γ ^ (5 + k) * toF s[244 + s[179 + k]! % 16]! := sum_congr rfl fun k hk => by
      rw [hg2 k (mem_range.1 hk)]; ring
    rw [s1, s2]
  · rw [get_set_ne _ 99 _ k (by omega), get_set_ne _ 100 _ k (by omega), get_set_ne _ 102 _ k (by omega)]

end Refine
