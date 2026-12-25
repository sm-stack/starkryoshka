import Refine.Horner
import Refine.EvalF
import Refine.Eval

/-!
# The final checks over `F` (Phase B7c)

`final_F`: when `finalStage` sets its flag, the final polynomial, whose
coefficients `load` read into `146 …`, evaluated in `F` at each round-one
point `z1_k` gives the folded answer `y1_k`, and at the domain point of each
distinct round-one index gives that index's folded leaf.
-/

namespace Refine

open Tarn Tarn.Surface Refine.Exec StageB.Bounds Finset

theorem loopExc_total {σ ε : Type} (g : ℕ → σ → σ) :
    ∀ k s, ∃ t, Tarn.loopExc (ε := ε) (fun i s => .ok (.yield (g i s))) k s = .ok t
  | 0, s => ⟨s, rfl⟩
  | k + 1, s => by
    simp only [Tarn.loopExc]
    exact loopExc_total g k _

/-- `at3` never fails. -/
theorem at3_ok (s : Array ℕ) (z : ℕ) (cd : Call) : ∃ r, StageB.Final.at3 s z cd = .ok r := by
  unfold StageB.Final.at3 StdDo.run
  delta StdDo.Action
  simp only [bind, pure, StdDo.run, Pure.runIf, seq_run, ret_run, throw, throwThe, forIn,
    forLoop_run, finish_run, bind_ok_step, keccakPacked_run, loadWord_eq, read_eq,
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  obtain ⟨t, ht⟩ := loopExc_total (ε := List ℕ) _ 128 ((0 : ℕ), (0 : ℕ), (0 : ℕ))
  rw [ht]
  exact ⟨_, rfl⟩

theorem toF_lanes {v : ℕ} (hv : Lim 0x10000000000000000 v) :
    lift3 (Tarn.wshr 160 v) (Tarn.wand (Tarn.wshr 80 v) StageB.lane) (Tarn.wand v StageB.lane) = toF v := by
  have h1 : Tarn.wand (Tarn.wshr 80 v) StageB.lane = l1 v := by
    have := hv.2.1
    unfold l1 at this ⊢
    rw [wand_low] at this
    rw [wand_lane, wand_low, ← Nat.mod_mod_of_dvd _ (by norm_num : (0x10000000000000000 : ℕ) ∣ 0x100000000000000000000),
      Nat.mod_eq_of_lt this]
  have h2 : Tarn.wand v StageB.lane = l2 v := by
    have := hv.2.2
    unfold l2 at this ⊢
    rw [wand_low] at this
    rw [wand_lane, wand_low, ← Nat.mod_mod_of_dvd _ (by norm_num : (0x10000000000000000 : ℕ) ∣ 0x100000000000000000000),
      Nat.mod_eq_of_lt this]
  rw [h1, h2]; rfl

/-- **The final checks over `F`.** -/
theorem final_F {tf t2 : Array ℕ} {cd : Call} (ht : tf.size = 274)
    (e : StageB.finalStage tf cd = .ok t2) (hok : t2[96]! = 1)
    (hpoly : ∀ q < 128, Lim 0x10000000000000000 tf[146 + q]!)
    (hz : ∀ k < 4, Lim 0xffffffff00000001 tf[108 + k]!) (hy : ∀ k < 4, Wide tf[100 + k]!)
    (hpt : ∀ j < 10, j < tf[99]! → tf[126 + j]! < StageB.p) (hv : ∀ j < 10, j < tf[99]! → Wide tf[136 + j]!) :
    (∀ k < 4, toF tf[100 + k]! = ∑ q ∈ range 128, toF tf[146 + q]! * toF tf[108 + k]! ^ q) ∧
    (∀ j < 10, j < tf[99]! → toF tf[136 + j]! = ∑ q ∈ range 128, toF tf[146 + q]! * (tf[126 + j]! : F) ^ q) := by
  obtain ⟨r, hr, rfl⟩ := Raw.finalStage_spec e
  obtain ⟨s1, s2, g, rr, h1, h2, h3, rfl⟩ := Raw.final_spec hr
  obtain ⟨f1, f2, f3, -, -⟩ := Raw.fields_spec (by simp) h1
  obtain ⟨v1, v2, v3⟩ := Raw.evaluate_spec f1 h2
  have hg : g = 1 := by
    rw [get_set_ne _ _ _ _ (by decide), get_set_eq _ _ _ (by omega), get_set_ne _ _ _ _ (by decide),
      get_set_eq _ _ _ (by omega)] at hok
    exact hok
  obtain ⟨hz1, hl⟩ := Raw.checks_good h3 hg
  have hcoef : ∀ j < 128, Tarn.wshr 160 tf[146 + j]! < 0x10000000000000000 ∧
      Tarn.wand (Tarn.wshr 80 tf[146 + j]!) StageB.lane < 0x10000000000000000 ∧
      Tarn.wand tf[146 + j]! StageB.lane < 0x10000000000000000 ∧
      s2[2 * j]! = StageB.lane0 (Tarn.wshr 160 tf[146 + j]!) (Tarn.wand (Tarn.wshr 80 tf[146 + j]!) StageB.lane) ∧
      s2[2 * j + 1]! = StageB.lane2 (Tarn.wand tf[146 + j]! StageB.lane) (Tarn.wand (Tarn.wshr 80 tf[146 + j]!) StageB.lane) :=
    fun j hj => by
      refine ⟨(hpoly j hj).1, by rw [wand_lane]; exact Nat.mod_lt _ (by decide),
        by rw [wand_lane]; exact Nat.mod_lt _ (by decide), ?_, ?_⟩
      · rw [v3 _ (Or.inl (by omega))]; exact (f2 j hj).1
      · rw [v3 _ (Or.inl (by omega))]; exact (f2 j hj).2
  refine ⟨fun k hk => ?_, fun j hj hn => ?_⟩
  · obtain ⟨a, ha⟩ := at3_ok s2 tf[108 + k]! cd
    have h := hz1 k hk
    unfold Raw.at3v at h
    rw [Raw.pv_of ha] at h
    obtain ⟨-, ta⟩ := at3_spec _ _ _ hcoef (hz k hk) ha
    rw [h, (lim_times1 (hy k hk) (x := 1) (by norm_num)).2, Nat.cast_one, mul_one] at ta
    rw [ta]
    refine sum_congr rfl fun q hq => ?_
    rw [coef, toF_lanes (hpoly q (mem_range.1 hq))]
  · have h := hl j hj hn
    rw [v2 j (by omega), f3 j hj] at h
    have := toF_evW (cd := cd) (c := fun q => tf[146 + q]!) (by omega) (hpt j hj hn) f2
      (fun q hq => ⟨(hpoly q hq).1, (hpoly q hq).2.1, (hpoly q hq).2.2⟩)
    rw [h, (lim_times1 (hv j hj hn) (x := 1) (by norm_num)).2, Nat.cast_one, mul_one] at this
    exact this

end Refine
