import Refine.Pcs1

/-!
# The round-one tail of the BEEP verifier over `F` (Phase B7c, Leg C)

`tail_F` chains `terminal`, `sampleQueries 1`, `weights 5`, `leaves1` and
`ascend 1` of an accepting run: the slots the final checks read are those
the round-one sumcheck left, the proof of work is zero when the flag
survives, the drawn indices are distinct and increasing, and each distinct
index carries its domain point and its leaf folded, over `F`, by the `eq`
table of the round-one coins.
-/

namespace Refine

open Beep Tarn Tarn.Surface Refine.Exec StageB.Bounds Finset

/-- **The round-one tail, composed.** -/
theorem tail_F {s9 s10 s11 s12 s13 s14 : Array ℕ} {cd : Call}
    (hp9 : s9[101]! < 2 ^ 32) (hρ9 : ∀ j < 5, Lim 0xffffffff00000001 s9[110 + j]!)
    (h15 : StageB.terminal s9 s9[101]! cd = .ok s10) (h16 : StageB.sampleQueries s10 1 cd = .ok s11)
    (h17 : StageB.weights s11 5 cd = .ok s12) (h18 : StageB.leaves1 s12 s12[101]! cd = .ok s13)
    (h19 : StageB.ascend s13 1 s13[101]! cd = .ok s14) :
    (∀ k, (k = 100 ∨ (102 ≤ k ∧ k < 147) ∨ (260 ≤ k ∧ k < 274)) → s14[k]! = s9[k]!) ∧
    (s14[98]! = 1 → Tarn.wshr 235 (Raw.powHash s10 1 cd) = 0) ∧
    1 ≤ s11[195]! ∧ s11[195]! ≤ 10 ∧ s14[195]! = s11[195]! ∧
    (∀ j < 10, s11[179 + j]! < s11[195]! ∧
      s11[212 + s11[179 + j]!]! = Raw.qdraw (Raw.powHash s10 1 cd) 1 cd j) ∧
    (∀ u v, u < v → v < s11[195]! → s11[212 + u]! < s11[212 + v]!) ∧
    s12[101]! = s9[101]! + 3080 ∧
    (∀ u < s11[195]!, s14[228 + u]! = Tarn.wshr 193 (Raw.ptHash 1 s11[212 + u]! cd) ∧
      Lim 0xffffffff00000001 s14[244 + u]! ∧
      toF s14[244 + u]! = ∑ k ∈ range 32, eqW (fun t => toF s9[110 + t]!) k *
        lift3 (Raw.bl0 (Raw.leaf1 cd (s12[101]! + 768 * u) k)) (Raw.bl1 (Raw.leaf1 cd (s12[101]! + 768 * u) k))
          (Raw.bl2 (Raw.leaf1 cd (s12[101]! + 768 * u) k))) := by
  -- terminal
  obtain ⟨-, -, -, -, -, -, t101, ft⟩ := Raw.terminal_spec (by omega) h15
  -- sampleQueries 1
  obtain ⟨-, -, q98, -, q101, -, c1, c2, hpl, hinc, hdr, f11⟩ := Raw.sampleQueries_spec (by decide) h16
  have hch : choose 1 10 14 = 10 := by decide
  rw [hch] at c2 hpl
  -- weights 5
  obtain ⟨-, -, -, w274, -, f12⟩ := Raw.weights_spec h17
  have co11 : ∀ t < 5, s11[110 + t]! = s9[110 + t]! := fun t ht => by
    rw [f11 _ (by omega), ft _ (by omega)]
  have hwc : ∀ t < 5, Wide (Raw.wcoin s11 5 t) := fun t ht => by
    rw [wcoin_eq s11 (by omega), show 105 + 5 + t = 110 + t by omega, co11 t ht]
    exact (hρ9 t ht).wide (by norm_num)
  have heq : ∀ k, k < 32 → s12[274 + k]! < 2 ^ 240 := fun k hk => by
    rw [w274 k hk]
    split
    · exact eqR_lim hwc k |>.wide (by norm_num)
    · exact (lim_eqE hwc 5 le_rfl k).1.wide (by norm_num)
  have p12 : s12[101]! = s9[101]! + 3080 := by
    rw [f12 _ (by omega), q101, t101, wadd_small (by omega)]
  -- leaves1
  obtain ⟨-, -, lv1, l98, -, f13⟩ := Raw.leaves1_spec (by omega) heq h18
  obtain ⟨-, -, ln, -, -⟩ := Raw.leaves1_shape h18
  have n12 : s12[195]! = s11[195]! := f12 _ (by omega)
  have cnt : Tarn.wand s12[195]! 15 = s11[195]! := by rw [n12]; exact Raw.mand15 _ (by omega)
  rw [cnt] at lv1 ln
  have i13 : ∀ j < 16, s13[212 + j]! = s11[212 + j]! := fun j hj => by
    rw [f13 _ (by omega), f12 _ (by omega)]
  have n13 : s13[195]! = s11[195]! := by rw [f13 _ (by omega), n12]
  -- ascend 1
  obtain ⟨-, -, alone, nF, -, -, a98, -, f14⟩ := Raw.ascend_spec (by decide) (by omega) (by omega)
    (fun j hj => by rw [i13 j (by omega), i13 (j + 1) (by omega)]; exact hinc j (j + 1) (by omega) (by omega))
    (fun j hj => by
      rw [i13 j (by omega)]
      obtain ⟨i, -, hi⟩ := hdr j (by omega)
      rw [hi]; exact Raw.qdraw_lt (by decide) i)
    (fun j hj => by rw [n13] at hj; exact (ln j hj).1) h19
  have fr : ∀ k, (k = 100 ∨ (102 ≤ k ∧ k < 147) ∨ (260 ≤ k ∧ k < 274)) → s14[k]! = s9[k]! := fun k hk => by
    rw [f14 _ (by omega) (by omega) (by omega), f13 _ (by omega), f12 _ (by omega), f11 _ (by omega),
      ft _ (by omega)]
  refine ⟨fr, fun h => ?_, c1, c2, by rw [f14 _ (by omega) (by omega) (by omega), n13], hpl, hinc, p12,
    fun u hu => ?_⟩
  · rw [a98, l98, f12 _ (by omega), q98] at h
    have h1 := (land_odd (a := Tarn.wand (Tarn.wand s10[98]! _) _) (by rw [h])).1
    have h2 := (land_odd h1).1
    exact wiszero_odd (land_odd h2).2
  · obtain ⟨-, e228, e244⟩ := lv1 u hu
    have h228 : s14[228 + u]! = s13[228 + u]! := f14 _ (by omega) (by omega) (by omega)
    have h244 : s14[244 + u]! = s13[244 + u]! := f14 _ (by omega) (by omega) (by omega)
    refine ⟨by rw [h228, e228, f12 _ (by omega)], by rw [h244, e244]; exact lim_pack _ _ _, ?_⟩
    rw [h244, e244, toF_row1Val]
    refine sum_congr rfl fun k hk => ?_
    have hw : toF s12[274 + k]! = eqW (fun t => toF s9[110 + t]!) k := by
      rw [weights_eq h17 hwc k (mem_range.1 hk), eqW]
      refine prod_congr rfl fun t ht => ?_
      rw [wcoin_eq s11 (by have := mem_range.1 ht; omega), show 105 + 5 + t = 110 + t by omega,
        co11 t (mem_range.1 ht)]
    rw [hw]

end Refine
