import Refine.Pcs0
import Refine.Combine
import Refine.Round1
import Refine.LeafF
import Refine.Cursor
import Refine.Sample

/-!
# Round one of the BEEP verifier up to its sumcheck, composed (Phase B7c)

`round1_F` chains `round1`, `weights 0`, `sampleQueries 0`, `leaves0`,
`ascend 0`, `combine` and the round-one `sumcheck` of an accepting run.
The round-one claim is the folded round-zero claim, the folded round-zero
answers at `γ^(1+t)`, and at `γ^(5+k)` the round-zero leaf of draw `k`
folded by the multilinear `eq` table of the round-zero coins. Every limb and
cursor bound of the stage specs is discharged; the cursor after `ascend`
comes from `ascend_cursor`.
-/

namespace Refine

open Beep Tarn Tarn.Surface Refine.Exec StageB.Bounds Finset

theorem wcoin_eq (s : Array ℕ) {first t : ℕ} (h : first + t < 16) :
    Raw.wcoin s first t = s[105 + first + t]! := by
  unfold Raw.wcoin
  rw [show StageB.S.coins 0 = 105 from rfl, wadd_small (a := first) (b := t) (by omega), Raw.mand15 _ h,
    wadd_small (by omega), Nat.add_assoc]

theorem lane0_lt {x0 x1 : ℕ} (h0 : x0 < 0x10000000000000000) : StageB.lane0 x0 x1 < 2 ^ 186 := by
  rw [lane0_exact h0]; unfold word
  have := Nat.mod_lt x1 (show 0 < 0x10000000000000 by decide); omega

theorem lane2_lt {x2 x1 : ℕ} (h2 : x2 < 0x10000000000000000) (h1 : x1 < 0x10000000000000000) :
    StageB.lane2 x2 x1 < 2 ^ 186 := by
  rw [lane2_exact h2 h1]; unfold word; omega

theorem eqR_lim {s : Array ℕ} {first : ℕ} (hc : ∀ t < 5, Wide (Raw.wcoin s first t)) (i : ℕ) :
    Lim 0xffffffff00000001 (Raw.eqR s first i) :=
  (lim_times1 ((lim_eqE hc 5 le_rfl i).1.wide (by norm_num)) (x := 1) (by norm_num)).1

theorem lim_join_wmod (a b c : ℕ) :
    Lim 0xffffffff00000001 (StageB.join (wmod a StageB.p) (wmod b StageB.p) (wmod c StageB.p)) := by
  rw [Raw.wmod_p', Raw.wmod_p', Raw.wmod_p']
  have ha : a % StageB.p < 0xffffffff00000001 := Nat.mod_lt a (by decide)
  have hb : b % StageB.p < 0xffffffff00000001 := Nat.mod_lt b (by decide)
  have hc : c % StageB.p < 0xffffffff00000001 := Nat.mod_lt c (by decide)
  generalize a % StageB.p = x at ha ⊢
  generalize b % StageB.p = y at hb ⊢
  generalize c % StageB.p = z at hc ⊢
  have ej : StageB.join x y z = reg x y z := by
    rw [show StageB.join x y z = Tarn.wor (Tarn.wor (Tarn.wshl 160 x) (Tarn.wshl 80 y)) z from rfl,
      or3 (by omega) (by omega) (by omega)]
  exact ej ▸ lim_reg ha hb hc (by decide)

/-- The multilinear `eq` weight of row `q` at five coins. -/
noncomputable def eqW (ρ : ℕ → F) (q : ℕ) : F :=
  ∏ t ∈ range 5, if q.testBit t then ρ t else 1 - ρ t

theorem land_odd {a b : ℕ} (h : Tarn.wand a b % 2 = 1) : a % 2 = 1 ∧ b % 2 = 1 := by
  have h0 : (a &&& b).testBit 0 = true := by
    rw [Nat.testBit_zero]; exact decide_eq_true h
  rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero] at h0
  simpa using h0

theorem wiszero_odd {x : ℕ} (h : Tarn.wiszero x % 2 = 1) : x = 0 := by
  unfold Tarn.wiszero at h; split at h
  · assumption
  · simp at h

/-- **Round one up to its sumcheck, composed.** -/
theorem round1_F {s2 s3 s4 s5 s6 s7 s8 s9 : Array ℕ} {cd : Call}
    (hp2 : s2[101]! < 2 ^ 30) (hc2 : Lim 0x40000000000000000 s2[100]!)
    (hy2 : ∀ t < 4, Lim 0x4000000000000000000 s2[139 + t]!)
    (hρ2 : ∀ j < 5, Lim 0xffffffff00000001 s2[105 + j]!)
    (h8 : StageB.round1 s2 cd = .ok s3) (h9 : StageB.weights s3 0 cd = .ok s4)
    (h10 : StageB.sampleQueries s4 0 cd = .ok s5) (h11 : StageB.leaves0 s5 s5[101]! cd = .ok s6)
    (h12 : StageB.ascend s6 0 s6[101]! cd = .ok s7) (h13 : StageB.combine s7 cd = .ok s8)
    (h14 : StageB.sumcheck s8 5 10 cd = .ok s9) {n K : ℕ} (D : Fin n → F) (W : Rows 5 → Fin K → F) :
    let ρ0 : ℕ → F := fun t => toF s2[105 + t]!
    let γ := toF s8[102]!
    ((∀ i < 14, s8[260 + i]! = Tarn.wshr 193 (Raw.ptHash 0 (Raw.qdraw (Raw.powHash s4 0 cd) 0 cd i) cd)) ∧
      (s7[98]! = 1 → Tarn.wshr 235 (Raw.powHash s4 0 cd) = 0) ∧
      (∀ k, 104 ≤ k → k < 115 → s8[k]! = s2[k]!) ∧
      s9[101]! = s8[101]! + 720 ∧ Lim 0x40000000000000000 s9[100]! ∧
      (∀ t : Fin 4, Lim 0x4000000000000000000 s9[139 + (t : ℕ)]!) ∧
      (∀ k, ((102 ≤ k ∧ k < 110) ∨ (115 ≤ k ∧ k < 139) ∨ 143 ≤ k) → s9[k]! = s8[k]!)) ∧
    (Lim 0xffffffff00000001 s8[102]! ∧ (∃ h, StageB.challenge s7[99]! gammaLabel 0 cd = .ok (h, s8[102]!)) ∧
      s5[101]! = s2[101]! + 136 ∧ 1 ≤ s5[195]! ∧ s5[195]! ≤ 14 ∧ (∀ k < 14, s5[179 + k]! < s5[195]!) ∧
      toF s8[100]! = toF s2[100]! + ∑ t ∈ range 4, γ ^ (1 + t) * toF s2[139 + t]! +
        ∑ k ∈ range 14, γ ^ (5 + k) * ∑ q ∈ range 32,
          (Raw.limb8 cd (s5[101]! + 256 * s5[179 + k]!) q : F) * eqW ρ0 q) ∧
    (s8[101]! < 2 ^ 31 ∧ (∀ t < 4, s8[115 + t]! = s3[115 + t]!) ∧ (∀ j < 20, s8[119 + j]! = s3[119 + j]!) ∧
      (∀ t < 4, s8[139 + t]! = StageB.wide (cd (s2[101]! + 32 + 24 * t))) ∧ s8[103]! = cd s2[101]! ∧
      (∀ t < 4, Lim 0xffffffff00000001 s3[115 + t]!) ∧ (∀ j < 20, Lim 0xffffffff00000001 s3[119 + j]!)) ∧
    let ρ : ℕ → F := fun j => toF s9[110 + j]!
    let ms := sumMsgs (c0At cd s8[101]!) (c2At cd s8[101]!) ρ (toF s8[100]!) 5
    let cn : ℕ → Fin 4 → F := fun j t => toF s8[119 + 5 * (t : ℕ) + (4 - j)]!
    runOk D 5 W (toF s8[100]!) ms (fun i => ρ i) ∧
      runV 5 W (toF s8[100]!) ms (fun i => ρ i) = toF s9[100]! ∧
      runY cn 5 (fun t => toF s8[139 + (t : ℕ)]!) (fun i => eAt cd s8[101]! i) (fun i => ρ i) =
        (fun t : Fin 4 => toF s9[139 + (t : ℕ)]!) ∧
      (∀ j < 5, Lim 0xffffffff00000001 s9[110 + j]!) := by
  intro ρ0 γ
  -- round1
  obtain ⟨-, -, lz1, lb1, hy3, r103, r101, -, f3⟩ := round1_spec (by omega) h8
  -- weights 0
  have hwc : ∀ t < 5, Wide (Raw.wcoin s3 0 t) := fun t ht => by
    rw [wcoin_eq s3 (by omega), f3 _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))]
    exact (hρ2 t ht).wide (by norm_num)
  obtain ⟨-, -, -, w274, wlanes, f4⟩ := Raw.weights_spec h9
  have w32 : Tarn.wand (Tarn.wshr 0 32) 63 = 32 := by decide
  rw [w32] at w274 wlanes
  have heqR : ∀ i < 32, Lim 0xffffffff00000001 (Raw.eqR s3 0 i) := fun i _ => eqR_lim hwc i
  have heqF : ∀ i < 32, toF (Raw.eqR s3 0 i) = eqW ρ0 i := fun i hi => by
    have := weights_eq h9 hwc i hi
    rw [w274 i hi, if_pos hi] at this
    rw [this]; unfold eqW
    refine prod_congr rfl fun t ht => ?_
    have ht5 := mem_range.1 ht
    rw [wcoin_eq s3 (by omega), f3 _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))]
  -- sampleQueries 0
  obtain ⟨-, -, q98, -, q101, -, c1, c2, hpl, hinc, hdr, f5⟩ := Raw.sampleQueries_spec (by decide) h10
  have hch : choose 0 10 14 = 14 := by decide
  rw [hch] at c2 hpl
  have p4 : s4[101]! = s2[101]! + 128 := by rw [f4 _ (by omega), r101]
  have p5 : s5[101]! = s2[101]! + 136 := by rw [q101, p4, wadd_small (by omega)]
  -- leaves0
  have hwt : ∀ q < 64, s5[306 + q]! < 2 ^ 186 := fun q hq => by
    rw [f5 _ (by omega)]
    by_cases h : q < 32
    · rw [(wlanes q h).1]
      exact lane0_lt ((heqR q h).1.trans (by norm_num))
    · have := (wlanes (q - 32) (by omega)).2
      rw [show 338 + (q - 32) = 306 + q by omega] at this
      rw [this]
      exact lane2_lt ((heqR _ (by omega)).2.2.trans (by norm_num)) ((heqR _ (by omega)).2.1.trans (by norm_num))
  obtain ⟨-, -, lv, lxs, l98, l101, f6⟩ := Raw.leaves0_spec (by omega) hwt h11
  obtain ⟨-, -, ln, -, -⟩ := Raw.leaves0_shape h11
  have cnt : Tarn.wand s5[195]! 15 = s5[195]! := Raw.mand15 _ (by omega)
  rw [cnt] at lv l101 ln
  -- ascend 0
  have k6 : ∀ k, (101 < k ∧ k < 196) → s6[k]! = s5[k]! := fun k hk => f6 k (Or.inr (Or.inr (Or.inr (Or.inl hk))))
  have i6 : ∀ j < 16, s6[212 + j]! = s5[212 + j]! := fun j hj => f6 _ (by omega)
  have c6 : s6[195]! = s5[195]! := k6 195 (by omega)
  obtain ⟨-, -, alone, nF, -, -, a98, -, f7⟩ := Raw.ascend_spec (by decide) (by omega) (by omega)
    (fun j hj => by rw [i6 j (by omega), i6 (j + 1) (by omega)]; exact hinc j (j + 1) (by omega) (by omega))
    (fun j hj => by
      rw [i6 j (by omega)]
      obtain ⟨i, -, hi⟩ := hdr j (by omega)
      rw [hi]; exact Raw.qdraw_lt (by decide) i)
    (fun j hj => (ln j (by omega)).1) h12
  have a101 := Raw.ascend_cursor (by omega) (by omega)
    (fun j hj => by rw [i6 j (by omega), i6 (j + 1) (by omega)]; exact hinc j (j + 1) (by omega) (by omega))
    (by rw [l101, p5]; omega) h12
  rw [l101, p5] at a101
  -- combine
  have pl7 : ∀ k < 14, s7[179 + k]! = s5[179 + k]! := fun k hk => by
    rw [f7 _ (by omega) (by omega) (by omega), k6 _ (by omega)]
  have v7 : ∀ k < 14, s7[244 + s7[179 + k]! % 16]! = Raw.rowVal s5 cd (s5[101]! + 256 * s5[179 + k]!) := fun k hk => by
    have hlt := (hpl k hk).1
    rw [pl7 k hk, Nat.mod_eq_of_lt (by omega), f7 _ (by omega) (by omega) (by omega)]
    exact (lv _ hlt).2.2
  have y7 : ∀ t < 4, s7[143 + t]! = s2[139 + t]! := fun t ht => by
    rw [f7 _ (by omega) (by omega) (by omega), k6 _ (by omega), f5 _ (by omega), f4 _ (by omega)]
    exact (hy3 t ht).1
  have cl7 : s7[100]! = s2[100]! := by
    rw [f7 _ (by omega) (by omega) (by omega), f6 _ (by omega), f5 _ (by omega), f4 _ (by omega),
      f3 _ (by omega)]
  -- the leaf values over F
  have hrow : ∀ k < 14, toF (Raw.rowVal s5 cd (s5[101]! + 256 * s5[179 + k]!)) =
      ∑ q ∈ range 32, (Raw.limb8 cd (s5[101]! + 256 * s5[179 + k]!) q : F) * eqW ρ0 q := fun k _ => by
    rw [toF_rowVal s5 cd _ (fun q => Raw.eqR s3 0 q)
      (fun q hq => ⟨(heqR q hq).1.trans (by norm_num), (heqR q hq).2.1.trans (by norm_num),
        (heqR q hq).2.2.trans (by norm_num)⟩)
      (fun q hq => by rw [f5 _ (by omega)]; exact (wlanes q hq).1)
      (fun q hq => by rw [f5 _ (by omega)]; exact (wlanes q hq).2)]
    exact sum_congr rfl fun q hq => by rw [heqF q (mem_range.1 hq)]
  have hval : ∀ k < 14, Wide s7[244 + s7[179 + k]! % 16]! := fun k hk => by
    rw [v7 k hk]
    unfold Raw.rowVal
    exact (lim_join_wmod _ _ _).wide (by norm_num)
  obtain ⟨-, -, lγ, hγ, lc8, tc8, f8⟩ := combine_spec (by rw [cl7]; exact hc2)
    (fun t ht => by rw [y7 t ht]; exact (hy2 t ht).wide (by norm_num)) hval h13
  -- frames from s3 to s8
  have k8 : ∀ k, 103 ≤ k → k < 147 → s8[k]! = s3[k]! := fun k k1 k2 => by
    rw [f8 _ (by omega) (by omega) (by omega), f7 _ (by omega) (by omega) (by omega), k6 _ (by omega),
      f5 _ (by omega), f4 _ (by omega)]
  have p8 : s8[101]! = s7[101]! := f8 _ (by omega) (by omega) (by omega)
  have xs8 : ∀ i < 14, s8[260 + i]! = Tarn.wshr 193 (Raw.ptHash 0 (Raw.qdraw (Raw.powHash s4 0 cd) 0 cd i) cd) :=
    fun i hi => by
      have hlt := (hpl i hi).1
      have m : Tarn.wand s5[179 + i]! 15 = s5[179 + i]! := Raw.mand15 _ (by omega)
      have := lxs i hi (by rw [m, cnt]; exact hlt)
      rw [m, (hpl i hi).2] at this
      rw [f8 _ (by omega) (by omega) (by omega), f7 _ (by omega) (by omega) (by omega), this]
  have pow0 : s7[98]! = 1 → Tarn.wshr 235 (Raw.powHash s4 0 cd) = 0 := fun h => by
    rw [a98, l98, q98] at h
    have h1 := (land_odd (a := Tarn.wand (Tarn.wand s4[98]! _) _) (by rw [h])).1
    have h2 := (land_odd h1).1
    exact wiszero_odd (land_odd h2).2
  have fr8 : ∀ k, 104 ≤ k → k < 115 → s8[k]! = s2[k]! := fun k k1 k2 => by
    rw [f8 _ (by omega) (by omega) (by omega), f7 _ (by omega) (by omega) (by omega), k6 _ (by omega),
      f5 _ (by omega), f4 _ (by omega), f3 _ (by omega)]
  have hb : ∀ j < 20, Wide s8[119 + j]! := fun j hj => by
    rw [k8 _ (by omega) (by omega)]; exact (lb1 j hj).wide (by norm_num)
  have hy : ∀ t : Fin 4, Lim 0x4000000000000000000 s8[139 + (t : ℕ)]! := fun t => by
    rw [k8 _ (by omega) (by omega), (hy3 t t.2).2]
    exact (lim_wide (word_lt cd _)).1.mono (by norm_num)
  obtain ⟨-, -, -, l100, -, hy9, p101, -, fs9⟩ :=
    sumcheck_spec (first := 5) (Or.inr rfl) (by omega) (lc8.mono (by norm_num)) hy hb h14
  refine ⟨⟨xs8, pow0, fr8, p101, l100, fun t => (hy9 t).1, fun k hk => fs9 k (by omega) (by omega) (by omega)⟩, ⟨lγ, hγ, p5, c1, c2, fun k hk => (hpl k hk).1, ?_⟩, ⟨by omega, fun t ht => k8 _ (by omega) (by omega),
    fun j hj => k8 _ (by omega) (by omega), fun t ht => by rw [k8 _ (by omega) (by omega)]; exact (hy3 t ht).2,
    by rw [k8 _ (by omega) (by omega)]; exact r103, lz1, lb1⟩, ?_⟩
  · have e1 : ∑ t ∈ range 4, toF s8[102]! ^ (1 + t) * toF s7[143 + t]! =
        ∑ t ∈ range 4, toF s8[102]! ^ (1 + t) * toF s2[139 + t]! :=
      sum_congr rfl fun t ht => by rw [y7 t (mem_range.1 ht)]
    have e2 : ∑ k ∈ range 14, toF s8[102]! ^ (5 + k) * toF s7[244 + s7[179 + k]! % 16]! =
        ∑ k ∈ range 14, toF s8[102]! ^ (5 + k) * ∑ q ∈ range 32,
          (Raw.limb8 cd (s5[101]! + 256 * s5[179 + k]!) q : F) * eqW ρ0 q :=
      sum_congr rfl fun k hk => by rw [v7 k (mem_range.1 hk), hrow k (mem_range.1 hk)]
    rw [tc8, cl7, e1, e2]
  · exact sumcheck_refines (first := 5) (Or.inr rfl) (by omega) (lc8.mono (by norm_num)) hy hb h14 D W

end Refine
