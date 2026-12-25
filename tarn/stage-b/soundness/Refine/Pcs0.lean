import Refine.Round
import Refine.Zero
import Refine.Claim0
import Refine.ClaimRaw
import Refine.Publics
import Refine.Glue

/-!
# Round zero of the BEEP verifier, composed (Phase B7c)

`round0_F` chains `publics`, `deep0`, `reduceRows`, `airStage`,
`claimStage`, `opening` and the round-zero `sumcheck` of an accepting run:
every limb and cursor bound of `sumcheck_refines` is discharged, and the
initial claim is the openings in `δ`, appended to the claimed values, plus
`δ^1768 words[0]`.
-/

namespace Refine

open Beep Tarn Tarn.Surface Refine.Exec StageB.Bounds Finset

theorem lim_mul_any (a b : ℕ) : Lim 0xffffffff00000001 (StageB.mul a b) := lim_pack _ _ _

theorem lim_slotOf (d : ℕ) : Lim 0xffffffff00000001 (Raw.slotOf d) := lim_mul_any _ _

theorem lim_zero : Lim 1 0 := ⟨by simp [l0, Tarn.wshr], by simp [l1, Tarn.wshr, Tarn.wand], by simp [l2, Tarn.wand]⟩

theorem pubOK_zeros : PubOK StageB.C.zeros := by
  intro k k1 k2
  have : StageB.C.zeros[k]! = 0 := by
    show (Array.replicate StageB.C.size 0)[k]! = 0
    rw [show StageB.C.size = 402 from rfl]
    simp [show k < 402 by omega]
  rw [this]; exact lim_zero.mono (by norm_num)

/-- **Round zero, composed.** -/
theorem round0_F {c1 c2 c3 c4 c5 s1 s2 : Array ℕ} {cd : Call} (hm : cd 68 < 2)
    (h1 : StageB.publics StageB.C.zeros (cd 68) cd = .ok c1) (h2 : StageB.deep0 c1 cd = .ok c2)
    (h3 : StageB.reduceRows c2 c2[99]! cd = .ok c3) (h4 : StageB.airStage c3 cd = .ok c4)
    (h5 : StageB.claimStage c4 cd = .ok c5) (h6 : StageB.opening StageB.S.zeros c5 cd = .ok s1)
    (h7 : StageB.sumcheck s1 0 5 cd = .ok s2) {n K : ℕ} (D : Fin n → F) (W : Rows 5 → Fin K → F) :
    let δ := toF c3[103]!
    (s2[101]! < 2 ^ 30 ∧ Lim 0x40000000000000000 s2[100]! ∧
      (∀ t : Fin 4, Lim 0x4000000000000000000 s2[139 + (t : ℕ)]!) ∧ s2[104]! = Raw.slotOf c3[103]!) ∧
    (∃ r known1, StageB.Claim.claimValues (Array.replicate 402 0) c4 cd = .ok r ∧
      StageB.Claim.openingSum c4 c3[103]! known1 cd = .ok c5[100]! ∧ Lim 0x40000000000000000 known1 ∧
      toF s1[100]! = toF known1 * δ ^ 89 + ∑ i ∈ range 89, toF (StageB.wide (cd (Raw.zpos cd 11 + 24 * i))) * δ ^ i +
        δ ^ 1768 * toF c1[115]!) ∧
    let ρ : ℕ → F := fun j => toF s2[105 + j]!
    let ms := sumMsgs (c0At cd s1[101]!) (c2At cd s1[101]!) ρ (toF s1[100]!) 5
    let cn : ℕ → Fin 4 → F := fun j t => toF s1[119 + 5 * (t : ℕ) + (4 - j)]!
    runOk D 5 W (toF s1[100]!) ms (fun i => ρ i) ∧
      runV 5 W (toF s1[100]!) ms (fun i => ρ i) = toF s2[100]! ∧
      runY cn 5 (fun t => toF s1[139 + (t : ℕ)]!) (fun i => eAt cd s1[101]! i) (fun i => ρ i) =
        (fun t : Fin 4 => toF s2[139 + (t : ℕ)]!) ∧
      (∀ j < 5, Lim 0xffffffff00000001 s2[105 + j]!) := by
  intro δ
  -- publics, deep0, reduceRows, airStage, claimStage
  have p1 := publics_lim hm pubOK_zeros h1
  have m1 := publics_mode h1
  obtain ⟨-, d1, -, hb0, -, -, df⟩ := Raw.deep0_spec h2
  obtain ⟨-, r1, h0, -, -, -, -, hop, ⟨tδ, hδ⟩, -, rf⟩ := Raw.reduceRows_spec h3
  obtain ⟨ra, -, ea⟩ := Raw.airStage_spec h4
  obtain ⟨rc, hrc, ec⟩ := Raw.claimStage_spec h5
  have f4 : ∀ k, k ≠ 98 → c4[k]! = c3[k]! := fun k hk => by rw [ea]; exact get_set_ne _ _ _ _ (Ne.symm hk)
  have f5 : ∀ k, k ≠ 100 → c5[k]! = c4[k]! := fun k hk => by rw [ec]; exact get_set_ne _ _ _ _ (Ne.symm hk)
  have z4 : c4.size = 402 := by rw [ea, Exec.size_set]; exact r1
  have c5v : c5[100]! = rc[100]! := by rw [ec]; exact get_set_eq _ _ _ (by rw [z4]; decide)
  -- the claim
  have hd : Lim 0xffffffff00000001 c3[103]! := (challenge_coin hδ).1
  have mode4 : c4[101]! = cd 68 := by
    rw [f4 _ (by decide), rf 101 (Or.inl rfl), df 101 (by omega)]; exact m1.2
  have d4 : c4[103]! = c3[103]! := f4 _ (by decide)
  obtain ⟨s1', s2', s3', mu, ot, wired, known, zv, known1, sum, -, -, -, -, -, -, -, -, -, hpin, hos, hrs⟩ :=
    Raw.claimValues_spec (by simp) hrc
  rw [mode4, d4] at hpin
  rw [d4] at hos
  have hc4 : ∀ u < 87, Lim 0x10000000000000000 c4[116 + u]! := fun u hu => by
    rw [f4 _ (by omega), rf _ (Or.inr (Or.inl ⟨by omega, by omega⟩)), df _ (by omega)]
    exact p1 _ (by omega) (by omega)
  obtain ⟨lk, -⟩ := pinSum_spec hm hd (lim_pack _ _ _) hc4 hpin
  have ho4 : ∀ i < 89, c4[204 + i]! = StageB.wide (cd (Raw.zpos cd 11 + 24 * i)) := fun i hi => by
    rw [f4 _ (by omega)]; exact hop i hi
  obtain ⟨ls, ts⟩ := openingSum_spec hd (lk.mono (by norm_num))
    (fun i hi => by rw [ho4 i hi]; exact (lim_wide (word_lt cd _)).1.1.trans (by norm_num)) hos
  -- the opening
  obtain ⟨-, -, -, -, -, o100, o101, o104, o119, o139, -⟩ := Raw.opening_spec h6
  have e103 : c5[103]! = c3[103]! := by rw [f5 _ (by decide), d4]
  have e115 : c5[115]! = c1[115]! := by
    rw [f5 _ (by decide), f4 _ (by decide), rf _ (Or.inr (Or.inl ⟨by omega, by omega⟩)), df _ (by omega)]
  have l115 : Lim 0x10000000000000000 c1[115]! := p1 115 (by omega) (by omega)
  have hsl := lim_times ((lim_slotOf c3[103]!).wide (by norm_num)) (l115.wide (by norm_num))
  have lc5 : Lim 0xffffffff00000001 c5[100]! := by rw [c5v, hrs]; exact ls
  have hs1 := lim_wadd lc5 hsl.1 (by norm_num)
  have hrw : s1[100]! = Tarn.wadd c5[100]! (StageB.times (Raw.slotOf c3[103]!) c1[115]!) := by
    rw [o100, e103, e115]; rfl
  have p101 : s1[101]! < 2 ^ 21 := by
    rw [o101]; have := Raw.zeroAt_lt cd; rw [wadd_small (by omega)]; omega
  have hpos : s1[101]! < 2 ^ 64 := by omega
  have hcl : Lim 0x4000000000000000000 s1[100]! := by rw [hrw]; exact hs1.1.mono (by norm_num)
  have hy : ∀ t : Fin 4, Lim 0x4000000000000000000 s1[139 + (t : ℕ)]! := fun t => by
    rw [o139 t t.2]; exact (lim_wide (word_lt cd _)).1.mono (by norm_num)
  have hb : ∀ j < 20, Wide s1[119 + j]! := fun j hj => by
    rw [o119 j hj, f5 _ (by omega), f4 _ (by omega), rf _ (Or.inr (Or.inr (by omega)))]
    exact (challenge_coin (hb0 j hj)).1.wide (by norm_num)
  obtain ⟨-, -, -, l100, -, hy2, q101, -, fs⟩ := sumcheck_spec (first := 0) (Or.inl rfl) hpos hcl hy hb h7
  refine ⟨⟨by omega, l100, fun t => (hy2 t).1, by rw [fs 104 (by omega) (by omega) (by omega), o104, e103]⟩,
    ⟨rc, known1, hrc, by rw [c5v, hrs]; exact hos, lk.mono (by norm_num), ?_⟩, ?_⟩
  · rw [hrw, hs1.2, hsl.2, toF_slotOf (hd.wide (by norm_num)), c5v, hrs, ts]
    rw [sum_congr rfl fun i hi => by rw [ho4 i (mem_range.1 hi)]]
  · exact sumcheck_refines (Or.inl rfl) hpos hcl hy hb h7 D W

end Refine
