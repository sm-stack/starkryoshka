import Refine.Pcs0
import Refine.ZeroV
import Refine.ClaimF

/-!
# The round-zero claim, by its parts (Phase B7c, Leg C)

`claim0_F`: the round-zero claim of an accepting run is the pin Horner sum
`pinH` from `v δ^2 + chain δ + zv`, times `δ^89`, plus the openings in `δ`
and `δ^1768 words[0]`. Here `v` is the public word 68, and `chain` and `zv`
are the verifier's own words from `claimValues`.
-/

namespace Refine

open Beep Tarn Tarn.Surface Refine.Exec StageB.Bounds Finset

theorem pinH_congr {c c' : Array ℕ} (h : ∀ u, u < 87 → c[116 + u]! = c'[116 + u]!) (mode : ℕ) (d s : F) :
    ∀ n, n ≤ 87 → pinH c mode d s n = pinH c' mode d s n
  | 0, _ => rfl
  | n + 1, hn => by
    simp only [pinH]
    rw [pinH_congr h mode d s n (by omega), h _ (by omega)]

/-- The chain word of the claim. -/
def chainW (v mu ot known lan g : ℕ) : ℕ :=
  StageB.sub (StageB.Claim.mul v (wadd lan (StageB.Claim.mul g ot))) (StageB.Claim.mul mu known)

/-- **The round-zero claim, by its parts.** -/
theorem claim0_F {c1 c2 c3 c4 c5 s1 : Array ℕ} {cd : Call} (hm : cd 68 < 2)
    (h1 : StageB.publics StageB.C.zeros (cd 68) cd = .ok c1) (h2 : StageB.deep0 c1 cd = .ok c2)
    (h3 : StageB.reduceRows c2 c2[99]! cd = .ok c3) (h4 : StageB.airStage c3 cd = .ok c4)
    (h5 : StageB.claimStage c4 cd = .ok c5) (h6 : StageB.opening StageB.S.zeros c5 cd = .ok s1) :
    let δ := toF c3[103]!
    ∃ f1 f2 f3 : Array ℕ, ∃ mu ot wired known zv : ℕ,
      StageB.Claim.claimFields (Array.replicate 402 0) c4 cd = .ok f1 ∧
      StageB.Claim.noise f1 (cd 68) cd = .ok mu ∧ StageB.Claim.oodTerm f1 (cd 68) cd = .ok ot ∧
      StageB.Claim.diffusions f1 (cd 68) cd = .ok f2 ∧ StageB.Claim.weightsAll f2 (cd 68) cd = .ok f3 ∧
      StageB.Claim.wiring f3 cd = .ok wired ∧ StageB.Claim.known8 f3 wired cd = .ok known ∧
      StageB.Claim.zeroValue f3 cd = .ok zv ∧
      toF s1[100]! = pinH c1 (cd 68) δ (toF c1[203]! * δ ^ 2 +
          toF (chainW c1[203]! mu ot known f3[StageB.Claim.cLan]! f3[183]!) * δ + toF zv) 87 * δ ^ 89 +
        ∑ i ∈ range 89, toF (StageB.wide (cd (Raw.zpos cd 11 + 24 * i))) * δ ^ i + δ ^ 1768 * toF c1[115]! := by
  intro δ
  have p1 := publics_lim hm pubOK_zeros h1
  have m1 := publics_mode h1
  obtain ⟨-, d1, -, -, -, -, df⟩ := Raw.deep0_spec h2
  obtain ⟨-, r1, -, -, -, -, -, hop, ⟨tδ, hδ⟩, -, rf⟩ := Raw.reduceRows_spec h3
  obtain ⟨ra, -, ea⟩ := Raw.airStage_spec h4
  obtain ⟨rc, hrc, ec⟩ := Raw.claimStage_spec h5
  have f4 : ∀ k, k ≠ 98 → c4[k]! = c3[k]! := fun k hk => by rw [ea]; exact get_set_ne _ _ _ _ (Ne.symm hk)
  have f5 : ∀ k, k ≠ 100 → c5[k]! = c4[k]! := fun k hk => by rw [ec]; exact get_set_ne _ _ _ _ (Ne.symm hk)
  have z4 : c4.size = 402 := by rw [ea, Exec.size_set]; exact r1
  have c5v : c5[100]! = rc[100]! := by rw [ec]; exact get_set_eq _ _ _ (by rw [z4]; decide)
  have hd : Lim 0xffffffff00000001 c3[103]! := (challenge_coin hδ).1
  have mode4 : c4[101]! = cd 68 := by
    rw [f4 _ (by decide), rf 101 (Or.inl rfl), df 101 (by omega)]; exact m1.2
  have d4 : c4[103]! = c3[103]! := f4 _ (by decide)
  have e41 : ∀ k, 115 ≤ k → k < 204 → c4[k]! = c1[k]! := fun k k1 k2 => by
    rw [f4 _ (by omega), rf _ (Or.inr (Or.inl ⟨by omega, by omega⟩)), df _ (by omega)]
  obtain ⟨f1, f2, f3, mu, ot, wired, known, zv, known1, sum, g1, z1, hmu, hot, hf2, hf3, hw, hk, hz, hpin,
    hos, hrs⟩ := Raw.claimValues_spec (by simp) hrc
  rw [mode4, d4] at hpin
  rw [d4] at hos
  rw [mode4] at hmu hot hf2 hf3
  have v203 : f1[203]! = c1[203]! := by
    rw [claimFields_get (by simp) g1 105 (by omega), e41 _ (by omega) (by omega)]
  rw [v203] at hpin
  have hc4 : ∀ u < 87, Lim 0x10000000000000000 c4[116 + u]! := fun u hu => by
    rw [e41 _ (by omega) (by omega)]; exact p1 _ (by omega) (by omega)
  -- the start word
  have hv : Lim 0x10000000000000000 c1[203]! := p1 203 (by omega) (by omega)
  have ma := lim_mul (hv.wide (by norm_num)) (hd.wide (by norm_num))
  have ch := lim_sub' (A := 0xffffffff00000001) (lim_mul_any c1[203]! (wadd f3[StageB.Claim.cLan]!
    (StageB.Claim.mul f3[183]! ot))) (by norm_num) (lim_mul_any mu known)
  have a1 := lim_wadd ma.1 ch.1 (by norm_num)
  have mb := lim_mul (a1.1.wide (by norm_num)) (hd.wide (by norm_num))
  have a2 := lim_wadd mb.1 (zeroValue_lim hz) (by norm_num)
  have sc := lim_times1 (a2.1.wide (by norm_num)) (by norm_num : (1 : ℕ) < 0x100000000000000000000)
  obtain ⟨lk, tk⟩ := pinSum_spec hm hd sc.1 hc4 hpin
  have ts0 : toF (StageB.times1 (wadd (StageB.mul (wadd (StageB.mul c1[203]! c3[103]!) (StageB.sub
      (StageB.mul c1[203]! (wadd f3[StageB.Claim.cLan]! (StageB.Claim.mul f3[183]! ot))) (StageB.mul mu known)))
        c3[103]!) zv) 1) = toF c1[203]! * toF c3[103]! ^ 2 +
      toF (chainW c1[203]! mu ot known f3[StageB.Claim.cLan]! f3[183]!) * toF c3[103]! + toF zv := by
    rw [sc.2, a2.2, mb.2, a1.2, ma.2, Nat.cast_one, mul_one]
    unfold chainW; rw [show StageB.Claim.mul = StageB.mul from rfl]; ring
  rw [ts0, pinH_congr (fun u hu => e41 _ (by omega) (by omega)) _ _ _ 87 le_rfl] at tk
  -- the openings
  have ho4 : ∀ i < 89, c4[204 + i]! = StageB.wide (cd (Raw.zpos cd 11 + 24 * i)) := fun i hi => by
    rw [f4 _ (by omega)]; exact hop i hi
  obtain ⟨ls, ts⟩ := openingSum_spec hd (lk.mono (by norm_num))
    (fun i hi => by rw [ho4 i hi]; exact (lim_wide (word_lt cd _)).1.1.trans (by norm_num)) hos
  obtain ⟨-, -, -, -, -, o100, -, -, -, -, -⟩ := Raw.opening_spec h6
  have e103 : c5[103]! = c3[103]! := by rw [f5 _ (by decide), d4]
  have e115 : c5[115]! = c1[115]! := by rw [f5 _ (by decide), e41 _ (by omega) (by omega)]
  have l115 : Lim 0x10000000000000000 c1[115]! := p1 115 (by omega) (by omega)
  have hsl := lim_times ((lim_slotOf c3[103]!).wide (by norm_num)) (l115.wide (by norm_num))
  have lc5 : Lim 0xffffffff00000001 c5[100]! := by rw [c5v, hrs]; exact ls
  have hs1 := lim_wadd lc5 hsl.1 (by norm_num)
  have hrw : s1[100]! = Tarn.wadd c5[100]! (StageB.times (Raw.slotOf c3[103]!) c1[115]!) := by
    rw [o100, e103, e115]; rfl
  refine ⟨f1, f2, f3, mu, ot, wired, known, zv, g1, hmu, hot, hf2, hf3, hw, hk, hz, ?_⟩
  rw [hrw, hs1.2, hsl.2, toF_slotOf (hd.wide (by norm_num)), c5v, hrs, ts, tk]
  unfold chainW
  rw [sum_congr rfl fun i hi => by rw [ho4 i (mem_range.1 hi)]]

end Refine
