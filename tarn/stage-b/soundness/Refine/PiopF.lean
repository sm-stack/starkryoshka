import Refine.Pcs0
import Refine.AirR5

/-!
# The PIOP terminal check, composed (Phase B7c, Leg C)

`piop_F`: on an accepting run (`s1[98] = 1` after `opening`), the zerocheck
value that `reduceRows` folds from the calldata messages is the batched AIR
constraint value `AirF.term` at the coin `α`, the zerocheck point, the
calldata openings, the Stage A coins and the roots of `publics`. This is the
`piopOk` conjunct of `Beep.accept`.
-/

namespace Refine

open Beep Tarn Tarn.Surface Refine.Exec Finset

/-- **The PIOP check of an accepting run.** -/
theorem piop_F {c1 c2 c3 c4 c5 s1 : Array ℕ} {cd : Tarn.Call} (hm : cd 68 < 2)
    (h1 : StageB.publics StageB.C.zeros (cd 68) cd = .ok c1) (h2 : StageB.deep0 c1 cd = .ok c2)
    (h3 : StageB.reduceRows c2 c2[99]! cd = .ok c3) (h4 : StageB.airStage c3 cd = .ok c4)
    (h5 : StageB.claimStage c4 cd = .ok c5) (h6 : StageB.opening StageB.S.zeros c5 cd = .ok s1)
    (hok : s1[98]! = 1) {O : ℕ → F} (hO : ∀ j, j < 89 → O j = ofWire (cd (Raw.zpos cd 11 + 24 * j))) :
    ∃ h0, StageB.challenge c2[99]! Raw.labAlpha 0 cd = .ok (h0, c3[102]!) ∧
      (∀ j, j < 11 → Lim 0xffffffff00000001 (Raw.rhoW h0 cd j)) ∧
      (∀ j, j < 11 → Lim 0xffffffff00000001 c3[104 + j]!) ∧
      Beep.zcFinal 11 (fun i => toF (Raw.rhoW h0 cd i)) 0 (fun i (m : Fin 8) => zmsg cd (Raw.zpos cd i) m)
          (fun i => toF c3[104 + (i : ℕ)]!) =
        AirF.term ⟨cd 68, fun i => toF c1[165 + i]!, fun i => toF c1[127 + i]!⟩ (toF c3[102]!)
          (Sel.selF (cd 68) (fun j : Fin 11 => toF c3[104 + (j : ℕ)]!)) O := by
  have p1 := publics_lim hm pubOK_zeros h1
  have m1 := publics_mode h1
  obtain ⟨-, -, -, -, -, -, df⟩ := Raw.deep0_spec h2
  obtain ⟨-, r1, -, -, -, -, -, hop, -, -, rf⟩ := Raw.reduceRows_spec h3
  obtain ⟨h0, hch, hrho, hpt, hcl, hz⟩ := reduceRows_F h3
  obtain ⟨ra, hra, ea⟩ := Raw.airStage_spec h4
  obtain ⟨rc, -, ec⟩ := Raw.claimStage_spec h5
  obtain ⟨-, -, -, o98, -⟩ := Raw.opening_spec h6
  -- the verdict
  have v4 : c4[98]! = ra[98]! := by rw [ea]; exact get_set_eq _ _ _ (by rw [r1]; decide)
  have v5 : c5[98]! = c4[98]! := by rw [ec]; exact get_set_ne _ _ _ _ (by decide)
  have hv : ra[98]! ≠ 0 := by rw [← v4, ← v5, ← o98, hok]; decide
  -- the fields of `c3`
  have e3 : ∀ k, 115 ≤ k → k < 204 → c3[k]! = c1[k]! := fun k k1 k2 => by
    rw [rf k (Or.inr (Or.inl ⟨k1, k2⟩)), df k (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  have md : c3[101]! = cd 68 := by rw [rf 101 (Or.inl rfl), df 101 (by omega)]; exact m1.2
  refine ⟨h0, hch, hrho, hpt, ?_⟩
  rw [← hz]
  have A := air_F (c := c3) (O := O) (by rw [md]; omega) (fun j hj => by rw [hop j hj]; exact (lim_wide (word_lt cd _)).1)
    (challenge_coin hch).1 hpt (fun i hi => by rw [e3 _ (by omega) (by omega)]; exact p1 _ (by omega) (by omega))
    (fun i hi => by rw [e3 _ (by omega) (by omega)]; exact p1 _ (by omega) (by omega)) hcl
    (st := ⟨cd 68, fun i => toF c1[165 + i]!, fun i => toF c1[127 + i]!⟩) md.symm
    (fun i hi => by rw [e3 _ (by omega) (by omega)]) (fun i hi => by rw [e3 _ (by omega) (by omega)])
    (fun j => rfl) (fun j hj => by rw [hO j hj, hop j hj, (lim_wide (word_lt cd _)).2]) hra hv
  calc toF c3[100]! = _ := A
    _ = _ := by rw [md]

end Refine
