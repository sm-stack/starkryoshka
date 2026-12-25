import Refine.Packed

/-!
# A Horner step with wider accumulator limbs

`horner_wide` is `horner_step` for accumulator limbs below `2^66` (the lane
words stay exact while the multipliers sum to at most `2^69`), with the
three unreduced limbs bounded. `horner_add` is the step of `openingSum` and
`Functional.inner`: multiply by `z`, then add the limbs of a register.
-/

namespace Refine

open StageB.Bounds StageB.Params

theorem horner_wide {a0 a1 a2 c0 c1 c2 z : ℕ} (ha0 : a0 < 0x40000000000000000) (ha1 : a1 < 0x40000000000000000) (ha2 : a2 < 0x40000000000000000)
    (hc0 : c0 < 0x10000000000000000) (hc1 : c1 < 0x10000000000000000) (hc2 : c2 < 0x10000000000000000) (hz0 : l0 z < 0xffffffff00000001) (hz1 : l1 z < 0xffffffff00000001)
    (hz2 : l2 z < 0xffffffff00000001) :
    let U := Tarn.wadd (Tarn.wadd (Tarn.wadd (Tarn.wmul a0 (StageB.fixA z)) (Tarn.wmul a1 (StageB.fixC z)))
      (Tarn.wmul a2 (StageB.fixE z))) (StageB.lane0 c0 c1)
    let V := Tarn.wadd (Tarn.wadd (Tarn.wadd (Tarn.wmul a0 (StageB.fixB z)) (Tarn.wmul a1 (StageB.fixD z)))
      (Tarn.wmul a2 (StageB.fixF z))) (StageB.lane2 c2 c1)
    lift3 (Tarn.wmod (StageB.limb0 U) StageB.p) (Tarn.wmod (StageB.limb1 U V) StageB.p)
        (Tarn.wmod (StageB.limb2 V) StageB.p) = lift3 a0 a1 a2 * toF z + lift3 c0 c1 c2 ∧
      StageB.limb0 U < 2 ^ 200 ∧ StageB.limb1 U V < 2 ^ 200 ∧ StageB.limb2 V < 2 ^ 200 := by
  intro U V
  have s02 : Tarn.wadd (l0 z) (l2 z) = l0 z + l2 z := wadd_lit (by omega)
  have s12 : Tarn.wadd (l1 z) (l2 z) = l1 z + l2 z := wadd_lit (by omega)
  have r1 : (l0 z + l2 z) % 0xffffffff00000001 < 0xffffffff00000001 := Nat.mod_lt _ (by decide)
  have r2 : (l1 z + l2 z) % 0xffffffff00000001 < 0xffffffff00000001 := Nat.mod_lt _ (by decide)
  have fA : StageB.fixA z = word (l0 z) (l1 z % 0x10000000000000) := lane0_exact (x0 := l0 z) (x1 := l1 z) (by omega)
  have fB : StageB.fixB z = word (l2 z) (l1 z / 0x10000000000000) :=
    lane2_exact (x2 := l2 z) (x1 := l1 z) (by omega) (by omega)
  have fC : StageB.fixC z = word (l2 z) ((l0 z + l2 z) % 0xffffffff00000001 % 0x10000000000000) := by
    show StageB.lane0 (l2 z) (Tarn.wmod (Tarn.wadd (l0 z) (l2 z)) StageB.p) = _
    rw [s02, wmod_p]; exact lane0_exact (by omega)
  have fD : StageB.fixD z = word (l1 z) ((l0 z + l2 z) % 0xffffffff00000001 / 0x10000000000000) := by
    show StageB.lane2 (l1 z) (Tarn.wmod (Tarn.wadd (l0 z) (l2 z)) StageB.p) = _
    rw [s02, wmod_p]; exact lane2_exact (by omega) (by omega)
  have fE : StageB.fixE z = word (l1 z) ((l1 z + l2 z) % 0xffffffff00000001 % 0x10000000000000) := by
    show StageB.lane0 (l1 z) (Tarn.wmod (Tarn.wadd (l1 z) (l2 z)) StageB.p) = _
    rw [s12, wmod_p]; exact lane0_exact (by omega)
  have fF : StageB.fixF z = word ((l0 z + l2 z) % 0xffffffff00000001) ((l1 z + l2 z) % 0xffffffff00000001 / 0x10000000000000) := by
    show StageB.lane2 (Tarn.wmod (Tarn.wadd (l0 z) (l2 z)) StageB.p)
      (Tarn.wmod (Tarn.wadd (l1 z) (l2 z)) StageB.p) = _
    rw [s02, s12, wmod_p, wmod_p]; exact lane2_exact (by omega) (by omega)
  have cU : StageB.lane0 c0 c1 = word c0 (c1 % 0x10000000000000) := lane0_exact hc0
  have cV : StageB.lane2 c2 c1 = word c2 (c1 / 0x10000000000000) := lane2_exact hc2 hc1
  -- Round of U.
  obtain ⟨u1, fu1⟩ := lane_first (m := a0) (x := l0 z) (h := l1 z % 0x10000000000000) (by omega) (by omega)
    (by omega)
  obtain ⟨u2, fu2⟩ := lane_step fu1 (m := a1) (x := l2 z) (h := (l0 z + l2 z) % 0xffffffff00000001 % 0x10000000000000) (by omega)
    (by omega) (by omega)
  obtain ⟨u3, fu3⟩ := lane_step fu2 (m := a2) (x := l1 z) (h := (l1 z + l2 z) % 0xffffffff00000001 % 0x10000000000000) (by omega)
    (by omega) (by omega)
  obtain ⟨u4, fu4⟩ := lane_step fu3 (m := 1) (x := c0) (h := c1 % 0x10000000000000) (by omega) (by omega)
    (by omega)
  have hU : U = word (a0 * l0 z + a1 * l2 z + a2 * l1 z + 1 * c0)
      (a0 * (l1 z % 0x10000000000000) + a1 * ((l0 z + l2 z) % 0xffffffff00000001 % 0x10000000000000) + a2 * ((l1 z + l2 z) % 0xffffffff00000001 % 0x10000000000000) +
        1 * (c1 % 0x10000000000000)) := by
    show Tarn.wadd (Tarn.wadd (Tarn.wadd (Tarn.wmul a0 (StageB.fixA z)) (Tarn.wmul a1 (StageB.fixC z)))
      (Tarn.wmul a2 (StageB.fixE z))) (StageB.lane0 c0 c1) = _
    rw [fA, fC, fE, cU, u1, u2, u3, ← wmul_one (w := word c0 (c1 % 0x10000000000000)) (by unfold word; omega), u4]
  -- Round of V.
  obtain ⟨v1, fv1⟩ := lane_first (m := a0) (x := l2 z) (h := l1 z / 0x10000000000000) (by omega) (by omega)
    (by omega)
  obtain ⟨v2, fv2⟩ := lane_step fv1 (m := a1) (x := l1 z) (h := (l0 z + l2 z) % 0xffffffff00000001 / 0x10000000000000) (by omega)
    (by omega) (by omega)
  obtain ⟨v3, fv3⟩ := lane_step fv2 (m := a2) (x := (l0 z + l2 z) % 0xffffffff00000001)
    (h := (l1 z + l2 z) % 0xffffffff00000001 / 0x10000000000000) (by omega) (by omega) (by omega)
  obtain ⟨v4, fv4⟩ := lane_step fv3 (m := 1) (x := c2) (h := c1 / 0x10000000000000) (by omega) (by omega)
    (by omega)
  have hV : V = word (a0 * l2 z + a1 * l1 z + a2 * ((l0 z + l2 z) % 0xffffffff00000001) + 1 * c2)
      (a0 * (l1 z / 0x10000000000000) + a1 * ((l0 z + l2 z) % 0xffffffff00000001 / 0x10000000000000) + a2 * ((l1 z + l2 z) % 0xffffffff00000001 / 0x10000000000000) +
        1 * (c1 / 0x10000000000000)) := by
    show Tarn.wadd (Tarn.wadd (Tarn.wadd (Tarn.wmul a0 (StageB.fixB z)) (Tarn.wmul a1 (StageB.fixD z)))
      (Tarn.wmul a2 (StageB.fixF z))) (StageB.lane2 c2 c1) = _
    rw [fB, fD, fF, cV, v1, v2, v3, ← wmul_one (w := word c2 (c1 / 0x10000000000000)) (by unfold word; omega), v4]
  obtain ⟨L0, L1, L2⟩ := lane_limbs fu4 fv4 (by omega)
  obtain ⟨g0, g1⟩ := fu4
  obtain ⟨g2, g3⟩ := fv4
  rw [hU, hV]
  refine ⟨?_, by rw [L0]; omega, by rw [L1]; omega, by rw [L2]; omega⟩
  rw [wmod_p, wmod_p, wmod_p, lift3_mod, L0, L1, L2]
  have k1 := recut a0 (l1 z); have k2 := recut a1 ((l0 z + l2 z) % 0xffffffff00000001)
  have k3 := recut a2 ((l1 z + l2 z) % 0xffffffff00000001); have k4 := recut 1 c1
  rw [show a0 * (l1 z % 0x10000000000000) + a1 * ((l0 z + l2 z) % 0xffffffff00000001 % 0x10000000000000) + a2 * ((l1 z + l2 z) % 0xffffffff00000001 % 0x10000000000000) +
      1 * (c1 % 0x10000000000000) + 0x10000000000000 * (a0 * (l1 z / 0x10000000000000) + a1 * ((l0 z + l2 z) % 0xffffffff00000001 / 0x10000000000000) +
        a2 * ((l1 z + l2 z) % 0xffffffff00000001 / 0x10000000000000) + 1 * (c1 / 0x10000000000000)) =
      a0 * l1 z + a1 * ((l0 z + l2 z) % 0xffffffff00000001) + a2 * ((l1 z + l2 z) % 0xffffffff00000001) + 1 * c1 by omega]
  simp only [toF, lift3, Nat.cast_add, Nat.cast_mul, Nat.cast_one, cast_mod]
  linear_combination (-((a1 : F) * l2 z + (a2 : F) * l1 z) - (a2 : F) * l2 z * u) * u_cube


theorem lane0_zero : StageB.lane0 0 0 = 0 := by
  rw [lane0_exact (by decide)]; rfl

/-- **The step of `openingSum`**: `a z + r` in `F`, limbs reduced. -/
theorem horner_add {a0 a1 a2 z r : ℕ} (ha0 : a0 < 0x40000000000000000) (ha1 : a1 < 0x40000000000000000)
    (ha2 : a2 < 0x40000000000000000) (hz : l0 z < 0xffffffff00000001 ∧ l1 z < 0xffffffff00000001 ∧
      l2 z < 0xffffffff00000001) (hr : l0 r < 2 ^ 80) :
    let U := Tarn.wadd (Tarn.wadd (Tarn.wmul a0 (StageB.fixA z)) (Tarn.wmul a1 (StageB.fixC z)))
      (Tarn.wmul a2 (StageB.fixE z))
    let V := Tarn.wadd (Tarn.wadd (Tarn.wmul a0 (StageB.fixB z)) (Tarn.wmul a1 (StageB.fixD z)))
      (Tarn.wmul a2 (StageB.fixF z))
    let b0 := Tarn.wmod (Tarn.wadd (StageB.limb0 U) (Tarn.wshr 160 r)) StageB.p
    let b1 := Tarn.wmod (Tarn.wadd (StageB.limb1 U V) (Tarn.wand (Tarn.wshr 80 r) StageB.low)) StageB.p
    let b2 := Tarn.wmod (Tarn.wadd (StageB.limb2 V) (Tarn.wand r StageB.low)) StageB.p
    b0 < 0xffffffff00000001 ∧ b1 < 0xffffffff00000001 ∧ b2 < 0xffffffff00000001 ∧
      lift3 b0 b1 b2 = lift3 a0 a1 a2 * toF z + toF r := by
  intro U V b0 b1 b2
  have hU : Tarn.wadd U (StageB.lane0 0 0) = U := by
    rw [lane0_zero]; unfold U Tarn.wadd; simp
  have hV : Tarn.wadd V (StageB.lane2 0 0) = V := by
    rw [show StageB.lane2 0 0 = 0 by rw [lane2_exact (by decide) (by decide)]; rfl]; unfold V Tarn.wadd; simp
  have H := horner_wide (c0 := 0) (c1 := 0) (c2 := 0) (z := z) ha0 ha1 ha2 (by decide) (by decide) (by decide)
    hz.1 hz.2.1 hz.2.2
  simp only [] at H
  rw [hU, hV] at H
  obtain ⟨H, B0, B1, B2⟩ := H
  have r1 : Tarn.wand (Tarn.wshr 80 r) StageB.low < 2 ^ 80 := by rw [wand_low]; exact Nat.mod_lt _ (by decide)
  have r2 : Tarn.wand r StageB.low < 2 ^ 80 := by rw [wand_low]; exact Nat.mod_lt _ (by decide)
  have r0 : Tarn.wshr 160 r < 2 ^ 80 := hr
  have e0 : Tarn.wadd (StageB.limb0 U) (Tarn.wshr 160 r) = StageB.limb0 U + Tarn.wshr 160 r :=
    wadd_lit (by omega)
  have e1 : Tarn.wadd (StageB.limb1 U V) (Tarn.wand (Tarn.wshr 80 r) StageB.low) =
      StageB.limb1 U V + Tarn.wand (Tarn.wshr 80 r) StageB.low := wadd_lit (by omega)
  have e2 : Tarn.wadd (StageB.limb2 V) (Tarn.wand r StageB.low) = StageB.limb2 V + Tarn.wand r StageB.low :=
    wadd_lit (by omega)
  refine ⟨by unfold b0; rw [wmod_p]; exact Nat.mod_lt _ (by decide),
    by unfold b1; rw [wmod_p]; exact Nat.mod_lt _ (by decide),
    by unfold b2; rw [wmod_p]; exact Nat.mod_lt _ (by decide), ?_⟩
  unfold b0 b1 b2
  rw [e0, e1, e2, wmod_p, wmod_p, wmod_p, lift3_mod]
  rw [wmod_p, wmod_p, wmod_p, lift3_mod] at H
  have : lift3 (StageB.limb0 U + Tarn.wshr 160 r) (StageB.limb1 U V + Tarn.wand (Tarn.wshr 80 r) StageB.low)
      (StageB.limb2 V + Tarn.wand r StageB.low) =
      lift3 (StageB.limb0 U) (StageB.limb1 U V) (StageB.limb2 V) + toF r := by
    unfold toF lift3 l0 l1 l2; push_cast; ring
  rw [this, H]
  simp [lift3]

end Refine
