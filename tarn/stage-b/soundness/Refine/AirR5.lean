import Refine.AirR3
import Refine.AirR4
import Refine.AirW5

/-!
# `airCheck` over `F` (Phase B7c, Leg C)

`air_F`: when `airCheck` leaves a nonzero verdict in slot 98, the claim
`c[100]` is the batched constraint value `AirF.term st α (Sel.selF mode R) O`
at the coin `α = c[102]`, the zerocheck point `R = c[104 ..]`, the openings
`O = c[204 ..]`, the Stage A coins `c[165 ..]` and the roots `c[127 ..]`.
-/

noncomputable section

namespace Refine

open Refine.AirW

attribute [local irreducible] StageB.times StageB.sub StageB.wsub StageB.times1 StageB.sum2 StageB.square

theorem rep_of_lim {B a : ℕ} (h : Lim B a) : Rep B a (toF a) := ⟨h, rfl⟩

/-- **The AIR check over `F`.** -/
theorem air_F {c r : Array ℕ} {cd : Tarn.Call} (hmode : c[101]! ≤ 1)
    (ho : ∀ j, j < 89 → Lim 0x10000000000000000 c[204 + j]!) (ha : Lim 0xffffffff00000001 c[102]!)
    (hp : ∀ j, j < 11 → Lim 0xffffffff00000001 c[104 + j]!)
    (hc : ∀ i, i < 17 → Lim 0x10000000000000000 c[165 + i]!)
    (hr : ∀ i, i < 8 → Lim 0x10000000000000000 c[127 + i]!)
    (hcl : Lim 0x10000000000000000000 c[100]!)
    {st : AirF.St} (hst : st.mode = c[101]!) (hsc : ∀ i, i < 17 → st.coin i = toF c[165 + i]!)
    (hsr : ∀ i, i < 8 → st.root i = toF c[127 + i]!)
    {R : Fin 11 → F} (hR : ∀ j : Fin 11, R j = toF c[104 + (j : ℕ)]!)
    {O : ℕ → F} (hO : ∀ j, j < 89 → O j = toF c[204 + j]!)
    (e : StageB.Air.airCheck (Array.replicate 402 0) c cd = .ok r) (hok : r[98]! ≠ 0) :
    toF c[100]! = AirF.term st (toF c[102]!) (Sel.selF c[101]! R) O := by
  obtain ⟨s0, s1, s2, f1, f3, g1, g2, g3, p1, p2, hv⟩ := airCheck_word hmode e
  -- the arrays agree with `c`
  have c0 : ∀ i, 98 ≤ i → i < 293 → s1[i]! = c[i]! := fun i h1 h2 => by
    rw [g2 i (by omega) (by omega)]
    have := f3 (i - 98) (by omega); rwa [Nat.add_sub_cancel' h1] at this
  have c2 : ∀ i, 98 ≤ i → i < 293 → s2[i]! = c[i]! := fun i h1 h2 => by rw [p2 i (by omega), c0 i h1 h2]
  have hRc : ∀ j, j < 11 → Rep 0xffffffff00000001 s0[104 + j]! (Sel.co R j) := fun j hj => by
    have := f3 (6 + j) (by omega)
    rw [show 98 + (6 + j) = 104 + j by omega] at this
    rw [this, Sel.co, dif_pos hj, hR]
    exact rep_of_lim (hp j hj)
  have BS : (0x115fffffeea00000118 : ℕ) ≤ 0x40000000000000000000 := by norm_num
  have hS1 : ∀ i, i < 12 → Rep 0x115fffffeea00000118 s1[317 + i]! (Sel.selF c[101]! R i) := fun i hi => by
    rw [g3 i hi]; exact sel_F hRc hmode i hi
  have hS2 : ∀ i, i < 12 → Rep 0x115fffffeea00000118 s2[317 + i]! (Sel.selF c[101]! R i) := fun i hi => by
    rw [p2 _ (by omega)]; exact hS1 i hi
  have ho1 : ∀ j, j < 89 → Rep 0x10000000000000000 s1[204 + j]! (O j) := fun j hj => by
    rw [c0 _ (by omega) (by omega), hO j hj]; exact rep_of_lim (ho j hj)
  have ho2 : ∀ j, j < 89 → Rep 0x10000000000000000 s2[204 + j]! (O j) := fun j hj => by
    rw [p2 _ (by omega)]; exact ho1 j hj
  have ha1 : Rep 0xffffffff00000001 s1[102]! (toF c[102]!) := by
    rw [c0 102 (by omega) (by omega)]; exact rep_of_lim ha
  have ha2 : Rep 0xffffffff00000001 s2[102]! (toF c[102]!) := by rw [p2 _ (by omega)]; exact ha1
  have hr2 : ∀ i, i < 8 → Rep 0x10000000000000000 s2[127 + i]! (st.root i) := fun i hi => by
    rw [c2 _ (by omega) (by omega), hsr i hi]; exact rep_of_lim (hr i hi)
  have hc2 : ∀ i, i < 17 → Rep 0x10000000000000000 s2[165 + i]! (st.coin i) := fun i hi => by
    rw [c2 _ (by omega) (by omega), hsc i hi]; exact rep_of_lim (hc i hi)
  -- the three blocks of rows
  have P := perm_F ho1 ha1 (fun i hi => hS1 i (by omega)) (by norm_num)
  have Ch := chain_F ho2 ha2 hS2 BS hst hmode hr2 P (by norm_num)
  have Q := query_F ho2 ha2 hS2 BS hst hmode hc2 Ch (by norm_num)
  have V : hF (toF c[102]!) (hF (toF c[102]!) (AirF.horner (toF c[102]!) ((AirF.g0 O).map (Sel.selF c[101]! R 0 * ·) ++
      (AirF.g1 O).map (Sel.selF c[101]! R 1 * ·) ++ (AirF.g2 O).map (Sel.selF c[101]! R 2 * ·) ++
      (AirF.g3 O).map (Sel.selF c[101]! R 3 * ·)))
      ((AirF.g4 O).map ((Sel.selF c[101]! R 5 + Sel.selF c[101]! R 6) * ·) ++
        (AirF.g5 st O 0).map (Sel.selF c[101]! R 5 * ·) ++ (AirF.g5 st O 1).map (Sel.selF c[101]! R 6 * ·) ++
        AirF.g7 st (Sel.selF c[101]! R) O))
      ((AirF.g8 O).map ((Sel.selF c[101]! R 8 + Sel.selF c[101]! R 9) * ·) ++
        [AirF.e8 st (Sel.selF c[101]! R) O] ++
        (AirF.g9 O).map ((Sel.selF c[101]! R 10 + Sel.selF c[101]! R 11) * ·) ++
        AirF.e9 st (Sel.selF c[101]! R) O) = AirF.term st (toF c[102]!) (Sel.selF c[101]! R) O := by
    rw [← hF_zero, ← hF_append, ← hF_append, hF_zero]
    unfold AirF.term AirF.airList
    simp only [List.append_assoc]
  rw [V] at Q
  -- the verdict
  have hw : Tarn.weq (StageB.times1 (queryW s2 (chainW s2 (permW s1) c[101]!) c[101]!) 1)
      (StageB.times1 c[100]! 1) ≠ 0 := by
    intro h0; rw [h0] at hv; apply hok; rw [hv]; exact Nat.and_zero _
  unfold Tarn.weq at hw
  have heq : StageB.times1 (queryW s2 (chainW s2 (permW s1) c[101]!) c[101]!) 1 = StageB.times1 c[100]! 1 := by
    by_contra h; exact hw (if_neg h)
  have t1 := (rep_times1 Q (by norm_num) (k := 1) (by norm_num)).2
  have t2 := (rep_times1 (rep_of_lim hcl) (by norm_num) (k := 1) (by norm_num)).2
  rw [heq, t2] at t1
  calc toF c[100]! = toF c[100]! * ((1 : ℕ) : F) := by rw [Nat.cast_one, mul_one]
    _ = AirF.term st (toF c[102]!) (Sel.selF c[101]! R) O * ((1 : ℕ) : F) := t1
    _ = AirF.term st (toF c[102]!) (Sel.selF c[101]! R) O := by rw [Nat.cast_one, mul_one]

end Refine
