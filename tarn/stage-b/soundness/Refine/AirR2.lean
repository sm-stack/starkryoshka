import Refine.AirR

/-!
# The chain rows over `F` (Phase B7c, Leg C)

`chain_F`: the word `chainW s input mode` that `airChain` returns continues
the Horner sum of `input` by the chain groups of `AirF.airList`.
-/

namespace Refine

open StageB.Bounds Refine.AirW Finset

attribute [local irreducible] StageB.times StageB.sub StageB.wsub StageB.times1 StageB.sum2 StageB.square

section
variable {s : Array ℕ}

/-- The bound of a pushed entry. -/
abbrev EB : ℕ := 0x10000000000000000 + 0xffffffff0000000100

theorem rep_fe (ho : ∀ j, j < 89 → Lim 0x10000000000000000 s[204 + j]!) :
    Rep (2 + 0xffffffff0000000100) (feW s) (AirF.fe (oF s)) := by
  unfold feW AirF.fe
  exact rep_sub rep_one (rep_wadd (rep_o ho (by norm_num)) (rep_o ho (by norm_num)) (by norm_num))
    (by norm_num) (by norm_num)

theorem toF_node : toF nodeW = AirF.node := rfl

theorem rep_node : Rep 0x10000000000000000 nodeW AirF.node := by
  have e : nodeW = reg 0xb1b0bbba00000000 0 0 := by unfold nodeW reg; norm_num
  exact ⟨e ▸ lim_reg (by norm_num) (by norm_num) (by norm_num) (by norm_num), rfl⟩

theorem rep_c3 (ho : ∀ j, j < 89 → Lim 0x10000000000000000 s[204 + j]!) {l : ℕ} (hl : l < 4) :
    Rep (2 * 0x10000000000000000) (Tarn.wadd s[204 + (76 + l)]! (Tarn.wmul (Tarn.wdiv l 3) nodeW))
      (oF s (76 + l) + ((l / 3 : ℕ) : F) * AirF.node) := by
  have hd : Tarn.wdiv l 3 = l / 3 := by unfold Tarn.wdiv; simp
  rw [hd]
  have o := rep_o ho (j := 76 + l) (by omega)
  by_cases h3 : l = 3
  · subst h3
    have m : Tarn.wmul (3 / 3) nodeW = nodeW := by unfold Tarn.wmul nodeW; norm_num
    rw [m]
    exact (rep_wadd o rep_node (by norm_num)).congr (by norm_num)
  · have h0 : l / 3 = 0 := by omega
    have m : Tarn.wmul (l / 3) nodeW = 0 := by rw [h0]; unfold Tarn.wmul; simp
    rw [m, h0]
    exact (rep_wadd o rep_zero (by norm_num)).mono (by norm_num) |>.congr (by simp)

theorem rep_child (ho : ∀ j, j < 89 → Lim 0x10000000000000000 s[204 + j]!) {l : ℕ} (hl : l < 4) :
    Rep 0x40000000000000000 (childW s l) (AirF.child (oF s) l) := by
  unfold childW AirF.child
  dsimp only
  have c0 := rep_o ho (j := 64 + l) (by omega)
  have c1 := rep_o ho (j := 68 + l) (by omega)
  have c2 := rep_o ho (j := 72 + l) (by omega)
  have c3 := rep_c3 ho hl
  have b0 := rep_o ho (j := 59) (by omega)
  have b1 := rep_o ho (j := 60) (by omega)
  have t1 := rep_times b0 (rep_sub c1 c0 (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  have t2 := rep_times b1 (rep_sub c2 c0 (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  have t3 := rep_times (rep_times b0 b1 (by norm_num) (by norm_num))
    (rep_sub (rep_wadd c0 c3 (by norm_num)) (rep_wadd c1 c2 (by norm_num)) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)
  exact (rep_wadd (rep_wadd (rep_wadd c0 t1 (by norm_num)) t2 (by norm_num)) t3 (by norm_num)).mono (by norm_num)

theorem g4_split (o : ℕ → F) : AirF.g4 o =
    (List.range 4).map (fun i => o (if i = 0 then 53 else 57 + i) * o (if i = 0 then 53 else 57 + i) -
      o (if i = 0 then 53 else 57 + i)) ++
    [o 53 * o 58, (1 - o 53) * o 49, AirF.fe o * o 50, AirF.fe o * o 48] ++
    (List.range 4).map (fun l => o 53 * (o (64 + (12 + l)) - o (32 + (12 + l)))) ++
    (List.range 4).map (fun l => o 58 * ((o (32 + l) + o (54 + l)) - AirF.child o l)) := by
  simp [AirF.g4, List.range_succ]

theorem rep_L4 (ho : ∀ j, j < 89 → Lim 0x10000000000000000 s[204 + j]!) :
    List.Forall₂ (Rep EB) (L4W s) (AirF.g4 (oF s)) := by
  have fe := rep_fe ho
  have o := fun j (hj : j < 89) => rep_o ho (j := j) hj
  rw [g4_split]
  unfold L4W
  refine List.rel_append (List.rel_append (List.rel_append (forall2_range 4 fun i hi => ?_) ?_)
    (forall2_range 4 fun i hi => ?_)) (forall2_range 4 fun i hi => ?_)
  · have hx : (if i = 0 then 53 else 57 + i) < 89 := by
      by_cases h : i = 0
      · rw [if_pos h]; omega
      · rw [if_neg h]; omega
    have x := o (if i = 0 then 53 else 57 + i) hx
    exact (rep_sub (rep_times x x (by norm_num) (by norm_num)) x (by norm_num) (by norm_num)).mono (by norm_num)
  · refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil)))
    · exact (rep_times (o 53 (by norm_num)) (o 58 (by norm_num)) (by norm_num) (by norm_num)).mono (by norm_num)
    · exact (rep_times (rep_sub rep_one (o 53 (by norm_num)) (by norm_num) (by norm_num)) (o 49 (by norm_num))
        (by norm_num) (by norm_num)).mono (by norm_num)
    · exact (rep_times fe (o 50 (by norm_num)) (by norm_num) (by norm_num)).mono (by norm_num)
    · exact (rep_times fe (o 48 (by norm_num)) (by norm_num) (by norm_num)).mono (by norm_num)
  · exact (rep_times (o 53 (by norm_num)) (rep_sub (o (64 + (12 + i)) (by omega)) (o (32 + (12 + i)) (by omega))
      (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)).mono (by norm_num)
  · exact (rep_times (o 58 (by norm_num)) (rep_sub (rep_wadd (o (32 + i) (by omega)) (o (54 + i) (by omega))
      (by norm_num))
      (rep_child ho hi) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)).mono (by norm_num)

theorem rep_L5 (ho : ∀ j, j < 89 → Lim 0x10000000000000000 s[204 + j]!) {st : AirF.St}
    (hr : ∀ i, i < 8 → Rep 0x10000000000000000 s[127 + i]! (st.root i)) {r : ℕ} (hr2 : r < 2) :
    List.Forall₂ (Rep EB) (L5W s r) (AirF.g5 st (oF s) r) := by
  unfold L5W AirF.g5
  refine forall2_range 4 fun l hl => ?_
  exact (rep_times (rep_fe ho) (rep_sub (rep_wadd (rep_o ho (by omega)) (rep_o ho (by omega)) (by norm_num))
    (hr _ (by omega)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)).mono (by norm_num)

theorem g7_split (st : AirF.St) (S o : ℕ → F) : AirF.g7 st S o =
    (S 4 * ((o 85 + o 53) - (o 49 + 2 * AirF.fe o)) - S 7 * AirF.fe o) ::
    ([S 4 * ((o 86 + o 58) - (o 50 + ((11 + st.mode : ℕ) : F) * AirF.fe o)),
      S 4 * o 58 * (o 48 - (4 * o 84 + o 59 + 2 * o 60)),
      S 4 * o 53 * (o 84 - o 48),
      S 4 * (o 87 - (o 53 * o 51 + o 58 * (o 51 * (1 + o 59 * (o 52 - 1)) * (1 + o 60 * (o 52 * o 52 - 1))) +
        7 * AirF.fe o)),
      S 4 * (o 88 - (o 53 * o 52 + o 58 * ((o 52 * o 52) * (o 52 * o 52)) + AirF.fe o * AirF.key (170 + 6 * st.mode))) -
        S 7 * AirF.fe o * AirF.key (171 + 6 * st.mode),
      S 4 * AirF.fe o * (o 76 - (0x4c45414600000001 : ℕ))] ++
    (List.range 3).map (fun i => S 4 * AirF.fe o * o (64 + (13 + i)))) := by
  simp [AirF.g7, List.range_succ]

theorem rep_E0 (ho : ∀ j, j < 89 → Lim 0x10000000000000000 s[204 + j]!) {BS : ℕ} {S : ℕ → F}
    (hS : ∀ i, i < 12 → Rep BS s[317 + i]! (S i)) (hBS : BS ≤ 0x40000000000000000000) :
    Rep (0xffffffff00000001 + 0xffffffff0000000100) (E0W s)
      (S 4 * ((oF s 85 + oF s 53) - (oF s 49 + 2 * AirF.fe (oF s))) - S 7 * AirF.fe (oF s)) := by
  unfold E0W
  have fe := rep_fe ho
  have s4 := hS 4 (by norm_num); have s7 := hS 7 (by norm_num)
  simp only [Nat.reduceAdd] at s4 s7
  have w := rep_wsub (rep_wadd (rep_o ho (j := 85) (by norm_num)) (rep_o ho (j := 53) (by norm_num)) (by norm_num))
    (rep_wadd (rep_o ho (j := 49) (by norm_num)) (rep_wmul fe (k := 2) (by norm_num) (by norm_num)) (by norm_num))
    (by norm_num) (by norm_num)
  exact (rep_sub (rep_times s4 w (by omega) (by norm_num)) (rep_times s7 fe (by omega) (by norm_num))
    (by norm_num) (by norm_num)).congr (by push_cast; ring)

theorem wmul6 {mode : ℕ} (h : mode ≤ 1) (c : ℕ) (hc : c < 1000) : Tarn.wadd c (Tarn.wmul 6 mode) = c + 6 * mode := by
  have : Tarn.wmul 6 mode = 6 * mode := by unfold Tarn.wmul; exact Nat.mod_eq_of_lt (by omega)
  rw [this]; exact Refine.Exec.wadd_small (by omega)

theorem rep_L7 (ho : ∀ j, j < 89 → Lim 0x10000000000000000 s[204 + j]!) {BS : ℕ} {S : ℕ → F}
    (hS : ∀ i, i < 12 → Rep BS s[317 + i]! (S i)) (hBS : BS ≤ 0x40000000000000000000)
    {st : AirF.St} {mode : ℕ} (hm : st.mode = mode) (hmode : mode ≤ 1) :
    List.Forall₂ (Rep (0xffffffff00000001 + EB)) (L7W s mode) (AirF.g7 st S (oF s)).tail := by
  rw [g7_split]
  unfold L7W
  dsimp only
  have fe := rep_fe ho
  have o := fun j (hj : j < 89) => rep_o ho (j := j) hj
  have s4 := hS 4 (by norm_num); have s7 := hS 7 (by norm_num)
  simp only [Nat.reduceAdd] at s4 s7
  have one := rep_one
  have pw2 := rep_times (o 52 (by norm_num)) (o 52 (by norm_num)) (by norm_num) (by norm_num)
  refine List.rel_append (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil)))))) (forall2_range 3 fun i hi => ?_)
  · have hk : Tarn.wadd 11 mode = 11 + st.mode := by rw [hm]; exact Refine.Exec.wadd_small (by omega)
    rw [hk]
    have w := rep_wsub (rep_wadd (o 86 (by norm_num)) (o 58 (by norm_num)) (by norm_num))
      (rep_wadd (o 50 (by norm_num)) (rep_wmul fe (k := 11 + st.mode) (by omega) (by omega)) (by omega))
      (by norm_num) (by omega)
    exact (rep_times s4 w (by omega) (by omega)).mono (by norm_num)
  · have w := rep_sub (o 48 (by norm_num)) (rep_wadd (rep_wadd (rep_wmul (o 84 (by norm_num)) (k := 4) (by norm_num)
      (by norm_num)) (o 59 (by norm_num)) (by norm_num)) (rep_wmul (o 60 (by norm_num)) (k := 2) (by norm_num)
      (by norm_num)) (by norm_num)) (by norm_num) (by norm_num)
    exact (rep_times (rep_times s4 (o 58 (by norm_num)) (by omega) (by norm_num)) w (by norm_num) (by norm_num)).mono
      (by norm_num) |>.congr (by push_cast; ring)
  · exact (rep_times (rep_times s4 (o 53 (by norm_num)) (by omega) (by norm_num))
      (rep_sub (o 84 (by norm_num)) (o 48 (by norm_num)) (by norm_num) (by norm_num)) (by norm_num)
      (by norm_num)).mono (by norm_num)
  · have st1 := rep_times (rep_times (o 51 (by norm_num)) (rep_wadd one (rep_times (o 59 (by norm_num))
      (rep_sub (o 52 (by norm_num)) one (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num))
      (by norm_num) (by norm_num)) (rep_wadd one (rep_times (o 60 (by norm_num))
      (rep_sub pw2 one (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num)) (by norm_num)
      (by norm_num)
    have w := rep_wsub (o 87 (by norm_num)) (rep_wadd (rep_wadd (rep_times (o 53 (by norm_num)) (o 51 (by norm_num))
      (by norm_num) (by norm_num)) (rep_times (o 58 (by norm_num)) st1 (by norm_num) (by norm_num)) (by norm_num))
      (rep_wmul fe (k := 7) (by norm_num) (by norm_num)) (by norm_num)) (by norm_num) (by norm_num)
    exact (rep_times s4 w (by omega) (by norm_num)).mono (by norm_num) |>.congr (by push_cast; ring)
  · rw [wmul6 hmode 170 (by norm_num), wmul6 hmode 171 (by norm_num), ← hm]
    have k0 := keyW_lt (170 + 6 * st.mode)
    have k1 := keyW_lt (171 + 6 * st.mode)
    have w := rep_wsub (o 88 (by norm_num)) (rep_wadd (rep_wadd (rep_times (o 53 (by norm_num)) (o 52 (by norm_num))
      (by norm_num) (by norm_num)) (rep_times (o 58 (by norm_num)) (rep_times pw2 pw2 (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)) (by norm_num)) (rep_times1 fe (by norm_num) (k0.trans (by norm_num)))
      (by norm_num)) (by norm_num) (by norm_num)
    exact (rep_sub (rep_times s4 w (by omega) (by norm_num)) (rep_times1 (rep_times s7 fe (by omega) (by norm_num))
      (by norm_num) (k1.trans (by norm_num))) (by norm_num) (by norm_num)).mono (by norm_num)
      |>.congr (by rw [key_eq, key_eq])
  · have k := rep_ofBase (k := 5495870689179074561) (by norm_num)
    exact (rep_times (rep_times s4 fe (by omega) (by norm_num)) (rep_sub (o 76 (by norm_num)) k (by norm_num)
      (by norm_num)) (by norm_num) (by norm_num)).mono (by norm_num) |>.congr (by norm_num)
  · exact (rep_times (rep_times s4 fe (by omega) (by norm_num)) (o (64 + (13 + i)) (by omega)) (by norm_num)
      (by norm_num)).mono (by norm_num)

theorem hF_cons_pow (α Y e : F) (L : List F) : hF α Y (e :: L) = Y * α ^ (L.length + 1) + hF α e L := by
  show hF α (Y * α + e) L = _
  rw [hF_eq, hF_eq]; ring

theorem g45_len (st : AirF.St) (o : ℕ → F) (r : ℕ) : (AirF.g4 o).length = 16 ∧ (AirF.g5 st o r).length = 4 := by
  simp [AirF.g4, AirF.g5]

/-- **The chain rows over `F`**: `airChain` continues the Horner sum. -/
theorem chain_F (ho : ∀ j, j < 89 → Lim 0x10000000000000000 s[204 + j]!)
    {α : F} (ha : Rep 0xffffffff00000001 s[102]! α) {BS : ℕ} {S : ℕ → F}
    (hS : ∀ i, i < 12 → Rep BS s[317 + i]! (S i)) (hBS : BS ≤ 0x40000000000000000000)
    {st : AirF.St} {mode : ℕ} (hm : st.mode = mode) (hmode : mode ≤ 1)
    (hr : ∀ i, i < 8 → Rep 0x10000000000000000 s[127 + i]! (st.root i))
    {BI input : ℕ} {X : F} (hI : Rep BI input X) (hBI : BI ≤ 0x100000000000000000000) :
    Rep 0x10000000000000000000 (chainW s input mode)
      (hF α X ((AirF.g4 (oF s)).map ((S 5 + S 6) * ·) ++ (AirF.g5 st (oF s) 0).map (S 5 * ·) ++
        (AirF.g5 st (oF s) 1).map (S 6 * ·) ++ AirF.g7 st S (oF s))) := by
  have s5 := hS 5 (by norm_num); have s6 := hS 6 (by norm_num)
  simp only [Nat.reduceAdd] at s5 s6
  have z := rep_zero.mono (C := 0xffffffff00000001 + EB) (by norm_num)
  have E : (0xffffffff00000001 + EB : ℕ) ≤ 0x100000000000000000000 := by norm_num
  have h4 := rep_hW z ha (rep_L4 ho) le_rfl E
  have t0 := rep_dot2 hI (rep_powA ha 16 (by norm_num)) (rep_wadd s5 s6 (by omega)) h4 hBI (by norm_num)
    (by omega) E
  have t1 := rep_dot2 t0 (rep_powA ha 4 (by norm_num)) s5 (rep_hW z ha (rep_L5 ho hr (r := 0) (by norm_num))
    le_rfl E) (by norm_num) (by norm_num) (by omega) E
  have t2 := rep_dot2 t1 (rep_powA ha 4 (by norm_num)) s6 (rep_hW z ha (rep_L5 ho hr (r := 1) (by norm_num))
    le_rfl E) (by norm_num) (by norm_num) (by omega) E
  have h7 := rep_hW ((rep_E0 ho hS hBS).mono (C := 0xffffffff00000001 + EB) (by norm_num)) ha
    (rep_L7 ho hS hBS hm hmode) (by norm_num) (by norm_num)
  have f := rep_wadd (rep_times t2 (rep_powA ha 10 (by norm_num)) (by norm_num) (by norm_num)) h7 (by norm_num)
  refine (f.mono (by norm_num)).congr ?_
  obtain ⟨l4, l5⟩ := g45_len st (oF s) 0
  obtain ⟨-, l5'⟩ := g45_len st (oF s) 1
  rw [g7_split, List.tail_cons, hF_append, hF_append, hF_append, hF_close, hF_close, hF_close, l4, l5, l5',
    hF_cons_pow]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_range]
  rfl

end

end Refine
