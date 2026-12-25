import Refine.AirR2
import Refine.AirW3

/-!
# The query rows over `F` (Phase B7c, Leg C)

`query_F`: the word `queryW s total0 mode` that `airQuery` leaves in slot
345 continues the Horner sum of `total0` by the fold and term rows of
`AirF.airList`.
-/

namespace Refine

open StageB.Bounds Refine.AirW Finset

attribute [local irreducible] StageB.times StageB.sub StageB.wsub StageB.times1 StageB.sum2 StageB.square

theorem rep_mulU {A a : ℕ} {x : F} (ha : Rep A a x) (hA : 2 * A ≤ 0x100000000000000000000) :
    Rep (2 * A) (StageB.mulU a) (u * x) := by
  obtain ⟨a0, a1, a2⟩ := ha.1
  obtain ⟨e, t⟩ := toF_mulU (a := a) (by omega)
  refine ⟨?_, by rw [t, ha.2]⟩
  rw [e]; exact lim_reg (by omega) (by omega) (by omega) hA

theorem rep_triple {a b c : ℕ} {x y z : F} (ha : Rep 0x10000000000000000 a x) (hb : Rep 0x10000000000000000 b y)
    (hc : Rep 0x10000000000000000 c z) :
    Rep (7 * 0x10000000000000000) (StageB.triple a b c) (AirF.triple x y z) := by
  have e : StageB.triple a b c = Tarn.wadd a (StageB.mulU (Tarn.wadd b (StageB.mulU c))) := rfl
  rw [e]
  exact (rep_wadd ha (rep_mulU (rep_wadd hb (rep_mulU hc (by norm_num)) (by norm_num)) (by norm_num))
    (by norm_num)).mono (by norm_num) |>.congr (by unfold AirF.triple; ring)

/-! ### The Stage A fold -/

theorem rep_tpow {t step : ℕ} {τ : F} (ht : Rep 0xffffffff00000001 t τ) (hs : step < 0x100000000000000000000) :
    ∀ j, Rep 0xffffffff00000001 (tpow t step j) (τ * (step : F) ^ j)
  | 0 => ht.congr (by simp)
  | j + 1 => by
    unfold tpow
    exact (rep_times1 (rep_tpow ht hs j) (by norm_num) hs).congr (by ring)

theorem stepW_spec (step0 : ℕ) (h : step0 < 0xffffffff00000001) : ∀ i,
    stepW step0 i < 0xffffffff00000001 ∧ (stepW step0 i : F) = (step0 : F) ^ 2 ^ i
  | 0 => ⟨h, by simp [stepW]⟩
  | i + 1 => by
    obtain ⟨h1, h2⟩ := stepW_spec step0 h i
    have e : stepW step0 (i + 1) = stepW step0 i * stepW step0 i % 0xffffffff00000001 := by
      show Tarn.wmulmod _ _ StageB.p = _
      unfold Tarn.wmulmod; rw [if_neg (by decide)]
    refine ⟨by rw [e]; exact Nat.mod_lt _ (by decide), ?_⟩
    rw [e, cast_mod, Nat.cast_mul, h2, ← pow_add, pow_succ, mul_two]

theorem rep_foldW {s : Array ℕ} {st : AirF.St} {c0 size step0 BL : ℕ} {L : ℕ → ℕ} {Lf : ℕ → F}
    (hc : ∀ i, i < 5 → Rep 0xffffffff00000001 s[165 + c0 + i]! (st.coin (c0 + i)))
    (ho : ∀ i, i < 5 → Rep 0x10000000000000000 s[252 + i]! (oF s (48 + i)))
    (hstep : step0 < 0xffffffff00000001)
    (hL : ∀ j, j < 2 * size → Rep BL (L j) (Lf j)) (hP : 0xffffffff00000001 ≤ BL)
    (hBL : BL ≤ 0xffffffff0000000101) :
    ∀ i, i ≤ 5 → ∀ j, j < 2 * size →
      Rep BL (foldW s c0 size step0 i L j) (AirF.foldF st (oF s) c0 size (step0 : F) i Lf j)
  | 0, _, j, hj => hL j hj
  | i + 1, hi, j, hj => by
    have ih := rep_foldW hc ho hstep hL hP hBL i (by omega)
    have hh : size / 2 ^ i ≤ size := Nat.div_le_self _ _
    obtain ⟨sl, se⟩ := stepW_spec step0 hstep i
    unfold foldW lvlW AirF.foldF AirF.foldLvl
    dsimp only
    by_cases h : j < size / 2 ^ i
    · rw [if_pos h, if_pos h]
      have a := ih j hj
      have b := ih (j + size / 2 ^ i) (by omega)
      have lf := rep_sub rep_one (hc i (by omega)) (by norm_num) (by norm_num)
      have tt := rep_tpow (rep_times (hc i (by omega)) (ho i (by omega)) (by norm_num) (by norm_num))
        (step := stepW step0 i) (by omega) j
      refine (rep_dot2 lf (rep_wadd a b (by omega)) tt (rep_sub a b (by omega) (by omega)) (by norm_num)
        (by omega) (by norm_num) (by omega)).mono hP |>.congr ?_
      rw [se]
    · rw [if_neg h, if_neg h]; exact ih j hj

/-! ### `eqPowers` and the digits -/

theorem rep_eqW {s : Array ℕ} {st : AirF.St} {c0 o0 lo N : ℕ}
    (hc : ∀ i, i < N → Rep 0xffffffff00000001 s[165 + c0 + lo + i]! (st.coin (c0 + lo + i)))
    (ho : ∀ i, i < N → Rep 0x10000000000000000 s[204 + o0 + lo + i]! (oF s (o0 + lo + i))) :
    ∀ n, n ≤ N → Rep 0xffffffff00000001 (eqW s c0 o0 lo n) (AirF.eqPow st (oF s) c0 o0 lo n)
  | 0, _ => by
    unfold eqW AirF.eqPow; rw [loopF.eq_1]
    exact (rep_one.mono (by norm_num)).congr (by simp)
  | n + 1, hn => by
    have ih := rep_eqW hc ho n (by omega)
    unfold eqW AirF.eqPow at *
    rw [loopF.eq_2, prod_range_succ]
    exact rep_times ih (rep_wadd rep_one (rep_times (hc n (by omega)) (rep_sub (ho n (by omega)) rep_one
      (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num)) (by norm_num) (by norm_num)

theorem rep_topW {s : Array ℕ} (ho : ∀ j, j < 89 → Lim 0x10000000000000000 s[204 + j]!) : ∀ n, n ≤ 32 →
    Rep (n * 0xffffffff00000001 + 1) (loopF (fun i t => if i > 15 then
        Tarn.wadd t (StageB.times1 (o s (15 + i)) (Tarn.wshl (Tarn.wsub (Tarn.wmul 2 i) 32) 1)) else t) n 0)
      (∑ i ∈ range n, if 15 < i then oF s (15 + i) * ((2 ^ (2 * i - 32) : ℕ) : F) else 0)
  | 0, _ => by rw [loopF.eq_1]; exact rep_zero.congr (by simp)
  | n + 1, hn => by
    have ih := rep_topW ho n (by omega)
    rw [loopF.eq_2, sum_range_succ]
    by_cases c : n > 15
    · rw [if_pos c, if_pos c]
      have k : Tarn.wshl (Tarn.wsub (Tarn.wmul 2 n) 32) 1 = 2 ^ (2 * n - 32) := by
        have w1 : Tarn.wmul 2 n = 2 * n := by unfold Tarn.wmul; exact Nat.mod_eq_of_lt (by omega)
        have w2 : Tarn.wsub (2 * n) 32 = 2 * n - 32 := by unfold Tarn.wsub; omega
        rw [w1, w2]; unfold Tarn.wshl; rw [if_pos (by omega), Nat.one_mul]
        exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
      rw [k]
      have hk : 2 ^ (2 * n - 32) < 0x100000000000000000000 :=
        lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) (show 2 * n - 32 < 80 by omega)) (by norm_num)
      exact (rep_wadd ih (rep_times1 (rep_o ho (j := 15 + n) (by omega)) (by norm_num) hk) (by nlinarith)).mono
        (by nlinarith)
    · rw [if_neg c, if_neg c, add_zero]; exact ih.mono (by nlinarith)

theorem top_eq (o : ℕ → F) : (∑ i ∈ range 32, if 15 < i then o (15 + i) * ((2 ^ (2 * i - 32) : ℕ) : F) else 0) =
    AirF.top o := by
  unfold AirF.top
  rw [range_eq_Ico, ← sum_Ico_consecutive _ (show 0 ≤ 16 by norm_num) (show 16 ≤ 32 by norm_num)]
  rw [sum_eq_zero (fun i hi => by rw [if_neg (by simp at hi; omega)]), zero_add]
  exact sum_congr rfl (fun i hi => by rw [if_pos (by simp at hi; omega)])

theorem choose_wlt (m x y : ℕ) : Tarn.choose (Tarn.wlt m 2) x y = if m < 2 then x else y := by
  unfold Tarn.choose Tarn.wlt; by_cases h : m < 2 <;> simp [h]

section
variable {s : Array ℕ}

theorem rep_L8 (ho : ∀ j, j < 89 → Lim 0x10000000000000000 s[204 + j]!) :
    List.Forall₂ (Rep EB) (L8W s) (AirF.g8 (oF s)) := by
  unfold L8W AirF.g8
  refine List.rel_append (forall2_range 4 fun i hi => ?_) (.cons ?_ .nil)
  · exact (rep_sub (rep_o ho (j := 49 + i) (by omega)) (rep_times (rep_o ho (j := 48 + i) (by omega))
      (rep_o ho (j := 48 + i) (by omega)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)).mono (by norm_num)
  · exact (rep_sub (rep_times (rep_o ho (j := 48) (by norm_num)) (rep_o ho (j := 64) (by norm_num)) (by norm_num)
      (by norm_num)) rep_one (by norm_num) (by norm_num)).mono (by norm_num)

theorem rep_L9 (ho : ∀ j, j < 89 → Lim 0x10000000000000000 s[204 + j]!) :
    List.Forall₂ (Rep (8 * 0x10000000000000000 + 0xffffffff0000000100)) (L9W s) (AirF.g9 (oF s)) := by
  unfold L9W AirF.g9
  have o := fun j (hj : j < 89) => rep_o ho (j := j) hj
  refine List.rel_append (List.rel_append (forall2_range 14 fun m hm => ?_) (forall2_range 32 fun i hi => ?_))
    (.cons ?_ (.cons ?_ .nil))
  · rw [choose_wlt]
    have x := o m (by omega)
    have x2 := rep_times x x (by norm_num) (by norm_num)
    by_cases c : m < 2
    · rw [if_pos c, if_pos c]
      exact (rep_sub (o (1 + m) (by omega)) (rep_times x2 x2 (by norm_num) (by norm_num)) (by norm_num)
        (by norm_num)).mono (by norm_num) |>.congr (by ring)
    · rw [if_neg c, if_neg c]
      exact (rep_sub (o (1 + m) (by omega)) x2 (by norm_num) (by norm_num)).mono (by norm_num)
  · have d := o (15 + i) (by omega)
    have e := rep_sub (rep_times d d (by norm_num) (by norm_num)) (rep_wmul d (k := 3) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)
    exact (rep_times e (rep_wadd e (rep_wmul rep_one (k := 2) (by norm_num) (by norm_num)) (by norm_num))
      (by norm_num) (by norm_num)).mono (by norm_num) |>.congr (by push_cast; ring)
  · have t := rep_topW ho 32 le_rfl
    rw [top_eq] at t
    exact (rep_sub (rep_times (o 47 (by norm_num)) (rep_sub t (rep_ofBase (k := 4294967295) (by norm_num))
      (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) rep_one (by norm_num) (by norm_num)).mono (by norm_num)
  · exact (rep_sub (rep_triple (o 54 (by norm_num)) (o 55 (by norm_num)) (o 56 (by norm_num)))
      (rep_times (rep_triple (o 48 (by norm_num)) (o 49 (by norm_num)) (o 50 (by norm_num)))
        (rep_triple (o 51 (by norm_num)) (o 52 (by norm_num)) (o 53 (by norm_num))) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)).mono (by norm_num)

theorem mode_n {mode : ℕ} (h : mode ≤ 1) : Tarn.wand (Tarn.wsub (Tarn.wadd 11 mode) 6) 7 = 5 + mode ∧
    Tarn.wand (Tarn.wsub (Tarn.wadd 7 mode) 6) 7 = 1 + mode := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h | h <;> subst h <;> decide

theorem g89_len (o : ℕ → F) : (AirF.g8 o).length = 5 ∧ (AirF.g9 o).length = 48 := by
  simp [AirF.g8, AirF.g9]

/-- **The query rows over `F`**: `airQuery` continues the Horner sum. -/
theorem query_F (ho : ∀ j, j < 89 → Lim 0x10000000000000000 s[204 + j]!)
    {α : F} (ha : Rep 0xffffffff00000001 s[102]! α) {BS : ℕ} {S : ℕ → F}
    (hS : ∀ i, i < 12 → Rep BS s[317 + i]! (S i)) (hBS : BS ≤ 0x40000000000000000000)
    {st : AirF.St} {mode : ℕ} (hm : st.mode = mode) (hmode : mode ≤ 1)
    (hc : ∀ i, i < 17 → Rep 0xffffffff00000001 s[165 + i]! (st.coin i))
    {BI total0 : ℕ} {X : F} (hI : Rep BI total0 X) (hBI : BI ≤ 0x100000000000000000000) :
    Rep 0x10000000000000000000 (queryW s total0 mode)
      (hF α X ((AirF.g8 (oF s)).map ((S 8 + S 9) * ·) ++ [AirF.e8 st S (oF s)] ++
        (AirF.g9 (oF s)).map ((S 10 + S 11) * ·) ++ AirF.e9 st S (oF s))) := by
  have ro := fun j (hj : j < 89) => rep_o ho (j := j) hj
  have s8 := hS 8 (by norm_num); have s9 := hS 9 (by norm_num)
  have s10 := hS 10 (by norm_num); have s11 := hS 11 (by norm_num)
  simp only [Nat.reduceAdd] at s8 s9 s10 s11
  have E : (0xffffffff00000001 + EB : ℕ) ≤ 0x100000000000000000000 := by norm_num
  have h8 := rep_hW (rep_zero.mono (C := 0xffffffff00000001 + EB) (by norm_num)) ha (rep_L8 ho) le_rfl E
  have t1 := rep_dot2 hI (rep_powA ha 5 (by norm_num)) (rep_wadd s8 s9 (by omega)) h8 hBI (by norm_num) (by omega) E
  have v := rep_triple (ro 53 (by norm_num)) (ro 54 (by norm_num)) (ro 55 (by norm_num))
  have hob : ∀ i, i < 5 → Rep 0x10000000000000000 s[252 + i]! (oF s (48 + i)) := fun i hi => by
    have := ro (48 + i) (by omega); rwa [show 204 + (48 + i) = 252 + i by omega] at this
  have F0 := rep_foldW (st := st) (c0 := 0) (size := 16) (step0 := 18446744069414322177)
    (BL := 0x10000000000000000) (L := AirW.o s) (Lf := oF s)
    (fun i hi => by rw [Nat.add_zero, Nat.zero_add]; exact hc i (by omega)) hob (by norm_num)
    (fun j hj => ro j (by omega)) (by norm_num) (by norm_num) 5 le_rfl 0 (by norm_num)
  have f0 := rep_times1 F0 (by norm_num) (k := 17870283317245378561) (by norm_num)
  have F1 := rep_foldW (st := st) (c0 := 5) (size := 8) (step0 := 68719476736) (BL := 7 * 0x10000000000000000)
    (L := fun j => StageB.triple (AirW.o s (3 * j)) (AirW.o s (3 * j + 1)) (AirW.o s (3 * j + 2)))
    (Lf := fun j => AirF.triple (oF s (3 * j)) (oF s (3 * j + 1)) (oF s (3 * j + 2)))
    (fun i hi => by rw [Nat.add_assoc]; exact hc (5 + i) (by omega)) hob (by norm_num)
    (fun j hj => rep_triple (ro _ (by omega)) (ro _ (by omega)) (ro _ (by omega))) (by norm_num) (by norm_num)
    5 le_rfl 0 (by norm_num)
  have f1 := rep_times1 F1 (by norm_num) (k := 17293822565076172801) (by norm_num)
  have t2 := rep_wadd (rep_wadd (rep_times t1 ha (by norm_num) (by norm_num))
    (rep_times s8 (rep_sub v f0 (by norm_num) (by norm_num)) (by omega) (by norm_num)) (by norm_num))
    (rep_times s9 (rep_sub v f1 (by norm_num) (by norm_num)) (by omega) (by norm_num)) (by norm_num)
  have E9 : (0xffffffff00000001 + (8 * 0x10000000000000000 + 0xffffffff0000000100) : ℕ) ≤ 0x100000000000000000000 := by
    norm_num
  have h9 := rep_hW (rep_zero.mono (C := 0xffffffff00000001 + (8 * 0x10000000000000000 + 0xffffffff0000000100))
    (by norm_num)) ha (rep_L9 ho) le_rfl E9
  have t3 := rep_dot2 t2 (rep_powA ha 48 (by norm_num)) (rep_wadd s10 s11 (by omega)) h9 (by norm_num) (by norm_num)
    (by omega) E9
  have ta := rep_triple (ro 48 (by norm_num)) (ro 49 (by norm_num)) (ro 50 (by norm_num))
  have tb := rep_triple (ro 51 (by norm_num)) (ro 52 (by norm_num)) (ro 53 (by norm_num))
  have cc : ∀ c0 lo N, c0 + lo + N ≤ 17 → ∀ i, i < N →
      Rep 0xffffffff00000001 s[165 + c0 + lo + i]! (st.coin (c0 + lo + i)) := fun c0 lo N h i hi => by
    have := hc (c0 + lo + i) (by omega); rwa [← Nat.add_assoc, ← Nat.add_assoc] at this
  have oo : ∀ o0 lo N, o0 + lo + N ≤ 89 → ∀ i, i < N →
      Rep 0x10000000000000000 s[204 + o0 + lo + i]! (oF s (o0 + lo + i)) := fun o0 lo N h i hi => by
    have := ro (o0 + lo + i) (by omega); rwa [← Nat.add_assoc, ← Nat.add_assoc] at this
  obtain ⟨n0, n1⟩ := mode_n hmode
  have a0 := rep_eqW (cc 5 0 6 (by norm_num)) (oo 3 0 6 (by norm_num)) 6 le_rfl
  have a1 := rep_eqW (cc 9 0 6 (by norm_num)) (oo 2 0 6 (by norm_num)) 6 le_rfl
  have b0 := rep_eqW (cc 5 6 (5 + mode) (by omega)) (oo 3 6 (5 + mode) (by omega)) (5 + mode) le_rfl
  have b1 := rep_eqW (cc 9 6 (1 + mode) (by omega)) (oo 2 6 (1 + mode) (by omega)) (1 + mode) le_rfl
  have t4 := rep_wadd (rep_times t3 ha (by norm_num) (by norm_num))
    (rep_wadd (rep_times s10 (rep_sub ta a0 (by norm_num) (by norm_num)) (by omega) (by norm_num))
      (rep_times s11 (rep_sub ta a1 (by norm_num) (by norm_num)) (by omega) (by norm_num)) (by norm_num)) (by norm_num)
  have t5 := rep_wadd (rep_times t4 ha (by norm_num) (by norm_num))
    (rep_wadd (rep_times s10 (rep_sub tb b0 (by norm_num) (by norm_num)) (by omega) (by norm_num))
      (rep_times s11 (rep_sub tb b1 (by norm_num) (by norm_num)) (by omega) (by norm_num)) (by norm_num)) (by norm_num)
  unfold queryW
  dsimp only
  rw [n0, n1]
  refine (t5.mono (by norm_num)).congr ?_
  obtain ⟨l8, l9⟩ := g89_len (oF s)
  rw [hF_append, hF_append, hF_append, hF_close, hF_close, l8, l9]
  simp only [AirF.e8, AirF.e9, AirF.f0, AirF.f1, hF, List.foldl_cons, List.foldl_nil, hm, AirF.horner]
  ring

end

end Refine
