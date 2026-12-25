import Refine.Rep
import Refine.Sel
import Refine.AirW4

/-!
# The selectors over `F` (Phase B7c, Leg C)

`sel_F`: the twelve selector words `selW` of `selectors_word` are the
selectors `Sel.selF mode R` at the zerocheck point `R`, with limbs below
`0x115fffffeea00000118`.
-/

noncomputable section

namespace Refine

open Refine.AirW Finset

attribute [local irreducible] StageB.times StageB.sub StageB.wsub StageB.times1 StageB.sum2 StageB.square

section
variable {s : Array ℕ} {R : Fin 11 → F}

/-- Summand `j` of `Sel.pre R x m t`. -/
def termF (R : Fin 11 → F) (x m t j : ℕ) : F :=
  if x.testBit j then Sel.hiEq R x j * (1 - Sel.co R j) *
    Sel.tabm (Sel.co R) m j (((m - 1) * (x >>> (j + 1) <<< (j + 1)) + t) % m) else 0

/-- Factor `t` of `Sel.preE R x`. -/
def litF (R : Fin 11 → F) (x t : ℕ) : F := if x.testBit t then Sel.co R t else 1 - Sel.co R t

theorem tF_pos {x m t j : ℕ} (h : x.testBit j = true) : termF R x m t j = Sel.hiEq R x j * (1 - Sel.co R j) *
    Sel.tabm (Sel.co R) m j (((m - 1) * (x >>> (j + 1) <<< (j + 1)) + t) % m) := by unfold termF; rw [if_pos h]

theorem tF_neg {x m t j : ℕ} (h : x.testBit j = false) : termF R x m t j = 0 := by
  unfold termF; rw [if_neg (by simp [h])]

theorem lF_pos {x t : ℕ} (h : x.testBit t = true) : litF R x t = Sel.co R t := by unfold litF; rw [if_pos h]

theorem lF_neg {x t : ℕ} (h : x.testBit t = false) : litF R x t = 1 - Sel.co R t := by
  unfold litF; rw [if_neg (by simp [h])]

theorem rep_t3 (hR : ∀ j, j < 11 → Rep 0xffffffff00000001 s[104 + j]! (Sel.co R j)) :
    ∀ j, j ≤ 11 → ∀ x, Rep (2 + j * 0xffffffff00000001) (t3W s j x) (Sel.tab3 (Sel.co R) j x)
  | 0, _, x => by
    rw [t3W.eq_1, Sel.tab3]
    by_cases h : x = 0
    · rw [if_pos h, if_pos h]; exact rep_one.mono (by norm_num)
    · rw [if_neg h, if_neg h]; exact rep_zero.mono (by norm_num)
  | j + 1, hj, x => by
    have ih := rep_t3 hR j (by omega)
    rw [t3W.eq_2, Sel.tab3]
    refine (rep_wadd (ih x) (rep_times (hR j (by omega))
      (rep_sub (ih ((x + 2 - j % 2) % 3)) (ih x) (by omega) (by omega)) (by norm_num) (by omega))
      (by omega)).mono (by omega)

theorem rep_t2 (hR : ∀ j, j < 11 → Rep 0xffffffff00000001 s[104 + j]! (Sel.co R j)) :
    ∀ j x, Rep 0xffffffff0000000102 (t2W s j x) (Sel.tab2 (Sel.co R) j x)
  | 0, x => by
    rw [t2W.eq_1, Sel.tab2]
    by_cases h : x = 0
    · rw [if_pos h, if_pos h]; exact rep_one.mono (by norm_num)
    · rw [if_neg h, if_neg h]; exact rep_zero.mono (by norm_num)
  | j + 1, x => by
    rw [t2W.eq_2, Sel.tab2]
    by_cases h : x = 0
    · rw [if_pos h, if_pos h]
      exact (rep_sub rep_one (hR 0 (by decide)) (by norm_num) (by norm_num)).mono (by norm_num)
    · rw [if_neg h, if_neg h]
      by_cases h1 : x = 1
      · rw [if_pos h1, if_pos h1]; exact (hR 0 (by decide)).mono (by norm_num)
      · rw [if_neg h1, if_neg h1]; exact rep_zero.mono (by norm_num)

theorem rep_tab (hR : ∀ j, j < 11 → Rep 0xffffffff00000001 s[104 + j]! (Sel.co R j)) {x m j t : ℕ}
    (hm : m = 2 ∨ m = 3) (hj : j ≤ 10) :
    Rep 0xffffffff0000000102 (tabW s (hiW x m j t))
      (Sel.tabm (Sel.co R) m j (((m - 1) * (x >>> (j + 1) <<< (j + 1)) + t) % m)) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  unfold tabW hiW Sel.tabm
  have hv := Nat.mod_lt ((m - 1) * (x / 2 ^ (j + 1) * 2 ^ (j + 1)) + t) (show m > 0 by omega)
  generalize ((m - 1) * (x / 2 ^ (j + 1) * 2 ^ (j + 1)) + t) % m = v at hv ⊢
  rcases hm with rfl | rfl
  · rw [if_neg (by omega), if_neg (by omega)]
    have e1 : (36 * (3 - 2) + 3 * j + v - 36) / 3 = j := by omega
    have e2 : (36 * (3 - 2) + 3 * j + v - 36) % 3 = v := by omega
    rw [e1, e2]; exact rep_t2 hR j v
  · rw [if_pos (by omega), if_pos rfl]
    have e1 : (36 * (3 - 3) + 3 * j + v) / 3 = j := by omega
    have e2 : (36 * (3 - 3) + 3 * j + v) % 3 = v := by omega
    rw [e1, e2]; exact (rep_t3 hR j (by omega) v).mono (by omega)

theorem rep_ps (hR : ∀ j, j < 11 → Rep 0xffffffff00000001 s[104 + j]! (Sel.co R j)) {x m : ℕ}
    (hm : m = 2 ∨ m = 3) : ∀ n, n ≤ 11 →
    Rep (1 + n * 0xffffffff00000001) (loopF (psF (fun j => s[104 + j]!) (tabW s) x m) n (0, 0, 0, StageB.one)).1
        (∑ j ∈ Ico (11 - n) 11, termF R x m 0 j) ∧
      Rep (1 + n * 0xffffffff00000001) (loopF (psF (fun j => s[104 + j]!) (tabW s) x m) n (0, 0, 0, StageB.one)).2.1
        (∑ j ∈ Ico (11 - n) 11, termF R x m 1 j) ∧
      Rep (1 + n * 0xffffffff00000001) (loopF (psF (fun j => s[104 + j]!) (tabW s) x m) n (0, 0, 0, StageB.one)).2.2.1
        (∑ j ∈ Ico (11 - n) 11, termF R x m 2 j) ∧
      Rep (2 + n * 0xffffffff0000000100) (loopF (psF (fun j => s[104 + j]!) (tabW s) x m) n (0, 0, 0, StageB.one)).2.2.2
        (∏ t ∈ Ico (11 - n) 11, litF R x t) := by
  intro n hn
  induction n with
  | zero =>
    rw [loopF.eq_1, Nat.sub_zero, Ico_self, sum_empty, sum_empty, sum_empty, prod_empty]
    exact ⟨rep_zero.mono (by norm_num), rep_zero.mono (by norm_num), rep_zero.mono (by norm_num),
      rep_one.mono (by norm_num)⟩
  | succ n ih =>
    obtain ⟨ha, hb, hc, hf⟩ := ih (by omega)
    rw [loopF.eq_2]
    generalize loopF (psF (fun j => s[104 + j]!) (tabW s) x m) n (0, 0, 0, StageB.one) = p at ha hb hc hf ⊢
    obtain ⟨a, b, c, f⟩ := p
    dsimp only at ha hb hc hf
    have hj : 11 - (n + 1) = 10 - n := by omega
    have hj1 : 10 - n + 1 = 11 - n := by omega
    rw [hj]
    have sp : ∀ t, ∑ j ∈ Ico (10 - n) 11, termF R x m t j =
        termF R x m t (10 - n) + ∑ j ∈ Ico (11 - n) 11, termF R x m t j := by
      intro t; rw [sum_eq_sum_Ico_succ_bot (by omega), hj1]
    have pp : ∏ t ∈ Ico (10 - n) 11, litF R x t = litF R x (10 - n) * ∏ t ∈ Ico (11 - n) 11, litF R x t := by
      rw [prod_eq_prod_Ico_succ_bot (by omega), hj1]
    have hh : Sel.hiEq R x (10 - n) = ∏ t ∈ Ico (11 - n) 11, litF R x t := by
      unfold Sel.hiEq litF; rw [hj1]
    have hr := hR (10 - n) (by omega)
    have hT : ∀ t, Rep 0xffffffff0000000102 (tabW s (hiW x m (10 - n) t))
        (Sel.tabm (Sel.co R) m (10 - n) (((m - 1) * (x >>> (10 - n + 1) <<< (10 - n + 1)) + t) % m)) :=
      fun t => rep_tab hR hm (by omega)
    have hft := rep_times hf hr (by omega) (by norm_num)
    have hmiss := rep_sub hf hft (by omega) (by norm_num)
    rw [sp, sp, sp, pp]
    unfold psF
    dsimp only
    by_cases hbit : x / 2 ^ (10 - n) % 2 = 1
    · have tb : x.testBit (10 - n) = true := by rw [Nat.testBit_eq_decide_div_mod_eq]; exact decide_eq_true hbit
      rw [if_pos hbit]
      dsimp only
      rw [tF_pos tb, tF_pos tb, tF_pos tb, lF_pos tb, hh]
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact (rep_wadd ha (rep_times hmiss (hT 0) (by omega) (by norm_num)) (by omega)).mono (by omega)
          |>.congr (by ring)
      · exact (rep_wadd hb (rep_times hmiss (hT 1) (by omega) (by norm_num)) (by omega)).mono (by omega)
          |>.congr (by ring)
      · exact (rep_wadd hc (rep_times hmiss (hT 2) (by omega) (by norm_num)) (by omega)).mono (by omega)
          |>.congr (by ring)
      · exact (hft.mono (by omega)).congr (by ring)
    · have tb : x.testBit (10 - n) = false := by rw [Nat.testBit_eq_decide_div_mod_eq]; exact decide_eq_false hbit
      rw [if_neg hbit]
      dsimp only
      rw [tF_neg tb, tF_neg tb, tF_neg tb, lF_neg tb]
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact (ha.mono (by omega)).congr (by ring)
      · exact (hb.mono (by omega)).congr (by ring)
      · exact (hc.mono (by omega)).congr (by ring)
      · exact (hmiss.mono (by omega)).congr (by ring)

theorem rows_eq : ∀ i, i < 6 → ∀ mode, mode ≤ 1 →
    Tarn.wand (Tarn.wshr (Tarn.wmul 12 i) (rowsW mode)) 2047 = (Sel.rowsOf mode >>> (12 * i)) &&& 2047 ∧
      Tarn.wsub 3 (Tarn.wdiv i 3) = 3 - i / 3 := by decide

theorem rep_preW (hR : ∀ j, j < 11 → Rep 0xffffffff00000001 s[104 + j]! (Sel.co R j)) {mode : ℕ} (hmode : mode ≤ 1)
    (n : ℕ) (hn : n < 24) : Rep 0xafffffff50000000c (preW s mode n) (Sel.preN mode R n) := by
  obtain ⟨e1, e2⟩ := rows_eq (n / 4) (by omega) mode hmode
  have hm := m_cases (n / 4) (by omega)
  obtain ⟨ha, hb, hc, hf⟩ := rep_ps (x := Tarn.wand (Tarn.wshr (Tarn.wmul 12 (n / 4)) (rowsW mode)) 2047) hR hm 11 le_rfl
  rw [Nat.sub_self, ← range_eq_Ico] at ha hb hc hf
  unfold preW preP psW Sel.preN
  dsimp only
  rw [e1, e2] at ha hb hc hf ⊢
  rw [e2] at hm
  have pre_eq : ∀ t, Sel.pre R ((Sel.rowsOf mode >>> (12 * (n / 4))) &&& 2047) (3 - n / 4 / 3) t =
      ∑ j ∈ range 11, termF R ((Sel.rowsOf mode >>> (12 * (n / 4))) &&& 2047) (3 - n / 4 / 3) t j := fun t => rfl
  have preE_eq : Sel.preE R ((Sel.rowsOf mode >>> (12 * (n / 4))) &&& 2047) =
      ∏ t ∈ range 11, litF R ((Sel.rowsOf mode >>> (12 * (n / 4))) &&& 2047) t := rfl
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h
  · rw [if_pos h, if_neg (by omega), h, pre_eq]; exact ha.mono (by norm_num)
  · rw [if_neg (by omega), if_pos h, if_neg (by omega), h, pre_eq]; exact hb.mono (by norm_num)
  · rw [if_neg (by omega), if_neg (by omega), if_pos h, if_neg (by omega), h, pre_eq]; exact hc.mono (by norm_num)
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h, preE_eq]
    exact ((rep_times1 hf (by norm_num) (by norm_num)).mono (by norm_num)).congr (by rw [Nat.cast_one, mul_one])

/-- **The selectors over `F`.** -/
theorem sel_F (hR : ∀ j, j < 11 → Rep 0xffffffff00000001 s[104 + j]! (Sel.co R j)) {mode : ℕ} (hmode : mode ≤ 1)
    (k : ℕ) (hk : k < 12) : Rep 0x115fffffeea00000118 (selW s mode k) (Sel.selF mode R k) := by
  have p := fun n (hn : n < 24) => rep_preW hR hmode n hn
  have W := fun a b (ha : a < 24) (hb : b < 24) => rep_wadd (p a ha) (p b hb) (by norm_num)
  have S := fun {A B : ℕ} {u v : ℕ} {x y : F} (hu : Rep A u x) (hv : Rep B v y)
      (hA : A ≤ 0x15ffffffea00000018) (hB : B ≤ 0x15ffffffea00000018) =>
    (rep_sub (hu.mono hA) (hv.mono hB) (by norm_num) (by norm_num)).mono (by norm_num : (0x15ffffffea00000018 : ℕ) +
      0xffffffff0000000100 ≤ 0x115fffffeea00000118)
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨
      k = 11) with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    simp only [selW, selL, List.getD_cons_succ, List.getD_cons_zero, Sel.selF]
  · exact (p 8 (by norm_num)).mono (by norm_num)
  · exact (p 9 (by norm_num)).mono (by norm_num)
  · exact (W 10 11 (by norm_num) (by norm_num)).mono (by norm_num)
  · exact (p 2 (by norm_num)).mono (by norm_num)
  · exact S (p 10 (by norm_num)) (W 2 3 (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  · exact S (W 6 7 (by norm_num) (by norm_num)) (W 2 3 (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  · exact S (W 10 11 (by norm_num) (by norm_num)) (W 6 7 (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  · exact S (p 10 (by norm_num)) (p 6 (by norm_num)) (by norm_num) (by norm_num)
  · exact S (p (17 - mode) (by omega)) (p (13 - mode) (by omega)) (by norm_num) (by norm_num)
  · exact S (p (21 - mode) (by omega)) (p (17 - mode) (by omega)) (by norm_num) (by norm_num)
  · exact S (p (16 + mode) (by omega)) (p (12 + mode) (by omega)) (by norm_num) (by norm_num)
  · exact S (p (20 + mode) (by omega)) (p (16 + mode) (by omega)) (by norm_num) (by norm_num)

end

end Refine
