import Refine.Rep
import Refine.Sel
import Refine.FunW1

/-!
# The functional over `F`: row kernels (Phase B7c, Leg C)

`kern_F`: the kernels `Functional.kernels` stores are `Sel.kern` at the
point and the coins of `T`, for the shifts `0, 1, 3`.
-/

namespace Refine.FunR

open Tarn Refine.Exec Refine.FunW Refine.AirW

attribute [local irreducible] StageB.times StageB.sub StageB.wsub StageB.times1 StageB.sum2 StageB.square

theorem kk_vals : kkW 0 = 0 ∧ kkW 1 = 1 ∧ kkW 2 = 3 := by decide

theorem bit_cond (k b : ℕ) (hb : b < 10) : ((Tarn.wand (Tarn.wshr b k) 1 == 0) = true) = (k.testBit b = false) := by
  rw [AirW.wand_one, AirW.wshr_lt (by omega), Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (k / 2 ^ b) with h | h <;> simp [h]

theorem rep_same {a b : ℕ} {x y : F} (ha : Rep 0xffffffff00000001 a x) (hb : Rep 0xffffffff00000001 b y) :
    Rep 0x10000000000000000000 (sameW a b) (1 + 2 * (x * y) - (x + y)) := by
  have t := rep_times ha hb (by norm_num) (by norm_num)
  have w := rep_wmul t (k := 2) (by norm_num) (by norm_num)
  have a1 := rep_wadd rep_one w (by norm_num)
  have a2 := rep_wadd ha hb (by norm_num)
  have r := rep_sub a1 a2 (by norm_num) (by norm_num)
  refine (r.mono (by norm_num)).congr ?_
  push_cast; ring

theorem rep_up {a b : ℕ} {x y : F} (ha : Rep 0xffffffff00000001 a x) (hb : Rep 0xffffffff00000001 b y) :
    Rep 0x10000000000000000000 (upW a b) (y - x * y) :=
  (rep_sub hb (rep_times ha hb (by norm_num) (by norm_num)) (by norm_num) (by norm_num)).mono (by norm_num)

theorem rep_down {a b : ℕ} {x y : F} (ha : Rep 0xffffffff00000001 a x) (hb : Rep 0xffffffff00000001 b y) :
    Rep 0x10000000000000000000 (downW a b) (x - x * y) :=
  (rep_sub ha (rep_times ha hb (by norm_num) (by norm_num)) (by norm_num) (by norm_num)).mono (by norm_num)

theorem kd_F (k : ℕ) (s : Array ℕ) (r c : ℕ → F) (hr : ∀ b, b < 10 → Rep 0xffffffff00000001 s[3 + b]! (r b))
    (hc : ∀ b, b < 10 → Rep 0xffffffff00000001 s[83 + b]! (c b)) : ∀ n, n ≤ 10 →
    Rep 0xffffffff00000001 (loopF (kdF k s) n (StageB.one, 0)).1 (Sel.kd k r c n false) ∧
      Rep 0xffffffff00000001 (loopF (kdF k s) n (StageB.one, 0)).2 (Sel.kd k r c n true)
  | 0, _ => by
    rw [loopF.eq_1]
    exact ⟨rep_one.mono (by norm_num), (rep_zero.mono (by norm_num)).congr (by simp [Sel.kd])⟩
  | n + 1, hn => by
    obtain ⟨i0, i1⟩ := kd_F k s r c hr hc n (by omega)
    have hS := rep_same (hr n (by omega)) (hc n (by omega))
    have hU := rep_up (hr n (by omega)) (hc n (by omega))
    have hD := rep_down (hr n (by omega)) (hc n (by omega))
    rw [loopF.eq_2]
    generalize loopF (kdF k s) n (StageB.one, 0) = L at i0 i1 ⊢
    unfold kdF
    simp only [Sel.kd]
    by_cases hw : (Tarn.wand (Tarn.wshr n k) 1 == 0) = true
    · have hk : k.testBit n = false := (bit_cond k n (by omega)) ▸ hw
      rw [if_pos hw]
      simp only [hk, Bool.false_eq_true, if_false]
      refine ⟨(rep_sum2 i0 hS i1 hU (by norm_num) (by norm_num) (by norm_num) (by norm_num)).congr ?_,
        (rep_times i1 hD (by norm_num) (by norm_num)).congr ?_⟩
      · simp only [Sel.same, Sel.up]
      · simp only [Sel.down]
    · have hk : k.testBit n = true := by
        have := (bit_cond k n (by omega)) ▸ hw
        simpa using this
      rw [if_neg hw]
      simp only [hk, if_true]
      refine ⟨(rep_times i0 hU (by norm_num) (by norm_num)).congr ?_,
        (rep_sum2 i0 hD i1 hS (by norm_num) (by norm_num) (by norm_num) (by norm_num)).congr ?_⟩
      · simp only [Sel.up]
      · simp only [Sel.same, Sel.down]

/-- **The row kernels over `F`.** -/
theorem kern_F {s s' : Array ℕ} {k : ℕ} {cd : Tarn.Call} (hs : s.size = 682)
    (e : StageB.Functional.kernels s k cd = .ok s') (r c : ℕ → F)
    (hr : ∀ b, b ≤ 10 → Rep 0xffffffff00000001 s[3 + b]! (r b))
    (hc : ∀ b, b < 10 → Rep 0xffffffff00000001 s[83 + b]! (c b)) :
    s'.size = 682 ∧ (∀ i, (i < 353 ∨ 401 ≤ i) → s'[i]! = s[i]!) ∧
      ∀ i, i < 3 → ∀ h : Bool, Rep 0xffffffff00000001 s'[385 + 2 * i + (if h then 1 else 0)]!
        (Sel.kern (kkW i) r c h) := by
  obtain ⟨z, f, hk⟩ := kernels_word hs e
  refine ⟨z, f, fun i hi h => ?_⟩
  obtain ⟨d0, d1⟩ := kd_F (kkW i) s r c (fun b hb => hr b (by omega)) hc 10 le_rfl
  have r10 := hr 10 le_rfl
  have e0 := rep_sub (rep_one) r10 (by norm_num) (by norm_num)
  obtain ⟨k0, k1⟩ := hk i hi
  cases h
  · simp only [Bool.false_eq_true, if_false, Nat.add_zero, Sel.kern]
    rw [k0]
    exact rep_times e0 d0 (by norm_num) (by norm_num)
  · simp only [if_true, Sel.kern]
    rw [show 385 + 2 * i + 1 = 386 + 2 * i by omega, k1]
    exact rep_sum2 r10 d0 e0 d1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Refine.FunR
