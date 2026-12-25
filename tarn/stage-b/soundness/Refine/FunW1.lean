import Refine.AirW5
import Functional

/-!
# The functional over words: row kernels (Phase B7c, Leg C)

`kernels_word`: `Functional.kernels` stores, for the shifts `k = 0, 1, 3`,
the carry recurrence `kdW` of the ten low row bits at the point `T.point`
and the coins `T.coins`, closed by the eleventh point coordinate.
-/

namespace Refine.FunW

open Tarn Tarn.Surface Refine.Exec Refine.AirW

attribute [local irreducible] StageB.times StageB.sub StageB.wsub StageB.times1 StageB.sum2 StageB.square

theorem ker_lit (b : Nat) (h : b < 1000) : StageB.T.ker b = 353 + b := wadd_small (by omega)
theorem tpoint_lit (b : Nat) (h : b < 1000) : StageB.T.point b = 3 + b := wadd_small (by omega)
theorem tcoins_lit (b : Nat) (h : b < 1000) : StageB.T.coins b = 83 + b := wadd_small (by omega)

/-- Equal bits, a carry in and a carry out (`ker b`, `ker (10 + b)`, `ker (20 + b)`). -/
def sameW (r c : Nat) : Nat := StageB.sub (wadd StageB.one (wmul 2 (StageB.times r c))) (wadd r c)
def upW (r c : Nat) : Nat := StageB.sub c (StageB.times r c)
def downW (r c : Nat) : Nat := StageB.sub r (StageB.times r c)

/-- Bit `b` of the carry recurrence of shift `k`. -/
def kdF (k : Nat) (s : Array Nat) (b : Nat) (d : Nat × Nat) : Nat × Nat :=
  if (wand (wshr b k) 1 == 0) = true then
    (StageB.sum2 d.1 (sameW s[3 + b]! s[83 + b]!) d.2 (upW s[3 + b]! s[83 + b]!),
      StageB.times d.2 (downW s[3 + b]! s[83 + b]!))
  else (StageB.times d.1 (upW s[3 + b]! s[83 + b]!),
      StageB.sum2 d.1 (downW s[3 + b]! s[83 + b]!) d.2 (sameW s[3 + b]! s[83 + b]!))

/-- The carry recurrence after ten bits. -/
def kdW (k : Nat) (s : Array Nat) : Nat × Nat := loopF (kdF k s) 10 (StageB.one, 0)

/-- The shift of kernel `i`. -/
def kkW (i : Nat) : Nat := wand (wshr (wmul 4 i) 784) 3

theorem kernels_word {s s' : Array Nat} {k : Nat} {cd : Call} (hs : s.size = 682)
    (e : StageB.Functional.kernels s k cd = .ok s') :
    s'.size = 682 ∧ (∀ i, (i < 353 ∨ 401 ≤ i) → s'[i]! = s[i]!) ∧
      ∀ i, i < 3 → s'[385 + 2 * i]! = StageB.times (StageB.sub StageB.one s[13]!) (kdW (kkW i) s).1 ∧
        s'[386 + 2 * i]! = StageB.sum2 s[13]! (kdW (kkW i) s).1 (StageB.sub StageB.one s[13]!) (kdW (kkW i) s).2 := by
  unfold StageB.Functional.kernels at e
  obtain ⟨y, hy, e1⟩ := run_bind_ok e
  obtain ⟨z, hz, e2⟩ := run_bind_ok e1
  have e2 := run_pure_ok e2
  subst e2
  -- the bit factors
  have L1 := forIn_inv0 (fun b (x : Array Nat) => x.size = 682 ∧ (∀ j, (j < 353 ∨ 383 ≤ j) → x[j]! = s[j]!) ∧
      ∀ b', b' < b → x[353 + b']! = sameW s[3 + b']! s[83 + b']! ∧ x[363 + b']! = upW s[3 + b']! s[83 + b']! ∧
        x[373 + b']! = downW s[3 + b']! s[83 + b']!)
    ⟨hs, fun _ _ => rfl, fun _ h => absurd h (by omega)⟩ ?_ hy
  case refine_1 =>
    intro b x q hb ⟨g1, g2, g3⟩ hq
    have hq := run_pure_ok hq
    simp only [read_eq, tpoint_lit b (by omega), tcoins_lit b (by omega), ker_lit b (by omega),
      wadd_small (show 10 + b < 2 ^ 200 by omega), wadd_small (show 20 + b < 2 ^ 200 by omega),
      ker_lit (10 + b) (by omega), ker_lit (20 + b) (by omega)] at hq
    rw [g2 (3 + b) (by omega), g2 (83 + b) (by omega)] at hq
    subst hq
    refine ⟨_, rfl, by simp only [Exec.size_set, g1], fun j hj => ?_, fun b' hb' => ?_⟩
    · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega)]
      exact g2 j hj
    · have z0 : 353 + b < x.size := by rw [g1]; omega
      have z1 : ∀ v, 353 + (10 + b) < (x.set! (353 + b) v).size := fun v => by simp only [Exec.size_set, g1]; omega
      have z2 : ∀ v w, 353 + (20 + b) < ((x.set! (353 + b) v).set! (353 + (10 + b)) w).size := fun v w => by
        simp only [Exec.size_set, g1]; omega
      by_cases hbb : b' < b
      · obtain ⟨a1, a2, a3⟩ := g3 b' hbb
        refine ⟨?_, ?_, ?_⟩
        · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega)]; exact a1
        · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega)]; exact a2
        · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega)]; exact a3
      · have hb1 : b' = b := by omega
        subst hb1
        refine ⟨?_, ?_, ?_⟩
        · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_eq _ _ _ z0]; rfl
        · rw [get_set_ne _ _ _ _ (by omega), show 363 + b' = 353 + (10 + b') by omega, get_set_eq _ _ _ (z1 _)]; rfl
        · rw [show 373 + b' = 353 + (20 + b') by omega, get_set_eq _ _ _ (z2 _ _)]; rfl
  obtain ⟨y1, y2, y3⟩ := L1
  -- the three kernels
  have inner : ∀ (x : Array Nat) (kk : Nat) (d : Nat × Nat), (∀ b, b < 10 → x[353 + b]! = y[353 + b]! ∧
      x[363 + b]! = y[363 + b]! ∧ x[373 + b]! = y[373 + b]!) →
      StdDo.run (forIn [:10] (StageB.one, 0) fun b (__s : Nat × Nat) =>
        have d0 := __s.fst;
        have d1 := __s.snd;
        have same := StdDo.uncheckedRead x (StageB.T.ker b);
        have up := StdDo.uncheckedRead x (StageB.T.ker (wadd 10 b));
        have down := StdDo.uncheckedRead x (StageB.T.ker (wadd 20 b));
        if (wand (wshr b kk) 1 == 0) = true then
          have d0 := StageB.sum2 d0 same d1 up;
          have d1 := StageB.times d1 down;
          pure (ForInStep.yield (d0, d1))
        else
          have d1 := StageB.sum2 d0 down d1 same;
          have d0 := StageB.times d0 up;
          pure (ForInStep.yield (d0, d1))) cd = .ok d → d = kdW kk s := by
    intro x kk d hx hd
    refine forIn_fold0 (kdF kk s) (fun b dd hb => ?_) hd
    obtain ⟨a1, a2, a3⟩ := y3 b hb
    obtain ⟨b1, b2, b3⟩ := hx b hb
    simp only [read_eq, ker_lit _ (by omega : b < 1000), wadd_small (show 10 + b < 2 ^ 200 by omega),
      wadd_small (show 20 + b < 2 ^ 200 by omega), ker_lit (10 + b) (by omega), ker_lit (20 + b) (by omega),
      show 353 + (10 + b) = 363 + b by omega, show 353 + (20 + b) = 373 + b by omega, b1, b2, b3, a1, a2, a3]
    unfold kdF
    split <;> exact run_pure _ _
  have r10 : y[StageB.T.point 10]! = s[13]! := by rw [tpoint_lit 10 (by decide)]; exact y2 13 (by omega)
  have L2 := forIn_inv0 (fun i (x : Array Nat) => x.size = 682 ∧ (∀ j, (j < 385 ∨ 391 ≤ j) → x[j]! = y[j]!) ∧
      ∀ i', i' < i → x[385 + 2 * i']! = StageB.times (StageB.sub StageB.one s[13]!) (kdW (kkW i') s).1 ∧
        x[386 + 2 * i']! = StageB.sum2 s[13]! (kdW (kkW i') s).1 (StageB.sub StageB.one s[13]!) (kdW (kkW i') s).2)
    ⟨y1, fun _ _ => rfl, fun _ h => absurd h (by omega)⟩ ?_ hz
  case refine_1 =>
    intro i x q hi ⟨g1, g2, g3⟩ hq
    obtain ⟨d, hd, hq⟩ := run_bind_ok hq
    have hd := inner x _ d (fun b hb => ⟨g2 _ (by omega), g2 _ (by omega), g2 _ (by omega)⟩) hd
    have hq := run_pure_ok hq
    have w32 : wadd 32 (wmul 2 i) = 32 + 2 * i := by rw [wmul_small (by omega), wadd_small (by omega)]
    have w33 : wadd 33 (wmul 2 i) = 33 + 2 * i := by rw [wmul_small (by omega), wadd_small (by omega)]
    simp only [read_eq, r10, w32, w33, ker_lit (32 + 2 * i) (by omega), ker_lit (33 + 2 * i) (by omega),
      show 353 + (32 + 2 * i) = 385 + 2 * i by omega, show 353 + (33 + 2 * i) = 386 + 2 * i by omega] at hq
    rw [hd] at hq
    subst hq
    refine ⟨_, rfl, by simp only [Exec.size_set, g1], fun j hj => ?_, fun i' hi' => ?_⟩
    · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega)]; exact g2 j hj
    · have z0 : 385 + 2 * i < x.size := by rw [g1]; omega
      have z1 : ∀ v, 386 + 2 * i < (x.set! (385 + 2 * i) v).size := fun v => by simp only [Exec.size_set, g1]; omega
      by_cases hii : i' < i
      · obtain ⟨a1, a2⟩ := g3 i' hii
        exact ⟨by rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega)]; exact a1,
          by rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega)]; exact a2⟩
      · have hi1 : i' = i := by omega
        subst hi1
        exact ⟨by rw [get_set_ne _ _ _ _ (by omega), get_set_eq _ _ _ z0]; rfl, by rw [get_set_eq _ _ _ (z1 _)]; rfl⟩
  obtain ⟨z1, z2, z3⟩ := L2
  refine ⟨z1, fun i hi => ?_, z3⟩
  rw [z2 i (by omega), y2 i (by omega)]

end Refine.FunW
