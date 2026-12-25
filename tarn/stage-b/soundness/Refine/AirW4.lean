import Refine.AirW3

/-!
# `selectors` over words (Phase B7c, Leg C, Mathlib-free)

`residues_word` (the residue tables `t3W`, `t2W`), `prefixSums_word` (the
loop `psF`) and `selectors_word` with `selW`.
-/

namespace Refine.AirW

open Tarn Tarn.Surface Refine.Exec

attribute [local irreducible] StageB.times StageB.sub StageB.wsub StageB.times1 StageB.sum2 StageB.square

theorem tab_lit (i : Nat) (h : i < 1000) : StageB.C.tab i = i := by
  unfold StageB.C.tab; rw [wadd_small (by omega), Nat.zero_add]

theorem point_lit (i : Nat) (h : i < 1000) : StageB.C.point i = 104 + i := wadd_small (by omega)

theorem pre_lit (i : Nat) (h : i < 1000) : StageB.C.pre i = 293 + i := wadd_small (by omega)

theorem wmul_small {a b : Nat} (h : a * b < 2 ^ 200) : wmul a b = a * b := by
  unfold wmul; exact Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))

theorem wsub_small {a b : Nat} (h : b ≤ a) (h2 : a < 2 ^ 200) : wsub a b = a - b := by
  unfold wsub
  rw [show 2 ^ 256 + a - b = (a - b) + 2 ^ 256 by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

theorem wmod_ne {a m : Nat} (h : m ≠ 0) : wmod a m = a % m := by unfold wmod; rw [if_neg h]

theorem wand_one (a : Nat) : wand a 1 = a % 2 := Nat.and_one_is_mod a

theorem wshr_lt {k a : Nat} (h : k < 256) : wshr k a = a / 2 ^ k := by unfold wshr; rw [if_pos h]

/-! ### `residues` -/

/-- The mod-3 residue table: slot `3 j + x`. -/
def t3W (s : Array Nat) : Nat → Nat → Nat
  | 0, x => if x = 0 then StageB.one else 0
  | j + 1, x => wadd (t3W s j x) (StageB.times s[104 + j]! (StageB.sub (t3W s j ((x + 2 - j % 2) % 3)) (t3W s j x)))

/-- The mod-2 residue table: slot `36 + 3 j + x`. -/
def t2W (s : Array Nat) : Nat → Nat → Nat
  | 0, x => if x = 0 then StageB.one else 0
  | _ + 1, x => if x = 0 then StageB.sub StageB.one s[104]! else if x = 1 then s[104]! else 0

/-- Both tables by slot. -/
def tabW (s : Array Nat) (i : Nat) : Nat :=
  if i < 36 then t3W s (i / 3) (i % 3) else t2W s ((i - 36) / 3) ((i - 36) % 3)

theorem residues_word {s s' : Array Nat} {k : Nat} {cd : Call} (hs : s.size = 402)
    (e : StageB.Air.residues s k cd = .ok s') :
    s'.size = 402 ∧ (∀ i, 72 ≤ i → s'[i]! = s[i]!) ∧
      ∀ j x, j ≤ 11 → x < 3 → s'[3 * j + x]! = t3W s j x ∧ s'[36 + 3 * j + x]! = t2W s j x := by
  unfold StageB.Air.residues at e
  obtain ⟨y, hy, e1⟩ := run_bind_ok e
  have e1 := run_pure_ok e1
  subst e1
  simp only [read_eq, point_lit 0 (by decide), tab_lit 0 (by decide), tab_lit 1 (by decide),
    tab_lit 2 (by decide), tab_lit 36 (by decide), tab_lit 37 (by decide), tab_lit 38 (by decide)] at hy
  refine forIn_inv0 (fun j (st : Array Nat) => st.size = 402 ∧ (∀ i, 72 ≤ i → st[i]! = s[i]!) ∧
      ∀ j' x, j' ≤ j → x < 3 → st[3 * j' + x]! = t3W s j' x ∧ st[36 + 3 * j' + x]! = t2W s j' x)
    ⟨?_, ?_, ?_⟩ ?_ hy
  · simp only [Exec.size_set, hs]
  · intro i hi
    rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega),
      get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega)]
  · intro j' x hj hx
    have hj0 : j' = 0 := by omega
    subst hj0
    have z : ∀ i, i < 402 → ∀ (t : Array Nat), t.size = 402 → i < t.size := fun i hi t ht => by rw [ht]; exact hi
    have z1 : (s.set! 0 StageB.one).size = 402 := by rw [Exec.size_set, hs]
    have z2 : ((s.set! 0 StageB.one).set! 1 0).size = 402 := by rw [Exec.size_set, z1]
    have z3 : (((s.set! 0 StageB.one).set! 1 0).set! 2 0).size = 402 := by rw [Exec.size_set, z2]
    have z4 : ((((s.set! 0 StageB.one).set! 1 0).set! 2 0).set! 36 StageB.one).size = 402 := by
      rw [Exec.size_set, z3]
    have z5 : (((((s.set! 0 StageB.one).set! 1 0).set! 2 0).set! 36 StageB.one).set! 37 0).size = 402 := by
      rw [Exec.size_set, z4]
    rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2) with h | h | h <;> subst h
    · refine ⟨?_, ?_⟩
      · rw [t3W.eq_1, if_pos rfl, get_set_ne _ _ _ _ (by decide), get_set_ne _ _ _ _ (by decide),
          get_set_ne _ _ _ _ (by decide), get_set_ne _ _ _ _ (by decide), get_set_ne _ _ _ _ (by decide)]
        exact get_set_eq _ _ _ (by rw [hs]; decide)
      · rw [t2W.eq_1, if_pos rfl, get_set_ne _ _ _ _ (by decide), get_set_ne _ _ _ _ (by decide)]
        exact get_set_eq _ _ _ (z _ (by decide) _ z3)
    · refine ⟨?_, ?_⟩
      · rw [t3W.eq_1, if_neg (by decide), get_set_ne _ _ _ _ (by decide), get_set_ne _ _ _ _ (by decide),
          get_set_ne _ _ _ _ (by decide), get_set_ne _ _ _ _ (by decide)]
        exact get_set_eq _ _ _ (z _ (by decide) _ z1)
      · rw [t2W.eq_1, if_neg (by decide), get_set_ne _ _ _ _ (by decide)]
        exact get_set_eq _ _ _ (z _ (by decide) _ z4)
    · refine ⟨?_, ?_⟩
      · rw [t3W.eq_1, if_neg (by decide), get_set_ne _ _ _ _ (by decide), get_set_ne _ _ _ _ (by decide),
          get_set_ne _ _ _ _ (by decide)]
        exact get_set_eq _ _ _ (z _ (by decide) _ z2)
      · rw [t2W.eq_1, if_neg (by decide)]
        exact get_set_eq _ _ _ (z _ (by decide) _ z5)
  · intro j st q hj ⟨g1, g2, g3⟩ hq
    obtain ⟨y, hy, hq⟩ := run_bind_ok hq
    have hq := run_pure_ok hq
    have hr : st[StageB.C.point j]! = s[104 + j]! := by
      rw [point_lit j (by omega), g2 _ (by omega)]
    rw [hr] at hy
    have L := forIn_inv0 (fun x (st' : Array Nat) => st'.size = 402 ∧
        (∀ i, (i < 3 * j + 3 ∨ 36 ≤ i) → st'[i]! = st[i]!) ∧ ∀ x', x' < x → st'[3 * j + 3 + x']! = t3W s (j + 1) x')
      ⟨g1, fun _ _ => rfl, fun _ h => absurd h (by omega)⟩ ?_ hy
    rotate_left
    · intro x st' q' hx ⟨f1, f2, f3⟩ hq'
      have hq' := run_pure_ok hq'
      have w0 : wmul 3 j = 3 * j := wmul_small (by omega)
      have w1 : StageB.C.tab (wadd (wmul 3 j) x) = 3 * j + x := by
        rw [w0, wadd_small (by omega), tab_lit _ (by omega)]
      have w2 : StageB.C.tab (wadd (wadd (wmul 3 j) 3) x) = 3 * j + 3 + x := by
        rw [w0, wadd_small (a := 3 * j) (by omega), wadd_small (by omega), tab_lit _ (by omega)]
      have w3 : StageB.C.tab (wadd (wmul 3 j) (wmod (wsub (wadd x 2) (wand j 1)) 3)) =
          3 * j + (x + 2 - j % 2) % 3 := by
        rw [w0, wand_one, wadd_small (a := x) (by omega), wsub_small (by omega) (by omega),
          wmod_ne (by decide), wadd_small (by omega), tab_lit _ (by omega)]
      refine ⟨_, hq'.symm, ?_, ?_, ?_⟩
      · simp only [Exec.size_set, f1]
      · intro i hi
        try simp only []
        rw [w2, get_set_ne _ _ _ _ (by omega)]; exact f2 i hi
      · intro x' hx'
        try simp only []
        rw [w1, w2, w3, f2 _ (by omega), f2 _ (by omega)]
        by_cases h : x' = x
        · subst h
          rw [get_set_eq _ _ _ (by rw [f1]; omega), (g3 j _ (Nat.le_refl j) (by omega)).1,
            (g3 j _ (Nat.le_refl j) (Nat.mod_lt _ (by decide))).1, t3W]; rfl
        · rw [get_set_ne _ _ _ _ (by omega)]; exact f3 x' (by omega)
    obtain ⟨f1, f2, f3⟩ := L
    subst hq
    have w0 : wmul 3 j = 3 * j := wmul_small (by omega)
    have ta : StageB.C.tab (wadd 39 (wmul 3 j)) = 36 + 3 * (j + 1) + 0 := by
      rw [w0, wadd_small (by omega), tab_lit _ (by omega)]; omega
    have tb : StageB.C.tab (wadd 40 (wmul 3 j)) = 36 + 3 * (j + 1) + 1 := by
      rw [w0, wadd_small (by omega), tab_lit _ (by omega)]; omega
    have tc : StageB.C.tab (wadd 41 (wmul 3 j)) = 36 + 3 * (j + 1) + 2 := by
      rw [w0, wadd_small (by omega), tab_lit _ (by omega)]; omega
    rw [ta, tb, tc]
    refine ⟨_, rfl, by simp only [Exec.size_set, f1], fun i hi => ?_, fun j' x hj' hx => ?_⟩
    · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega),
        f2 i (by omega)]; exact g2 i hi
    · by_cases hjj : j' ≤ j
      · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega),
          get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega),
          f2 _ (by omega), f2 _ (by omega)]
        exact g3 j' x hjj hx
      · have hj1 : j' = j + 1 := by omega
        subst hj1
        refine ⟨?_, ?_⟩
        · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega)]
          exact f3 x hx
        · have hz : ∀ v1 v2, 36 + 3 * (j + 1) + 2 < ((y.set! (36 + 3 * (j + 1) + 0) v1).set! (36 + 3 * (j + 1) + 1) v2).size := by
            intro v1 v2; simp only [Exec.size_set, f1]; omega
          have hz1 : ∀ v1, 36 + 3 * (j + 1) + 1 < (y.set! (36 + 3 * (j + 1) + 0) v1).size := by
            intro v1; simp only [Exec.size_set, f1]; omega
          have hz0 : 36 + 3 * (j + 1) + 0 < y.size := by rw [f1]; omega
          rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2) with h | h | h <;> subst h
          · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_eq _ _ _ hz0]; rfl
          · rw [get_set_ne _ _ _ _ (by omega), get_set_eq _ _ _ (hz1 _)]; rfl
          · rw [get_set_eq _ _ _ (hz _ _)]; rfl

/-! ### `prefixSums` -/

/-- The table slot of residue `t` below bit `j` of `x`, modulus `m`. -/
def hiW (x m j t : Nat) : Nat := 36 * (3 - m) + 3 * j + ((m - 1) * (x / 2 ^ (j + 1) * 2 ^ (j + 1)) + t) % m

/-- Turn `jj` of `prefixSums` (bit `10 - jj`), with point reader `R` and table reader `T`. -/
def psF (R T : Nat → Nat) (x m jj : Nat) (st : Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat :=
  if x / 2 ^ (10 - jj) % 2 = 1 then
    (wadd st.1 (StageB.times (StageB.sub st.2.2.2 (StageB.times st.2.2.2 (R (10 - jj)))) (T (hiW x m (10 - jj) 0))),
      wadd st.2.1 (StageB.times (StageB.sub st.2.2.2 (StageB.times st.2.2.2 (R (10 - jj)))) (T (hiW x m (10 - jj) 1))),
      wadd st.2.2.1 (StageB.times (StageB.sub st.2.2.2 (StageB.times st.2.2.2 (R (10 - jj)))) (T (hiW x m (10 - jj) 2))),
      StageB.times st.2.2.2 (R (10 - jj)))
  else (st.1, st.2.1, st.2.2.1, StageB.sub st.2.2.2 (StageB.times st.2.2.2 (R (10 - jj))))

/-- The loop of `prefixSums`. -/
def psW (R T : Nat → Nat) (x m : Nat) : Nat × Nat × Nat × Nat := loopF (psF R T x m) 11 (0, 0, 0, StageB.one)

theorem hiW_lt {x m j t : Nat} (hm : m = 2 ∨ m = 3) (hj : j ≤ 10) : hiW x m j t < 72 := by
  unfold hiW
  have : ((m - 1) * (x / 2 ^ (j + 1) * 2 ^ (j + 1)) + t) % m < m := Nat.mod_lt _ (by omega)
  omega

theorem hi_tab {x m j t : Nat} (hx : x < 2048) (hm : m = 2 ∨ m = 3) (hj : j ≤ 10) (ht : t ≤ 2) :
    StageB.C.tab (wadd (wadd (wmul 36 (wsub 3 m)) (wmul 3 j))
      (wmod (wadd (wmul (wsub m 1) (wshl (wadd j 1) (wshr (wadd j 1) x))) t) m)) = hiW x m j t := by
  have hd : x / 2 ^ (j + 1) * 2 ^ (j + 1) ≤ x := Nat.div_mul_le_self _ _
  have h1 : wshl (wadd j 1) (wshr (wadd j 1) x) = x / 2 ^ (j + 1) * 2 ^ (j + 1) := by
    rw [wadd_small (by omega), wshr_lt (by omega)]
    unfold wshl; rw [if_pos (by omega)]; exact Nat.mod_eq_of_lt (by omega)
  have h3 := hiW_lt (x := x) (t := t) hm hj
  unfold hiW at h3 ⊢
  rw [h1]
  generalize x / 2 ^ (j + 1) * 2 ^ (j + 1) = D at hd h3 ⊢
  rcases hm with rfl | rfl <;>
    simp (disch := omega) only [wsub_small, wmul_small, wadd_small, wmod_ne, tab_lit, Nat.reduceSub, Nat.reduceMul,
      Nat.one_mul]

theorem prefixSums_word {s : Array Nat} {x m : Nat} {r : Nat × Nat × Nat × Nat} {cd : Call} (hx : x < 2048)
    (hm : m = 2 ∨ m = 3) (e : StageB.Air.prefixSums s x m cd = .ok r) :
    r = ((psW (fun j => s[104 + j]!) (fun i => s[i]!) x m).1, (psW (fun j => s[104 + j]!) (fun i => s[i]!) x m).2.1,
      (psW (fun j => s[104 + j]!) (fun i => s[i]!) x m).2.2.1,
      StageB.times1 (psW (fun j => s[104 + j]!) (fun i => s[i]!) x m).2.2.2 1) := by
  unfold StageB.Air.prefixSums at e
  obtain ⟨y, hy, e1⟩ := run_bind_ok e
  have e1 := run_pure_ok e1
  subst e1
  have := forIn_fold0 (psF (fun j => s[104 + j]!) (fun i => s[i]!) x m) (fun jj st hjj => ?_) hy
  · rw [this]; rfl
  obtain ⟨a, b, c, f⟩ := st
  have w0 : wsub 10 jj = 10 - jj := wsub_small (by omega) (by omega)
  have wc : (wand (wshr (10 - jj) x) 1 == 1) = decide (x / 2 ^ (10 - jj) % 2 = 1) := by
    rw [wand_one, wshr_lt (by omega)]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ (10 - jj)) with h | h <;> rw [h] <;> rfl
  simp only [w0, read_eq, wc, decide_eq_true_eq, point_lit _ (by omega : 10 - jj < 1000)]
  rw [hi_tab hx hm (by omega) (by decide), hi_tab hx hm (by omega) (by decide)]
  have h0 := hi_tab (t := 0) hx hm (by omega : 10 - jj ≤ 10) (by decide)
  have wz : ∀ a b, wadd (wmul a b) 0 = wmul a b := fun a b => by
    unfold wadd; rw [Nat.add_zero]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  rw [wz] at h0
  rw [h0]
  by_cases hc : x / 2 ^ (10 - jj) % 2 = 1
  · rw [if_pos hc, run_pure, psF, if_pos hc]
  · rw [if_neg hc, run_pure, psF, if_neg hc]

theorem psW_congr {R R' T T' : Nat → Nat} {x m : Nat} (hm : m = 2 ∨ m = 3) (hR : ∀ j, j ≤ 10 → R j = R' j)
    (hT : ∀ i, i < 72 → T i = T' i) : psW R T x m = psW R' T' x m := by
  unfold psW
  suffices ∀ n, n ≤ 11 → loopF (psF R T x m) n (0, 0, 0, StageB.one) = loopF (psF R' T' x m) n (0, 0, 0, StageB.one) from
    this 11 (Nat.le_refl _)
  intro n hn
  induction n with
  | zero => rw [loopF.eq_1, loopF.eq_1]
  | succ n ih =>
    rw [loopF.eq_2, loopF.eq_2, ih (by omega)]
    unfold psF
    rw [hR _ (by omega), hT _ (hiW_lt hm (by omega)), hT _ (hiW_lt hm (by omega)), hT _ (hiW_lt hm (by omega))]

/-! ### `selectors` -/

/-- The rows of the six prefix sums. -/
def rowsW (mode : Nat) : Nat := choose mode 2315623271965330968986 2300630505887376261434

/-- Prefix sums `4 i .. 4 i + 3` before the last scaling. -/
def preP (s : Array Nat) (mode i : Nat) : Nat × Nat × Nat × Nat :=
  psW (fun j => s[104 + j]!) (tabW s) (wand (wshr (wmul 12 i) (rowsW mode)) 2047) (wsub 3 (wdiv i 3))

/-- **Prefix sum `n`** (`C.pre n`). -/
def preW (s : Array Nat) (mode n : Nat) : Nat :=
  if n % 4 = 0 then (preP s mode (n / 4)).1 else if n % 4 = 1 then (preP s mode (n / 4)).2.1
  else if n % 4 = 2 then (preP s mode (n / 4)).2.2.1 else StageB.times1 (preP s mode (n / 4)).2.2.2 1

/-- **The twelve selectors** (`C.sel k` is entry `k`). -/
def selL (s : Array Nat) (mode : Nat) : List Nat :=
  [preW s mode 8, preW s mode 9, wadd (preW s mode 10) (preW s mode 11), preW s mode 2,
    StageB.sub (preW s mode 10) (wadd (preW s mode 2) (preW s mode 3)),
    StageB.sub (wadd (preW s mode 6) (preW s mode 7)) (wadd (preW s mode 2) (preW s mode 3)),
    StageB.sub (wadd (preW s mode 10) (preW s mode 11)) (wadd (preW s mode 6) (preW s mode 7)),
    StageB.sub (preW s mode 10) (preW s mode 6),
    StageB.sub (preW s mode (17 - mode)) (preW s mode (13 - mode)),
    StageB.sub (preW s mode (21 - mode)) (preW s mode (17 - mode)),
    StageB.sub (preW s mode (16 + mode)) (preW s mode (12 + mode)),
    StageB.sub (preW s mode (20 + mode)) (preW s mode (16 + mode))]

/-- Selector `k`. -/
def selW (s : Array Nat) (mode k : Nat) : Nat := (selL s mode).getD k 0

/-- One turn of the last loop of `selectors`. -/
def selStep (mode i : Nat) (st : Array Nat) : Array Nat :=
  (st.set! (317 + (8 + i)) (StageB.sub st[293 + (17 + 4 * i - mode)]! st[293 + (13 + 4 * i - mode)]!)).set!
    (317 + (10 + i))
    (StageB.sub (st.set! (317 + (8 + i)) (StageB.sub st[293 + (17 + 4 * i - mode)]! st[293 + (13 + 4 * i - mode)]!))[293 + (16 + 4 * i + mode)]!
      (st.set! (317 + (8 + i)) (StageB.sub st[293 + (17 + 4 * i - mode)]! st[293 + (13 + 4 * i - mode)]!))[293 + (12 + 4 * i + mode)]!)

theorem m_cases : ∀ i, i < 6 → wsub 3 (wdiv i 3) = 2 ∨ wsub 3 (wdiv i 3) = 3 := by decide

theorem selectors_word {s s' : Array Nat} {mode : Nat} {cd : Call} (hs : s.size = 402) (hmode : mode ≤ 1)
    (e : StageB.Air.selectors s mode cd = .ok s') :
    s'.size = 402 ∧ (∀ i, 72 ≤ i → (i < 293 ∨ 329 ≤ i) → s'[i]! = s[i]!) ∧
      ∀ k, k < 12 → s'[317 + k]! = selW s mode k := by
  unfold StageB.Air.selectors at e
  obtain ⟨x1, h1, e⟩ := run_bind_ok e
  have h1 := once h1
  obtain ⟨r1, r2, r3⟩ := residues_word hs h1
  have RT : ∀ i, i < 72 → x1[i]! = tabW s i := by
    intro i hi
    unfold tabW
    by_cases h : i < 36
    · rw [if_pos h]
      have := (r3 (i / 3) (i % 3) (by omega) (Nat.mod_lt _ (by decide))).1
      rwa [Nat.div_add_mod] at this
    · rw [if_neg h]
      have := (r3 ((i - 36) / 3) ((i - 36) % 3) (by omega) (Nat.mod_lt _ (by decide))).2
      rwa [Nat.add_assoc, Nat.div_add_mod, Nat.add_sub_cancel' (by omega)] at this
  obtain ⟨x2, h2, e⟩ := run_bind_ok e
  have L := forIn_inv0 (fun i (st : Array Nat) => st.size = 402 ∧ (∀ k, (k < 293 ∨ 317 ≤ k) → st[k]! = x1[k]!) ∧
      ∀ i' t, i' < i → t < 4 → st[293 + 4 * i' + t]! = preW s mode (4 * i' + t))
    ⟨r1, fun _ _ => rfl, fun _ _ h => absurd h (by omega)⟩ ?_ h2
  rotate_left
  · intro i st q hi ⟨g1, g2, g3⟩ hq
    obtain ⟨p, hp, hq⟩ := run_bind_ok hq
    have hX : wand (wshr (wmul 12 i) (rowsW mode)) 2047 < 2048 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    have hM := m_cases i hi
    have hp := prefixSums_word hX hM hp
    have hc : psW (fun j => st[104 + j]!) (fun i => st[i]!) (wand (wshr (wmul 12 i) (rowsW mode)) 2047)
        (wsub 3 (wdiv i 3)) = preP s mode i :=
      psW_congr hM (fun j hj => by rw [g2 _ (by omega), r2 _ (by omega)])
        (fun k hk => by rw [g2 _ (by omega), RT k hk])
    rw [hc] at hp
    subst hp
    have hq := run_pure_ok hq
    have p0 : StageB.C.pre (wmul 4 i) = 293 + 4 * i + 0 := by rw [wmul_small (by omega), pre_lit _ (by omega)]; rfl
    have p1 : StageB.C.pre (wadd (wmul 4 i) 1) = 293 + 4 * i + 1 := by
      rw [wmul_small (by omega), wadd_small (by omega), pre_lit _ (by omega)]; omega
    have p2 : StageB.C.pre (wadd (wmul 4 i) 2) = 293 + 4 * i + 2 := by
      rw [wmul_small (by omega), wadd_small (by omega), pre_lit _ (by omega)]; omega
    have p3 : StageB.C.pre (wadd (wmul 4 i) 3) = 293 + 4 * i + 3 := by
      rw [wmul_small (by omega), wadd_small (by omega), pre_lit _ (by omega)]; omega
    rw [p0, p1, p2, p3] at hq
    subst hq
    refine ⟨_, rfl, by simp only [Exec.size_set, g1], fun k hk => ?_, fun i' t hi' ht => ?_⟩
    · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega),
        get_set_ne _ _ _ _ (by omega)]; exact g2 k hk
    · by_cases hii : i' < i
      · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega),
          get_set_ne _ _ _ _ (by omega)]; exact g3 i' t hii ht
      · have : i' = i := by omega
        subst this
        have d4 : (4 * i' + t) / 4 = i' := by omega
        unfold preW
        rw [d4]
        rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with h | h | h | h <;> subst h
        · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega),
            get_set_eq _ _ _ (by simp only [Exec.size_set, g1]; omega), if_pos (by omega)]
        · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega),
            get_set_eq _ _ _ (by simp only [Exec.size_set, g1]; omega), if_neg (by omega), if_pos (by omega)]
        · rw [get_set_ne _ _ _ _ (by omega),
            get_set_eq _ _ _ (by simp only [Exec.size_set, g1]; omega), if_neg (by omega), if_neg (by omega),
            if_pos (by omega)]
        · rw [get_set_eq _ _ _ (by simp only [Exec.size_set, g1]; omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega)]
  obtain ⟨u1, u2, u3⟩ := L
  have hP : ∀ k, 293 ≤ k → k < 317 → x2[k]! = preW s mode (k - 293) := by
    intro k hk1 hk2
    have := u3 ((k - 293) / 4) ((k - 293) % 4) (by omega) (Nat.mod_lt _ (by decide))
    rwa [Nat.add_assoc, Nat.div_add_mod, Nat.add_sub_cancel' hk1] at this
  obtain ⟨x3, h3, e⟩ := run_bind_ok e
  have e := run_pure_ok e
  subst e
  have F := forIn_fold0 (selStep mode) (fun i st hi => by
    dsimp only
    rw [run_pure]
    simp (disch := omega) only [read_eq, sel_lit, pre_lit, wadd_small, wmul_small, wsub_small]
    rfl) h3
  rw [F, loopF.eq_2, loopF.eq_2, loopF.eq_1]
  unfold selStep
  have rs : ∀ (t : Array Nat) (v n c : Nat), c < 24 → (t.set! (317 + n) v)[293 + c]! = t[293 + c]! :=
    fun t v n c hc => get_set_ne _ _ _ _ (by omega)
  have hP' : ∀ c, c < 24 → x2[293 + c]! = preW s mode c := fun c hc => by
    rw [hP _ (by omega) (by omega), Nat.add_sub_cancel_left]
  simp (disch := omega) only [read_eq, sel_lit, pre_lit]
  simp (disch := omega) only [rs]
  simp (disch := omega) only [hP']
  refine ⟨by simp only [Exec.size_set, u1], fun i hi1 hi2 => ?_, fun k hk => ?_⟩
  · simp (disch := omega) only [get_set_ne]; rw [u2 _ (by omega), r2 _ hi1]
  · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨
      k = 11) with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    simp only [Nat.reduceAdd, Nat.add_zero, Nat.mul_zero, Nat.mul_one] <;>
    (try simp (disch := omega) only [get_set_ne]) <;>
    rw [get_set_eq _ _ _ (by simp only [Exec.size_set, u1]; omega)] <;>
    simp only [selW, selL, List.getD_cons_succ, List.getD_cons_zero]

end Refine.AirW
