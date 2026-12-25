import Refine.AirW2

/-!
# `airQuery` over words (Phase B7c, Leg C, Mathlib-free)

`foldStage_word` (the in-place Stage A fold), `eqPowers_word` and
`airQuery_word` with `queryW`.
-/

namespace Refine.AirW

open Tarn Tarn.Surface Refine.Exec

attribute [local irreducible] StageB.times StageB.sub StageB.wsub StageB.times1 StageB.sum2 StageB.square
  StageB.triple

/-- The running twiddle `t step^j`. -/
def tpow (t step : Nat) : Nat → Nat
  | 0 => t
  | j + 1 => StageB.times1 (tpow t step j) step

/-- One fold level on the leaf values `L`. -/
def lvlW (L : Nat → Nat) (half left t step : Nat) : Nat → Nat := fun j =>
  if j < half then StageB.Air.dot2 left (wadd (L j) (L (j + half))) (tpow t step j) (StageB.sub (L j) (L (j + half)))
  else L j

/-- The level steps `step0^(2^i) mod p`. -/
def stepW (step0 : Nat) : Nat → Nat
  | 0 => step0
  | i + 1 => Tarn.Surface.mulmod (stepW step0 i) (stepW step0 i) StageB.p

/-- `i` levels of the fold of `foldStage` from coin `c0`. -/
def foldW (s : Array Nat) (c0 size step0 : Nat) : Nat → (Nat → Nat) → (Nat → Nat)
  | 0, L => L
  | i + 1, L => lvlW (foldW s c0 size step0 i L) (size / 2 ^ i) (StageB.sub StageB.one s[165 + c0 + i]!)
      (StageB.times s[165 + c0 + i]! s[252 + i]!) (stepW step0 i)

theorem pub_lit (i : Nat) (h : i < 1000) : StageB.C.pub i = 135 + i := wadd_small (by omega)

theorem wand31' {x : Nat} (h : x < 32) : wand x 31 = x := by
  rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl]; exact Nat.and_two_pow_sub_one_of_lt_two_pow h

theorem foldStage_word {s s' : Array Nat} {c0 size step0 norm : Nat} {cd : Call} (hs : s.size = 402)
    (hz : size ≤ 16) (hc : c0 ≤ 5) (e : StageB.Air.foldStage s 346 c0 size step0 norm cd = .ok s') :
    s'.size = 402 ∧ (∀ i, (i < 346 ∨ 378 ≤ i) → s'[i]! = s[i]!) ∧
      s'[346]! = StageB.times1 (foldW s c0 size step0 5 (fun j => s[346 + j]!) 0) norm := by
  unfold StageB.Air.foldStage at e
  obtain ⟨x, hx, e1⟩ := run_bind_ok e
  have e1 := run_pure_ok e1
  subst e1
  have L := forIn_inv0 (fun i (st : Array Nat × Nat × Nat) => st.1.size = 402 ∧
      (∀ k, (k < 346 ∨ 378 ≤ k) → st.1[k]! = s[k]!) ∧
      (∀ j, j < 32 → st.1[346 + j]! = foldW s c0 size step0 i (fun j => s[346 + j]!) j) ∧
      st.2.1 = size / 2 ^ i ∧ st.2.2 = stepW step0 i)
    ⟨hs, fun _ _ => rfl, fun _ _ => rfl, by simp, rfl⟩ ?_ hx
  rotate_left
  · intro i ⟨st, half, step⟩ q hi ⟨h1, h2, h3, h4, h5⟩ hq
    simp only at h1 h2 h3 h4 h5
    obtain ⟨y, hy, hq⟩ := run_bind_ok hq
    have hq := run_pure_ok hq
    have hh : half ≤ 16 := by rw [h4]; exact Nat.le_trans (Nat.div_le_self _ _) hz
    rw [wand31' (x := half) (by omega)] at hy
    have hr : StdDo.uncheckedRead st (StageB.C.pub (wadd (wadd StageB.pCoins c0) i)) = s[165 + c0 + i]! := by
      rw [read_eq, show StageB.pCoins = 30 from rfl, wadd_small (a := 30) (by omega), wadd_small (by omega),
        pub_lit _ (by omega), h2 _ (by omega)]; congr 1; omega
    have ho : StdDo.uncheckedRead st (StageB.C.opens (wadd 48 i)) = s[252 + i]! := by
      rw [read_eq, wadd_small (by omega), opens_lit _ (by omega), h2 _ (by omega)]; congr 1; omega
    rw [hr, ho] at hy
    -- the inner loop
    have L2 := forIn_inv0 (fun j (st' : Array Nat × Nat) => st'.1.size = 402 ∧
        (∀ k, (k < 346 ∨ 378 ≤ k) → st'.1[k]! = s[k]!) ∧
        (∀ k, k < 32 → st'.1[346 + k]! = if k < j then lvlW (foldW s c0 size step0 i (fun j => s[346 + j]!))
          half (StageB.sub StageB.one s[165 + c0 + i]!) (StageB.times s[165 + c0 + i]! s[252 + i]!) step k
          else foldW s c0 size step0 i (fun j => s[346 + j]!) k) ∧
        st'.2 = tpow (StageB.times s[165 + c0 + i]! s[252 + i]!) step j)
      ⟨h1, h2, fun k hk => by rw [if_neg (by omega)]; exact h3 k hk, rfl⟩ ?_ hy
    rotate_left
    · intro j ⟨st', t⟩ q' hj ⟨g1, g2, g3, g4⟩ hq'
      simp only at g1 g2 g3 g4
      have hq' := run_pure_ok hq'
      refine ⟨_, hq'.symm, ?_, ?_, ?_, ?_⟩
      · simp only [Exec.size_set, g1]
      · intro k hk
        simp only []
        rw [get_set, g1, if_neg (by unfold wadd; omega)]; exact g2 k hk
      · intro k hk
        simp only []
        have w1 : wadd 346 j = 346 + j := wadd_small (by omega)
        have w2 : wadd (346 + j) half = 346 + (j + half) := by rw [wadd_small (by omega)]; omega
        rw [w1, read_eq, read_eq, w2, g3 j (by omega), g3 (j + half) (by omega), if_neg (by omega),
          if_neg (by omega), get_set, g1]
        by_cases hk' : 346 + j = 346 + k
        · have hjk : j = k := by omega
          subst hjk
          rw [if_pos ⟨rfl, by omega⟩, if_pos (by omega), g4]
          unfold lvlW; rw [if_pos (by omega)]
        · rw [if_neg (fun h => hk' h.1), g3 k hk]
          by_cases hkj : k < j
          · rw [if_pos hkj, if_pos (by omega)]
          · rw [if_neg hkj, if_neg (by omega)]
      · simp only []
        rw [g4]; rfl
    obtain ⟨g1, g2, g3, -⟩ := L2
    subst hq
    refine ⟨_, rfl, g1, g2, fun k hk => ?_, ?_, ?_⟩
    · rw [g3 k hk]
      by_cases hkh : k < half
      · rw [if_pos hkh]; simp only [foldW, h4, h5]
      · rw [if_neg hkh]; simp only [foldW]; unfold lvlW; rw [← h4, if_neg hkh]
    · show wshr 1 half = size / 2 ^ (i + 1)
      rw [h4]; unfold wshr; rw [if_pos (by decide)]; rw [Nat.pow_succ, Nat.div_div_eq_div_mul]; rfl
    · show Tarn.Surface.mulmod step step StageB.p = stepW step0 (i + 1)
      rw [h5]; rfl
  obtain ⟨g1, g2, g3, -, -⟩ := L
  refine ⟨by rw [Exec.size_set, g1], fun i hi => ?_, ?_⟩
  · rw [get_set, g1, if_neg (by omega)]; exact g2 i hi
  · rw [get_set_eq _ _ _ (by rw [g1]; decide), read_eq]
    have := g3 0 (by decide)
    rw [Nat.add_zero] at this
    rw [this]; rfl

/-! ### Loops as folds -/

/-- `n` turns of `F` from `x`. -/
def loopF {σ : Type} (F : Nat → σ → σ) : Nat → σ → σ
  | 0, x => x
  | i + 1, x => F i (loopF F i x)

theorem forIn_fold0 {σ : Type} {n : Nat} {init t : σ} {f : Nat → σ → StdDo.Action (ForInStep σ)} {cd : Call}
    (F : Nat → σ → σ) (hf : ∀ i x, i < n → StdDo.run (f i x) cd = .ok (.yield (F i x)))
    (e : StdDo.run (forIn [:n] init f) cd = .ok t) : t = loopF F n init := by
  refine forIn_inv0 (fun i x => x = loopF F i init) rfl ?_ e
  intro i x q hi h1 hq
  rw [hf i x hi] at hq
  injection hq with hq
  exact ⟨_, hq.symm, by rw [h1]; rfl⟩

/-! ### `eqPowers` -/

/-- `∏_{i<n} (1 + c_(c0+lo+i) (o_(o0+lo+i) - 1))` in words. -/
def eqW (s : Array Nat) (c0 o0 lo n : Nat) : Nat :=
  loopF (fun i a => StageB.times a (wadd StageB.one (StageB.times s[165 + c0 + lo + i]!
    (StageB.sub s[204 + o0 + lo + i]! StageB.one)))) n StageB.one

theorem eqPowers_word {s : Array Nat} {c0 o0 lo hi a : Nat} {cd : Call} (hc : c0 ≤ 9) (ho : o0 ≤ 3)
    (hl : lo ≤ 6) (e : StageB.Air.eqPowers s c0 o0 lo hi cd = .ok a) :
    a = eqW s c0 o0 lo (wand (wsub hi lo) 7) := by
  unfold StageB.Air.eqPowers at e
  obtain ⟨x, hx, e1⟩ := run_bind_ok e
  have e1 := run_pure_ok e1
  subst e1
  have h7 : wand (wsub hi lo) 7 < 8 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  refine forIn_fold0 _ (fun i a hi' => ?_) hx
  dsimp only
  rw [run_pure]
  have w1 : wadd (wadd (wadd (StageB.C.pub StageB.pCoins) c0) lo) i = 165 + c0 + lo + i := by
    rw [show StageB.pCoins = 30 from rfl, pub_lit 30 (by decide), wadd_small (a := 135 + 30) (b := c0) (by omega),
      wadd_small (a := 135 + 30 + c0) (b := lo) (by omega), wadd_small (a := 135 + 30 + c0 + lo) (b := i) (by omega)]
  have w2 : wadd (wadd (StageB.C.opens o0) lo) i = 204 + o0 + lo + i := by
    rw [opens_lit o0 (by omega), wadd_small (a := 204 + o0) (b := lo) (by omega),
      wadd_small (a := 204 + o0 + lo) (b := i) (by omega)]
  rw [read_eq, read_eq, w1, w2]; rfl

theorem foldW_congr {s s' : Array Nat} {c0 size step0 : Nat} {L L' : Nat → Nat} (hz : size ≤ 16)
    (hc : ∀ i, i < 5 → s[165 + c0 + i]! = s'[165 + c0 + i]!) (ho : ∀ i, i < 5 → s[252 + i]! = s'[252 + i]!)
    (hL : ∀ j, j < 2 * size → L j = L' j) :
    ∀ i, i ≤ 5 → ∀ j, j < 2 * size → foldW s c0 size step0 i L j = foldW s' c0 size step0 i L' j
  | 0, _, j, hj => hL j hj
  | i + 1, hi, j, hj => by
    have ih := foldW_congr (step0 := step0) hz hc ho hL i (by omega)
    have hh : size / 2 ^ i ≤ size := Nat.div_le_self _ _
    unfold foldW lvlW
    rw [hc i (by omega), ho i (by omega)]
    by_cases h : j < size / 2 ^ i
    · rw [if_pos h, if_pos h, ih j hj, ih (j + size / 2 ^ i) (by omega)]
    · rw [if_neg h, if_neg h, ih j hj]

/-! ### `airQuery` -/

section
variable (s : Array Nat)

/-- The fold rows. -/
def L8W : List Nat :=
  (List.range 4).map (fun i => StageB.sub (o s (49 + i)) (StageB.times (o s (48 + i)) (o s (48 + i)))) ++
    [StageB.sub (StageB.times (o s 48) (o s 64)) StageB.one]

/-- The digits' top half. -/
def topW : Nat :=
  loopF (fun i t => if i > 15 then wadd t (StageB.times1 (o s (15 + i)) (wshl (wsub (wmul 2 i) 32) 1)) else t)
    32 0

/-- The term rows. -/
def L9W : List Nat :=
  (List.range 14).map (fun m => StageB.sub (o s (1 + m))
    (choose (wlt m 2) (StageB.times (StageB.times (o s m) (o s m)) (StageB.times (o s m) (o s m)))
      (StageB.times (o s m) (o s m)))) ++
  (List.range 32).map (fun i => StageB.times (StageB.sub (StageB.times (o s (15 + i)) (o s (15 + i))) (wmul 3 (o s (15 + i))))
    (wadd (StageB.sub (StageB.times (o s (15 + i)) (o s (15 + i))) (wmul 3 (o s (15 + i)))) (wmul 2 StageB.one))) ++
  [StageB.sub (StageB.times (o s 47) (StageB.sub (topW s) (StageB.ofBase 4294967295))) StageB.one,
    StageB.sub (StageB.triple (o s 54) (o s 55) (o s 56))
      (StageB.times (StageB.triple (o s 48) (o s 49) (o s 50)) (StageB.triple (o s 51) (o s 52) (o s 53)))]

/-- The two folded values. -/
def f0W : Nat := StageB.times1 (foldW s 0 16 18446744069414322177 5 (fun j => o s j) 0) 17870283317245378561

def f1W : Nat := StageB.times1 (foldW s 5 8 68719476736 5
  (fun j => StageB.triple (o s (3 * j)) (o s (3 * j + 1)) (o s (3 * j + 2))) 0) 17293822565076172801

/-- **The value `airQuery` leaves in slot 345.** -/
def queryW (total0 mode : Nat) : Nat :=
  let A := s[102]!
  let v := StageB.triple (o s 53) (o s 54) (o s 55)
  let ta := StageB.triple (o s 48) (o s 49) (o s 50)
  let tb := StageB.triple (o s 51) (o s 52) (o s 53)
  let t1 := StageB.Air.dot2 total0 (powA s 5) (wadd s[325]! s[326]!) (hW 0 A (L8W s))
  let t2 := wadd (wadd (StageB.times t1 A) (StageB.times s[325]! (StageB.sub v (f0W s))))
    (StageB.times s[326]! (StageB.sub v (f1W s)))
  let t3 := StageB.Air.dot2 t2 (powA s 48) (wadd s[327]! s[328]!) (hW 0 A (L9W s))
  let t4 := wadd (StageB.times t3 A) (wadd (StageB.times s[327]! (StageB.sub ta (eqW s 5 3 0 6)))
    (StageB.times s[328]! (StageB.sub ta (eqW s 9 2 0 6))))
  wadd (StageB.times t4 A) (wadd (StageB.times s[327]! (StageB.sub tb (eqW s 5 3 6 (wand (wsub (wadd 11 mode) 6) 7))))
    (StageB.times s[328]! (StageB.sub tb (eqW s 9 2 6 (wand (wsub (wadd 7 mode) 6) 7)))))

end

theorem loopF_pair {α β : Type} (G : Nat → α → α) (H : Nat → β → β) : ∀ n x y,
    loopF (fun i (p : α × β) => (G i p.1, H i p.2)) n (x, y) = (loopF G n x, loopF H n y)
  | 0, _, _ => rfl
  | n + 1, x, y => by
    rw [loopF.eq_2, loopF_pair G H n x y, loopF.eq_2, loopF.eq_2]

theorem loopF_hW (g a : Nat) (E : Nat → Nat) : ∀ n,
    loopF (fun i g => wadd (StageB.times g a) (E i)) n g = hW g a ((List.range n).map E)
  | 0 => by simp [loopF, hW_nil]
  | n + 1 => by
    rw [loopF.eq_2, loopF_hW g a E n, hW_range_succ]

theorem eqW_congr {s s' : Array Nat} {c0 o0 lo : Nat} (h : ∀ k, k < 345 → s[k]! = s'[k]!) (hc : c0 ≤ 9)
    (ho : o0 ≤ 3) (hl : lo ≤ 6) (n : Nat) (hn : n ≤ 8) : eqW s c0 o0 lo n = eqW s' c0 o0 lo n := by
  unfold eqW
  induction n with
  | zero => rw [loopF.eq_1, loopF.eq_1]
  | succ n ih =>
    rw [loopF.eq_2, loopF.eq_2, ih (by omega)]
    have e1 := h (165 + c0 + lo + n) (by omega)
    have e2 := h (204 + o0 + lo + n) (by omega)
    rw [e1, e2]

theorem leaf_lit (i : Nat) (h : i < 1000) : StageB.C.leaf i = 346 + i := wadd_small (by omega)

theorem airQuery_word {s s' : Array Nat} {total0 mode : Nat} {cd : Call} (hs : s.size = 402)
    (e : StageB.Air.airQuery s total0 mode cd = .ok s') :
    s'.size = 402 ∧ (∀ i, (i < 345 ∨ 378 ≤ i) → s'[i]! = s[i]!) ∧ s'[345]! = queryW s total0 mode := by
  unfold StageB.Air.airQuery at e
  obtain ⟨g1, h1, e⟩ := run_bind_ok e
  obtain ⟨t1, ht1, e⟩ := run_bind_ok e
  obtain ⟨x1, hx1, e⟩ := run_bind_ok e
  obtain ⟨x2, hx2, e⟩ := run_bind_ok e
  obtain ⟨x3, hx3, e⟩ := run_bind_ok e
  obtain ⟨x4, hx4, e⟩ := run_bind_ok e
  obtain ⟨g2, h2, e⟩ := run_bind_ok e
  obtain ⟨p, hp, e⟩ := run_bind_ok e
  obtain ⟨t3, ht3, e⟩ := run_bind_ok e
  obtain ⟨a0, ha0, e⟩ := run_bind_ok e
  obtain ⟨b0, hb0, e⟩ := run_bind_ok e
  obtain ⟨a1, ha1, e⟩ := run_bind_ok e
  obtain ⟨b1, hb1, e⟩ := run_bind_ok e
  have e := run_pure_ok e
  have al : StdDo.uncheckedRead s StageB.C.alpha = s[102]! := rfl
  -- the fold rows
  have q1 := forIn_hW0 (A := s[102]!)
    (fun i => StageB.sub (o s (49 + i)) (StageB.times (o s (48 + i)) (o s (48 + i)))) (fun i g hi => by
      dsimp only
      rw [run_pure]
      simp (disch := omega) only [read_eq, al, opens_add, StageB.Air.mul]
      simp +arith only [o]) h1
  have c1 := close_word ht1
  -- the leaves
  have L1 := forIn_inv0 (fun i (st : Array Nat) => st.size = 402 ∧ (∀ k, (k < 346 ∨ 378 ≤ k) → st[k]! = s[k]!) ∧
      ∀ j, j < 32 → st[346 + j]! = if j < i then s[204 + j]! else s[346 + j]!)
    ⟨hs, fun _ _ => rfl, fun j _ => by rw [if_neg (by omega)]⟩ ?_ hx1
  rotate_left
  · intro i st q hi ⟨g1, g2, g3⟩ hq
    have hq := run_pure_ok hq
    refine ⟨_, hq.symm, by rw [Exec.size_set, g1], fun k hk => ?_, fun j hj => ?_⟩
    · rw [read_eq, leaf_lit i (by omega), get_set, g1, if_neg (by omega)]; exact g2 k hk
    · rw [read_eq, leaf_lit i (by omega), opens_lit i (by omega), get_set, g1, g2 (204 + i) (by omega)]
      by_cases hij : 346 + i = 346 + j
      · have : i = j := by omega
        subst this; rw [if_pos ⟨rfl, by omega⟩, if_pos (by omega)]
      · rw [if_neg (fun h => hij h.1), g3 j hj]
        by_cases h' : j < i
        · rw [if_pos h', if_pos (by omega)]
        · rw [if_neg h', if_neg (by omega)]
  obtain ⟨u1, u2, u3⟩ := L1
  have hx2 := once_lift (f := fun s => StageB.Air.foldStage s (StageB.C.leaf 0) 0 16 18446744069414322177
    17870283317245378561) hx2
  simp only [leaf_lit 0 (by decide), Nat.add_zero] at hx2
  obtain ⟨v1, v2, v3⟩ := foldStage_word u1 (by decide) (by decide) hx2
  have L3 := forIn_inv0 (fun i (st : Array Nat) => st.size = 402 ∧ (∀ k, (k < 346 ∨ 378 ≤ k) → st[k]! = s[k]!) ∧
      ∀ j, j < 16 → st[346 + j]! = if j < i then
        StageB.triple (o s (3 * j)) (o s (3 * j + 1)) (o s (3 * j + 2)) else x2[346 + j]!)
    ⟨v1, fun k hk => (v2 k hk).trans (u2 k hk), fun j _ => by rw [if_neg (by omega)]⟩ ?_ hx3
  rotate_left
  · intro i st q hi ⟨g1, g2, g3⟩ hq
    have hq := run_pure_ok hq
    have w0 : Tarn.wmul 3 i = 3 * i := by unfold Tarn.wmul; exact Nat.mod_eq_of_lt (by omega)
    refine ⟨_, hq.symm, by rw [Exec.size_set, g1], fun k hk => ?_, fun j hj => ?_⟩
    · rw [leaf_lit i (by omega), get_set, g1, if_neg (by omega)]; exact g2 k hk
    · rw [read_eq, read_eq, read_eq, leaf_lit i (by omega), w0, wadd_small (a := 3 * i) (b := 1) (by omega),
        wadd_small (a := 3 * i) (b := 2) (by omega), opens_lit _ (by omega), opens_lit _ (by omega),
        opens_lit _ (by omega), get_set, g1, g2 (204 + 3 * i) (by omega), g2 (204 + (3 * i + 1)) (by omega),
        g2 (204 + (3 * i + 2)) (by omega)]
      by_cases hij : 346 + i = 346 + j
      · have : i = j := by omega
        subst this; rw [if_pos ⟨rfl, by omega⟩, if_pos (by omega)]
      · rw [if_neg (fun h => hij h.1), g3 j hj]
        by_cases h' : j < i
        · rw [if_pos h', if_pos (by omega)]
        · rw [if_neg h', if_neg (by omega)]
  obtain ⟨w1, w2, w3⟩ := L3
  have hx4 := once_lift (f := fun s => StageB.Air.foldStage s (StageB.C.leaf 0) 5 8 68719476736
    17293822565076172801) hx4
  simp only [leaf_lit 0 (by decide), Nat.add_zero] at hx4
  obtain ⟨y1, y2, y3⟩ := foldStage_word w1 (by decide) (by decide) hx4
  have R : ∀ k, k < 345 → x4[k]! = s[k]! := fun k hk => (y2 k (by omega)).trans (w2 k (by omega))
  -- the term rows
  have q2 := forIn_hW0 (A := s[102]!) (fun m => StageB.sub (o s (1 + m))
    (choose (wlt m 2) (StageB.times (StageB.times (o s m) (o s m)) (StageB.times (o s m) (o s m)))
      (StageB.times (o s m) (o s m)))) (fun m g hm => by
      dsimp only
      rw [run_pure]
      simp (disch := omega) only [read_eq, al, opens_add, opens_lit m (by omega), R]
      simp +arith only [o]) h2
  have qp := forIn_inv0 (fun i (p : Nat × Nat) =>
      p.1 = hW g2 s[102]! ((List.range i).map fun i => StageB.times (StageB.sub (StageB.times (o s (15 + i))
        (o s (15 + i))) (wmul 3 (o s (15 + i)))) (wadd (StageB.sub (StageB.times (o s (15 + i)) (o s (15 + i)))
        (wmul 3 (o s (15 + i)))) (wmul 2 StageB.one))) ∧
      p.2 = loopF (fun i t => if i > 15 then wadd t (StageB.times1 (o s (15 + i)) (wshl (wsub (wmul 2 i) 32) 1))
        else t) i 0) ⟨by rw [List.range_zero, List.map_nil, hW_nil], rfl⟩ ?_ hp
  rotate_left
  · intro i p q hi ⟨k1, k2⟩ hq
    dsimp only at hq
    have hd : StdDo.uncheckedRead x4 (wadd (StageB.C.opens 15) i) = o s (15 + i) := by
      rw [read_eq, opens_add 15 i (by omega), R _ (by omega), Nat.add_assoc]
    rw [hd, al] at hq
    by_cases c : i > 15
    · rw [if_pos c, run_pure] at hq
      injection hq with hq
      refine ⟨_, hq.symm, ?_, ?_⟩
      · rw [hW_range_succ, ← k1]
      · rw [loopF.eq_2, ← k2, if_pos c]; rfl
    · rw [if_neg c, run_pure] at hq
      injection hq with hq
      refine ⟨_, hq.symm, ?_, ?_⟩
      · rw [hW_range_succ, ← k1]
      · rw [loopF.eq_2, ← k2, if_neg c]
  have c3 := close_word ht3
  have ea0 := eqPowers_word (by decide) (by decide) (by decide) ha0
  have eb0 := eqPowers_word (by decide) (by decide) (by decide) hb0
  have ea1 := eqPowers_word (by decide) (by decide) (by decide) ha1
  have eb1 := eqPowers_word (by decide) (by decide) (by decide) hb1
  have n6 : wand (wsub 6 0) 7 = 6 := by decide
  have m0 : wand (wsub (wadd 11 mode) 6) 7 ≤ 8 := Nat.le_trans Nat.and_le_right (by decide)
  have m1 : wand (wsub (wadd 7 mode) 6) 7 ≤ 8 := Nat.le_trans Nat.and_le_right (by decide)
  rw [n6, eqW_congr R (by decide) (by decide) (by decide) 6 (by decide)] at ea0 ea1
  rw [eqW_congr R (by decide) (by decide) (by decide) _ m0] at eb0
  rw [eqW_congr R (by decide) (by decide) (by decide) _ m1] at eb1
  have F0 : foldW x1 0 16 18446744069414322177 5 (fun j => x1[346 + j]!) 0 =
      foldW s 0 16 18446744069414322177 5 (fun j => o s j) 0 :=
    foldW_congr (by decide) (fun i hi => u2 _ (by omega)) (fun i hi => u2 _ (by omega))
      (fun j hj => by rw [u3 j (by omega), if_pos (by omega)]) 5 (Nat.le_refl 5) 0 (by decide)
  have F1 : foldW x3 5 8 68719476736 5 (fun j => x3[346 + j]!) 0 =
      foldW s 5 8 68719476736 5 (fun j => StageB.triple (o s (3 * j)) (o s (3 * j + 1)) (o s (3 * j + 2))) 0 :=
    foldW_congr (by decide) (fun i hi => w2 _ (by omega)) (fun i hi => w2 _ (by omega))
      (fun j hj => by rw [w3 j (by omega), if_pos (by omega)]) 5 (Nat.le_refl 5) 0 (by decide)
  subst e
  refine ⟨by rw [Exec.size_set, y1], fun i hi => ?_, ?_⟩
  · rw [st_lit 16 (by decide), get_set, y1, if_neg (by omega), y2 i (by omega), w2 i (by omega)]
  · rw [st_lit 16 (by decide), get_set_eq _ _ _ (by rw [y1]; decide), c3, ea0, eb0, ea1, eb1, qp.1, qp.2, q2, c1, q1]
    simp only [read_eq, al, leaf_lit 0 (by decide), Nat.add_zero, v3, y3, F0, F1, sel_lit 8 (by decide),
      sel_lit 9 (by decide), sel_lit 10 (by decide), sel_lit 11 (by decide), Nat.reduceAdd,
      opens_lit 47 (by decide), opens_lit 48 (by decide), opens_lit 49 (by decide), opens_lit 50 (by decide),
      opens_lit 51 (by decide), opens_lit 52 (by decide), opens_lit 53 (by decide), opens_lit 54 (by decide),
      opens_lit 55 (by decide), opens_lit 56 (by decide), opens_lit 64 (by decide)]
    simp (disch := omega) only [R]
    unfold queryW f0W f1W L8W L9W topW
    simp only [hW_append, hW_cons, hW_nil, StageB.Air.mul, o, Nat.reduceAdd, powA]
    done

end Refine.AirW
