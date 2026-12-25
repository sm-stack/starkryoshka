import Air
import Refine.Exec

/-!
# The frames of `airCheck` over words (Phase B7c, Leg C, Mathlib-free)

Each frame of `src/Air.lean` as an explicit word function of the slots it
reads: `ext_word` (the external layer, no reduction).
-/

namespace Refine.AirW

open Tarn Tarn.Surface Refine.Exec

/-- `circ(2,3,1,1)` on the block of lane `j`, in words. -/
def mdsW (x : Nat → Nat) (j : Nat) : Nat :=
  let b := 4 * (j / 4)
  let t := wadd (wadd (wadd (x b) (x (b + 1))) (x (b + 2))) (x (b + 3))
  if j % 4 = 0 then wadd (wadd t (x b)) (wmul 2 (x (b + 1)))
  else if j % 4 = 1 then wadd (wadd t (x (b + 1))) (wmul 2 (x (b + 2)))
  else if j % 4 = 2 then wadd (wadd t (x (b + 2))) (wmul 2 (x (b + 3)))
  else wadd (wadd t (x (b + 3))) (wmul 2 (x b))

/-- The external layer, in words. -/
def extW (x : Nat → Nat) (i : Nat) : Nat :=
  wadd (mdsW x i) (wadd (wadd (wadd (mdsW x (i % 4)) (mdsW x (4 + i % 4))) (mdsW x (8 + i % 4)))
    (mdsW x (12 + i % 4)))

theorem cases16 {l : Nat} (h : l < 16) : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨
    l = 8 ∨ l = 9 ∨ l = 10 ∨ l = 11 ∨ l = 12 ∨ l = 13 ∨ l = 14 ∨ l = 15 := by omega

theorem st_lit (i : Nat) (h : i < 1000) : StageB.C.st i = 329 + i := wadd_small (by omega)

/-- **The external layer** writes `extW` of the 16 lanes and nothing else. -/
theorem ext_word {s s' : Array Nat} {k : Nat} {cd : Call} (hs : s.size = 402)
    (e : StageB.Air.ext s k cd = .ok s') :
    s'.size = 402 ∧ (∀ i, (i < 329 ∨ 345 ≤ i) → s'[i]! = s[i]!) ∧
      ∀ l < 16, s'[329 + l]! = extW (fun j => s[329 + j]!) l := by
  unfold StageB.Air.ext StdDo.run at e
  delta StdDo.Action at e
  simp only [bind, pure, StdDo.run, Pure.runIf, seq_run, ret_run, throw, throwThe, read_eq,
    st_lit 0 (by decide), st_lit 1 (by decide), st_lit 2 (by decide), st_lit 3 (by decide),
    st_lit 4 (by decide), st_lit 5 (by decide), st_lit 6 (by decide), st_lit 7 (by decide),
    st_lit 8 (by decide), st_lit 9 (by decide), st_lit 10 (by decide), st_lit 11 (by decide),
    st_lit 12 (by decide), st_lit 13 (by decide), st_lit 14 (by decide), st_lit 15 (by decide),
    Nat.reduceAdd] at e
  simp only [get_set, Exec.size_set, hs, Nat.reduceLT, Nat.reduceEqDiff, and_true, and_false, if_true,
    if_false, Except.ok.injEq] at e
  subst e
  refine ⟨by simp only [Exec.size_set, hs], fun i hi => ?_, fun l hl => ?_⟩
  · have n0 : ¬ (329 = i) := by omega
    have n1 : ¬ (330 = i) := by omega
    have n2 : ¬ (331 = i) := by omega
    have n3 : ¬ (332 = i) := by omega
    have n4 : ¬ (333 = i) := by omega
    have n5 : ¬ (334 = i) := by omega
    have n6 : ¬ (335 = i) := by omega
    have n7 : ¬ (336 = i) := by omega
    have n8 : ¬ (337 = i) := by omega
    have n9 : ¬ (338 = i) := by omega
    have n10 : ¬ (339 = i) := by omega
    have n11 : ¬ (340 = i) := by omega
    have n12 : ¬ (341 = i) := by omega
    have n13 : ¬ (342 = i) := by omega
    have n14 : ¬ (343 = i) := by omega
    have n15 : ¬ (344 = i) := by omega
    simp only [get_set, Exec.size_set, hs, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14,
      n15, false_and, if_false]
  · rcases cases16 hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    · simp only [Nat.reduceAdd, get_set, Exec.size_set, hs, Nat.reduceLT, Nat.reduceEqDiff, and_true,
        and_false, if_true, if_false]
      simp only [extW, mdsW, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff,
        if_true, if_false]


/-! ### `round` -/

/-- Key `i` of the table. -/
def keyW (i : Nat) : Nat := StageB.Air.keys16[i % 178]!

/-- The S-box input and output of lane `l` of a full round with keys from `r`. -/
def sboxW (s : Array Nat) (r l : Nat) : Nat :=
  StageB.Air.sbox (wadd s[329 + l]! (StageB.ofBase (keyW (wadd r l))))

/-- A Horner accumulation of `T l - X l` from `g`. -/
def hornerW (g a : Nat) (T X : Nat → Nat) : Nat → Nat
  | 0 => g
  | n + 1 => wadd (StageB.times (hornerW g a T X n) a) (StageB.sub (T n) (X n))

theorem hornerW_congr {g a : Nat} {T X T' X' : Nat → Nat} :
    ∀ n, (∀ l, l < n → T l = T' l) → (∀ l, l < n → X l = X' l) → hornerW g a T X n = hornerW g a T' X' n
  | 0, _, _ => rfl
  | n + 1, hT, hX => by
    unfold hornerW
    rw [hornerW_congr n (fun l hl => hT l (by omega)) (fun l hl => hX l (by omega)), hT n (by omega),
      hX n (by omega)]

theorem mdsW_congr {x x' : Nat → Nat} (h : ∀ j, j < 16 → x j = x' j) {j : Nat} (hj : j < 16) :
    mdsW x j = mdsW x' j := by
  unfold mdsW; dsimp only
  rw [h (4 * (j / 4)) (by omega), h (4 * (j / 4) + 1) (by omega), h (4 * (j / 4) + 2) (by omega),
    h (4 * (j / 4) + 3) (by omega)]

theorem extW_congr {x x' : Nat → Nat} (h : ∀ j, j < 16 → x j = x' j) {l : Nat} (hl : l < 16) :
    extW x l = extW x' l := by
  unfold extW
  rw [mdsW_congr h hl, mdsW_congr h (j := l % 4) (by omega), mdsW_congr h (j := 4 + l % 4) (by omega),
    mdsW_congr h (j := 8 + l % 4) (by omega), mdsW_congr h (j := 12 + l % 4) (by omega)]

theorem once {σ : Type} {init t : σ} {g : σ → StdDo.Action σ} {cd : Call}
    (e : StdDo.run (forIn [:1] init (fun _ s => do let x ← g s; pure (ForInStep.yield x))) cd = .ok t) :
    StdDo.run (g init) cd = .ok t := by
  have := forIn_inv0 (n := 1) (fun i st => (i = 0 → st = init) ∧ (i = 1 → StdDo.run (g init) cd = .ok st))
    ⟨fun _ => rfl, fun h => absurd h (by decide)⟩ ?_ e
  · exact this.2 rfl
  intro i s r hi hI hr
  have hi0 : i = 0 := by omega
  subst hi0
  have hs := hI.1 rfl
  subst hs
  obtain ⟨a, ha, hp⟩ := run_bind_ok hr
  have hp := run_pure_ok hp
  exact ⟨a, hp.symm, fun h => absurd h (by decide), fun _ => ha⟩

theorem key16_ok {i k : Nat} {cd : Call}
    (e : StdDo.run (monadLift (StageB.Air.key16 i) : StdDo.Action Nat) cd = .ok k) : k = keyW i := by
  rw [run_lift] at e; injection e.symm

/-- **A full round** against the committed values at opening `c`: the lanes
become those values and slot 345 accumulates their differences from the
external layer of the S-boxes. -/
theorem round_word {s s' : Array Nat} {r c : Nat} {cd : Call} (hs : s.size = 402) (hc : c ≤ 73)
    (e : StageB.Air.round s r c cd = .ok s') :
    s'.size = 402 ∧ (∀ i, (i < 329 ∨ 346 ≤ i) → s'[i]! = s[i]!) ∧
      (∀ l < 16, s'[329 + l]! = s[204 + c + l]!) ∧
      s'[345]! = hornerW s[345]! s[102]! (fun l => s[204 + c + l]!)
        (fun l => extW (sboxW s r) l) 16 := by
  unfold StageB.Air.round at e
  obtain ⟨x, hx, e1⟩ := run_bind_ok e
  obtain ⟨y, hy, e2⟩ := run_bind_ok e1
  obtain ⟨z, hz, e3⟩ := run_bind_ok e2
  have e3 := run_pure_ok e3
  subst e3
  have hn : wand (wsub s.size (wsub StageB.C.size 16)) 31 = 16 := by rw [hs]; rfl
  have htop : wsub s.size (wsub StageB.C.size (StageB.C.st 16)) = 345 := by rw [hs]; rfl
  have hidx : ∀ l, l < 16 → wsub 345 (wsub 16 l) = 329 + l := fun l hl => by
    unfold wsub; omega
  have hends : wadd (StageB.C.opens 16) (wand c 127) = 220 + c := by
    rw [show wand c 127 = c from by
      rw [show (127 : Nat) = 2 ^ 7 - 1 from rfl]; exact Nat.and_two_pow_sub_one_of_lt_two_pow (by omega)]
    exact wadd_small (by show 204 + 16 + c < _; omega)
  have htg : ∀ l, l < 16 → wsub (220 + c) (wsub 16 l) = 204 + c + l := fun l hl => by
    unfold wsub; omega
  clear e e1 e2
  rw [hn, htop] at hx
  -- the S-boxes
  have L1 := forIn_inv0 (fun l (st : Array Nat) => st.size = 402 ∧
      ∀ i, st[i]! = if 329 ≤ i ∧ i < 329 + l then sboxW s r (i - 329) else s[i]!)
    ⟨hs, fun i => by rw [if_f (by omega)]⟩ ?_ hx
  rotate_left
  · intro l st q hl ⟨h1, h2⟩ hq
    obtain ⟨k, hk, hq⟩ := run_bind_ok hq
    have hk := key16_ok hk
    have hq := run_pure_ok hq
    refine ⟨_, hq.symm, ?_, ?_⟩
    · rw [Exec.size_set, h1]
    · intro i
      have t : st[329 + l]! = s[329 + l]! := by rw [h2, if_neg (by omega)]
      rw [read_eq, hidx l hl, get_set, h1, t]
      by_cases hi : 329 + l = i
      · rw [if_pos ⟨hi, by omega⟩, if_pos ⟨by omega, by omega⟩, ← hi, Nat.add_sub_cancel_left, hk]; rfl
      · rw [if_neg (fun h => hi h.1), h2 i]
        by_cases hj : 329 ≤ i ∧ i < 329 + l
        · rw [if_pos hj, if_pos ⟨hj.1, by omega⟩]
        · rw [if_neg hj, if_neg (by omega)]
  obtain ⟨x1, x2⟩ := L1
  -- the external layer
  have hy := once (g := fun s => (monadLift (StageB.Air.ext s r) : StdDo.Action (Array Nat))) hy
  rw [run_lift] at hy
  obtain ⟨y1, y2, y3⟩ := ext_word x1 hy
  -- the differences
  rw [hends, htop, hn] at hz
  have L3 := forIn_inv0 (fun l (st : Array Nat × Nat) => st.1.size = 402 ∧
      (∀ i, st.1[i]! = if 329 ≤ i ∧ i < 329 + l then y[204 + c + (i - 329)]! else y[i]!) ∧
      st.2 = hornerW y[345]! y[102]! (fun l => y[204 + c + l]!) (fun l => y[329 + l]!) l)
    ⟨y1, fun i => by rw [if_f (by omega)], rfl⟩ ?_ hz
  rotate_left
  · intro l st q hl ⟨h1, h2, h3⟩ hq
    have hq := run_pure_ok hq
    refine ⟨_, hq.symm, ?_, ?_, ?_⟩
    · simp only [Exec.size_set, h1]
    · intro i
      have t : st.1[204 + c + l]! = y[204 + c + l]! := by rw [h2, if_neg (by omega)]
      simp only [read_eq, hidx l hl, htg l hl, hends]
      rw [get_set, h1, t]
      by_cases hi : 329 + l = i
      · rw [if_pos ⟨hi, by omega⟩, if_pos ⟨by omega, by omega⟩, ← hi, Nat.add_sub_cancel_left]
      · rw [if_neg (fun h => hi h.1), h2 i]
        by_cases hj : 329 ≤ i ∧ i < 329 + l
        · rw [if_pos hj, if_pos ⟨hj.1, by omega⟩]
        · rw [if_neg hj, if_neg (by omega)]
    · have t1 : st.1[204 + c + l]! = y[204 + c + l]! := by rw [h2, if_neg (by omega)]
      have t2 : st.1[329 + l]! = y[329 + l]! := by rw [h2, if_neg (by omega)]
      simp only [read_eq, hidx l hl, htg l hl, hends]
      rw [t1, t2, h3]; rfl
  obtain ⟨z1, z2, z3⟩ := L3
  have st16 : StageB.C.st 16 = 345 := rfl
  rw [st16]
  have rd : ∀ i, (i < 329 ∨ 345 ≤ i) → y[i]! = s[i]! := fun i hi => by
    rw [y2 i hi, x2 i, if_f (by omega)]
  refine ⟨by rw [Exec.size_set, z1], fun i hi => ?_, fun l hl => ?_, ?_⟩
  · rw [get_set, z1, if_f (by omega), z2 i, if_f (by omega)]; exact rd i (by omega)
  · rw [get_set, z1, if_f (by omega), z2, if_t ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
    exact rd _ (by omega)
  · rw [get_set_eq _ _ _ (by rw [z1]; decide), z3, rd 345 (by omega), rd 102 (by omega)]
    refine hornerW_congr 16 (fun l hl => rd _ (by omega)) (fun l hl => ?_)
    rw [y3 l hl]
    refine extW_congr (fun j hj => ?_) hl
    rw [x2, if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]


/-! ### `partials` -/

/-- One partial round on lanes `z 0 … z 16` against the committed value `pv`
with key `k` and coin `a`. -/
def pStepW (pv k a : Nat) (z : Nat → Nat) (l : Nat) : Nat :=
  let sum := wadd (wadd (wadd (wadd (wadd (wadd (wadd (wadd (wadd (wadd (wadd (wadd (wadd (wadd (wadd pv (z 1))
    (z 2)) (z 3)) (z 4)) (z 5)) (z 6)) (z 7)) (z 8)) (z 9)) (z 10)) (z 11)) (z 12)) (z 13)) (z 14)) (z 15)
  let all := StageB.times1 sum 1
  if l = 0 then wadd all (StageB.times1 pv (keyW 150))
  else if l = 1 then wadd all (z 1)
  else if l < 16 then wadd all (StageB.times1 (z l) (keyW (150 + l)))
  else wadd (StageB.times (z 16) a) (StageB.sub pv (StageB.Air.sbox (wadd (z 0) (StageB.ofBase k))))

/-- The lanes after `j` partial rounds. -/
def pW (s : Array Nat) : Nat → Nat → Nat
  | 0 => fun l => s[329 + l]!
  | j + 1 => pStepW s[220 + j]! (keyW (wadd 64 j)) s[102]! (pW s j)

theorem cases17 {l : Nat} (h : l < 17) : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨
    l = 8 ∨ l = 9 ∨ l = 10 ∨ l = 11 ∨ l = 12 ∨ l = 13 ∨ l = 14 ∨ l = 15 ∨ l = 16 := by omega

set_option maxRecDepth 32000 in
/-- **The partial rounds** run `pStepW` 22 times on the lanes and slot 345. -/
theorem partials_word {s s' : Array Nat} {k : Nat} {cd : Call} (hs : s.size = 402)
    (e : StageB.Air.partials s k cd = .ok s') :
    s'.size = 402 ∧ (∀ i, (i < 329 ∨ 346 ≤ i) → s'[i]! = s[i]!) ∧ ∀ l < 17, s'[329 + l]! = pW s 22 l := by
  unfold StageB.Air.partials at e
  obtain ⟨x, hx, e1⟩ := run_bind_ok e
  have e1 := run_pure_ok e1
  subst e1
  have hn : wand (wsub s.size (wsub StageB.C.size 22)) 31 = 22 := by rw [hs]; rfl
  have hends : wsub s.size (wsub StageB.C.size (StageB.C.opens 38)) = 242 := by rw [hs]; rfl
  have hidx : ∀ j, j < 22 → wsub 242 (wsub 22 j) = 220 + j := fun j hj => by unfold wsub; omega
  clear e
  rw [hn, hends] at hx
  refine forIn_inv0 (fun j (st : Array Nat) => st.size = 402 ∧
      (∀ i, (i < 329 ∨ 346 ≤ i) → st[i]! = s[i]!) ∧ ∀ l < 17, st[329 + l]! = pW s j l)
    ⟨hs, fun _ _ => rfl, fun _ _ => rfl⟩ ?_ hx
  intro j st q hj ⟨h1, h2, h3⟩ hq
  obtain ⟨kk, hk, hq⟩ := run_bind_ok hq
  have hk := key16_ok hk
  have hq := run_pure_ok hq
  have pv : st[220 + j]! = s[220 + j]! := h2 _ (by omega)
  have al : st[102]! = s[102]! := h2 _ (by omega)
  refine ⟨_, hq.symm, ?_⟩
  simp only [read_eq, hidx j hj, pv, st_lit 0 (by decide), st_lit 1 (by decide), st_lit 2 (by decide),
    st_lit 3 (by decide), st_lit 4 (by decide), st_lit 5 (by decide), st_lit 6 (by decide),
    st_lit 7 (by decide), st_lit 8 (by decide), st_lit 9 (by decide), st_lit 10 (by decide),
    st_lit 11 (by decide), st_lit 12 (by decide), st_lit 13 (by decide), st_lit 14 (by decide),
    st_lit 15 (by decide), st_lit 16 (by decide), show StageB.C.alpha = 102 from rfl, Nat.reduceAdd]
  simp only [get_set, Exec.size_set, h1, Nat.reduceLT, Nat.reduceEqDiff, and_true, ite_true, ite_false]
  rw [al]
  have z : ∀ l, l < 17 → st[329 + l]! = pW s j l := h3
  have z0 := z 0 (by decide); have z1 := z 1 (by decide); have z2 := z 2 (by decide)
  have z3 := z 3 (by decide); have z4 := z 4 (by decide); have z5 := z 5 (by decide)
  have z6 := z 6 (by decide); have z7 := z 7 (by decide); have z8 := z 8 (by decide)
  have z9 := z 9 (by decide); have z10 := z 10 (by decide); have z11 := z 11 (by decide)
  have z12 := z 12 (by decide); have z13 := z 13 (by decide); have z14 := z 14 (by decide)
  have z15 := z 15 (by decide); have z16 := z 16 (by decide)
  simp only [Nat.reduceAdd] at z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16
  rw [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]
  refine ⟨by simp only [Exec.size_set, h1], fun i hi => ?_, fun l hl => ?_⟩
  · have n : ∀ m, m < 17 → ¬ (329 + m = i) := fun m hm => by omega
    simp only [get_set, Exec.size_set, h1, n 0 (by decide), n 1 (by decide), n 2 (by decide), n 3 (by decide),
      n 4 (by decide), n 5 (by decide), n 6 (by decide), n 7 (by decide), n 8 (by decide), n 9 (by decide),
      n 10 (by decide), n 11 (by decide), n 12 (by decide), n 13 (by decide), n 14 (by decide),
      n 15 (by decide), n 16 (by decide), Nat.reduceAdd, false_and, ite_false]
    exact h2 i hi
  · rw [hk]
    rcases cases17 hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    · simp only [Nat.reduceAdd, get_set, Exec.size_set, h1, Nat.reduceLT, Nat.reduceEqDiff, and_true,
        ite_true, ite_false]
      simp only [pW, pStepW, Nat.reduceAdd, Nat.reduceEqDiff, Nat.reduceLT, ite_true, ite_false]
      try rfl


/-! ### `match4`, `openState`, `powN`, `close` -/

theorem opens_lit (i : Nat) (h : i < 1000) : StageB.C.opens i = 204 + i := wadd_small (by omega)

theorem match4_word {s : Array Nat} {g0 a b v : Nat} {cd : Call} (ha : a ≤ 85) (hb : b ≤ 85)
    (e : StageB.Air.match4 s g0 a b cd = .ok v) :
    v = hornerW g0 s[102]! (fun l => s[204 + a + l]!) (fun l => s[204 + b + l]!) 4 := by
  unfold StageB.Air.match4 at e
  obtain ⟨x, hx, e1⟩ := run_bind_ok e
  have e1 := run_pure_ok e1
  subst e1
  refine forIn_inv0 (fun l g => g = hornerW g0 s[102]! (fun l => s[204 + a + l]!) (fun l => s[204 + b + l]!) l)
    rfl ?_ hx
  intro l g q hl h1 hq
  have hq := run_pure_ok hq
  refine ⟨_, hq.symm, ?_⟩
  rw [h1, read_eq, read_eq, read_eq, wadd_small (a := a) (by omega), wadd_small (a := b) (by omega),
    opens_lit _ (by omega), opens_lit _ (by omega), show StageB.C.alpha = 102 from rfl, ← Nat.add_assoc,
    ← Nat.add_assoc]
  rfl

/-- The lane state of the permutation rows: unchanged outside `329 … 345`,
lanes `L`, accumulator `g`. -/
def PS (s0 t : Array Nat) (L : Nat → Nat) (g : Nat) : Prop :=
  t.size = 402 ∧ (∀ i, (i < 329 ∨ 346 ≤ i) → t[i]! = s0[i]!) ∧ (∀ l, l < 16 → t[329 + l]! = L l) ∧ t[345]! = g

theorem openState_ps {s0 t t' : Array Nat} {L : Nat → Nat} {g k : Nat} {cd : Call} (h : PS s0 t L g)
    (e : StageB.Air.openState t k cd = .ok t') : PS s0 t' (fun l => s0[204 + l]!) 0 := by
  obtain ⟨h1, h2, -, -⟩ := h
  unfold StageB.Air.openState at e
  obtain ⟨x, hx, e1⟩ := run_bind_ok e
  have e1 := run_pure_ok e1
  subst e1
  have L := forIn_inv0 (fun l (st : Array Nat) => st.size = 402 ∧
      ∀ i, st[i]! = if 329 ≤ i ∧ i < 329 + l then s0[204 + (i - 329)]! else t[i]!)
    ⟨h1, fun i => by rw [if_neg (by omega)]⟩ ?_ hx
  rotate_left
  · intro l st q hl ⟨g1, g2⟩ hq
    have hq := run_pure_ok hq
    refine ⟨_, hq.symm, by rw [Exec.size_set, g1], fun i => ?_⟩
    have tt : st[204 + l]! = s0[204 + l]! := by rw [g2, if_neg (by omega)]; exact h2 _ (by omega)
    rw [read_eq, st_lit l (by omega), opens_lit l (by omega), get_set, g1, tt]
    by_cases hi : 329 + l = i
    · rw [if_pos ⟨hi, by omega⟩, if_pos ⟨by omega, by omega⟩, ← hi, Nat.add_sub_cancel_left]
    · rw [if_neg (fun h => hi h.1), g2 i]
      by_cases hj : 329 ≤ i ∧ i < 329 + l
      · rw [if_pos hj, if_pos ⟨hj.1, by omega⟩]
      · rw [if_neg hj, if_neg (by omega)]
  obtain ⟨g1, g2⟩ := L
  refine ⟨by rw [Exec.size_set, g1], fun i hi => ?_, fun l hl => ?_, ?_⟩
  · rw [st_lit 16 (by decide), get_set, g1, if_neg (by omega), g2, if_neg (by omega)]; exact h2 i hi
  · rw [st_lit 16 (by decide), get_set, g1, if_neg (by omega), g2, if_pos ⟨by omega, by omega⟩,
      Nat.add_sub_cancel_left]
  · rw [st_lit 16 (by decide), get_set_eq _ _ _ (by rw [g1]; decide)]

theorem ext_ps {s0 t t' : Array Nat} {L : Nat → Nat} {g k : Nat} {cd : Call} (h : PS s0 t L g)
    (e : StageB.Air.ext t k cd = .ok t') : PS s0 t' (extW L) g := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨y1, y2, y3⟩ := ext_word h1 e
  refine ⟨y1, fun i hi => (y2 i (by omega)).trans (h2 i hi), fun l hl => ?_, (y2 345 (by omega)).trans h4⟩
  rw [y3 l hl]; exact extW_congr (fun j hj => h3 j hj) hl

/-- The S-box of lane `l` against key `r + l`, on lanes `L`. -/
def sbW (L : Nat → Nat) (r l : Nat) : Nat := StageB.Air.sbox (wadd (L l) (StageB.ofBase (keyW (wadd r l))))

theorem round_ps {s0 t t' : Array Nat} {L : Nat → Nat} {g r c : Nat} {cd : Call} (hc : c ≤ 73)
    (h : PS s0 t L g) (e : StageB.Air.round t r c cd = .ok t') :
    PS s0 t' (fun l => s0[204 + c + l]!)
      (hornerW g s0[102]! (fun l => s0[204 + c + l]!) (fun l => extW (sbW L r) l) 16) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨y1, y2, y3, y4⟩ := round_word h1 hc e
  refine ⟨y1, fun i hi => (y2 i hi).trans (h2 i hi), fun l hl => (y3 l hl).trans (h2 _ (by omega)), ?_⟩
  rw [y4, h4, h2 102 (by omega)]
  refine hornerW_congr 16 (fun l hl => h2 _ (by omega)) (fun l hl => extW_congr (fun j hj => ?_) hl)
  unfold sboxW sbW; rw [h3 j hj]

/-- The partial rounds on lanes `z` against committed values `P`. -/
def pL (z P : Nat → Nat) (a : Nat) : Nat → Nat → Nat
  | 0 => z
  | j + 1 => pStepW (P j) (keyW (wadd 64 j)) a (pL z P a j)

theorem pStepW_congr {pv k a : Nat} {z z' : Nat → Nat} (h : ∀ l, l < 17 → z l = z' l) {l : Nat}
    (hl : l < 17) : pStepW pv k a z l = pStepW pv k a z' l := by
  unfold pStepW; dsimp only
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide),
    h 6 (by decide), h 7 (by decide), h 8 (by decide), h 9 (by decide), h 10 (by decide), h 11 (by decide),
    h 12 (by decide), h 13 (by decide), h 14 (by decide), h 15 (by decide), h 16 (by decide), h l hl]

theorem pW_eq (s : Array Nat) : ∀ j l, l < 17 →
    pW s j l = pL (fun l => s[329 + l]!) (fun j => s[220 + j]!) s[102]! j l
  | 0, _, _ => rfl
  | j + 1, l, hl => by
    unfold pW pL
    exact pStepW_congr (fun l hl => pW_eq s j l hl) hl

theorem pL_congr {z z' P P' : Nat → Nat} {a : Nat} (h : ∀ l, l < 17 → z l = z' l) : ∀ j,
    (∀ i, i < j → P i = P' i) → ∀ l, l < 17 → pL z P a j l = pL z' P' a j l
  | 0, _, l, hl => h l hl
  | j + 1, hP, l, hl => by
    unfold pL
    rw [hP j (by omega)]
    exact pStepW_congr (fun l hl => pL_congr h j (fun i hi => hP i (by omega)) l hl) hl

theorem partials_ps {s0 t t' : Array Nat} {L : Nat → Nat} {g k : Nat} {cd : Call} (h : PS s0 t L g)
    (e : StageB.Air.partials t k cd = .ok t') :
    PS s0 t' (fun l => pL (fun l => if l < 16 then L l else g) (fun j => s0[220 + j]!) s0[102]! 22 l)
      (pL (fun l => if l < 16 then L l else g) (fun j => s0[220 + j]!) s0[102]! 22 16) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨y1, y2, y3⟩ := partials_word h1 e
  have z : ∀ l, l < 17 → (fun l => t[329 + l]!) l = (fun l => if l < 16 then L l else g) l := fun l hl => by
    by_cases q : l < 16
    · simp only [if_pos q]; exact h3 l q
    · simp only [if_neg q]; rw [show l = 16 by omega]; exact h4
  have e2 : ∀ l, l < 17 → t'[329 + l]! = pL (fun l => if l < 16 then L l else g) (fun j => s0[220 + j]!)
      s0[102]! 22 l := fun l hl => by
    rw [y3 l hl, pW_eq t 22 l hl, pL_congr z 22 (fun i hi => h2 _ (by omega)) l hl, h2 102 (by omega)]
  refine ⟨y1, fun i hi => (y2 i hi).trans (h2 i hi), fun l hl => e2 l (by omega), e2 16 (by decide)⟩


/-- `powN` bit by bit: the running power and the running square. -/
def powW (x n : Nat) : Nat → Nat × Nat
  | 0 => (StageB.one, x)
  | i + 1 => ((if (wand (wshr i n) 1 == 1) = true then StageB.times (powW x n i).1 (powW x n i).2
      else (powW x n i).1), StageB.times (powW x n i).2 (powW x n i).2)

theorem powN_word {x n y : Nat} {cd : Call} (e : StageB.Air.powN x n cd = .ok y) : y = (powW x n 8).1 := by
  unfold StageB.Air.powN at e
  obtain ⟨p, hp, e1⟩ := run_bind_ok e
  have e1 := run_pure_ok e1
  subst e1
  have := forIn_inv0 (fun i (st : Nat × Nat) => st = powW x n i) rfl ?_ hp
  · rw [this]
  intro i st q hi h1 hq
  subst h1
  dsimp only at hq
  rw [run_ite] at hq
  by_cases c : (wand (wshr i n) 1 == 1) = true
  · rw [if_pos c] at hq
    have hq := run_pure_ok hq
    exact ⟨_, hq.symm, by simp only [powW, if_pos c]⟩
  · rw [if_neg c] at hq
    have hq := run_pure_ok hq
    exact ⟨_, hq.symm, by simp only [powW, if_neg c]⟩

theorem close_word {t g sel a n v : Nat} {cd : Call} (e : StageB.Air.close t g sel a n cd = .ok v) :
    v = StageB.Air.dot2 t (powW a n 8).1 sel g := by
  unfold StageB.Air.close at e
  obtain ⟨p, hp, e1⟩ := run_bind_ok e
  have e1 := run_pure_ok e1
  rw [← e1, powN_word (cd := cd) hp]

/-! ### `airPerm` -/

/-- Openings from `c`. -/
def oW (s : Array Nat) (c : Nat) : Nat → Nat := fun l => s[204 + c + l]!

/-- A full round row from accumulator `g` on lanes `L`, keys `r`, targets at `c`. -/
def rowW (s : Array Nat) (g : Nat) (L : Nat → Nat) (r c : Nat) : Nat :=
  hornerW g s[102]! (oW s c) (fun l => extW (sbW L r) l) 16

/-- The coin power `α^n`, as `close` computes it. -/
def powA (s : Array Nat) (n : Nat) : Nat := (powW s[102]! n 8).1

/-- The partial-round lanes of the second row. -/
def pP (s : Array Nat) : Nat → Nat := pL (fun l => if l < 16 then oW s 0 l else 0) (oW s 16) s[102]! 22

/-- **The batched permutation rows**, as `airPerm` leaves them in slot 345. -/
def permW (s : Array Nat) : Nat :=
  let r0 := rowW s 0 (extW (oW s 0)) 0 16
  let r1 := rowW s r0 (oW s 16) 16 32
  let r2 := rowW s r1 (oW s 32) 32 48
  let r3 := rowW s r2 (oW s 48) 48 64
  let t0 := StageB.Air.dot2 0 (powA s 68) s[317]! (hornerW r3 s[102]! (oW s 80) (oW s 0) 4)
  let q0 := rowW s (pP s 16) (pP s) 86 38
  let q1 := rowW s q0 (oW s 38) 102 64
  let t1 := StageB.Air.dot2 t0 (powA s 58) s[318]! (hornerW q1 s[102]! (oW s 80) (oW s 54) 4)
  let u0 := rowW s 0 (oW s 0) 118 16
  let u1 := rowW s u0 (oW s 16) 134 32
  let t2 := StageB.Air.dot2 t1 (powA s 32) s[319]! u1
  StageB.Air.dot2 t2 (powA s 4) s[320]! (hornerW 0 s[102]! (oW s 76) (oW s 44) 4)

theorem once_lift {init t : Array Nat} {f : Array Nat → Pure (Array Nat)} {cd : Call}
    (e : StdDo.run (forIn [:1] init (fun (_ : Nat) (s : Array Nat) =>
      ((monadLift (f s) : StdDo.Action (Array Nat)) >>= fun x => pure (ForInStep.yield x)))) cd = .ok t) :
    f init cd = .ok t := by
  have := once (g := fun s => (monadLift (f s) : StdDo.Action (Array Nat))) e; rwa [run_lift] at this

theorem ps_horner {s0 t : Array Nat} {L : Nat → Nat} {g : Nat} (h : PS s0 t L g) {g' a b : Nat}
    (ha : a ≤ 85) (hb : b ≤ 85) :
    hornerW g' t[102]! (fun l => t[204 + a + l]!) (fun l => t[204 + b + l]!) 4 =
      hornerW g' s0[102]! (oW s0 a) (oW s0 b) 4 := by
  rw [h.2.1 102 (by omega)]
  exact hornerW_congr 4 (fun l hl => h.2.1 _ (by omega)) (fun l hl => h.2.1 _ (by omega))

theorem airPerm_word {s s' : Array Nat} {k : Nat} {cd : Call} (hs : s.size = 402)
    (e : StageB.Air.airPerm s k cd = .ok s') :
    s'.size = 402 ∧ (∀ i, (i < 329 ∨ 346 ≤ i) → s'[i]! = s[i]!) ∧ s'[345]! = permW s := by
  unfold StageB.Air.airPerm at e
  have P0 : PS s s (fun l => s[329 + l]!) s[345]! := ⟨hs, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
  obtain ⟨x1, h1, e⟩ := run_bind_ok e
  have P1 := openState_ps P0 (once_lift (f := fun s => StageB.Air.openState s k) h1)
  obtain ⟨x2, h2, e⟩ := run_bind_ok e
  have P2 := ext_ps P1 (once_lift (f := fun s => StageB.Air.ext s k) h2)
  obtain ⟨x3, h3, e⟩ := run_bind_ok e
  have P3 := round_ps (by decide) P2 (once_lift (f := fun s => StageB.Air.round s 0 16) h3)
  obtain ⟨x4, h4, e⟩ := run_bind_ok e
  have P4 := round_ps (by decide) P3 (once_lift (f := fun s => StageB.Air.round s 16 32) h4)
  obtain ⟨x5, h5, e⟩ := run_bind_ok e
  have P5 := round_ps (by decide) P4 (once_lift (f := fun s => StageB.Air.round s 32 48) h5)
  obtain ⟨x6, h6, e⟩ := run_bind_ok e
  have P6 := round_ps (by decide) P5 (once_lift (f := fun s => StageB.Air.round s 48 64) h6)
  obtain ⟨g0, hg0, e⟩ := run_bind_ok e
  obtain ⟨t0, ht0, e⟩ := run_bind_ok e
  obtain ⟨x7, h7, e⟩ := run_bind_ok e
  have P7 := openState_ps P6 (once_lift (f := fun s => StageB.Air.openState s k) h7)
  obtain ⟨x8, h8, e⟩ := run_bind_ok e
  have P8 := partials_ps P7 (once_lift (f := fun s => StageB.Air.partials s k) h8)
  obtain ⟨x9, h9, e⟩ := run_bind_ok e
  have P9 := round_ps (by decide) P8 (once_lift (f := fun s => StageB.Air.round s 86 38) h9)
  obtain ⟨x10, h10, e⟩ := run_bind_ok e
  have P10 := round_ps (by decide) P9 (once_lift (f := fun s => StageB.Air.round s 102 64) h10)
  obtain ⟨g1, hg1, e⟩ := run_bind_ok e
  obtain ⟨t1, ht1, e⟩ := run_bind_ok e
  obtain ⟨x11, h11, e⟩ := run_bind_ok e
  have P11 := openState_ps P10 (once_lift (f := fun s => StageB.Air.openState s k) h11)
  obtain ⟨x12, h12, e⟩ := run_bind_ok e
  have P12 := round_ps (by decide) P11 (once_lift (f := fun s => StageB.Air.round s 118 16) h12)
  obtain ⟨x13, h13, e⟩ := run_bind_ok e
  have P13 := round_ps (by decide) P12 (once_lift (f := fun s => StageB.Air.round s 134 32) h13)
  obtain ⟨t2, ht2, e⟩ := run_bind_ok e
  obtain ⟨g3, hg3, e⟩ := run_bind_ok e
  obtain ⟨t3, ht3, e⟩ := run_bind_ok e
  have e := run_pure_ok e
  subst e
  have m0 := match4_word (by decide) (by decide) hg0
  have c0 := close_word ht0
  have m1 := match4_word (by decide) (by decide) hg1
  have c1 := close_word ht1
  have c2 := close_word ht2
  have m3 := match4_word (by decide) (by decide) hg3
  have c3 := close_word ht3
  simp only [read_eq, st_lit 16 (by decide), show StageB.C.alpha = 102 from rfl, show StageB.C.sel 0 = 317 from rfl,
    show StageB.C.sel 1 = 318 from rfl, show StageB.C.sel 2 = 319 from rfl, show StageB.C.sel 3 = 320 from rfl]
    at m0 c0 m1 c1 c2 m3 c3
  rw [P6.2.2.2, ps_horner P6 (by decide) (by decide)] at m0
  rw [P6.2.1 317 (by omega)] at c0
  rw [P10.2.2.2, ps_horner P10 (by decide) (by decide)] at m1
  rw [P10.2.1 318 (by omega)] at c1
  rw [P13.2.1 319 (by omega), P13.2.2.2] at c2
  rw [ps_horner P13 (by decide) (by decide)] at m3
  rw [P13.2.1 320 (by omega)] at c3
  obtain ⟨q1, q2, -, -⟩ := P13
  refine ⟨by rw [Exec.size_set, q1], fun i hi => ?_, ?_⟩
  · rw [st_lit 16 (by decide), get_set_ne _ _ _ _ (by omega)]; exact q2 i hi
  · rw [st_lit 16 (by decide), get_set_eq _ _ _ (by rw [q1]; decide), c3, c2, c1, c0, m3, m1, m0]
    rfl

end Refine.AirW
