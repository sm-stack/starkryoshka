import Refine.Open
import Remote

/-!
# The final stage, raw (Phase B7b, Mathlib-free)

`checks_spec` is the flag and the round-zero terms of `checks` as plain
folds over the values of `at3`, `eqPowers` and `eqPowers1`; `checks_good`
is what a set flag says: the final polynomial meets the folded round-one
answers at `z1` and the round-one leaves at their points. `final_spec` and
`finalStage_spec` compose the stage.
-/

namespace Refine.Raw

open Tarn Tarn.Surface Refine.Exec

/-- The value of a run, or a default. -/
def pv {α : Type} (x : Except (List Nat) α) (d : α) : α :=
  match x with
  | .ok a => a
  | .error _ => d

theorem run_lift_ok {α : Type} {f : Pure α} {a d : α} {cd : Call}
    (e : StdDo.run (monadLift f : StdDo.Action α) cd = .ok a) : a = pv (f cd) d := by
  have e' : f cd = .ok a := e
  unfold pv; rw [e']

/-- `at3`, `eqPowers` and `eqPowers1` as values. -/
def at3v (s : Array Nat) (z : Nat) (cd : Call) : Nat := pv (StageB.Final.at3 s z cd) 0
def eqPv (t : Array Nat) (z : Nat) (cd : Call) : Nat := pv (StageB.Final.eqPowers t z cd) 0
def eqP1v (t : Array Nat) (x : Nat) (cd : Call) : Nat := pv (StageB.Final.eqPowers1 t x cd) 0

/-- The flag after `k` point checks. -/
def zchk (s t : Array Nat) (cd : Call) : Nat → Nat
  | 0 => 1
  | k + 1 => wand (zchk s t cd k) (weq (at3v s t[108 + k]! cd) (StageB.times1 t[100 + k]! 1))

/-- The flag after `j` leaf checks. -/
def lchk (s t : Array Nat) (g0 : Nat) : Nat → Nat
  | 0 => g0
  | j + 1 => wand (lchk s t g0 j) (wor (weq s[288 + j]! (StageB.times1 t[136 + j]! 1)) (wsub 1 (wlt j t[99]!)))

/-- The power and the round-zero terms after `k` points. -/
def rz (s t : Array Nat) (cd : Call) : Nat → Nat × Nat
  | 0 => (t[98]!, 0)
  | k + 1 =>
    let q := rz s t cd k
    let z := t[104 + k]!
    let z2 := StageB.Final.mul z z
    let z4 := StageB.Final.mul z2 z2
    let z8 := StageB.Final.mul z4 z4
    let z16 := StageB.Final.mul z8 z8
    (StageB.Final.mul q.1 t[98]!,
      wadd q.2 (StageB.Final.mul (StageB.Final.mul q.1 (eqPv t z cd)) (at3v s (StageB.Final.mul z16 z16) cd)))

/-- Then after `k` draws. -/
def rx (s t : Array Nat) (cd : Call) (q0 : Nat × Nat) : Nat → Nat × Nat
  | 0 => q0
  | k + 1 =>
    let q := rx s t cd q0 k
    (StageB.Final.mul q.1 t[98]!,
      wadd q.2 (StageB.Final.mul (StageB.Final.mul q.1 (eqP1v t t[112 + k]! cd)) s[298 + k]!))

/-- **`checks`**, for an arbitrary call: the flag and the terms as folds. -/
theorem checks_spec {s t : Array Nat} {g r : Nat} {cd : Call}
    (e : StageB.Final.checks s t cd = .ok (g, r)) :
    g = lchk s t (zchk s t cd 4) 10 ∧ r = (rx s t cd (rz s t cd 4) 14).2 := by
  unfold StageB.Final.checks at e
  obtain ⟨x, hx, e1⟩ := run_bind_ok e
  obtain ⟨y, hy, e2⟩ := run_bind_ok e1
  obtain ⟨z, hz, e3⟩ := run_bind_ok e2
  obtain ⟨w, hw, e4⟩ := run_bind_ok e3
  have ef := run_pure_ok e4
  clear e e1 e2 e3 e4
  have L1 := forIn_inv0 (fun i q => q = zchk s t cd i) rfl ?s1 hx
  case s1 =>
    intro k q r hk hq hr
    subst hq
    obtain ⟨f, hf, hr⟩ := run_bind_ok hr
    have hf := run_lift_ok (d := 0) hf
    have hr := run_pure_ok hr
    subst hr hf
    refine ⟨_, rfl, ?_⟩
    rw [read_eq, read_eq, show StageB.P.z1 k = 108 + k from wadd_small (by omega),
      show StageB.P.y1v k = 100 + k from wadd_small (by omega)]
    rfl
  have L2 := forIn_inv0 (fun j q => q = lchk s t (zchk s t cd 4) j) L1 ?s2 hy
  case s2 =>
    intro j q r hj hq hr
    subst hq
    have hr := run_pure_ok hr
    subst hr
    refine ⟨_, rfl, ?_⟩
    rw [read_eq, read_eq, read_eq, show StageB.E.vals j = 288 + j from wadd_small (by omega),
      show StageB.P.val1 j = 136 + j from wadd_small (by omega)]
    rfl
  have L3 := forIn_inv0 (fun k q => q = rz s t cd k) (by rfl) ?s3 hz
  case s3 =>
    intro k q r hk hq hr
    subst hq
    obtain ⟨f, hf, hr⟩ := run_bind_ok hr
    have hf := run_lift_ok (d := 0) hf
    obtain ⟨e0, he, hr⟩ := run_bind_ok hr
    have he := run_lift_ok (d := 0) he
    have hr := run_pure_ok hr
    subst hr hf he
    refine ⟨_, rfl, ?_⟩
    rw [read_eq, show StageB.P.z0 k = 104 + k from wadd_small (by omega)]
    rfl
  have L4 := forIn_inv0 (fun k q => q = rx s t cd (rz s t cd 4) k) L3 ?s4 hw
  case s4 =>
    intro k q r hk hq hr
    subst hq
    obtain ⟨e0, he, hr⟩ := run_bind_ok hr
    have he := run_lift_ok (d := 0) he
    have hr := run_pure_ok hr
    subst hr he
    refine ⟨_, rfl, ?_⟩
    rw [read_eq, read_eq, show StageB.P.xs0 k = 112 + k from wadd_small (by omega),
      show StageB.E.vals (wadd 10 k) = 298 + k by
        rw [wadd_small (a := 10) (b := k) (by omega)]
        show wadd 288 (10 + k) = 298 + k
        rw [wadd_small (a := 288) (b := 10 + k) (by omega)]; omega]
    rfl
  injection ef with ef1 ef2
  subst L2 L4
  exact ⟨ef1.symm, ef2.symm⟩

theorem wand_one {a b : Nat} (h : wand a b = 1) : a % 2 = 1 ∧ b % 2 = 1 := by
  have h1 := congrArg (fun x => x.testBit 0) h
  simp only [wand, Nat.testBit_zero] at h1
  simpa using h1

theorem wand_odd {a b : Nat} (h : wand a b % 2 = 1) : a % 2 = 1 ∧ b % 2 = 1 := by
  have h' : (a &&& b) % 2 = 1 := h
  have h1 : (a &&& b).testBit 0 = true := by rw [Nat.testBit_zero, h']; rfl
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_zero, Nat.testBit_zero] at h1
  simpa using h1

theorem weq_odd {x y : Nat} (h : weq x y % 2 = 1) : x = y := by
  unfold weq at h; split at h
  · assumption
  · cases h

theorem zchk_odd (s t : Array Nat) (cd : Call) :
    ∀ n, zchk s t cd n % 2 = 1 → ∀ k, k < n → at3v s t[108 + k]! cd = StageB.times1 t[100 + k]! 1
  | 0, _, k, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, h, k, hk => by
    obtain ⟨h1, h2⟩ := wand_odd h
    by_cases e : k = n
    · subst e; exact weq_odd h2
    · exact zchk_odd s t cd n h1 k (by omega)

theorem lchk_odd (s t : Array Nat) (g0 : Nat) :
    ∀ n, lchk s t g0 n % 2 = 1 → g0 % 2 = 1 ∧
      ∀ j, j < n → j < t[99]! → s[288 + j]! = StageB.times1 t[136 + j]! 1
  | 0, h => ⟨h, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | n + 1, h => by
    obtain ⟨h1, h2⟩ := wand_odd h
    obtain ⟨g1, g2⟩ := lchk_odd s t g0 n h1
    refine ⟨g1, fun j hj hn => ?_⟩
    by_cases e : j = n
    · subst e
      have w : wsub 1 (wlt j t[99]!) = 0 := by
        unfold wlt; rw [if_t hn]; unfold wsub; decide
      rw [w] at h2
      exact weq_odd (by simpa [wor, Nat.or_zero] using h2)
    · exact g2 j (by omega) hn

/-- **A set flag** says that the final polynomial meets the folded
round-one answers at the four points `z1` (through `at3`), and that its
values at the round-one draws, below the count, are the folded round-one
leaves. -/
theorem checks_good {s t : Array Nat} {g r : Nat} {cd : Call}
    (e : StageB.Final.checks s t cd = .ok (g, r)) (hg : g = 1) :
    (∀ k, k < 4 → at3v s t[108 + k]! cd = StageB.times1 t[100 + k]! 1) ∧
      (∀ j, j < 10 → j < t[99]! → s[288 + j]! = StageB.times1 t[136 + j]! 1) := by
  obtain ⟨g1, -⟩ := checks_spec e
  subst hg
  obtain ⟨h0, hl⟩ := lchk_odd s t _ 10 (by rw [← g1])
  exact ⟨zchk_odd s t cd 4 h0, hl⟩

theorem run_one {body : Nat → Array Nat → StdDo.Action (ForInStep (Array Nat))}
    {f : Array Nat → Except (List Nat) (Array Nat)} {s x : Array Nat} {cd : Call}
    (step : ∀ i st r, StdDo.run (body i st) cd = .ok r → ∃ y, f st = .ok y ∧ r = .yield y)
    (h : StdDo.run (forIn [:1] s body) cd = .ok x) : f s = .ok x := by
  have L := forIn_inv0 (fun i st => (i = 0 ∧ st = s) ∨ (i = 1 ∧ f s = .ok st)) (Or.inl ⟨rfl, rfl⟩) ?st h
  case st =>
    intro i st r hi hs hr
    obtain ⟨y, hy, hr⟩ := step i st r hr
    subst hr
    refine ⟨_, rfl, Or.inr ⟨by omega, ?_⟩⟩
    rcases hs with ⟨_, rfl⟩ | ⟨h1, _⟩
    · exact hy
    · omega
  rcases L with ⟨h1, _⟩ | ⟨_, h2⟩
  · cases h1
  · exact h2

/-- **`final`** is `fields`, `evaluate` and `checks` in turn; the flag and
the terms land in `ok` and `rest`. -/
theorem final_spec {s t s' : Array Nat} {cd : Call} (e : StageB.Final.final s t cd = .ok s') :
    ∃ s1 s2 g r, StageB.Final.fields s t cd = .ok s1 ∧ StageB.Final.evaluate s1 0 cd = .ok s2 ∧
      StageB.Final.checks s2 t cd = .ok (g, r) ∧ s' = (s2.set! 312 g).set! 313 r := by
  unfold StageB.Final.final at e
  obtain ⟨x, hx, e1⟩ := run_bind_ok e
  obtain ⟨y, hy, e2⟩ := run_bind_ok e1
  obtain ⟨z, hz, e3⟩ := run_bind_ok e2
  obtain ⟨g, r⟩ := z
  have ef := run_pure_ok e3
  have hz : StageB.Final.checks y t cd = .ok (g, r) := hz
  have step : ∀ (g : Array Nat → Pure (Array Nat)) (_i : Nat) (st : Array Nat) (r : ForInStep (Array Nat)),
      StdDo.run (do let y ← (monadLift (g st) : StdDo.Action (Array Nat)); pure (ForInStep.yield y)) cd = .ok r →
        ∃ y, g st cd = .ok y ∧ r = .yield y := fun g _ st r hr => by
    obtain ⟨y, hy, hr⟩ := run_bind_ok hr
    exact ⟨y, hy, (run_pure_ok hr).symm⟩
  exact ⟨x, y, g, r, run_one (f := fun st => StageB.Final.fields st t cd)
    (fun i st r hr => step (fun st => StageB.Final.fields st t) i st r hr) hx,
    run_one (f := fun st => StageB.Final.evaluate st 0 cd)
    (fun i st r hr => step (fun st => StageB.Final.evaluate st 0) i st r hr) hy, hz, ef.symm⟩

/-- **`finalStage`** runs `final` on a zero array and stores its flag and
terms in `P.ok` and `P.rest`. -/
theorem finalStage_spec {t t' : Array Nat} {cd : Call} (e : StageB.finalStage t cd = .ok t') :
    ∃ r, StageB.Final.final (Array.replicate 314 0) t cd = .ok r ∧
      t' = (t.set! 96 r[312]!).set! 97 r[313]! := by
  unfold StageB.finalStage at e
  cases h : StageB.Final.final (Array.replicate StageB.E.size 0) t cd with
  | error err => rw [h] at e; cases e
  | ok r =>
    rw [h] at e
    injection e with e
    exact ⟨r, h, e.symm⟩

/-- Eight consecutive writes, read back. -/
theorem get_set8 (s : Array Nat) (b a0 a1 a2 a3 a4 a5 a6 a7 : Nat) (hb : b + 8 ≤ s.size) :
    let u := (((((((s.set! b a0).set! (b + 1) a1).set! (b + 2) a2).set! (b + 3) a3).set! (b + 4) a4).set!
      (b + 5) a5).set! (b + 6) a6).set! (b + 7) a7
    u.size = s.size ∧ u[b]! = a0 ∧ u[b + 1]! = a1 ∧ u[b + 2]! = a2 ∧ u[b + 3]! = a3 ∧ u[b + 4]! = a4 ∧
      u[b + 5]! = a5 ∧ u[b + 6]! = a6 ∧ u[b + 7]! = a7 ∧ ∀ k, (k < b ∨ b + 8 ≤ k) → u[k]! = s[k]! := by
  intro u
  have sz : u.size = s.size := by simp only [u, Exec.size_set]
  refine ⟨sz, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun k hk => ?_⟩ <;>
    simp (disch := ((try simp only [Exec.size_set]); omega)) only [u, get_set_ne, get_set_eq]

/-- The two pack words of a coefficient. -/
def pk0 (v : Nat) : Nat := StageB.lane0 (wshr 160 v) (wand (wshr 80 v) StageB.lane)
def pk1 (v : Nat) : Nat := StageB.lane2 (wand v StageB.lane) (wand (wshr 80 v) StageB.lane)

/-- The 32nd power of a base point, by squarings mod `p`. -/
def x32 (x : Nat) : Nat :=
  let x2 := Surface.mulmod x x StageB.p
  let x4 := Surface.mulmod x2 x2 StageB.p
  let x8 := Surface.mulmod x4 x4 StageB.p
  let x16 := Surface.mulmod x8 x8 StageB.p
  Surface.mulmod x16 x16 StageB.p

theorem and255 {i : Nat} (hi : i < 32) : wand (8 * i) 255 = 8 * i := by
  have : ∀ j, j < 32 → wand (8 * j) 255 = 8 * j := by decide
  exact this i hi

/-- **`fields`.** Coefficient `q` of the final polynomial goes to the pack
words `2q` and `2q + 1`; the round-one points are copied and the round-zero
points raised to the 32nd power. -/
theorem fields_spec {s t s' : Array Nat} {cd : Call} (hs : s.size = 314)
    (e : StageB.Final.fields s t cd = .ok s') :
    s'.size = 314 ∧
      (∀ q, q < 128 → s'[2 * q]! = pk0 t[146 + q]! ∧ s'[2 * q + 1]! = pk1 t[146 + q]!) ∧
      (∀ j, j < 10 → s'[264 + j]! = t[126 + j]!) ∧
      (∀ j, j < 14 → s'[274 + j]! = x32 t[112 + j]!) ∧
      ∀ k, ((256 ≤ k ∧ k < 264) ∨ 288 ≤ k) → s'[k]! = s[k]! := by
  unfold StageB.Final.fields at e
  obtain ⟨x, hx, e1⟩ := run_bind_ok e
  obtain ⟨y, hy, e2⟩ := run_bind_ok e1
  obtain ⟨z, hz, e3⟩ := run_bind_ok e2
  have ef := run_pure_ok e3
  clear e e1 e2 e3
  subst ef
  have L := forIn_inv0 (fun i st => st.size = 314 ∧
      (∀ q, q < 4 * i → st[2 * q]! = pk0 t[146 + q]! ∧ st[2 * q + 1]! = pk1 t[146 + q]!) ∧
      ∀ k, 8 * i ≤ k → st[k]! = s[k]!)
    ⟨hs, fun _ h => absurd h (by omega), fun _ _ => rfl⟩ ?s1 hx
  case s1 =>
    intro i st r hi ⟨g1, g2, g3⟩ hr
    have hr := run_pure_ok hr
    subst hr
    refine ⟨_, rfl, ?_⟩
    have k4 : wmul 4 i = 4 * i := by unfold wmul; exact Nat.mod_eq_of_lt (by omega)
    have k8 : wmul 8 i = 8 * i := by unfold wmul; exact Nat.mod_eq_of_lt (by omega)
    have rp : ∀ r, r < 4 → wadd (StageB.P.poly r) (4 * i) = 146 + (4 * i + r) := fun r hr => by
      show wadd (wadd 146 r) (4 * i) = _
      rw [wadd_small (a := 146) (by omega), wadd_small (by omega)]; omega
    have wp : ∀ r, r < 8 → wadd (StageB.E.pack r) (8 * i) = 8 * i + r := fun r hr => by
      show wadd (wadd 0 r) (8 * i) = _
      rw [wadd_small (a := 0) (by omega), wadd_small (by omega)]; omega
    try dsimp only
    rw [k4, k8, Refine.Raw.and124 (by omega), and255 (by omega), rp 0 (by omega), rp 1 (by omega),
      rp 2 (by omega), rp 3 (by omega), wp 0 (by omega), wp 1 (by omega), wp 2 (by omega), wp 3 (by omega),
      wp 4 (by omega), wp 5 (by omega), wp 6 (by omega), wp 7 (by omega), read_eq, read_eq, read_eq, read_eq]
    simp only [Nat.add_zero]
    have f0 : ∀ v, StageB.lane0 (wshr 160 v) (wand (wshr 80 v) StageB.lane) = pk0 v := fun _ => rfl
    have f1 : ∀ v, StageB.lane2 (wand v StageB.lane) (wand (wshr 80 v) StageB.lane) = pk1 v := fun _ => rfl
    simp only [f0, f1]
    obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9⟩ := get_set8 st (8 * i) (pk0 t[146 + 4 * i]!)
      (pk1 t[146 + 4 * i]!) (pk0 t[146 + (4 * i + 1)]!) (pk1 t[146 + (4 * i + 1)]!)
      (pk0 t[146 + (4 * i + 2)]!) (pk1 t[146 + (4 * i + 2)]!) (pk0 t[146 + (4 * i + 3)]!)
      (pk1 t[146 + (4 * i + 3)]!) (by omega)
    refine ⟨by rw [← g1]; exact u0, fun q hq => ?_, fun k hk => by rw [u9 k (by omega)]; exact g3 k (by omega)⟩
    by_cases e : q < 4 * i
    · rw [u9 _ (by omega), u9 _ (by omega)]; exact g2 q e
    · rcases (show q = 4 * i ∨ q = 4 * i + 1 ∨ q = 4 * i + 2 ∨ q = 4 * i + 3 by omega) with h | h | h | h <;>
        subst h
      · exact ⟨by rw [show 2 * (4 * i) = 8 * i by omega]; exact u1, by rw [show 2 * (4 * i) + 1 = 8 * i + 1 by omega]; exact u2⟩
      · exact ⟨by rw [show 2 * (4 * i + 1) = 8 * i + 2 by omega]; exact u3,
          by rw [show 2 * (4 * i + 1) + 1 = 8 * i + 3 by omega]; exact u4⟩
      · exact ⟨by rw [show 2 * (4 * i + 2) = 8 * i + 4 by omega]; exact u5,
          by rw [show 2 * (4 * i + 2) + 1 = 8 * i + 5 by omega]; exact u6⟩
      · exact ⟨by rw [show 2 * (4 * i + 3) = 8 * i + 6 by omega]; exact u7,
          by rw [show 2 * (4 * i + 3) + 1 = 8 * i + 7 by omega]; exact u8⟩
  obtain ⟨a1, a2, a3⟩ := L
  obtain ⟨b1, b2, b3⟩ := loop_fill (by decide) (by omega) hy
  have L3 := forIn_inv0 (fun j st => st.size = 314 ∧ (∀ j', j' < j → st[274 + j']! = x32 t[112 + j']!) ∧
      ∀ k, (k < 274 ∨ 274 + j ≤ k) → st[k]! = y[k]!)
    ⟨by rw [b1]; exact a1, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩ ?s3 hz
  case s3 =>
    intro j st r hj ⟨g1, g2, g3⟩ hr
    have hr := run_pure_ok hr
    subst hr
    refine ⟨_, rfl, ?_⟩
    have q : StageB.E.ats (wadd 10 j) = 274 + j := by
      rw [wadd_small (a := 10) (b := j) (by omega)]
      show wadd 264 (10 + j) = _
      rw [wadd_small (a := 264) (b := 10 + j) (by omega)]; omega
    try dsimp only
    rw [q, read_eq, show StageB.P.xs0 j = 112 + j from wadd_small (by omega)]
    refine ⟨by rw [Exec.size_set]; exact g1, fun j' hj' => ?_, fun k hk => ?_⟩
    · by_cases e : j' = j
      · subst e; rw [get_set_eq _ _ _ (by omega)]; rfl
      · rw [get_set_ne _ _ _ _ (by omega)]; exact g2 j' (by omega)
    · rw [get_set_ne _ _ _ _ (by omega)]; exact g3 k (by omega)
  obtain ⟨c1, c2, c3⟩ := L3
  refine ⟨c1, fun q hq => ?_, fun j hj => ?_, c2, fun k hk => ?_⟩
  · rw [c3 _ (by omega), c3 _ (by omega), b3 _ (by omega), b3 _ (by omega)]; exact a2 q (by omega)
  · rw [c3 _ (by omega), b2 j hj, read_eq, show StageB.P.xs1 j = 126 + j from wadd_small (by omega)]
  · rw [c3 _ (by omega), b3 _ (by omega)]; exact a3 k (by omega)

theorem pack_lt {n : Nat} (h : n < 264) : StageB.E.pack n = n := by
  show wadd 0 n = n; rw [wadd_small (a := 0) (b := n) (by omega)]; omega

/-- `group` reads only the pack region. -/
theorem group_congr {t t' : Array Nat} {i a b c : Nat} {cd : Call} (hi : i ≤ 240)
    (h : ∀ k, k < 264 → t[k]! = t'[k]!) :
    StageB.Final.group t i a b c cd = StageB.Final.group t' i a b c cd := by
  have w0 : wsub 254 i = 254 - i := by unfold wsub; omega
  have w : ∀ m, m ≤ 14 → wsub (254 - i) m = 254 - i - m := fun m hm => by unfold wsub; omega
  have w1 : ∀ m, m ≤ 14 → wadd (254 - i - m) 1 = 254 - i - m + 1 := fun m hm => wadd_small (by omega)
  have w10 : wadd (254 - i) 1 = 254 - i + 1 := wadd_small (by omega)
  unfold StageB.Final.group
  simp only [read_eq, w0, w10, w 2 (by omega), w 4 (by omega), w 6 (by omega), w 8 (by omega), w 10 (by omega),
    w 12 (by omega), w 14 (by omega), w1 0 (by omega), w1 2 (by omega), w1 4 (by omega), w1 6 (by omega),
    w1 8 (by omega), w1 10 (by omega), w1 12 (by omega), w1 14 (by omega), Nat.sub_zero]
  simp (disch := omega) only [pack_lt, h]

/-- `block` reads only the pack region. -/
theorem block_congr {t t' : Array Nat} {i a b c : Nat} {cd : Call} (hi : i ≤ 192)
    (h : ∀ k, k < 264 → t[k]! = t'[k]!) :
    StageB.Final.block t i a b c cd = StageB.Final.block t' i a b c cd := by
  have hg : ∀ j, j ≤ 240 → ∀ a b c, StageB.Final.group t j a b c = StageB.Final.group t' j a b c :=
    fun j hj a b c => funext fun cd => group_congr hj h
  unfold StageB.Final.block
  simp (disch := first | omega | (simp only [Tarn.wadd]; omega)) only [hg]

/-- The array with the powers `x .. x^8` in words `256 .. 263`. -/
def powT (t : Array Nat) (x : Nat) : Array Nat :=
  let x2 := Surface.mulmod x x StageB.p
  let x3 := Surface.mulmod x2 x StageB.p
  let x4 := Surface.mulmod x2 x2 StageB.p
  (((((((t.set! 256 x).set! 257 x2).set! 258 x3).set! 259 x4).set! 260 (Surface.mulmod x4 x StageB.p)).set!
    261 (Surface.mulmod x4 x2 StageB.p)).set! 262 (Surface.mulmod x4 x3 StageB.p)).set! 263
    (Surface.mulmod x4 x4 StageB.p)

theorem powT_size (t : Array Nat) (x : Nat) : (powT t x).size = t.size := by
  simp only [powT, Exec.size_set]

theorem powT_congr {t t' : Array Nat} {x : Nat} (hs : t.size = t'.size) (h264 : 264 ≤ t.size)
    (h : ∀ k, k < 256 → t[k]! = t'[k]!) : ∀ k, k < 264 → (powT t x)[k]! = (powT t' x)[k]! := by
  intro k hk
  by_cases e : k < 256
  · simp (disch := omega) only [powT, get_set_ne]; exact h k e
  · rcases (show k = 256 ∨ k = 257 ∨ k = 258 ∨ k = 259 ∨ k = 260 ∨ k = 261 ∨ k = 262 ∨ k = 263 by omega)
      with h' | h' | h' | h' | h' | h' | h' | h' <;> subst h' <;>
      simp (disch := ((try simp only [Exec.size_set]); omega)) only [powT, get_set_ne, get_set_eq]

theorem powT_frame {t : Array Nat} {x k : Nat} (hk : k < 256 ∨ 264 ≤ k) : (powT t x)[k]! = t[k]! := by
  simp (disch := omega) only [powT, get_set_ne]

theorem pv_of {α : Type} {f : Except (List Nat) α} {a d : α} (h : f = .ok a) : pv f d = a := by
  unfold pv; rw [h]

/-- The value word of the packed polynomial at `x`: four blocks of four
groups of eight coefficients over the powers of `x`. -/
def evW (t : Array Nat) (x : Nat) (cd : Call) : Nat :=
  let tp := powT t x
  let q0 := pv (StageB.Final.block0 tp cd) (0, 0, 0)
  let q1 := pv (StageB.Final.block1 tp q0.1 q0.2.1 q0.2.2 cd) (0, 0, 0)
  let q2 := pv (StageB.Final.block2 tp q1.1 q1.2.1 q1.2.2 cd) (0, 0, 0)
  let q3 := pv (StageB.Final.block3 tp q2.1 q2.2.1 q2.2.2 cd) (0, 0, 0)
  wor (wor (wshl 160 q3.1) (wshl 80 q3.2.1)) q3.2.2

/-- **`evaluate`.** The value word at point `j` is `evW` of the pack region
at `ats j`; the pack region and the points are kept. -/
theorem evaluate_spec {s s' : Array Nat} {cd : Call} (hs : s.size = 314)
    (e : StageB.Final.evaluate s 0 cd = .ok s') :
    s'.size = 314 ∧ (∀ j, j < 24 → s'[288 + j]! = evW s s[264 + j]! cd) ∧
      ∀ k, (k < 256 ∨ (264 ≤ k ∧ k < 288) ∨ 312 ≤ k) → s'[k]! = s[k]! := by
  unfold StageB.Final.evaluate at e
  obtain ⟨x, hx, e1⟩ := run_bind_ok e
  have ef := run_pure_ok e1
  clear e e1
  subst ef
  have L := forIn_inv0 (fun j st => st.size = 314 ∧ (∀ j', j' < j → st[288 + j']! = evW s s[264 + j']! cd) ∧
      ∀ k, (k < 256 ∨ (264 ≤ k ∧ k < 288) ∨ 288 + j ≤ k) → st[k]! = s[k]!)
    ⟨hs, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩ ?st hx
  case st =>
    intro j st r hj ⟨g1, g2, g3⟩ hr
    simp only [show StageB.E.ats j = 264 + j from wadd_small (by omega),
      show StageB.E.vals j = 288 + j from wadd_small (by omega)] at hr
    have hc : ∀ k, k < 264 → (powT st s[264 + j]!)[k]! = (powT s s[264 + j]!)[k]! :=
      powT_congr (by rw [g1, hs]) (by omega) (fun k hk => g3 k (by omega))
    obtain ⟨q0, h0, hr⟩ := run_bind_ok hr
    obtain ⟨a0, b0, c0⟩ := q0
    have h0 : StageB.Final.block0 (powT st st[264 + j]!) cd = .ok (a0, b0, c0) := h0
    obtain ⟨q1, h1, hr⟩ := run_bind_ok hr
    obtain ⟨a1, b1, c1⟩ := q1
    have h1 : StageB.Final.block1 (powT st st[264 + j]!) a0 b0 c0 cd = .ok (a1, b1, c1) := h1
    obtain ⟨q2, h2, hr⟩ := run_bind_ok hr
    obtain ⟨a2, b2, c2⟩ := q2
    have h2 : StageB.Final.block2 (powT st st[264 + j]!) a1 b1 c1 cd = .ok (a2, b2, c2) := h2
    obtain ⟨q3, h3, hr⟩ := run_bind_ok hr
    obtain ⟨a3, b3, c3⟩ := q3
    have h3 : StageB.Final.block3 (powT st st[264 + j]!) a2 b2 c2 cd = .ok (a3, b3, c3) := h3
    have hr := run_pure_ok hr
    subst hr
    refine ⟨_, rfl, ?_⟩
    rw [g3 (264 + j) (by omega)] at h0 h1 h2 h3
    have hv : evW s s[264 + j]! cd = wor (wor (wshl 160 a3) (wshl 80 b3)) c3 := by
      unfold StageB.Final.block0 at h0
      unfold StageB.Final.block1 at h1
      unfold StageB.Final.block2 at h2
      unfold StageB.Final.block3 at h3
      rw [block_congr (by omega) hc] at h0 h1 h2 h3
      unfold evW StageB.Final.block0 StageB.Final.block1 StageB.Final.block2 StageB.Final.block3
      simp only [pv_of h0, pv_of h1, pv_of h2, pv_of h3]
    have sz : (powT st s[264 + j]!).size = 314 := by rw [powT_size]; exact g1
    show ((powT st st[264 + j]!).set! (288 + j) (wor (wor (wshl 160 a3) (wshl 80 b3)) c3)).size = 314 ∧
      (∀ j', j' < j + 1 → ((powT st st[264 + j]!).set! (288 + j) (wor (wor (wshl 160 a3) (wshl 80 b3)) c3))[288 + j']! =
        evW s s[264 + j']! cd) ∧
      ∀ k, (k < 256 ∨ (264 ≤ k ∧ k < 288) ∨ 288 + (j + 1) ≤ k) →
        ((powT st st[264 + j]!).set! (288 + j) (wor (wor (wshl 160 a3) (wshl 80 b3)) c3))[k]! = s[k]!
    rw [g3 (264 + j) (by omega)]
    refine ⟨by rw [Exec.size_set]; exact sz, fun j' hj' => ?_, fun k hk => ?_⟩
    · by_cases e : j' = j
      · subst e; rw [get_set_eq _ _ _ (by omega), hv]
      · rw [get_set_ne _ _ _ _ (by omega), powT_frame (by omega)]; exact g2 j' (by omega)
    · rw [get_set_ne _ _ _ _ (by omega), powT_frame (by omega)]; exact g3 k (by omega)
  exact L

/-- **The leaf-value half, end to end.** When `finalStage` sets `P.ok`,
the pack words are those of the 128 coefficients, and the packed
polynomial's value word at each round-one point below the count is the
folded round-one leaf there. -/
theorem finalStage_leaves {t t' : Array Nat} {cd : Call} (ht : t.size = 274)
    (e : StageB.finalStage t cd = .ok t') (hok : t'[96]! = 1) :
    ∃ s1 : Array Nat, s1.size = 314 ∧
      (∀ q, q < 128 → s1[2 * q]! = pk0 t[146 + q]! ∧ s1[2 * q + 1]! = pk1 t[146 + q]!) ∧
      ∀ j, j < 10 → j < t[99]! → evW s1 t[126 + j]! cd = StageB.times1 t[136 + j]! 1 := by
  obtain ⟨r, hr, rfl⟩ := finalStage_spec e
  obtain ⟨s1, s2, g, rr, h1, h2, h3, rfl⟩ := final_spec hr
  obtain ⟨f1, f2, f3, -, -⟩ := fields_spec (by simp) h1
  obtain ⟨v1, v2, -⟩ := evaluate_spec f1 h2
  have hg : g = 1 := by
    rw [get_set_ne _ _ _ _ (by decide), get_set_eq _ _ _ (by omega), get_set_ne _ _ _ _ (by decide),
      get_set_eq _ _ _ (by omega)] at hok
    exact hok
  obtain ⟨-, hl⟩ := checks_good h3 hg
  refine ⟨s1, f1, f2, fun j hj hn => ?_⟩
  rw [← hl j hj hn, v2 j (by omega), f3 j hj]

end Refine.Raw
