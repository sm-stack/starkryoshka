import Refine.Exec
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

end Refine.Raw
