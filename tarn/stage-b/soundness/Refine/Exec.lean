import Tarn.Surface.StdDo
import Tarn.Proof.WordBounds
import Protocol

/-!
# Running `tarn_do` stages (Phase B7b)

`tarn_do` bodies elaborate into the `StdDo.Action` monad: `pure` is
`Core.ret`, `bind` is `Core.seq`, a `for` over `[:n]` is `Core.forLoop`,
which is `Tarn.loopExc` on the countdown `n - min r n`. These lemmas apply
each construct to a call, so a stage becomes a term of `Except`, and give
invariants for `loopExc` without and with `break`.
-/

namespace Refine.Exec

open Tarn Tarn.Surface

variable {α β σ : Type}

theorem ret_run (a : α) (cd : Call) : (Core.ret (m := Pure) a) cd = .ok a := by
  unfold Core.ret; rfl

theorem seq_run (x : Pure α) (k : α → Pure β) (cd : Call) :
    (Core.seq (m := Pure) x k) cd = (x cd).bind (fun a => k a cd) := by
  unfold Core.seq; rfl

theorem fail_run (e : List Nat) (cd : Call) : (Core.fail (m := Pure) e : Pure α) cd = .error e := by
  unfold Core.fail; rfl

theorem forLoop_run (n : Nat) (init : σ) (step : Nat → σ → Pure (Core.LoopStep σ)) (cd : Call) :
    (Core.forLoop (m := Pure) n init step) cd =
      Tarn.loopExc (fun r s => (step (n - min r n) s cd).bind fun
        | .cont t => .ok (.yield t)
        | .brk t => .ok (.done t)) n init := by
  unfold Core.forLoop
  show Tarn.loopExc _ n init = _
  congr 1
  funext r s
  show Except.bind _ _ = _
  congr 1
  funext x
  cases x <;> rfl

theorem finish_run (x : Pure (ForInStep σ)) (cd : Call) :
    (StdDo.finish id x) cd = (x cd).bind fun t => .ok (match t with
      | .done s => .brk s
      | .yield s => .cont s) := by
  unfold StdDo.finish; rw [seq_run]
  congr 1
  funext t
  cases t <;> exact ret_run _ cd

theorem keccakPacked_run (parts : List (Nat × Nat × Nat)) (cd : Call) :
    Pure.keccakPacked parts cd = .ok (keccakOf cd parts) := rfl

theorem keccakOf_lt (cd : Call) (parts : List (Nat × Nat × Nat)) : keccakOf cd parts < 2 ^ 256 :=
  Nat.mod_lt _ (by decide)

theorem word_lt (cd : Call) (o : Nat) : cd o < 2 ^ 256 := Tarn.Call.word_lt cd o

/-- `loadWord` under `withCall` reads the call. -/
theorem loadWord_eq (cd : Call) (o : Nat) : @Tarn.Surface.loadWord ⟨cd⟩ o = cd o := rfl

/-! ### The `Action` monad, applied to a call

Stated on `StdDo.run` so every rewritten term stays typed in `Action`. -/

theorem run_bind (x : StdDo.Action α) (k : α → StdDo.Action β) (cd : Call) :
    StdDo.run (x >>= k) cd = (StdDo.run x cd).bind (fun a => StdDo.run (k a) cd) :=
  seq_run x k cd

theorem run_pure (a : α) (cd : Call) : StdDo.run (pure a : StdDo.Action α) cd = .ok a :=
  ret_run a cd

theorem run_throw (e : List Nat) (cd : Call) :
    StdDo.run (throw e : StdDo.Action α) cd = .error e :=
  fail_run e cd

theorem run_lift (x : Pure α) (cd : Call) :
    StdDo.run (monadLift x : StdDo.Action α) cd = x cd := rfl

theorem run_ite (p : Prop) [Decidable p] (x y : StdDo.Action α) (cd : Call) :
    StdDo.run (if p then x else y) cd = if p then StdDo.run x cd else StdDo.run y cd := by
  split <;> rfl

theorem run_run (x : StdDo.Action α) (cd : Call) : StdDo.run (StdDo.run x) cd = StdDo.run x cd := rfl

theorem bind_ok_step (x : Except ε (ForInStep σ)) :
    (x.bind fun t => Except.ok (match t with
        | .done s => Core.LoopStep.brk s
        | .yield s => Core.LoopStep.cont s)).bind (fun
        | .cont t => Except.ok (ForInStep.yield t)
        | .brk t => Except.ok (ForInStep.done t)) = x := by
  cases x with
  | error e => rfl
  | ok t => cases t <;> rfl

/-- A `for` over a range is `loopExc` on its body, at the turn's index. -/
theorem run_forIn (r : Std.Legacy.Range) (init : σ) (f : Nat → σ → StdDo.Action (ForInStep σ))
    (cd : Call) :
    StdDo.run (forIn r init f) cd = Tarn.loopExc (fun i s =>
      StdDo.run (f (r.start + (r.size - min i r.size) * r.step) s) cd) r.size init := by
  show (Core.forLoop (m := Pure) r.size init fun i s =>
    StdDo.finish id (StdDo.run (f (r.start + i * r.step) s))) cd = _
  rw [forLoop_run]
  congr 1
  funext i s
  rw [finish_run, bind_ok_step]

/-! ### Loop invariants -/

/-- A loop whose turns never break: an invariant indexed by the turns done. -/
theorem loopExc_inv {ε : Type} (n : Nat) (f : Nat → σ → Except ε (ForInStep σ)) (I : Nat → σ → Prop)
    (step : ∀ i s, i < n → I i s → ∀ r, f (n - i) s = r →
      (∀ t, r ≠ .ok (.done t)) ∧ ∀ t, r = .ok (.yield t) → I (i + 1) t) :
    ∀ k s, k ≤ n → I (n - k) s → ∀ t, Tarn.loopExc f k s = .ok t → I n t
  | 0, s, _, h, t, e => by simp only [Tarn.loopExc, Except.ok.injEq] at e; subst e; simpa using h
  | k + 1, s, hk, h, t, e => by
    have hi : n - (k + 1) < n := by omega
    obtain ⟨nd, yd⟩ := step (n - (k + 1)) s hi h _ rfl
    have hnk : n - (n - (k + 1)) = k + 1 := by omega
    rw [hnk] at nd yd
    simp only [Tarn.loopExc] at e
    split at e
    · exact absurd e (by simp)
    · rename_i s' hs; exact absurd hs (nd s')
    · rename_i s' hs
      have := yd s' hs
      exact loopExc_inv n f I step k s' (by omega) (by rwa [show n - k = n - (k + 1) + 1 by omega]) t e

/-- A loop that may break: an invariant of the state alone. -/
theorem loopExc_inv' {ε : Type} (f : Nat → σ → Except ε (ForInStep σ)) (I : σ → Prop)
    (hy : ∀ i s t, I s → f i s = .ok (.yield t) → I t)
    (hd : ∀ i s t, I s → f i s = .ok (.done t) → I t) :
    ∀ k s t, I s → Tarn.loopExc f k s = .ok t → I t
  | 0, s, t, h, e => by simp only [Tarn.loopExc, Except.ok.injEq] at e; exact e ▸ h
  | k + 1, s, t, h, e => by
    simp only [Tarn.loopExc] at e
    split at e
    · exact absurd e (by simp)
    · rename_i s' hs; simp only [Except.ok.injEq] at e; exact e ▸ hd _ _ _ h hs
    · rename_i s' hs; exact loopExc_inv' f I hy hd k s' t (hy _ _ _ h hs) e

theorem bind_eq_ok {ε : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    x.bind f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => simp [Except.bind]
  | ok a => simp [Except.bind]

theorem wadd_small {a b : Nat} (h : a + b < 2 ^ 200) : Tarn.wadd a b = a + b := by
  unfold Tarn.wadd; exact Nat.mod_eq_of_lt (by omega)

/-! ### Arrays read and written by index -/

theorem read_eq (s : Array Nat) (i : Nat) : StdDo.uncheckedRead s i = s[i]! := rfl

theorem size_set (s : Array Nat) (i v : Nat) : (s.set! i v).size = s.size := by
  rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]

theorem get_set (s : Array Nat) (i v j : Nat) :
    (s.set! i v)[j]! = if i = j ∧ i < s.size then v else s[j]! := by
  simp only [Array.set!_eq_setIfInBounds, getElem!_def, Array.getElem?_setIfInBounds]
  by_cases h : i = j
  · subst h
    by_cases hi : i < s.size <;> simp [hi]
  · simp [h]

theorem get_set_eq (s : Array Nat) (i v : Nat) (h : i < s.size) : (s.set! i v)[i]! = v := by
  rw [get_set]; simp [h]

theorem get_set_ne (s : Array Nat) (i v j : Nat) (h : i ≠ j) : (s.set! i v)[j]! = s[j]! := by
  rw [get_set]; simp [h]

end Refine.Exec

/-! ### Peeling a stage one bind at a time

These take a hypothesis `run (x >>= k) cd = .ok b` apart without simplifying
`k`, so the later loops of a stage are never unfolded together. -/

namespace Refine.Exec

open Tarn Tarn.Surface

theorem if_t {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by
  simp [h]

theorem if_f {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) : (if c then a else b) = b := by
  simp [h]

theorem run_bind_ok {α β : Type} {x : StdDo.Action α} {k : α → StdDo.Action β} {cd : Call} {b : β}
    (e : StdDo.run (x >>= k) cd = .ok b) :
    ∃ a, StdDo.run x cd = .ok a ∧ StdDo.run (k a) cd = .ok b := by
  rw [run_bind] at e; exact bind_eq_ok.1 e

theorem run_pure_ok {α : Type} {a b : α} {cd : Call}
    (e : StdDo.run (pure a : StdDo.Action α) cd = .ok b) : a = b := by
  rw [run_pure] at e; injection e

/-- The size check that opens a stage. -/
theorem run_guard_ok {β : Type} {c : Bool} {J : Unit → StdDo.Action β} {cd : Call} {b : β}
    (e : StdDo.run (if c = true then (throw [] : StdDo.Action Unit) >>= J else J ()) cd = .ok b) :
    c = false ∧ StdDo.run (J ()) cd = .ok b := by
  cases c with
  | false => exact ⟨rfl, e⟩
  | true =>
    exfalso
    obtain ⟨_, he, _⟩ := run_bind_ok e
    rw [run_throw] at he; cases he

theorem withCall_run {α : Type} (f : [CallCtx] → Pure α) (cd : Call) :
    Pure.withCall f cd = @f ⟨cd⟩ cd := rfl

theorem run_keccak_ok {parts : List (Nat × Nat × Nat)} {cd : Call} {a : Nat}
    (e : StdDo.run (monadLift (Pure.keccakPacked parts) : StdDo.Action Nat) cd = .ok a) :
    a = keccakOf cd parts := by
  injection e.symm

/-- A loop over `[a:b]` that never breaks, with an invariant indexed by turns. -/
theorem forIn_inv {σ : Type} {a b : Nat} {init t : σ} {f : Nat → σ → StdDo.Action (ForInStep σ)}
    {cd : Call} (I : Nat → σ → Prop) (h0 : I 0 init)
    (step : ∀ i s r, i < b - a → I i s → StdDo.run (f (a + i) s) cd = .ok r →
      ∃ t, r = .yield t ∧ I (i + 1) t)
    (e : StdDo.run (forIn [a:b] init f) cd = .ok t) : I (b - a) t := by
  rw [run_forIn] at e
  have hs : ([a:b] : Std.Legacy.Range).size = b - a := by
    show (b - a + 1 - 1) / 1 = b - a
    rw [Nat.add_sub_cancel, Nat.div_one]
  rw [hs] at e
  refine loopExc_inv (b - a) _ I ?_ (b - a) init (Nat.le_refl _) (by rw [Nat.sub_self]; exact h0) t e
  intro i s hi hs r hr
  have hidx : a + (b - a - min (b - a - i) (b - a)) * 1 = a + i := by
    rw [Nat.min_eq_left (Nat.sub_le _ _), Nat.mul_one]; omega
  have hr' : StdDo.run (f (a + i) s) cd = r := by
    rw [← hidx]; exact hr
  constructor
  · intro t ht
    obtain ⟨t', h1, _⟩ := step i s _ hi hs (hr'.trans ht)
    cases h1
  · intro t ht
    obtain ⟨t', h1, h2⟩ := step i s _ hi hs (hr'.trans ht)
    cases h1; exact h2

/-- `forIn_inv` from zero. -/
theorem forIn_inv0 {σ : Type} {n : Nat} {init t : σ} {f : Nat → σ → StdDo.Action (ForInStep σ)}
    {cd : Call} (I : Nat → σ → Prop) (h0 : I 0 init)
    (step : ∀ i s r, i < n → I i s → StdDo.run (f i s) cd = .ok r →
      ∃ t, r = .yield t ∧ I (i + 1) t)
    (e : StdDo.run (forIn [:n] init f) cd = .ok t) : I n t := by
  have := forIn_inv (a := 0) (b := n) I h0
    (fun i s r hi hs hr => step i s r (by omega) hs (by rw [Nat.zero_add] at hr; exact hr)) e
  rwa [Nat.sub_zero] at this

end Refine.Exec
