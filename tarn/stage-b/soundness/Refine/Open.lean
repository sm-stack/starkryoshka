import Refine.Exec
import Opening

/-!
# The opening, deep and terminal stages, raw (Phase B7b, Mathlib-free)

`challenge_ok` is an accepted challenge: a canonical draw and its `wide`
coin. `deep0_spec` chains 24 challenges, `opening_spec` seeds the query
state, `terminal_spec` absorbs the final polynomial and `load_spec` reads
its 128 coefficients.
-/

namespace Refine.Raw

open Tarn Tarn.Surface Refine.Exec

/-- **An accepted challenge is a canonical draw**, and its coin is `wide`
of it. -/
theorem challenge_ok {state label round h r : Nat} {cd : Call}
    (e : StageB.challenge state label round cd = .ok (h, r)) :
    StageB.canon h = 1 ∧ r = StageB.wide h ∧
      ∃ retry, StageB.drawHash state label round 0 retry cd = .ok h := by
  unfold StageB.challenge StdDo.run at e
  delta StdDo.Action at e
  simp only [bind, pure, StdDo.run, Pure.runIf, seq_run, ret_run, throw, throwThe, forIn,
    forLoop_run, finish_run, bind_ok_step] at e
  obtain ⟨v, hv, e⟩ := bind_eq_ok.1 e
  let I : Nat × Nat → Prop := fun s =>
    s = (0, 0) ∨ (s.2 = StageB.canon s.1 ∧
      ∃ retry, StageB.drawHash state label round 0 retry cd = .ok s.1)
  have step : ∀ i s t, I s → ((StageB.drawHash state label round 0 i cd).bind fun x =>
      if (StageB.canon x == 1) = true then Except.ok (ForInStep.done (x, StageB.canon x))
      else Except.ok (ForInStep.yield (x, StageB.canon x))) = .ok t →
      (match t with | .done t => I t | .yield t => I t) := by
    intro i s t _ e
    obtain ⟨x, hx, e⟩ := bind_eq_ok.1 e
    split at e <;> (cases e; exact Or.inr ⟨rfl, i, hx⟩)
  have hI : I v := loopExc_inv' _ I (fun i s t hs e => step _ s (.yield t) hs e)
    (fun i s t hs e => step _ s (.done t) hs e) _ _ _ (Or.inl rfl) hv
  split at e
  · obtain ⟨_, he, _⟩ := bind_eq_ok.1 e
    delta StdDo.instMonadExceptOfListNatAction Core.fail at he
    cases he
  · rename_i hne
    simp only [Except.ok.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rcases hI with hI | ⟨h2, hd⟩
    · subst hI; simp at hne
    · refine ⟨?_, rfl, hd⟩
      rw [← h2]; simpa using hne

/-- The value of a challenge. -/
def cv (h label round : Nat) (cd : Call) : Nat × Nat :=
  match StageB.challenge h label round cd with
  | .ok p => p
  | .error _ => (0, 0)

theorem cv_of {h label round : Nat} {p : Nat × Nat} {cd : Call}
    (e : StageB.challenge h label round cd = .ok p) : cv h label round cd = p := by
  unfold cv; rw [e]

/-- The label of the round-zero points. -/
abbrev labZ0 : Nat := 532099192331401776
/-- The label of their row coins. -/
abbrev labB0 : Nat := 532099192331395632

/-- The states of the 24 challenges of `deep0`. -/
def dchain (h0 : Nat) (cd : Call) : Nat → Nat
  | 0 => h0
  | t + 1 => (cv (dchain h0 cd t) (if t < 4 then labZ0 else labB0) (if t < 4 then t else t - 4) cd).1

theorem dchain_z {h0 t : Nat} {cd : Call} (h : t < 4) :
    dchain h0 cd (t + 1) = (cv (dchain h0 cd t) labZ0 t cd).1 := by
  simp only [dchain]; rw [if_t h, if_t h]

theorem dchain_b {h0 j : Nat} {cd : Call} :
    dchain h0 cd (4 + j + 1) = (cv (dchain h0 cd (4 + j)) labB0 j cd).1 := by
  simp only [dchain]; rw [if_f (by omega), if_f (by omega), Nat.add_sub_cancel_left]

theorem run_challenge_ok {h label round : Nat} {p : Nat × Nat} {cd : Call}
    (e : StdDo.run (monadLift (StageB.challenge h label round) : StdDo.Action (Nat × Nat)) cd = .ok p) :
    StageB.challenge h label round cd = .ok p := e

/-- **`deep0`, for an arbitrary `Chain.hash`.** Four point challenges and
twenty coin challenges chain from `C.h`; the state then absorbs the three
answer words at `deepAt mode`, and the flag gains their canonicity. -/
theorem deep0_spec {s s' : Array Nat} {cd : Call} (e : StageB.deep0 s cd = .ok s') :
    s.size = 402 ∧ s'.size = 402 ∧
      (∀ t, t < 4 → StageB.challenge (dchain s[99]! cd t) labZ0 t cd =
        .ok (dchain s[99]! cd (t + 1), s'[378 + t]!)) ∧
      (∀ j, j < 20 → StageB.challenge (dchain s[99]! cd (4 + j)) labB0 j cd =
        .ok (dchain s[99]! cd (4 + j + 1), s'[382 + j]!)) ∧
      s'[99]! = keccakOf cd [(StageB.absorb, 23, 9), (dchain s[99]! cd 24, 0, 32),
        (42157241283741075991974183624354312134993117280, 9, 23),
        (cd (StageB.deepAt (cd 68)), 0, 32), (cd (wadd (StageB.deepAt (cd 68)) 32), 0, 32),
        (cd (wadd (StageB.deepAt (cd 68)) 64), 0, 32)] ∧
      s'[98]! = wand s[98]! (StageB.clean (wor (wor (wor (StageB.carry (StageB.wide (cd (StageB.deepAt (cd 68)))))
        (StageB.carry (StageB.wide (cd (wadd (StageB.deepAt (cd 68)) 24)))))
        (StageB.carry (StageB.wide (cd (wadd (StageB.deepAt (cd 68)) 48)))))
        (StageB.carry (StageB.wide (cd (wadd (StageB.deepAt (cd 68)) 72)))))) ∧
      ∀ k, (k < 98 ∨ (99 < k ∧ k < 378) ∨ 402 ≤ k) → s'[k]! = s[k]! := by
  unfold StageB.deep0 at e
  rw [withCall_run] at e
  obtain ⟨hsz, e0⟩ := run_guard_ok e
  have hsz : s.size = 402 := by simpa [StageB.C.size] using hsz
  obtain ⟨x, hx, e1⟩ := run_bind_ok e0
  obtain ⟨y, hy, e2⟩ := run_bind_ok e1
  obtain ⟨z, hz, e3⟩ := run_bind_ok e2
  have hz := run_keccak_ok hz
  have ef := run_pure_ok e3
  clear e e0 e1 e2 e3
  subst ef hz
  have L1 := forIn_inv0 (fun i q => q.1.size = 402 ∧ q.2 = dchain s[99]! cd i ∧
      (∀ t, t < i → StageB.challenge (dchain s[99]! cd t) labZ0 t cd =
        .ok (dchain s[99]! cd (t + 1), q.1[378 + t]!)) ∧
      ∀ k, (k < 378 ∨ 378 + i ≤ k) → q.1[k]! = s[k]!)
    ⟨hsz, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩ ?s1 hx
  case s1 =>
    intro t ⟨st, h⟩ r ht ⟨g1, g2, g3, g4⟩ hr
    simp only at g1 g2 g3 g4
    obtain ⟨p, hp, hr⟩ := run_bind_ok hr
    have hp := run_challenge_ok hp
    obtain ⟨h1, zz⟩ := p
    have hr := run_pure_ok hr
    subst hr g2
    refine ⟨_, rfl, ?_⟩
    have q : StageB.C.z0 t = 378 + t := wadd_small (by omega)
    dsimp only
    rw [q]
    refine ⟨by rw [Exec.size_set]; exact g1, ?_, ?_, ?_⟩
    · rw [dchain_z (by omega), cv_of hp]
    · intro t' ht'
      by_cases e : t' = t
      · subst e
        rw [get_set_eq _ _ _ (by omega), dchain_z (by omega), cv_of hp]; exact hp
      · rw [get_set_ne _ _ _ _ (by omega)]; exact g3 t' (by omega)
    · intro k hk
      rw [get_set_ne _ _ _ _ (by omega)]; exact g4 k (by omega)
  obtain ⟨a1, a2, a3, a4⟩ := L1
  have L2 := forIn_inv0 (fun j q => q.1.size = 402 ∧ q.2 = dchain s[99]! cd (4 + j) ∧
      (∀ t, t < 4 → q.1[378 + t]! = x.1[378 + t]!) ∧
      (∀ t, t < j → StageB.challenge (dchain s[99]! cd (4 + t)) labB0 t cd =
        .ok (dchain s[99]! cd (4 + t + 1), q.1[382 + t]!)) ∧
      ∀ k, (k < 382 ∨ 382 + j ≤ k) → q.1[k]! = x.1[k]!)
    ⟨a1, a2, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩ ?s2 hy
  case s2 =>
    intro j ⟨st, h⟩ r hj ⟨g1, g2, g0, g3, g4⟩ hr
    simp only at g1 g2 g0 g3 g4
    obtain ⟨p, hp, hr⟩ := run_bind_ok hr
    have hp := run_challenge_ok hp
    obtain ⟨h1, zz⟩ := p
    have hr := run_pure_ok hr
    subst hr g2
    refine ⟨_, rfl, ?_⟩
    have q : StageB.C.b0 j = 382 + j := wadd_small (by omega)
    dsimp only
    rw [q]
    refine ⟨by rw [Exec.size_set]; exact g1, ?_, ?_, ?_, ?_⟩
    · rw [show 4 + (j + 1) = 4 + j + 1 by omega, dchain_b, cv_of hp]
    · intro t ht; rw [get_set_ne _ _ _ _ (by omega)]; exact g0 t ht
    · intro t' ht'
      by_cases e : t' = j
      · subst e
        rw [get_set_eq _ _ _ (by omega), dchain_b, cv_of hp]; exact hp
      · rw [get_set_ne _ _ _ _ (by omega)]; exact g3 t' (by omega)
    · intro k hk
      rw [get_set_ne _ _ _ _ (by omega)]; exact g4 k (by omega)
  obtain ⟨b1, b2, b0, b3, b4⟩ := L2
  obtain ⟨st, h⟩ := y
  simp only at b1 b2 b0 b3 b4
  subst b2
  simp only [show StageB.C.ok = 98 from rfl, show StageB.C.h = 99 from rfl, read_eq, loadWord_eq]
  have fr : ∀ k, k ≠ 98 → k ≠ 99 → ∀ v w, ((st.set! 98 v).set! 99 w)[k]! = st[k]! := fun k k1 k2 v w => by
    rw [get_set_ne _ _ _ _ (Ne.symm k2), get_set_ne _ _ _ _ (Ne.symm k1)]
  refine ⟨hsz, by rw [Exec.size_set, Exec.size_set]; exact b1, fun t ht => ?_, fun j hj => ?_, ?_, ?_, ?_⟩
  · rw [fr _ (by omega) (by omega), b0 t ht]; exact a3 t ht
  · rw [fr _ (by omega) (by omega)]; exact b3 j hj
  · rw [get_set_eq _ _ _ (by rw [Exec.size_set]; omega)]
  · rw [get_set_ne _ _ _ _ (by decide), get_set_eq _ _ _ (by omega), b4 _ (by omega), a4 _ (by omega)]
  · intro k hk
    rw [fr _ (by omega) (by omega), b4 _ (by omega), a4 _ (by omega)]

/-- `n` squarings. -/
def sqN (x : Nat) : Nat → Nat
  | 0 => x
  | n + 1 => StageB.mul (sqN x n) (sqN x n)

theorem squareN_ok {x n r : Nat} {cd : Call}
    (e : StdDo.run (monadLift (StageB.squareN x n) : StdDo.Action Nat) cd = .ok r) : r = sqN x n := by
  have e' : StageB.squareN x n cd = .ok r := e
  unfold StageB.squareN at e'
  obtain ⟨y, hy, e1⟩ := run_bind_ok e'
  have ef := run_pure_ok e1
  subst ef
  have L := forIn_inv0 (fun i y => y = sqN x i) rfl ?st hy
  case st =>
    intro i y r _ hy hr
    have hr := run_pure_ok hr
    subst hr hy
    exact ⟨_, rfl, rfl⟩
  exact L

/-- A loop that writes `f j` at `base + j`. -/
theorem loop_fill {init u : Array Nat} {cd : Call} {n base : Nat} {f : Nat → Nat}
    (hb : base + n < 2 ^ 200) (hn : base + n ≤ init.size)
    (hu : StdDo.run (forIn [:n] init (fun j s =>
      (pure (ForInStep.yield (s.set! (wadd base j) (f j))) : StdDo.Action (ForInStep (Array Nat))))) cd = .ok u) :
    u.size = init.size ∧ (∀ j, j < n → u[base + j]! = f j) ∧
      ∀ k, (k < base ∨ base + n ≤ k) → u[k]! = init[k]! := by
  have L := forIn_inv0 (fun i st => st.size = init.size ∧ (∀ j, j < i → st[base + j]! = f j) ∧
      ∀ k, (k < base ∨ base + i ≤ k) → st[k]! = init[k]!)
    ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩ ?st hu
  case st =>
    intro i st r hi ⟨g1, g2, g3⟩ hr
    have hr := run_pure_ok hr
    subst hr
    refine ⟨_, rfl, ?_⟩
    rw [wadd_small (by omega)]
    refine ⟨by rw [Exec.size_set]; exact g1, fun j hj => ?_, fun k hk => ?_⟩
    · by_cases e : j = i
      · subst e; rw [get_set_eq _ _ _ (by omega)]
      · rw [get_set_ne _ _ _ _ (by omega)]; exact g2 j (by omega)
    · rw [get_set_ne _ _ _ _ (by omega)]; exact g3 k (by omega)
  exact L

/-- The slot power `delta^1768` as the source multiplies it. -/
def slotOf (d : Nat) : Nat :=
  let d8 := sqN d 3
  let d32 := sqN d8 2
  let d64 := StageB.mul d32 d32
  let d128 := StageB.mul d64 d64
  let d512 := sqN d128 2
  let d1024 := StageB.mul d512 d512
  StageB.mul (StageB.mul (StageB.mul d1024 d512) (StageB.mul d128 d64)) (StageB.mul d32 d8)

/-- **`opening`.** The query state takes the flag, the hash and the batch
claim plus `slot · words[0]` from the context, the slot power, the cursor,
the twenty round-zero row coins and the four answers at `deepAt mode`. -/
theorem opening_spec {s c s' : Array Nat} {cd : Call} (e : StageB.opening s c cd = .ok s') :
    s.size = 370 ∧ c.size = 402 ∧ s'.size = 370 ∧
      s'[98]! = c[98]! ∧ s'[99]! = c[99]! ∧
      s'[100]! = wadd c[100]! (StageB.mul (slotOf c[103]!) c[115]!) ∧
      s'[101]! = wadd (StageB.zeroAt (cd 68)) 4248 ∧ s'[104]! = slotOf c[103]! ∧
      (∀ j, j < 20 → s'[119 + j]! = c[382 + j]!) ∧
      (∀ t, t < 4 → s'[139 + t]! = StageB.wide (cd (wadd (StageB.deepAt (cd 68)) (wmul 24 t)))) ∧
      ∀ k, (k < 98 ∨ k = 102 ∨ (105 ≤ k ∧ k < 119) ∨ 143 ≤ k) → s'[k]! = s[k]! := by
  unfold StageB.opening at e
  rw [withCall_run] at e
  obtain ⟨hsz, e0⟩ := run_guard_ok e
  have hsz : s.size = 370 := by simpa [StageB.S.size] using hsz
  obtain ⟨hsz2, e0⟩ := run_guard_ok e0
  have hsz2 : c.size = 402 := by simpa [StageB.C.size] using hsz2
  obtain ⟨x, hx, e1⟩ := run_bind_ok e0
  obtain ⟨y, hy, e2⟩ := run_bind_ok e1
  obtain ⟨z, hz, e3⟩ := run_bind_ok e2
  obtain ⟨u, hu, e4⟩ := run_bind_ok e3
  obtain ⟨v, hv, e5⟩ := run_bind_ok e4
  have ef := run_pure_ok e5
  have hx := squareN_ok hx
  have hy := squareN_ok hy
  have hz := squareN_ok hz
  clear e e0 e1 e2 e3 e4 e5
  subst ef hx hy hz
  obtain ⟨u1, u2, u3⟩ := loop_fill (by decide) (by simp only [Exec.size_set]; omega) hu
  obtain ⟨v1, v2, v3⟩ := loop_fill (by decide) (by rw [u1]; simp only [Exec.size_set]; omega) hv
  simp only [Exec.size_set] at u1
  simp only [show StageB.S.ok = 98 from rfl, show StageB.S.slot = 104 from rfl, show StageB.S.claim = 100 from rfl,
    show StageB.S.h = 99 from rfl, show StageB.S.cursor = 101 from rfl, show StageB.C.ok = 98 from rfl,
    show StageB.C.h = 99 from rfl, show StageB.C.claim = 100 from rfl, show StageB.C.delta = 103 from rfl,
    show StageB.C.words 0 = 115 from rfl, read_eq, loadWord_eq] at u2 u3 v2 v3
  refine ⟨hsz, hsz2, by rw [v1, u1]; exact hsz, ?_, ?_, ?_, ?_, ?_, fun j hj => ?_, fun t ht => ?_, fun k hk => ?_⟩
  · rw [v3 _ (by omega), u3 _ (by omega), get_set_ne _ _ _ _ (by decide), get_set_ne _ _ _ _ (by decide),
      get_set_ne _ _ _ _ (by decide), get_set_ne _ _ _ _ (by decide), get_set_eq _ _ _ (by omega)]
  · rw [v3 _ (by omega), u3 _ (by omega), get_set_ne _ _ _ _ (by decide),
      get_set_eq _ _ _ (by simp only [Exec.size_set]; omega)]
  · rw [v3 _ (by omega), u3 _ (by omega), get_set_ne _ _ _ _ (by decide), get_set_ne _ _ _ _ (by decide),
      get_set_eq _ _ _ (by simp only [Exec.size_set]; omega)]; rfl
  · rw [v3 _ (by omega), u3 _ (by omega), get_set_eq _ _ _ (by simp only [Exec.size_set]; omega)]
  · rw [v3 _ (by omega), u3 _ (by omega), get_set_ne _ _ _ _ (by decide), get_set_ne _ _ _ _ (by decide),
      get_set_ne _ _ _ _ (by decide), get_set_eq _ _ _ (by simp only [Exec.size_set]; omega)]; rfl
  · rw [v3 _ (by omega), u2 j hj, show StageB.C.b0 j = 382 + j from wadd_small (by omega)]
  · rw [v2 t ht]
  · rw [v3 _ (by omega), u3 _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega),
      get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega)]

theorem run_hashArray_ok {a : Array Nat} {start count width y : Nat} {cd : Call}
    (e : StdDo.run (Core.hashArray a start count width : StdDo.Action Nat) cd = .ok y) :
    y = keccakBytes cd (arrBytes a start count width) := by
  unfold Core.hashArray at e; injection e.symm

/-- **`terminal`.** The message holds the frame of `"beep/pf"` under the
hash and then the 96 words of the final polynomial at `pos`; the hash moves
to the keccak of those 98 words and the cursor past them. -/
theorem terminal_spec {s s' : Array Nat} {pos : Nat} {cd : Call} (hpos : pos + 4096 < 2 ^ 200)
    (e : StageB.terminal s pos cd = .ok s') :
    s.size = 370 ∧ s'.size = 370 ∧
      s'[0]! = wor (wshl 184 StageB.absorb) (wshr 72 s[99]!) ∧
      s'[1]! = wor (wshl 184 s[99]!) 42157241283740897728608526529594726661104864256 ∧
      (∀ q, q < 96 → s'[2 + q]! = cd (pos + 32 * q)) ∧
      (∃ m : Array Nat, m.size = 370 ∧ (∀ k, k < 98 → m[k]! = s'[k]!) ∧
        s'[99]! = keccakBytes cd (arrBytes m 0 98 32)) ∧
      s'[101]! = pos + 3072 ∧
      ∀ k, (k = 98 ∨ k = 100 ∨ 101 < k) → s'[k]! = s[k]! := by
  unfold StageB.terminal at e
  rw [withCall_run] at e
  obtain ⟨hsz, e0⟩ := run_guard_ok e
  have hsz : s.size = 370 := by simpa [StageB.S.size] using hsz
  obtain ⟨x, hx, e1⟩ := run_bind_ok e0
  obtain ⟨y, hy, e2⟩ := run_bind_ok e1
  have hy := run_hashArray_ok hy
  have ef := run_pure_ok e2
  clear e e0 e1 e2
  subst ef hy
  simp only [show StageB.S.msg 0 = 0 from rfl, show StageB.S.msg 1 = 1 from rfl,
    show StageB.S.h = 99 from rfl, read_eq] at hx
  have L := forIn_inv0 (fun i st => st.size = 370 ∧ st[0]! = wor (wshl 184 StageB.absorb) (wshr 72 s[99]!) ∧
      st[1]! = wor (wshl 184 s[99]!) 42157241283740897728608526529594726661104864256 ∧
      (∀ q, q < 4 * i → st[2 + q]! = cd (pos + 32 * q)) ∧
      ∀ k, (2 + 4 * i ≤ k) → st[k]! = s[k]!)
    ⟨by simp only [Exec.size_set]; exact hsz,
      by rw [get_set_ne _ _ _ _ (by decide), get_set_eq _ _ _ (by omega)],
      by rw [get_set_eq _ _ _ (by simp only [Exec.size_set]; omega)],
      fun _ h => absurd h (by omega),
      fun k hk => by rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega)]⟩ ?st hx
  case st =>
    intro i st r hi ⟨g1, g2, g3, g4, g5⟩ hr
    have hr := run_pure_ok hr
    subst hr
    refine ⟨_, rfl, ?_⟩
    have k4 : wmul 4 i = 4 * i := by unfold wmul; exact Nat.mod_eq_of_lt (by omega)
    have k127 : wand (4 * i) 127 = 4 * i := by
      rw [show (127 : Nat) = 2 ^ 7 - 1 from rfl]; exact Nat.and_two_pow_sub_one_of_lt_two_pow (by omega)
    have p0 : wadd pos (wmul 32 (4 * i)) = pos + 32 * (4 * i) := by
      unfold wmul; rw [Nat.mod_eq_of_lt (by omega), wadd_small (by omega)]
    have m : ∀ r, r < 4 → StageB.S.msg (wadd (2 + r) (4 * i)) = 2 + r + 4 * i := fun r hr => by
      show wadd 0 (wadd (2 + r) (4 * i)) = _
      rw [wadd_small (a := 2 + r) (by omega), wadd_small (by omega), Nat.zero_add]
    have a32 : ∀ c, c ≤ 96 → wadd (pos + 32 * (4 * i)) c = pos + 32 * (4 * i) + c := fun c hc =>
      wadd_small (by omega)
    try dsimp only
    rw [k4, k127, p0, a32 32 (by omega), a32 64 (by omega), a32 96 (by omega), loadWord_eq, loadWord_eq,
      loadWord_eq, loadWord_eq, m 0 (by omega), m 1 (by omega), m 2 (by omega), m 3 (by omega)]
    simp only [Nat.add_zero]
    refine ⟨by simp only [Exec.size_set]; exact g1, ?_, ?_, ?_, ?_⟩
    · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega),
        get_set_ne _ _ _ _ (by omega)]; exact g2
    · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega),
        get_set_ne _ _ _ _ (by omega)]; exact g3
    · intro q hq
      by_cases e3 : q = 4 * i + 3
      · subst e3
        rw [show 2 + (4 * i + 3) = 2 + 3 + 4 * i by omega, show pos + 32 * (4 * i + 3) = pos + 32 * (4 * i) + 96 by omega,
          get_set_eq _ _ _ (by simp only [Exec.size_set]; omega)]
      rw [get_set_ne _ _ _ _ (by omega)]
      by_cases e2 : q = 4 * i + 2
      · subst e2
        rw [show 2 + (4 * i + 2) = 2 + 2 + 4 * i by omega, show pos + 32 * (4 * i + 2) = pos + 32 * (4 * i) + 64 by omega,
          get_set_eq _ _ _ (by simp only [Exec.size_set]; omega)]
      rw [get_set_ne _ _ _ _ (by omega)]
      by_cases e1 : q = 4 * i + 1
      · subst e1
        rw [show 2 + (4 * i + 1) = 2 + 1 + 4 * i by omega, show pos + 32 * (4 * i + 1) = pos + 32 * (4 * i) + 32 by omega,
          get_set_eq _ _ _ (by simp only [Exec.size_set]; omega)]
      rw [get_set_ne _ _ _ _ (by omega)]
      by_cases e0 : q = 4 * i
      · subst e0; rw [get_set_eq _ _ _ (by omega)]
      rw [get_set_ne _ _ _ _ (by omega)]; exact g4 q (by omega)
    · intro k hk
      rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega),
        get_set_ne _ _ _ _ (by omega)]; exact g5 k (by omega)
  obtain ⟨a1, a2, a3, a4, a5⟩ := L
  simp only [show StageB.S.h = 99 from rfl, show StageB.S.cursor = 101 from rfl]
  have fr : ∀ k, k ≠ 99 → k ≠ 101 → ∀ v w, ((x.set! 99 v).set! 101 w)[k]! = x[k]! := fun k k1 k2 v w => by
    rw [get_set_ne _ _ _ _ (Ne.symm k2), get_set_ne _ _ _ _ (Ne.symm k1)]
  refine ⟨hsz, by simp only [Exec.size_set]; exact a1, by rw [fr _ (by decide) (by decide)]; exact a2,
    by rw [fr _ (by decide) (by decide)]; exact a3, fun q hq => by rw [fr _ (by omega) (by omega)]; exact a4 q hq,
    ⟨x, a1, fun k hk => by rw [fr _ (by omega) (by omega)], ?_⟩, ?_, fun k hk => ?_⟩
  · rw [get_set_ne _ _ _ _ (by decide), get_set_eq _ _ _ (by omega)]
  · rw [get_set_eq _ _ _ (by simp only [Exec.size_set]; omega), wadd_small (by omega)]
  · rw [fr _ (by omega) (by omega)]; exact a5 k (by omega)

/-- The carries of the coefficients read by `load`, four per turn. -/
def loadAcc (cd : Call) (pos : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => wor (wor (wor (wor (loadAcc cd pos i) (StageB.carry (StageB.wide (cd (pos + 96 * i)))))
      (StageB.carry (StageB.wide (cd (pos + 96 * i + 24))))) (StageB.carry (StageB.wide (cd (pos + 96 * i + 48)))))
      (StageB.carry (StageB.wide (cd (pos + 96 * i + 72))))

theorem and124 {i : Nat} (hi : i < 32) : wand (4 * i) 124 = 4 * i := by
  have : ∀ j, j < 32 → wand (4 * j) 124 = 4 * j := by decide
  exact this i hi

/-- **`load`.** Coefficient `q` of the final polynomial is `wide` of the
word at `pos + 24 q`; `value` holds the or of their carries. -/
theorem load_spec {t t' : Array Nat} {pos : Nat} {cd : Call} (hpos : pos + 4096 < 2 ^ 200)
    (e : StageB.load t pos cd = .ok t') :
    t.size = 274 ∧ t'.size = 274 ∧
      (∀ q, q < 128 → t'[146 + q]! = StageB.wide (cd (pos + 24 * q))) ∧
      t'[0]! = loadAcc cd pos 32 ∧
      ∀ k, (0 < k ∧ k < 146) → t'[k]! = t[k]! := by
  unfold StageB.load at e
  rw [withCall_run] at e
  obtain ⟨hsz, e0⟩ := run_guard_ok e
  have hsz : t.size = 274 := by simpa [StageB.P.size] using hsz
  obtain ⟨x, hx, e1⟩ := run_bind_ok e0
  have ef := run_pure_ok e1
  clear e e0 e1
  subst ef
  have L := forIn_inv0 (fun i q => q.1.size = 274 ∧ q.2.1 = loadAcc cd pos i ∧ q.2.2 = pos + 96 * i ∧
      (∀ r, r < 4 * i → q.1[146 + r]! = StageB.wide (cd (pos + 24 * r))) ∧
      ∀ k, (k < 146 ∨ 146 + 4 * i ≤ k) → q.1[k]! = t[k]!)
    ⟨hsz, rfl, rfl, fun _ h => absurd h (by omega), fun _ _ => rfl⟩ ?st hx
  case st =>
    intro i ⟨st, acc, at0⟩ r hi ⟨g1, g2, g3, g4, g5⟩ hr
    simp only at g1 g2 g3 g4 g5
    subst g2 g3
    have hr := run_pure_ok hr
    subst hr
    refine ⟨_, rfl, ?_⟩
    have k4 : wmul 4 i = 4 * i := by unfold wmul; exact Nat.mod_eq_of_lt (by omega)
    have p0 : ∀ c, c ≤ 72 → wadd (pos + 96 * i) c = pos + 96 * i + c := fun c hc => wadd_small (by omega)
    have sl : ∀ r, r < 4 → wadd (StageB.P.poly r) (4 * i) = 146 + r + 4 * i := fun r hr => by
      show wadd (wadd 146 r) (4 * i) = _
      rw [wadd_small (a := 146) (by omega), wadd_small (by omega)]
    try dsimp only
    rw [k4, and124 (by omega), p0 0 (by omega), p0 24 (by omega), p0 48 (by omega), p0 72 (by omega),
      sl 0 (by omega), sl 1 (by omega), sl 2 (by omega), sl 3 (by omega), loadWord_eq, loadWord_eq,
      loadWord_eq, loadWord_eq, wadd_small (a := pos + 96 * i) (b := 96) (by omega)]
    simp only [Nat.add_zero]
    refine ⟨by simp only [Exec.size_set]; exact g1, rfl, by omega, fun q hq => ?_, fun k hk => ?_⟩
    · by_cases e3 : q = 4 * i + 3
      · subst e3
        rw [show 146 + (4 * i + 3) = 146 + 3 + 4 * i by omega, show pos + 24 * (4 * i + 3) = pos + 96 * i + 72 by omega,
          get_set_eq _ _ _ (by simp only [Exec.size_set]; omega)]
      rw [get_set_ne _ _ _ _ (by omega)]
      by_cases e2 : q = 4 * i + 2
      · subst e2
        rw [show 146 + (4 * i + 2) = 146 + 2 + 4 * i by omega, show pos + 24 * (4 * i + 2) = pos + 96 * i + 48 by omega,
          get_set_eq _ _ _ (by simp only [Exec.size_set]; omega)]
      rw [get_set_ne _ _ _ _ (by omega)]
      by_cases e1 : q = 4 * i + 1
      · subst e1
        rw [show 146 + (4 * i + 1) = 146 + 1 + 4 * i by omega, show pos + 24 * (4 * i + 1) = pos + 96 * i + 24 by omega,
          get_set_eq _ _ _ (by simp only [Exec.size_set]; omega)]
      rw [get_set_ne _ _ _ _ (by omega)]
      by_cases e0 : q = 4 * i
      · subst e0
        rw [show 146 + 4 * i = 146 + 0 + 4 * i by omega, show pos + 24 * (4 * i) = pos + 96 * i by omega,
          get_set_eq _ _ _ (by omega)]
      rw [get_set_ne _ _ _ _ (by omega)]; exact g4 q (by omega)
    · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega),
        get_set_ne _ _ _ _ (by omega)]; exact g5 k (by omega)
  obtain ⟨st, acc, at0⟩ := x
  obtain ⟨a1, a2, a3, a4, a5⟩ := L
  simp only at a1 a2 a3 a4 a5
  subst a2
  simp only [show StageB.P.value = 0 from rfl]
  refine ⟨hsz, by simp only [Exec.size_set]; exact a1, fun q hq => ?_, ?_, fun k hk => ?_⟩
  · rw [get_set_ne _ _ _ _ (by omega)]; exact a4 q (by omega)
  · rw [get_set_eq _ _ _ (by omega)]
  · rw [get_set_ne _ _ _ _ (by omega)]; exact a5 k (by omega)

end Refine.Raw
