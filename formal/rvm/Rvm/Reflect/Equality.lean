import Rvm.Reflect.Queries

/-! Replaying the equality rows of a compiled verifier.

`Circuit::equality` computes the weight of a claim with one row for eight coins. Each row
takes its weight and its point from the output of the row before, which is the cell `out` and
the next one. The coins are consecutive, and `checkCoins` shows that seven zeros follow them.
The rows are never shared, so a function gives their positions. -/
noncomputable section

namespace Rvm.Reflect

open Replay
open Lean.Grind (Semiring)
open WhirSchedule (FOLD_LOG)

section
variable (p : FullProgram) (l : Layout)

/-- `n` rows of one claim from row `k` on, with the cells of the point and of the weight that
row `k` takes. The result is the cell of the last weight. -/
def checkChain (row : Nat → Nat) (coins : Nat) : Nat → Nat → Nat → Nat → Replay Nat
  | 0, _, _, weight => pure weight
  | n + 1, k, point, weight => do
    let r := equalityAt p l (row k)
    require (Nat.blt (row k) l.equality && Nat.beq r.coins (coins + 8 * k) &&
      Nat.beq r.point point && Nat.beq r.weight weight)
    force r.out fun out => force (out + 1) fun point => force (k + 1) fun k =>
      checkChain row coins n k point out

/-- The cell with the point of claim `t` of round `i`. -/
def pointCell (s : WhirSchedule) (run : RunCells) (i t : Nat) : Nat :=
  bif Nat.blt (i + 1) s.rounds then bif Nat.beq t 0 then run.ood i else run.value i (t - 1) + 1
  else run.value i t + 1

/-- The rows of `n` claims of round `i` from claim `t` on. The result has the cells of their
weights at the folding coins. -/
def checkRoundEquality (s : WhirSchedule) (run : RunCells) (coins : Nat) (rows : RowCells)
    (weights : List (List Nat)) (i : Nat) : Nat → Nat → Replay (List Nat)
  | 0, _ => pure []
  | n + 1, t => do
    let out ← force (pointCell s run i t) fun point => force (at₂ weights i t) fun weight =>
      checkChain p l (rows.equality i t) (coins + FOLD_LOG * (i + 1))
        ((s.logDegree - FOLD_LOG * (i + 1) + 7) / 8) 0 point weight
    let rest ← force (t + 1) (checkRoundEquality s run coins rows weights i n)
    pure (out :: rest)

/-- The rows of `n` rounds from round `i` on. -/
def checkEqualityFrom (s : WhirSchedule) (run : RunCells) (coins : Nat) (rows : RowCells)
    (weights : List (List Nat)) : Nat → Nat → Replay (List (List Nat))
  | 0, _ => pure []
  | n + 1, i => do
    let outs ← checkRoundEquality p l s run coins rows weights i (s.claims i) 0
    let rest ← force (i + 1) (checkEqualityFrom s run coins rows weights n)
    pure (outs :: rest)

/-- All equality rows. `weights` has the cells of the initial weights. -/
def checkEquality (s : WhirSchedule) (run : RunCells) (coins : Nat) (rows : RowCells)
    (weights : List (List Nat)) : Replay (List (List Nat)) :=
  checkEqualityFrom p l s run coins rows weights s.rounds 0

end

section
variable {p : FullProgram} {l : Layout} {words : Nat → Fp} {a : Assignment}

private theorem beq_iff {m n : Nat} : Nat.beq m n = true ↔ m = n :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl m⟩

/-- Rows `k` to `k + n - 1` hold, and each takes the cells of the one before. -/
private theorem check_rows (h : p.Realizes l words a) (row : Nat → Nat) (coins : Nat) :
    ∀ n k point weight, (checkChain p l row coins n k point weight).Ensures fun out =>
      (∀ j < n, let r := equalityAt p l (row (k + j))
        r.Holds a ∧ r.coins = coins + 8 * (k + j) ∧
        r.weight = (if j = 0 then weight else (equalityAt p l (row (k + (j - 1)))).out) ∧
        r.point = if j = 0 then point else (equalityAt p l (row (k + (j - 1)))).out + 1) ∧
      out = if n = 0 then weight else (equalityAt p l (row (k + (n - 1)))).out
  | 0, _, _, _ => .pure ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), rfl⟩
  | n + 1, k, point, weight => by
    simp only [checkChain, force_eq]
    refine (ensures_require _).bind fun _ ok => ?_
    simp only [Bool.and_eq_true, beq_iff] at ok
    obtain ⟨⟨⟨lt, c⟩, x⟩, w⟩ := ok
    refine (check_rows h row coins n (k + 1) _ _).mono fun out ⟨all, last⟩ => ⟨fun j hj => ?_, ?_⟩
    · cases j with
      | zero => exact ⟨equality_at_holds h (Nat.le_of_ble_eq_true lt), c, w, x⟩
      | succ j =>
        have ⟨holds, c, w, x⟩ := all j (Nat.lt_of_succ_lt_succ hj)
        have same : k + 1 + j = k + (j + 1) := by omega
        rw [same] at holds c w x
        refine ⟨holds, c, w.trans ?_, x.trans ?_⟩ <;>
        · rw [ite_eq_right (Nat.succ_ne_zero j)]
          cases j with
          | zero => rfl
          | succ j =>
            rw [ite_eq_right (Nat.succ_ne_zero j), show k + 1 + (j + 1 - 1) = k + (j + 1 + 1 - 1) by
              omega]
    · rw [last, ite_eq_right (Nat.succ_ne_zero n)]
      cases n with
      | zero => rfl
      | succ n =>
        rw [ite_eq_right (Nat.succ_ne_zero n), show k + 1 + (n + 1 - 1) = k + (n + 1 + 1 - 1) by omega]

/-- The rows of one claim are an `EqualityChain`, and the result is the cell of its value. -/
theorem checkChain_sound (h : p.Realizes l words a) (row : Nat → Nat) (coins steps point weight : Nat) :
    (checkChain p l row coins ((steps + 7) / 8) 0 point weight).Ensures fun out =>
      RecursiveVerifier.EqualityChain a (fun k => equalityAt p l (row k)) coins steps (a point)
        (a weight) ∧
      a out = RecursiveVerifier.chainValue a (fun k => equalityAt p l (row k)) steps (a weight) := by
  refine (check_rows h row coins _ 0 point weight).mono fun out ⟨all, last⟩ => ?_
  have all (j : Nat) (hj : j < (steps + 7) / 8) := Nat.zero_add j ▸ all j hj
  refine ⟨⟨fun k hk => (all k hk).1, fun k hk b _ => ?_, fun k hk => ?_, fun k hk => ?_⟩, ?_⟩
  · rw [(all k hk).2.1]
  · rw [(all k hk).2.2.1]
    split
    · rfl
    · rw [Nat.zero_add]
  · rw [(all k hk).2.2.2]
    split
    · rfl
    · rw [Nat.zero_add]
  · rw [last, RecursiveVerifier.chainValue]
    split
    · rfl
    · rw [Nat.zero_add]

/-- What the rows of claim `t` of round `i` show. The first part is the field `equality` of
`RecursiveVerifier.Rows`, and the cell `out` has the value that the last equation takes. -/
def ClaimHolds (s : WhirSchedule) (a : Assignment) (run : RunCells) (c : VerifierCells)
    (i t out : Nat) : Prop :=
  RecursiveVerifier.EqualityChain a (c.equality i t) (c.coins + FOLD_LOG * (i + 1))
    (s.logDegree - FOLD_LOG * (i + 1))
    (Verifier.entry s i (run.run a).ood (fun i j => a ((if i = 0 then (c.tables j).value
      else (c.rounds i j).value) + 1)) t) (RecursiveVerifier.power ((run.run a).mix i) t) ∧
  a out = RecursiveVerifier.chainValue a (c.equality i t) (s.logDegree - FOLD_LOG * (i + 1))
    (RecursiveVerifier.power ((run.run a).mix i) t)

private theorem point_cell {s : WhirSchedule} {run : RunCells} {c : VerifierCells} {i t : Nat}
    (values : ∀ j < s.queryCount i, foldCell c i j = run.value i j) (ht : t < s.claims i) :
    a (pointCell s run i t) =
      Verifier.entry s i (run.run a).ood (fun i j => a ((if i = 0 then (c.tables j).value
        else (c.rounds i j).value) + 1)) t := by
  unfold WhirSchedule.claims at ht
  unfold pointCell Verifier.entry
  by_cases more : i + 1 < s.rounds
  · rw [show Nat.blt (i + 1) s.rounds = true from Nat.ble_eq_true_of_le more, ite_eq_left more]
    rw [ite_eq_left more] at ht
    cases t with
    | zero => rfl
    | succ t =>
      show a (run.value i t + 1) = a (foldCell c i t + 1)
      rw [values t (Nat.lt_of_succ_lt_succ ht)]
  · rw [ite_eq_right more, show Nat.blt (i + 1) s.rounds = false from
      Bool.eq_false_iff.2 fun e => more (Nat.le_of_ble_eq_true e)]
    rw [ite_eq_right more] at ht
    show a (run.value i t + 1) = a (foldCell c i t + 1)
    rw [values t ht]

private theorem check_round (h : p.Realizes l words a) (s : WhirSchedule) (run : RunCells)
    (input output coins : Nat) (rows : RowCells) (weights : List (List Nat)) (i : Nat)
    (values : ∀ j < s.queryCount i,
      foldCell (verifierCells p l input output coins rows) i j = run.value i j)
    (start : ∀ t < s.claims i,
      a (at₂ weights i t) = RecursiveVerifier.power ((run.run a).mix i) t) :
    ∀ n t, t + n ≤ s.claims i → (checkRoundEquality p l s run coins rows weights i n t).Ensures
      fun outs => outs.length = n ∧ ∀ j < n,
        ClaimHolds s a run (verifierCells p l input output coins rows) i (t + j) (nth 0 outs j)
  | 0, _, _ => .pure ⟨rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | n + 1, t, le => by
    simp only [checkRoundEquality, force_eq]
    refine (checkChain_sound h _ _ _ _ _).bind fun out ⟨chain, value⟩ => ?_
    refine (check_round h s run input output coins rows weights i values start n (t + 1)
      (by omega)).bind fun rest ⟨size, all⟩ => .pure ⟨by rw [List.length_cons, size], fun j hj => ?_⟩
    cases j with
    | zero =>
      rw [point_cell (a := a) (t := t) values (by omega), start t (by omega)] at chain
      rw [start t (by omega)] at value
      exact ⟨chain, value⟩
    | succ j =>
      have := all j (Nat.lt_of_succ_lt_succ hj)
      rw [show t + 1 + j = t + (j + 1) by omega] at this
      exact this

private theorem check_equality_from (h : p.Realizes l words a) (s : WhirSchedule) (run : RunCells)
    (input output coins : Nat) (rows : RowCells) (weights : List (List Nat))
    (values : ∀ i < s.rounds, ∀ j < s.queryCount i,
      foldCell (verifierCells p l input output coins rows) i j = run.value i j)
    (start : ∀ i < s.rounds, ∀ t < s.claims i,
      a (at₂ weights i t) = RecursiveVerifier.power ((run.run a).mix i) t) :
    ∀ n i, i + n ≤ s.rounds → (checkEqualityFrom p l s run coins rows weights n i).Ensures
      fun sums => sums.length = n ∧ ∀ j < n, (nth [] sums j).length = s.claims (i + j) ∧
        ∀ t < s.claims (i + j),
          ClaimHolds s a run (verifierCells p l input output coins rows) (i + j) t (at₂ sums j t)
  | 0, _, _ => .pure ⟨rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | n + 1, i, le => by
    simp only [checkEqualityFrom, force_eq]
    refine (check_round h s run input output coins rows weights i (values i (by omega))
      (start i (by omega)) _ 0 (by omega)).bind fun outs ⟨width, first⟩ => ?_
    refine (check_equality_from h s run input output coins rows weights values start n (i + 1)
      (by omega)).bind fun rest ⟨size, all⟩ => .pure ⟨by rw [List.length_cons, size], fun j hj => ?_⟩
    cases j with
    | zero => exact ⟨width, fun t ht => by
        have := first t ht
        rw [Nat.zero_add] at this
        exact this⟩
    | succ j =>
      have := all j (Nat.lt_of_succ_lt_succ hj)
      rw [show i + 1 + j = i + (j + 1) by omega] at this
      exact this

/-- The field `equality` of `RecursiveVerifier.Rows`, and the cells of the values of all claims.
`values` is a conclusion of `checkQueries_sound`, and `start` is one of `checkClaims_sound`. -/
theorem checkEquality_sound (h : p.Realizes l words a) (s : WhirSchedule) (run : RunCells)
    (input output coins : Nat) (rows : RowCells) (weights : List (List Nat))
    (values : ∀ i < s.rounds, ∀ j < s.queryCount i,
      foldCell (verifierCells p l input output coins rows) i j = run.value i j)
    (start : ∀ i < s.rounds, ∀ t < s.claims i,
      a (at₂ weights i t) = RecursiveVerifier.power ((run.run a).mix i) t) :
    (checkEquality p l s run coins rows weights).Ensures fun sums => ClaimShape s sums ∧
      ∀ i < s.rounds, ∀ t < s.claims i,
        ClaimHolds s a run (verifierCells p l input output coins rows) i t (at₂ sums i t) := by
  refine (check_equality_from h s run input output coins rows weights values start s.rounds 0
    (by omega)).mono fun sums ⟨size, all⟩ => ?_
  have all (i : Nat) (hi : i < s.rounds) := Nat.zero_add i ▸ all i hi
  exact ⟨⟨size, fun i hi => (all i hi).1⟩, fun i hi => (all i hi).2⟩

end

end Rvm.Reflect
