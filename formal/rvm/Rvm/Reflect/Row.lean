import Rvm.Reflect.Combinators

/-! Tools for replaying the constraint of a row.

`core/rvm/src/air.rs` evaluates the constraint of one row, and the recursive verifier
compiles this evaluation at the opened values. Its loops have a fixed number of steps, so
`checkList` runs one check for each position. All chips batch their equations by the same
powers of `alpha` (`checkBatch`), and many constants are negative (`minus`). -/
namespace Rvm.Reflect

open Replay
open Lean.Grind (Semiring)

/-! ## The cells of a row -/

/-- The cells of the selectors, of the columns of a row and of the leading columns of the
next row. -/
structure AirCells where
  sel : Nat → Nat
  main : Nat → Nat
  next : Nat → Nat

/-- The values of these cells. Only 24 selectors exist. -/
structure AirCells.Have (c : AirCells) (a : Assignment) (s m n : Nat → Ef) : Prop where
  sel : ∀ i < 24, a (c.sel i) = s i
  main : ∀ i, a (c.main i) = m i
  next : ∀ i, a (c.next i) = n i

/-- The cells of `1, x, …, x^(n - 1)`. -/
structure Powers (a : Assignment) (cs : List Nat) (x : Ef) (n : Nat) : Prop where
  length : cs.length = n
  all : ∀ i < n, at' a cs i = x ^ i

/-! ## Negative constants -/

/-- The residue of `-n`. -/
def minus (n : Nat) : Nat := (18446744069414584321 - n % 18446744069414584321) % 18446744069414584321

theorem value_minus (n : Nat) : value (minus n) = -((n : Nat) : Ef) := by
  rw [Ef.natCast_def, ← Ef.ofBase_neg]
  exact congrArg Ef.ofBase (Fp.ext (Nat.mod_mod _ _))

theorem value_nat (n : Nat) : value n = ((n : Nat) : Ef) := rfl

/-- A numeral that is reduced. -/
theorem value_mod (n : Nat) : value (n % 18446744069414584321) = ((n : Nat) : Ef) :=
  congrArg Ef.ofBase (Fp.ext (Nat.mod_mod _ _))

/-- The value of a power that is reduced. -/
theorem value_power (d e : Nat) : value (d ^ e % 18446744069414584321) = value d ^ e := by
  rw [value_mod]
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [Nat.pow_succ, Semiring.pow_succ, ← ih]
    exact Ef.natCast_mul _ _

/-! ## Loops -/

/-- One check for each of `n` positions from `i` on. -/
def checkList (f : Nat → Replay Nat) : Nat → Nat → Replay (List Nat)
  | 0, _ => pure []
  | n + 1, i => do
    let c ← f i
    let cs ← force (i + 1) (checkList f n)
    pure (c :: cs)

section
variable {a : Assignment}

theorem checkList_each {f : Nat → Replay Nat} {Q : Nat → Nat → Prop} : ∀ n i,
    (∀ k < n, (f (i + k)).Ensures (Q (i + k))) →
    (checkList f n i).Ensures fun cs => cs.length = n ∧ ∀ k < n, Q (i + k) (cs.getD k 0)
  | 0, _, _ => .pure ⟨rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | n + 1, i, each => by
    simp only [checkList, force_eq]
    refine (each 0 (Nat.succ_pos n)).bind fun c e => ?_
    refine (checkList_each (Q := Q) n (i + 1) fun k hk => ?_).bind fun cs ⟨size, all⟩ =>
      .pure ⟨by rw [List.length_cons, size], fun k hk => ?_⟩
    · rw [Nat.add_assoc, Nat.add_comm 1 k]
      exact each (k + 1) (Nat.succ_lt_succ hk)
    · cases k with
      | zero => exact e
      | succ k =>
        have := all k (Nat.lt_of_succ_lt_succ hk)
        rwa [Nat.add_assoc, Nat.add_comm 1 k] at this

/-- The values at the positions from zero on. -/
theorem checkList_all {f : Nat → Replay Nat} {g : Nat → Ef} (n : Nat)
    (each : ∀ k < n, (f k).Ensures fun c => a c = g k) :
    (checkList f n 0).Ensures fun cs => cs.length = n ∧ ∀ k < n, at' a cs k = g k :=
  (checkList_each (Q := fun k c => a c = g k) n 0 fun k hk => by
    rw [Nat.zero_add]; exact each k hk).mono
    fun cs ⟨size, all⟩ => ⟨size, fun k hk => by rw [at', all k hk, Nat.zero_add]⟩

theorem pair_sum_append (xs ys : List (Nat × Nat)) :
    pairSum a (xs ++ ys) = pairSum a xs + pairSum a ys := by
  induction xs with
  | nil => exact (Ef.zero_add _).symm
  | cons x xs ih => rw [List.cons_append, pairSum, pairSum, ih, Semiring.add_assoc]

theorem term_sum_append (xs ys : List (Nat × Nat)) :
    termSum a (xs ++ ys) = termSum a xs + termSum a ys := by
  induction xs with
  | nil => exact (Ef.zero_add _).symm
  | cons x xs ih => rw [List.cons_append, termSum, termSum, ih, Semiring.add_assoc]

theorem pair_sum_up : ∀ xs ys : List Nat, ys.length ≤ xs.length →
    pairSum a (pairUp xs ys) = sumTo (fun i => at' a xs i * at' a ys i) ys.length
  | _, [], _ => by
    rw [show ∀ xs, pairUp xs [] = [] from fun xs => by cases xs <;> rfl]
    rfl
  | [], _ :: _, h => absurd h (Nat.not_succ_le_zero _)
  | x :: xs, y :: ys, h => by
    rw [pairUp, pairSum, pair_sum_up xs ys (Nat.le_of_succ_le_succ h), List.length_cons, sumTo_front]
    rfl

theorem at_append_left {xs ys : List Nat} {i : Nat} (hi : i < xs.length) :
    at' a (xs ++ ys) i = at' a xs i := by
  rw [at', at', List.getD_eq_getElem?_getD, List.getElem?_append_left hi,
    ← List.getD_eq_getElem?_getD]

theorem at_append_right {xs ys : List Nat} {i : Nat} :
    at' a (xs ++ ys) (xs.length + i) = at' a ys i := by
  rw [at', at', List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]

theorem at_drop (xs : List Nat) (k i : Nat) : at' a (xs.drop k) i = at' a xs (k + i) := by
  unfold at'
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

end

/-! ## Powers and batches -/

section
variable (p : FullProgram) (l : Layout)

/-- `powers`: `1, x, …, x^(n + 1)`. The product with one costs nothing. -/
def checkTable (x n : Nat) : Replay (List Nat) := do
  let xs ← checkPowers p l x (n + 1)
  pure (1 :: xs)

/-- `Chips::batch`: the cell of `Σ alpha^(k + i) e[i]`. -/
def checkBatch (alphas : List Nat) (k : Nat) (es : List Nat) : Replay Nat :=
  checkDot p l (pairUp (alphas.drop k) es) 0

/-- `triple`. Cells two and three have `u` and `u²`. -/
def checkTriple (f : Nat → Nat) (i : Nat) : Replay Nat :=
  checkDot p l [(2, f (i + 1)), (3, f (i + 2))] (f i)

end

section
variable {p : FullProgram} {l : Layout} {words : Nat → Fp} {a : Assignment}

theorem power_eq (x : Ef) : ∀ i, RecursiveVerifier.power x i = x ^ (i + 1)
  | 0 => by rw [RecursiveVerifier.power, Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul]
  | i + 1 => by rw [RecursiveVerifier.power, power_eq x i, Semiring.pow_succ x (i + 1)]

theorem checkTable_sound (h : p.Realizes l words a) (x n : Nat) :
    (checkTable p l x n).Ensures fun cs => Powers a cs (a x) (n + 2) :=
  ((checkPowers_sound h x (n + 1)).and (checkPowers_length x (n + 1))).bind fun cs ⟨all, size⟩ =>
    .pure ⟨by rw [List.length_cons, size], fun i hi => by
      cases i with
      | zero => exact realizes_one h
      | succ i => exact (all i (Nat.lt_of_succ_lt_succ hi)).trans (power_eq _ i)⟩

theorem checkBatch_sound (h : p.Realizes l words a) {alphas : List Nat} {alpha : Ef} {m : Nat}
    (powers : Powers a alphas alpha m) (k : Nat) {es : List Nat} {e : Nat → Ef} {n : Nat}
    (size : es.length = n) (fit : k + n ≤ m) (values : ∀ i < n, at' a es i = e i) :
    (checkBatch p l alphas k es).Ensures fun c => a c = alpha ^ k * batch alpha n e :=
  (checkDot_sound h _ _).mono fun c o => by
    unfold Denotes at o
    rw [o, realizes_zero h, Semiring.add_zero, pair_sum_up _ _ (by
      rw [List.length_drop, powers.length, size]
      omega), size, batch_eq_sum, ← sumTo_mul]
    refine sumTo_congr fun i hi => ?_
    rw [at_drop, powers.all _ (by omega), values i hi, Semiring.pow_add, Semiring.mul_assoc]

/-- A batch from the first power on. -/
theorem checkBatch_first (h : p.Realizes l words a) {alphas : List Nat} {alpha : Ef} {m : Nat}
    (powers : Powers a alphas alpha m) {es : List Nat} {e : Nat → Ef} {n : Nat}
    (size : es.length = n) (fit : n ≤ m) (values : ∀ i < n, at' a es i = e i) :
    (checkBatch p l alphas 0 es).Ensures fun c => a c = batch alpha n e :=
  (checkBatch_sound h powers 0 size (by omega) values).mono fun c o => by
    rw [o, Semiring.pow_zero, Semiring.one_mul]

theorem cell_two (h : p.Realizes l words a) (x y : Nat) :
    (checkSum p l [x, y]).Ensures fun c => a c = a x + a y :=
  (checkSum_sound h _).mono fun c e => by
    unfold Denotes at e
    rw [e, cellSum, cellSum, cellSum, Semiring.add_zero]

theorem checkTriple_sound (h : p.Realizes l words a) (f : Nat → Nat) (i : Nat) :
    (checkTriple p l f i).Ensures fun c => a c = triple (fun i => a (f i)) i :=
  (checkDot_sound h _ _).mono fun c o => by
    unfold Denotes at o
    have ⟨u, u2⟩ := realizes_u h
    simp only [o, pairSum, u, u2, triple]
    grobner

/-- The same for the columns of a row. -/
theorem checkTriple_columns (h : p.Realizes l words a) {f : Nat → Nat} {m : Nat → Ef}
    (main : ∀ i, a (f i) = m i) (i : Nat) :
    (checkTriple p l f i).Ensures fun c => a c = triple m i :=
  (checkTriple_sound h f i).mono fun c o => by rw [o, funext main]

end

end Rvm.Reflect
