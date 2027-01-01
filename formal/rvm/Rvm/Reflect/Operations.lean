import Rvm.Reflect.Dag
import Rvm.Reflect.Row
import Rvm.Spec.Types

/-! Replaying a recorded run of `air.rs` on its circuit.

The recorder of `core/rvm/src/aggregate/tests/lean_air.rs` turns every call of an operation into
one `AirOp`, and `airValue` is the value of a result. `checkOps` walks such a list on the rows of
a `DagCircuit` and compares the output of every operation with the cell that the certificate has
for it. So for all inputs there is an assignment that satisfies the rows, has the inputs in
their cells, and has the value of every operation in its cell (`DagCircuit.computes`). The other
checks of `Rvm.Reflect` then say what these values are.

Reciprocals have no rows here. Their cells are inputs of the circuit, and `checkOps` returns
them with the cells of their operands. -/
noncomputable section

namespace Rvm.Reflect

open Replay Spec
open Lean.Grind (Semiring)

/-! ## The check -/

/-- The cell of a name. -/
def DagCircuit.cellOf (c : DagCircuit) (name : Nat) : Nat :=
  select (Nat.ble 4096 name) (Nat.mod (Nat.shiftRight c.outputs (Nat.mul 16 (Nat.sub name 4096))) 65536)
    (Nat.add 16384 name)

section
variable (p : FullProgram) (l : Layout)

/-- The cell has this constant of the base field. Zero and one are the fixed cells. -/
def hasConst (cell v : Nat) : Bool :=
  bif Nat.blt cell 16 then Nat.beq cell v && Nat.blt v 2 else
    Nat.blt (cell - 16) (16 * l.constants) && Nat.beq (p.constant l (cell - 16)) v

/-- The next gate multiplies a constant with `u` or `u²`, whose cell is `unit`. -/
def checkMultiple (unit v : Nat) : Replay Nat :=
  takeGate p l (fun g => Nat.beq g.d 0 && (Nat.beq g.b unit && hasConst p l g.a v)) Gate.out

/-- `Circuit::constant`, if at most one lane is not zero. The cell `out` has a constant of the base
field. -/
def checkElement (out x y z : Nat) : Replay Nat :=
  bif Nat.beq y 0 && Nat.beq z 0 then do
    require (hasConst p l out x)
    pure out
  else bif Nat.beq x 0 && Nat.beq z 0 then
    bif Nat.beq y 1 then pure 2 else checkMultiple p l 2 y
  else bif Nat.beq x 0 && Nat.beq y 0 then
    bif Nat.beq z 1 then pure 3 else checkMultiple p l 3 z
  else fail

/-- The cells of the operands of a sum. -/
def cellPairs (f : Nat → Nat) (qs : List (Nat × Nat)) : List (Nat × Nat) :=
  List.rec (motive := fun _ => List (Nat × Nat)) []
    (fun q _ rest => force (f q.1) fun x => force (f q.2) fun y => (x, y) :: rest) qs

/-- One operation, where `f` has the cells of all names. A constant of the base field and a
reciprocal have the cell `out`. -/
def checkOp (f : Nat → Nat) (out : Nat) : AirOp → Replay Nat
  | .constant x y z => checkElement p l out x y z
  | .fma a b d => force (f a) fun a => force (f b) fun b => force (f d) (checkFma p l a b)
  | .dot pairs d => force (f d) (checkDot p l (cellPairs f pairs))
  | .seventh x k => force (f x) fun x => takeSbox p l fun s => andThen (Nat.beq s.x x) (hasConst p l s.y k)
  | .inverse _ => pure out

/-- Both names of every pair are below `n`. -/
def pairsBelow (n : Nat) (pairs : List (Nat × Nat)) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun q _ rest => andThen (Nat.blt q.1 n) (andThen (Nat.blt q.2 n) rest)) pairs

/-- All operands have names below `n`. -/
def operandsBelow (n : Nat) : AirOp → Bool
  | .constant _ _ _ => true
  | .fma a b d => andThen (Nat.blt a n) (andThen (Nat.blt b n) (Nat.blt d n))
  | .dot pairs d => andThen (pairsBelow n pairs) (Nat.blt d n)
  | .seventh x _ | .inverse x => Nat.blt x n

/-- The cells of the operand and of the result, if the operation is a reciprocal. -/
def inversePair (f : Nat → Nat) (out : Nat) (rest : List (Nat × Nat)) : AirOp → List (Nat × Nat)
  | .inverse x => (f x, out) :: rest
  | _ => rest

/-- The operations from the name `n` on. The result has the cells of all reciprocals. -/
def checkOps (f : Nat → Nat) (ops : List AirOp) : Nat → Replay (List (Nat × Nat)) :=
  List.rec (motive := fun _ => Nat → Replay (List (Nat × Nat))) (fun _ => pure [])
    (fun op _ next n => force (f n) fun cell =>
      Replay.bind (fun ev => select (operandsBelow n op) (checkOp p l f cell op ev) none) fun out =>
        Replay.bind (fun ev => select (Nat.beq out cell) (force (Nat.succ n) next ev) none) fun rest =>
          pure (inversePair f cell rest op)) ops

end

/-! ## Soundness -/

section
variable {p : FullProgram} {l : Layout} {words : Nat → Fp} {a : Assignment}

private theorem blt_iff {m n : Nat} : Nat.blt m n = true ↔ m < n :=
  ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

private theorem beq_iff {m n : Nat} : Nat.beq m n = true ↔ m = n :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl m⟩

private theorem has_const (h : p.Realizes l words a) {cell v : Nat} (ok : hasConst p l cell v = true) :
    a cell = value v := by
  unfold hasConst at ok
  cases small : Nat.blt cell 16 <;> rw [small] at ok
  · rw [Bool.cond_false, Bool.and_eq_true, blt_iff, beq_iff] at ok
    have low : ¬cell < 16 := fun c => by rw [blt_iff.2 c] at small; cases small
    have : a (16 + (cell - 16)) = _ := h.constants _ ok.1
    rwa [Nat.add_sub_cancel' (Nat.le_of_not_lt low), ok.2] at this
  · rw [Bool.cond_true, Bool.and_eq_true, beq_iff, blt_iff] at ok
    obtain ⟨rfl, two⟩ := ok
    match cell, two with
    | 0, _ => exact realizes_zero h
    | 1, _ => exact realizes_one h

private theorem check_multiple (h : p.Realizes l words a) (unit v : Nat) :
    (checkMultiple p l unit v).Ensures fun c => a c = value v * a unit :=
  (takeGate_sound h _ _).mono fun c ⟨g, holds, ok, out⟩ => by
    simp only [Bool.and_eq_true, beq_iff] at ok
    rw [out, ← holds, ok.1, ok.2.1, has_const h ok.2.2, realizes_zero h, Semiring.add_zero]

private theorem check_element (h : p.Realizes l words a) (out x y z : Nat) :
    (checkElement p l out x y z).Ensures fun c => a c = ⟨Fp.ofNat x, Fp.ofNat y, Fp.ofNat z⟩ := by
  have ⟨u, u2⟩ := realizes_u h
  have zero : Ef.ofBase (Fp.ofNat 0) = 0 := rfl
  unfold checkElement
  cases base : Nat.beq y 0 && Nat.beq z 0
  · cases first : Nat.beq x 0 && Nat.beq z 0
    · cases second : Nat.beq x 0 && Nat.beq y 0
      · exact ensures_fail
      · rw [Bool.and_eq_true, beq_iff, beq_iff] at second
        rw [second.1, second.2]
        cases one : Nat.beq z 1
        · exact (check_multiple h 3 z).mono fun c e => by
            rw [e, u2, ← Ef.pack_eq, zero, value]
            grobner
        · exact .pure (u2.trans (by rw [beq_iff.1 one]; rfl))
    · rw [Bool.and_eq_true, beq_iff, beq_iff] at first
      rw [first.1, first.2]
      cases one : Nat.beq y 1
      · exact (check_multiple h 2 y).mono fun c e => by
          rw [e, u, ← Ef.pack_eq, zero, value]
          grobner
      · exact .pure (u.trans (by rw [beq_iff.1 one]; rfl))
  · rw [Bool.and_eq_true, beq_iff, beq_iff] at base
    rw [base.1, base.2]
    exact (ensures_require _).bind fun _ ok => .pure (has_const h ok)

private theorem fold_pairs (v : Nat → Ef) (f : Nat → Nat) {n : Nat} (known : ∀ i < n, v i = a (f i)) :
    ∀ (pairs : List (Nat × Nat)) (d : Ef), pairsBelow n pairs = true →
      pairs.foldl (fun sum q => sum + v q.1 * v q.2) d =
        pairSum a (cellPairs f pairs) + d
  | [], d, _ => (Ef.zero_add d).symm
  | q :: pairs, d, h => by
    have ⟨first, h⟩ := andThen_iff.1 (show andThen _ (andThen _ (pairsBelow n pairs)) = true from h)
    have ⟨second, h⟩ := andThen_iff.1 h
    have cells : cellPairs f (q :: pairs) = (f q.1, f q.2) :: cellPairs f pairs := by
      show force _ (fun x => force _ fun y => (x, y) :: cellPairs f pairs) = _
      rw [force_eq, force_eq]
    rw [List.foldl_cons, fold_pairs v f known pairs _ h, cells, pairSum, known _ (blt_iff.1 first),
      known _ (blt_iff.1 second)]
    grobner

/-- A check that needs a condition. -/
private theorem ensures_select {α : Type} {b : Bool} {m : Replay α} {Q : α → Prop}
    (h : b = true → m.Ensures Q) : Ensures (fun ev => select b (m ev) none) Q := by
  cases b
  · exact ensures_fail
  · exact h rfl

/-- The cell that the check returns has the value of the operation. -/
private theorem check_op (h : p.Realizes l words a) {f : Nat → Nat} {n : Nat} : ∀ {op : AirOp},
    operandsBelow n op = true → (checkOp p l f (f n) op).Ensures fun c => ∀ v : Nat → Ef,
      (∀ i < n, v i = a (f i)) → (∀ q ∈ inversePair f (f n) [] op, a q.2 = (a q.1).inv) →
        a c = op.value v
  | .constant x y z, _ => (check_element h _ x y z).mono fun c e _ _ _ => e
  | .fma x y d, below => by
    simp only [checkOp, force_eq]
    refine (checkFma_sound h _ _ _).mono fun c e v known _ => ?_
    simp only [operandsBelow, andThen_iff, blt_iff] at below
    unfold Denotes at e
    rw [e, AirOp.value, known _ below.1, known _ below.2.1, known _ below.2.2]
  | .dot pairs d, below => by
    rw [checkOp, force_eq]
    refine (checkDot_sound h _ _).mono fun c e v known _ => ?_
    rw [operandsBelow, andThen_iff, blt_iff] at below
    unfold Denotes at e
    rw [e, AirOp.value, fold_pairs v f known pairs _ below.1, known _ below.2]
  | .seventh x k, below => by
    rw [checkOp, force_eq]
    refine (takeSbox_sound h _).mono fun c ⟨s, holds, ok, out⟩ v known _ => ?_
    rw [andThen_iff, beq_iff] at ok
    rw [out, holds, ok.1, has_const h ok.2, AirOp.value, known _ (blt_iff.1 below)]
    rfl
  | .inverse x, below => .pure fun v known inverses => by
    rw [AirOp.value, known _ (blt_iff.1 below)]
    exact inverses _ (.head _)

private theorem check_ops_cons (f : Nat → Nat) (op : AirOp) (ops : List AirOp) (n : Nat) :
    checkOps p l f (op :: ops) n =
      Replay.bind (fun ev => select (operandsBelow n op) (checkOp p l f (f n) op ev) none) fun out =>
        Replay.bind (fun ev => select (Nat.beq out (f n)) (force (Nat.succ n) (checkOps p l f ops) ev)
          none) fun rest => pure (inversePair f (f n) rest op) := by
  unfold checkOps
  exact force_eq (f n) fun cell =>
    Replay.bind (fun ev => select (operandsBelow n op) (checkOp p l f cell op ev) none) fun out =>
      Replay.bind (fun ev => select (Nat.beq out cell) (force (Nat.succ n) (checkOps p l f ops) ev)
        none) fun rest => pure (inversePair f cell rest op)

private theorem check_ops (h : p.Realizes l words a) {f : Nat → Nat} : ∀ (ops : List AirOp) (n : Nat),
    (checkOps p l f ops n).Ensures fun pairs => ∀ v : Nat → Ef, (∀ i < n, v i = a (f i)) →
      (∀ q ∈ pairs, a q.2 = (a q.1).inv) → ∀ i < n + ops.length, AirOp.run ops n v i = a (f i)
  | [], n => .pure fun _ known _ => known
  | op :: ops, n => by
    rw [check_ops_cons]
    refine Ensures.bind (Q := fun out => ∀ v : Nat → Ef, (∀ i < n, v i = a (f i)) →
      (∀ q ∈ inversePair f (f n) [] op, a q.2 = (a q.1).inv) → a out = op.value v)
      (ensures_select fun below => check_op h below) fun out value => ?_
    refine Ensures.bind (ensures_select fun same => (force_eq (Nat.succ n) (checkOps p l f ops) ▸
      check_ops h ops (n + 1)).mono fun rest all => And.intro same all) fun rest ⟨same, all⟩ =>
        .pure fun v known inverses i hi => ?_
    have split : (∀ q ∈ inversePair f (f n) [] op, a q.2 = (a q.1).inv) ∧
        ∀ q ∈ rest, a q.2 = (a q.1).inv := by
      cases op with
      | inverse x => exact ⟨fun q m => inverses q (List.mem_singleton.1 m ▸ .head _),
          fun q m => inverses q (.tail _ m)⟩
      | _ => exact ⟨fun _ m => (List.not_mem_nil m).elim, inverses⟩
    rw [AirOp.run]
    refine all _ (fun j hj => ?_) split.2 i (by rw [List.length_cons] at hi; omega)
    by_cases last : j = n
    · rw [ite_eq_left last, last, ← Nat.eq_of_beq_eq_true same, value v known split.1]
    · rw [ite_eq_right last]
      exact known j (by omega)

end

/-! ## Recorded runs -/

namespace DagCircuit

/-- The kernel finds every operation in the circuit, and these reciprocals. The evidence has the rows
alone, because the cells of all constants are known. -/
def replays (c : DagCircuit) (ops : List AirOp) (reciprocals : List (Nat × Nat)) : Bool :=
  (checkOps c.program c.layout c.cellOf ops 4096).run c.evidence fun pairs => pairs == reciprocals

/-- For all inputs, and any values of the reciprocals, there is an assignment that satisfies the
rows. If its reciprocals are right, it has the value of every operation. -/
theorem computes {c : DagCircuit} {ops : List AirOp} {reciprocals : List (Nat × Nat)}
    (ordered : c.orderedCheck = true) (replayed : c.replays ops reciprocals = true) (x : AirInputs)
    (y : Nat → Ef) : ∃ a, c.program.Realizes c.layout (fun _ => 0) a ∧
      (∀ i, a (INPUT_CELLS + i) = if i < 4096 then x.value i else y (i - 4096)) ∧
      ((∀ q ∈ reciprocals, a q.2 = (a q.1).inv) →
        ∀ i < 4096 + ops.length, airValue ops x i = a (c.cellOf i)) := by
  obtain ⟨a, h, inputs⟩ := realizes ordered fun i => if i < 4096 then x.value i else y (i - 4096)
  refine ⟨a, h, inputs, fun inverses => ?_⟩
  obtain ⟨pairs, same, all⟩ := run_sound replayed (check_ops h ops 4096)
  refine all x.value (fun i hi => ?_) (eq_of_beq same ▸ inverses)
  have low : Nat.ble 4096 i = false :=
    Bool.eq_false_iff.2 fun c => Nat.not_le_of_lt hi (Nat.le_of_ble_eq_true c)
  have cell : c.cellOf i = INPUT_CELLS + i := by
    rw [cellOf, low]
    rfl
  rw [cell, inputs, ite_eq_left hi]

end DagCircuit

end Rvm.Reflect
