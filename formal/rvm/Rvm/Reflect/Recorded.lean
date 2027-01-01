import Rvm.Reflect.Air
import Rvm.Reflect.Operations
import Rvm.Reflect.Selectors

/-! What the recorded runs of `air.rs` compute, for any circuit that passes the checks.

`Rvm.Reflect.Operations` gives every operation a cell of a circuit with its value. The checks
for the recursive verifier find `Relation::new`, the selectors and `evaluate` in the rows of a
program, and here they find them in the rows of this circuit. Both together say that a result of
the recorded run is the value of the formula in Lean, for all inputs. -/
noncomputable section

namespace Rvm.Reflect

open Replay Spec
open Lean.Grind (Semiring)

/-! ## Inputs -/

/-- The cell of input `i` of a kind. -/
def inputCell (kind i : Nat) : Nat := INPUT_CELLS + (16 * i + kind)

/-- The cells of the selectors and of the columns of a row. -/
def rowCells : AirCells := ⟨inputCell 3, inputCell 0, inputCell 1⟩

private theorem input_value (x : AirInputs) {k : Nat} (i : Nat) (hk : k < 16) :
    x.value (16 * i + k) = x.ofKind k i := by
  rw [AirInputs.value, show (16 * i + k) / 16 = i by omega, show (16 * i + k) % 16 = k by omega]

/-- All inputs are in their cells, if the cells of the reciprocals have the values of the names
that they would have. -/
private theorem input_cell {a : Assignment} {x : AirInputs} (inputs : ∀ i, a (INPUT_CELLS + i) =
    if i < 4096 then x.value i else x.value (4096 + (i - 4096))) {k : Nat} (hk : k < 16) (i : Nat) :
    a (inputCell k i) = x.ofKind k i := by
  rw [inputCell, inputs, ← input_value x i hk]
  split
  · rfl
  · rw [Nat.add_sub_cancel' (by omega)]

/-- The cells of `1, x, …, x^(n - 1)`, if the inputs are these powers. -/
private theorem powers_of_cells {a : Assignment} {f : Nat → Nat} {n : Nat} {x : Ef}
    (h : ∀ i < n, a (f i) = x ^ i) : Powers a (cells f n) x n :=
  ⟨cells_length f n, fun i hi => (at_cells f hi).trans (h i hi)⟩

/-- The values of a list of names. -/
private theorem at_names {a : Assignment} {f : Nat → Nat} {cs names : List Nat} {i : Nat}
    (same : (cs == names.map f) = true) (hi : i < names.length) :
    at' a cs i = a (f (names.getD i 0)) := by
  rw [eq_of_beq same, at', nth_eq_get, List.getElem?_map,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

namespace DagCircuit

/-! ## The constraint of a row -/

/-- The kernel finds these operations and `evaluate` of this machine in the same rows, with the
result in the same cell. The evidence has what this machine uses, in the order of the compiler. -/
def evaluates (c : DagCircuit) (ops : List AirOp) (out : Nat) (l : Layout) (restarts : List Nat)
    (evidence : List Evidence) : Bool :=
  (checkEvaluate c.program c.layout l restarts rowCells (inputCell 2) (inputCell 4)
    (cells (inputCell 6) 8) (cells (inputCell 5) 82) (inputCell 7 0) (inputCell 7 1)).run evidence
      fun cell => Nat.beq cell (c.cellOf out) && Nat.blt out (4096 + ops.length)

theorem evaluates_sound {c : DagCircuit} {ops : List AirOp} {out : Nat} {l : Layout}
    {restarts : List Nat} {evidence : List Evidence} (ordered : c.orderedCheck = true)
    (replayed : c.replays ops [] = true)
    (evaluated : c.evaluates ops out l restarts evidence = true) (x : AirInputs)
    (alphas : ∀ i < 82, x.alphas i = x.alpha ^ i) (betas : ∀ i < 8, x.betas i = x.beta ^ i) :
    airValue ops x out = Bus.rowConstraint x.selectors x.main x.next x.program
      (hashEnd l restarts x.selectors)
      (Bus.lookup (fun k => (Bus.term l x.selectors x.main x.next k).num)
        (fun k => (Bus.term l x.selectors x.main x.next k).den x.beta x.gamma)
        (fun k => triple x.aux (3 + 3 * k)) (triple x.aux 0) (triple x.aux 39) x.publicSum
        (x.selectors Sel.FIRST) (x.selectors Sel.LAST)) x.alpha := by
  obtain ⟨a, h, inputs, values⟩ := computes ordered replayed x fun i => x.value (4096 + i)
  have input {k : Nat} (hk : k < 16) := input_cell inputs hk
  have row : rowCells.Have a x.selectors x.main x.next :=
    ⟨fun i _ => input (k := 3) (by decide) i, input (k := 0) (by decide), input (k := 1) (by decide)⟩
  have alpha : Powers a (cells (inputCell 5) 82) x.alpha 82 :=
    powers_of_cells fun i hi => (input (by decide) i).trans (alphas i hi)
  have beta : Powers a (cells (inputCell 6) 8) x.beta 8 :=
    powers_of_cells fun i hi => (input (by decide) i).trans (betas i hi)
  have program : (fun i => a (inputCell 4 i)) = x.program := funext (input (by decide))
  have aux : (fun i => a (inputCell 2 i)) = x.aux := funext (input (by decide))
  have gamma : a (inputCell 7 0) = x.gamma := input (by decide) 0
  have sum : a (inputCell 7 1) = x.publicSum := input (by decide) 1
  obtain ⟨cell, same, value⟩ := run_sound evaluated
    (checkEvaluate_sound h l restarts row (inputCell 2) (inputCell 4) beta alpha (inputCell 7 0)
      (inputCell 7 1))
  rw [Bool.and_eq_true] at same
  rw [values (fun _ m => (List.not_mem_nil m).elim) out (Nat.le_of_ble_eq_true same.2),
    ← Nat.eq_of_beq_eq_true same.1, value, program, aux, gamma, sum]

/-! ## The selectors -/

/-- The same for the selectors of a machine at a point. -/
def selects (c : DagCircuit) (ops : List AirOp) (out : List Nat) (l : Layout) (restarts : List Nat)
    (evidence : List Evidence) : Bool :=
  (checkMarked c.program c.layout l restarts (inputCell 9)).run evidence fun cs =>
    cs == out.map c.cellOf && (Nat.beq out.length 24 && out.all fun v => Nat.blt v (4096 + ops.length))

theorem selects_sound {c : DagCircuit} {ops : List AirOp} {out : List Nat} {l : Layout}
    {restarts : List Nat} {evidence : List Evidence} (ordered : c.orderedCheck = true)
    (replayed : c.replays ops [] = true) (selected : c.selects ops out l restarts evidence = true)
    (x : AirInputs) :
    ∀ i < 24, airValue ops x (out.getD i 0) = markedAtPoint l restarts x.point i := by
  obtain ⟨a, h, inputs, values⟩ := computes ordered replayed x fun i => x.value (4096 + i)
  have point : (fun i => a (inputCell 9 i)) = x.point := funext (input_cell inputs (by decide))
  obtain ⟨cs, same, _, all⟩ := run_sound selected (checkMarked_sound h l restarts (inputCell 9))
  simp only [Bool.and_eq_true] at same
  obtain ⟨same, size, below⟩ := same
  have size := Nat.eq_of_beq_eq_true size
  intro i hi
  have hi' : i < out.length := size ▸ hi
  have lt : out.getD i 0 < 4096 + ops.length := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    exact Nat.le_of_ble_eq_true (List.all_eq_true.1 below _ (List.getElem_mem hi'))
  rw [values (fun _ m => (List.not_mem_nil m).elim) _ lt, ← at_names (a := a) same hi', all i hi, point]

/-! ## The relation -/

/-- The operand of reciprocal `i`. -/
def denominator (ops : List AirOp) (i : Nat) : Nat :=
  (ops.filterMap fun op => match op with
    | .inverse x => some x
    | _ => none).getD i 0

/-- The cells of the nine reciprocals, which are inputs of the circuit. -/
def reciprocals (c : DagCircuit) (ops : List AirOp) : List (Nat × Nat) :=
  (List.range 9).map fun i => (c.cellOf (denominator ops i), INPUT_CELLS + (4096 + i))

/-- `Relation::new`: the cells of the denominators, and of the powers of `beta`, the powers of
`alpha` and the public sum. -/
def checkRelation (p : FullProgram) (l : Layout) : Replay (List Nat × List Nat) := do
  let beta ← checkTable p l (inputCell 7 2) 6
  let dens ← checkList (fun i => checkPublicDen p l beta (inputCell 7 0) (inputCell 8 i) i) 9 0
  let sum ← checkSum p l (cells (fun i => INPUT_CELLS + (4096 + i)) 9)
  let alpha ← checkTable p l (inputCell 7 3) 80
  pure (dens, beta ++ (alpha ++ [sum]))

/-- The same for `Relation::new`. -/
def relates (c : DagCircuit) (ops : List AirOp) (out : List Nat) (evidence : List Evidence) : Bool :=
  (checkRelation c.program c.layout).run evidence fun r =>
    r.1 == cells (fun i => c.cellOf (denominator ops i)) 9 && (r.2 == out.map c.cellOf &&
      (Nat.beq out.length 91 && out.all fun v => Nat.blt v (4096 + ops.length)))

theorem relates_sound {c : DagCircuit} {ops : List AirOp} {out : List Nat} {evidence : List Evidence}
    (ordered : c.orderedCheck = true) (replayed : c.replays ops (c.reciprocals ops) = true)
    (related : c.relates ops out evidence = true) (x : AirInputs) :
    (∀ i < 8, airValue ops x (out.getD i 0) = x.beta ^ i) ∧
    (∀ i < 82, airValue ops x (out.getD (8 + i) 0) = x.alpha ^ i) ∧
    airValue ops x (out.getD 90 0) = Bus.publicSum x.beta x.gamma x.words := by
  let den := fun i => (Bus.publicTerm x.words i).den x.beta x.gamma
  obtain ⟨a, h, inputs, values⟩ := computes ordered replayed x fun i => (den i).inv
  have input {k i : Nat} (hk : k < 16) (lt : i < 255) : a (inputCell k i) = x.ofKind k i := by
    rw [inputCell, inputs, ite_eq_left (by omega), input_value x i hk]
  have gamma : a (inputCell 7 0) = x.gamma := input (by decide) (by decide)
  have beta : a (inputCell 7 2) = x.beta := input (by decide) (by decide)
  have alpha : a (inputCell 7 3) = x.alpha := input (by decide) (by decide)
  have inverse (i : Nat) : a (INPUT_CELLS + (4096 + i)) = (den i).inv := by
    rw [inputs, ite_eq_right (by omega), Nat.add_sub_cancel_left]
  have sound : (checkRelation c.program c.layout).Ensures fun r =>
      (∀ i < 9, at' a r.1 i = den i) ∧ (∀ i < 8, at' a r.2 i = x.beta ^ i) ∧
      (∀ i < 82, at' a r.2 (8 + i) = x.alpha ^ i) ∧ at' a r.2 90 = sumTo (fun i => (den i).inv) 9 := by
    refine (checkTable_sound h _ 6).bind fun bs hb => ?_
    refine (checkList_all (a := a) (g := den) 9 fun i hi =>
      (checkPublicDen_sound h hb _ (inputCell 8) i).mono fun c e => ?_).bind fun ds ⟨_, hd⟩ => ?_
    · rw [← e, gamma, beta]
      have word : a (inputCell 8 i) = x.words i := input (by decide) (by omega)
      show (Bus.publicTerm _ i).den _ _ = (Bus.publicTerm _ i).den _ _
      simp only [Bus.publicTerm, word]
    refine (checkSum_sound h _).bind fun sum e => ?_
    refine (checkTable_sound h _ 80).bind fun as ha => .pure ⟨hd, fun i hi => ?_, fun i hi => ?_, ?_⟩
    · rw [at_append_left (by rw [hb.length]; exact hi), hb.all i hi, beta]
    · have size : bs.length = 8 := hb.length
      rw [← size, at_append_right, at_append_left (by rw [ha.length]; exact hi), ha.all i hi, alpha]
    · have size : bs.length = 8 := hb.length
      have size' : as.length = 82 := ha.length
      rw [show 90 = bs.length + (as.length + 0) by rw [size, size'], at_append_right, at_append_right]
      refine Eq.trans e ?_
      rw [cell_sum_eq, cells_length]
      exact sumTo_congr fun i hi => (at_cells _ hi).trans (inverse i)
  obtain ⟨r, same, dens, betas, alphas, sum⟩ := run_sound related sound
  simp only [Bool.and_eq_true] at same
  obtain ⟨first, same, size, below⟩ := same
  have size := Nat.eq_of_beq_eq_true size
  have right : ∀ q ∈ c.reciprocals ops, a q.2 = (a q.1).inv := fun q m => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 m
    have hi := List.mem_range.1 hi
    have := dens i hi
    rw [eq_of_beq first, at_cells _ hi] at this
    rw [inverse, this]
  have value {i : Nat} (hi : i < 91) : airValue ops x (out.getD i 0) = at' a r.2 i := by
    have hi' : i < out.length := size ▸ hi
    have lt : out.getD i 0 < 4096 + ops.length := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
      exact Nat.le_of_ble_eq_true (List.all_eq_true.1 below _ (List.getElem_mem hi'))
    rw [values right _ lt, at_names same hi']
  exact ⟨fun i hi => (value (by omega)).trans (betas i hi),
    fun i hi => (value (by omega)).trans (alphas i hi), (value (by decide)).trans sum⟩

end DagCircuit

end Rvm.Reflect
