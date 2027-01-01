import Rvm.Reflect.Folds
import Rvm.Reflect.Lookups
import Rvm.Reflect.ThirdRow

/-! Replaying `Relation::new` and `evaluate` of `core/rvm/src/air.rs` on the cells of a proof.

`checkAIR` repeats the whole row constraint of the machine: the lookup terms, the three rows of
a permutation and all chips. `checkAIR_sound` names its result: `Verifier.rowValue` of the proof
that the cells hold. -/
noncomputable section

namespace Rvm.Reflect

open Replay Chips
open Lean.Grind (Semiring)

/-- The columns of `opened_row` and the cells of the selectors. -/
def openedCells (sel : Nat → Nat) (π : ProofCells) : AirCells where
  sel := sel
  main i := bif Nat.blt i 64 then π.main i else 0
  next i := bif Nat.blt i 20 then π.main (64 + i) else 0

section
variable (p : FullProgram) (l : Layout)

/-- The rows of a permutation. `stop` is the cell of `Bus.stop`. -/
def checkHashRows (inner : Layout) (restarts alphas : List Nat) (c : AirCells) (stop : Nat)
    (program : Nat → Nat) : Replay (List (Nat × Nat)) := do
  let weights ← checkTransposed p l alphas
  let first ← checkFirst p l alphas weights c
  let second ← checkSecond p l alphas weights c
  let third ← checkThird p l inner restarts alphas weights c stop program
  pure [(c.sel 0, first), (c.sel 1, second), (1, third)]

/-- The rows with ports. `less` is the cell of minus one. -/
def checkPortRows (less : Nat) (alphas : List Nat) (c : AirCells) :
    Replay (List (Nat × Nat)) := do
  let ports ← checkPorts p l c
  let folds ← checkFoldRow p l alphas ports c
  let equality ← checkEqualityRow p l alphas ports c
  let dot ← checkDotRow p l less alphas ports
  let sbox ← checkSboxRow p l alphas ports c
  let gate ← checkGateRow p l alphas ports
  let fixed ← checkFixedRow p l alphas ports
  let constant ← checkConstantRow p l alphas ports c
  let digits ← checkDigitRow p l alphas c
  pure [(1, folds), (c.sel Sel.EQUALITY, equality), (c.sel Sel.DOT, dot), (c.sel Sel.SBOX, sbox),
    (c.sel Sel.GATE, gate), (c.sel Sel.FIXED, fixed), (c.sel Sel.CONSTANT, constant),
    (c.sel Sel.DIGITS, digits)]

/-- `evaluate` from the tables of powers on. -/
def checkEvaluate (inner : Layout) (restarts : List Nat) (c : AirCells) (aux program : Nat → Nat)
    (beta alphas : List Nat) (gamma publicSum : Nat) : Replay Nat := do
  let g ← checkGroups p l c
  let less ← checkConst p l 18446744069414584320
  let slots ← checkTerms p l inner c g beta gamma
  let lookups ← checkLookups p l c aux alphas publicSum slots
  let hash ← checkHashRows p l inner restarts alphas c g.stop program
  let rest ← checkPortRows p l less alphas c
  checkDot p l ((1, lookups) :: (hash ++ rest)) 0

/-- `Relation::new` and `evaluate` of `inner` with its restarts, for the cells of a proof. -/
def checkAIR (inner : Layout) (restarts : List Nat) (sel : Nat → Nat) (π : ProofCells)
    (run : RunCells) (program public' : Nat → Nat) : Replay Nat := do
  let beta ← checkTable p l run.beta 6
  let sum ← checkPublicSum p l beta run.gamma public'
  let alphas ← checkTable p l run.alpha 80
  checkEvaluate p l inner restarts (openedCells sel π) π.aux program beta alphas run.gamma sum.2

end

section
variable {p : FullProgram} {l : Layout} {words : Nat → Fp} {a : Assignment}
  {s m n : Nat → Ef} {c : AirCells} {alphas beta : List Nat} {alpha b : Ef}

theorem checkHashRows_sound (h : p.Realizes l words a) (inner : Layout) (restarts : List Nat)
    (powers : Powers a alphas alpha 82)
    (air : c.Have a s m n) {stop : Nat} (hs : a stop = Bus.stop m) (program : Nat → Nat) :
    (checkHashRows p l inner restarts alphas c stop program).Ensures fun o => pairSum a o =
      s 0 * Poseidon2.first alpha m n + s 1 * Poseidon2.second alpha m n +
      s 2 * (Poseidon2.third alpha m + alpha ^ 36 * batch alpha 4 (placed m n) +
        alpha ^ 40 * batch alpha 12 (flags s m)) + alpha ^ 52 * capacity s (thirdRow m n) alpha +
      hashEnd inner restarts s * (alpha ^ 56 * batch alpha 4 fun i => m (36 + i) - a (program i)) := by
  refine (checkTransposed_sound h powers (by decide)).bind fun weights weighted => ?_
  refine (checkFirst_sound h powers weighted air).bind fun first e₁ => ?_
  refine (checkSecond_sound h powers weighted air).bind fun second e₂ => ?_
  refine (checkThird_sound h inner restarts powers weighted air hs program).bind fun third e₃ => .pure ?_
  simp only [pairSum, e₁, e₂, e₃, air.sel 0 (by decide), air.sel 1 (by decide), realizes_one h]
  generalize Poseidon2.first alpha m n = x₁
  generalize Poseidon2.second alpha m n = x₂
  generalize Poseidon2.third alpha m = x₃
  generalize alpha ^ 36 * _ = x₄
  generalize alpha ^ 40 * _ = x₅
  generalize alpha ^ 52 * _ = x₆
  generalize alpha ^ 56 * _ = x₇
  grobner

theorem checkPortRows_sound (h : p.Realizes l words a) (powers : Powers a alphas alpha 82)
    (air : c.Have a s m n) {less : Nat} (hl : a less = -1) :
    (checkPortRows p l less alphas c).Ensures fun o => pairSum a o =
      batch alpha COUNT (folds s m n) + s Sel.DIGITS * batch alpha 47 (Digits.equation m) +
      s Sel.EQUALITY * batch alpha 8 (equality m) + s Sel.DOT * batch alpha 2 (Chips.dot m) +
      s Sel.SBOX * batch alpha 8 (sbox m) + s Sel.GATE * batch alpha 4 (gate m) +
      s Sel.FIXED * batch alpha 4 (fixed m) + s Sel.CONSTANT * batch alpha 16 (constant m) := by
  refine (checkPorts_sound h air).bind fun ports hp => ?_
  refine (checkFoldRow_sound h powers air hp).bind fun _ e₁ => ?_
  refine (checkEqualityRow_sound h powers air hp).bind fun _ e₂ => ?_
  refine (checkDotRow_sound h powers hp hl).bind fun _ e₃ => ?_
  refine (checkSboxRow_sound h powers air hp).bind fun _ e₄ => ?_
  refine (checkGateRow_sound h powers hp).bind fun _ e₅ => ?_
  refine (checkFixedRow_sound h powers hp).bind fun _ e₆ => ?_
  refine (checkConstantRow_sound h powers air hp).bind fun _ e₇ => ?_
  refine (checkDigitRow_sound h powers air).bind fun _ e₈ => .pure ?_
  simp only [pairSum, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, air.sel Sel.EQUALITY (by decide),
    air.sel Sel.DOT (by decide), air.sel Sel.SBOX (by decide), air.sel Sel.GATE (by decide),
    air.sel Sel.FIXED (by decide), air.sel Sel.CONSTANT (by decide),
    air.sel Sel.DIGITS (by decide), realizes_one h]
  generalize batch alpha COUNT _ = x₁
  generalize batch alpha 47 _ = x₂
  generalize batch alpha 8 (equality m) = x₃
  generalize batch alpha 2 _ = x₄
  generalize batch alpha 8 (sbox m) = x₅
  generalize batch alpha 4 (gate m) = x₆
  generalize batch alpha 4 (fixed m) = x₇
  generalize batch alpha 16 _ = x₈
  grobner

/-- The row constraint of `inner`, for any columns. -/
theorem checkEvaluate_sound (h : p.Realizes l words a) (inner : Layout) (restarts : List Nat)
    (air : c.Have a s m n)
    (aux program : Nat → Nat) (weights : Powers a beta b 8) (powers : Powers a alphas alpha 82)
    (gamma publicSum : Nat) :
    (checkEvaluate p l inner restarts c aux program beta alphas gamma publicSum).Ensures fun o => a o =
      Bus.rowConstraint s m n (fun i => a (program i)) (hashEnd inner restarts s)
        (Bus.lookup (fun k => (Bus.term inner s m n k).num)
          (fun k => (Bus.term inner s m n k).den b (a gamma))
          (fun k => triple (fun i => a (aux i)) (3 + 3 * k)) (triple (fun i => a (aux i)) 0)
          (triple (fun i => a (aux i)) 39) (a publicSum) (s Sel.FIRST) (s Sel.LAST)) alpha := by
  refine (checkGroups_sound h air).bind fun g groups => ?_
  refine (checkConst_sound h _).bind fun less e => ?_
  refine (checkTerms_sound h air groups weights gamma).bind fun slots terms => ?_
  refine (checkLookups_sound h air aux powers publicSum terms).bind fun _ e₁ => ?_
  refine (checkHashRows_sound h inner restarts powers air groups.stop program).bind fun hash e₂ => ?_
  refine (checkPortRows_sound h powers air (e.trans value_minus_one)).bind fun rest e₃ => ?_
  refine (checkDot_sound h _ _).mono fun o e₄ => ?_
  unfold Denotes at e₄
  rw [e₄, pairSum, pair_sum_append, e₁, e₂, e₃, realizes_one h, realizes_zero h, Bus.rowConstraint,
    Chips.evaluate]
  show _ = _ + alpha ^ 68 * batch alpha 14 _
  generalize alpha ^ 68 * batch alpha 14 _ = x₀
  generalize s 0 * _ = x₁
  generalize s 1 * _ = x₂
  generalize s 2 * _ = x₃
  generalize alpha ^ 52 * _ = x₄
  generalize hashEnd inner restarts s * _ = x₅
  generalize batch alpha COUNT _ = x₆
  generalize s Sel.DIGITS * _ = x₇
  generalize s Sel.EQUALITY * _ = x₈
  generalize s Sel.DOT * _ = x₉
  generalize s Sel.SBOX * _ = y₀
  generalize s Sel.GATE * _ = y₁
  generalize s Sel.FIXED * _ = y₂
  generalize s Sel.CONSTANT * _ = y₃
  grobner

/-- The result is the value of the opened row, with a witness for each of the nine inverses in
the sum of the public words. -/
theorem checkAIR_sound (h : p.Realizes l words a) (inner : Layout) (restarts : List Nat) {sel : Nat → Nat}
    (π : ProofCells) (run : RunCells) (o : Openings) (program public' : Nat → Nat)
    (selectors : ∀ i < 24, a (sel i) = markedAtPoint inner restarts (run.run a).point i) :
    (checkAIR p l inner restarts sel π run program public').Ensures fun out => ∃ inverse : Nat → Ef,
      (∀ i < 9, (Bus.publicTerm (fun i => a (public' i)) i).den (run.run a).beta (run.run a).gamma *
        inverse i = 1) ∧
      Denotes a out (Verifier.rowValue inner restarts (fun i => a (program i)) (π.proof a o) (run.run a)
        (sumTo inverse 9)) := by
  have air : (openedCells sel π).Have a (markedAtPoint inner restarts (run.run a).point)
      (Verifier.openedMain (π.proof a o)) (Verifier.openedNext (π.proof a o)) := by
    have pick (i k : Nat) (cell : Nat) : a (bif Nat.blt i k then cell else 0) =
        if i < k then a cell else 0 := by
      by_cases lt : i < k
      · rw [show Nat.blt i k = true from Nat.ble_eq_true_of_le lt, ite_eq_left lt, Bool.cond_true]
      · rw [show Nat.blt i k = false from
          Bool.eq_false_iff.2 fun e => lt (Nat.le_of_ble_eq_true e), ite_eq_right lt,
          Bool.cond_false, realizes_zero h]
    exact ⟨selectors, fun i => pick i 64 _, fun i => pick i 20 _⟩
  refine (checkTable_sound h run.beta 6).bind fun beta weights => ?_
  refine (checkPublicSum_sound h weights run.gamma public').bind fun sum ⟨inverse, one, e⟩ => ?_
  refine (checkTable_sound h run.alpha 80).bind fun alphas powers => ?_
  refine (checkEvaluate_sound h inner restarts air π.aux program weights powers run.gamma sum.2).mono
    fun out value => ⟨inverse, one, ?_⟩
  rw [e] at value
  have beta' : (run.run a).beta = a run.beta := rfl
  have gamma' : (run.run a).gamma = a run.gamma := rfl
  have alpha' : (run.run a).alpha = a run.alpha := rfl
  have aux' : (π.proof a o).aux = fun i => a (π.aux i) := rfl
  unfold Denotes
  rw [value]
  simp only [Verifier.rowValue, Verifier.openedLookups, beta', gamma',
    alpha', aux']

end

end Rvm.Reflect
