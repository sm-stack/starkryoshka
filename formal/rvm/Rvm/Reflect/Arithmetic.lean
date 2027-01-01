import Rvm.ProgramTrace

/-! Replaying the arithmetic of a compiled verifier against its rows.

`core/rvm/src/circuit.rs` compiles an expression into gates, dots and seventh powers, and
drops what it can: a product with the zero cell, a product with the unit cell, a term that it
has computed before. The functions here repeat these decisions on addresses. Where the
compiler refers to a row, the exporter names the row (`Evidence`), and the check compares its
input wires with the expected ones. The result is the output cell. Where the compiler drops
an operation, nothing is named. So the evidence is the sequence of rows to which the compiler
refers, in the order of its calls. That includes the rows that it takes from its memo.

The evidence is not trusted. If a check succeeds and the assignment satisfies the rows of the
program (`FullProgram.Realizes`), the output cell has the value of the expression
(`checkFma_sound`, `checkDot_sound` and so on). Every theorem is about one operation, and an
expression gets its theorem from those of its operations by `Replay.Ensures.bind`. No syntax
tree of the expression exists, neither in a proof nor in the evaluation of a check. -/
namespace Rvm.Reflect

open Lean.Grind (Semiring)

/-! ## Evidence -/

/-- A reference of the compiler to one row or cell of the program. -/
inductive Evidence where
  /-- Gate `k`, counted over all lanes of the gate rows. -/
  | gate (k : Nat)
  /-- Sum `k` of the dot rows. -/
  | dot (k : Nat)
  /-- Lane `k` of the seventh power rows. -/
  | sbox (k : Nat)
  /-- Digit row `k`. -/
  | digit (k : Nat)
  /-- Cell `k` of the cells that every machine fixes. -/
  | fixed (k : Nat)
  /-- Public word `k`. -/
  | publicWord (k : Nat)
  /-- Constant `k` of the program, in cell `16 + k`. -/
  | constant (k : Nat)

/-- A check that reads evidence from the front of a list. It fails or returns a result and the
evidence that is left. -/
def Replay (α : Type) : Type := List Evidence → Option (α × List Evidence)

namespace Replay
variable {α β : Type} {m : Replay α} {f : α → Replay β} {Q Q' : α → Prop} {R : β → Prop}

instance : Monad Replay where
  pure x := fun ev => some (x, ev)
  bind m f := fun ev =>
    match m ev with
    | some (x, rest) => f x rest
    | none => none

def fail : Replay α := fun _ => none

/-- The check succeeds only if `b` holds. -/
def require (b : Bool) : Replay Unit := fun ev => bif b then some ((), ev) else none

/-- Whenever the check succeeds, its result satisfies `Q`. This says nothing if it fails. -/
def Ensures (m : Replay α) (Q : α → Prop) : Prop :=
  ∀ ev x rest, m ev = some (x, rest) → Q x

theorem Ensures.pure {x : α} (h : Q x) : Ensures (Pure.pure x) Q := by
  intro ev y rest e
  cases e
  exact h

theorem Ensures.bind (h : m.Ensures Q) (next : ∀ x, Q x → (f x).Ensures R) :
    Ensures (m >>= f) R := by
  intro ev y rest e
  have e : (match m ev with
    | some (x, rest) => f x rest
    | none => none) = some (y, rest) := e
  split at e
  · next x left first => exact next x (h ev x left first) left y rest e
  · cases e

theorem Ensures.mono (h : m.Ensures Q) (imp : ∀ x, Q x → Q' x) : m.Ensures Q' :=
  fun ev x rest e => imp x (h ev x rest e)

theorem Ensures.and (h : m.Ensures Q) (h' : m.Ensures Q') : m.Ensures fun x => Q x ∧ Q' x :=
  fun ev x rest e => ⟨h ev x rest e, h' ev x rest e⟩

theorem ensures_fail : (fail : Replay α).Ensures Q := by
  intro ev x rest e
  cases e

theorem ensures_require (b : Bool) : (require b).Ensures fun _ => b = true := by
  intro ev x rest e
  cases b
  · cases e
  · rfl

/-- The check succeeds with all of this evidence, and its result satisfies `ok`. The kernel
evaluates this. -/
def run (m : Replay α) (ev : List Evidence) (ok : α → Bool) : Bool :=
  match m ev with
  | some (x, []) => ok x
  | _ => false

theorem run_sound {ev : List Evidence} {ok : α → Bool} (h : m.run ev ok = true)
    (sound : m.Ensures Q) : ∃ x, ok x = true ∧ Q x := by
  unfold run at h
  split at h
  · next x e => exact ⟨x, h, sound ev x [] e⟩
  · cases h

end Replay

open Replay

/-! ## Values of cells -/

/-- The cell has this value. -/
def Denotes (a : Assignment) (cell : Nat) (x : Ef) : Prop := a cell = x

/-- The values of a list of cells. Past its end is the zero cell. -/
def at' (a : Assignment) (cells : List Nat) (i : Nat) : Ef := a (cells.getD i 0)

/-- A constant of the program, given by a numeral. -/
def value (v : Nat) : Ef := Ef.ofBase (Fp.ofNat v)

/-- `acc x^e` modulo `P`, by squaring, for an exponent below `2^k`. -/
def powMod : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | k + 1, x, e, acc =>
    force (Nat.mod (Nat.mul x x) 18446744069414584321) fun y =>
      bif Nat.beq (e % 2) 1 then
        force (Nat.mod (Nat.mul acc x) 18446744069414584321) (powMod k y (e / 2))
      else force (e / 2) fun e => powMod k y e acc

private theorem ofNat_mod (x y : Nat) :
    Fp.ofNat (Nat.mod (Nat.mul x y) 18446744069414584321) = Fp.ofNat x * Fp.ofNat y := by
  rw [← Fp.ofNat_mul]
  exact Fp.ext (Nat.mod_mod _ _)

theorem powMod_eq : ∀ k x e acc, e < 2 ^ k →
    Fp.ofNat (powMod k x e acc) = Fp.ofNat acc * Fp.ofNat x ^ e
  | 0, x, e, acc, h => by
    rw [Nat.lt_one_iff.1 h, powMod, Semiring.pow_zero, Semiring.mul_one]
  | k + 1, x, e, acc, h => by
    have half : e / 2 < 2 ^ k := by
      rw [Nat.pow_succ] at h
      omega
    have square : Fp.ofNat (Nat.mod (Nat.mul x x) 18446744069414584321) ^ (e / 2) =
        Fp.ofNat x ^ (2 * (e / 2)) := by
      rw [ofNat_mod, pow_mul, Semiring.pow_succ, Semiring.pow_succ, Semiring.pow_zero,
        Semiring.one_mul]
    rw [powMod]
    simp only [force_eq]
    cases odd : Nat.beq (e % 2) 1
    · rw [Bool.cond_false, powMod_eq k _ _ _ half, square]
      have : e % 2 ≠ 1 := fun c => by rw [c] at odd; cases odd
      rw [show 2 * (e / 2) = e by omega]
    · rw [Bool.cond_true, powMod_eq k _ _ _ half, square, ofNat_mod]
      have := Nat.eq_of_beq_eq_true odd
      have split : Fp.ofNat x ^ e = Fp.ofNat x ^ (2 * (e / 2)) * Fp.ofNat x := by
        rw [← Semiring.pow_succ, show 2 * (e / 2) + 1 = e by omega]
      rw [split]
      grobner

/-- `Σ a x · a y` over pairs of cells. -/
def pairSum (a : Assignment) : List (Nat × Nat) → Ef
  | [] => 0
  | q :: qs => a q.1 * a q.2 + pairSum a qs

/-- `Σ v · a x` over terms of a constant and a cell. -/
def termSum (a : Assignment) : List (Nat × Nat) → Ef
  | [] => 0
  | t :: ts => value t.1 * a t.2 + termSum a ts

/-- `Σ a x` over cells. -/
def cellSum (a : Assignment) : List Nat → Ef
  | [] => 0
  | c :: cs => a c + cellSum a cs

theorem cell_sum_eq (a : Assignment) : ∀ cells, cellSum a cells = sumTo (at' a cells) cells.length
  | [] => rfl
  | c :: cs => by
    rw [cellSum, cell_sum_eq a cs, List.length_cons, sumTo_front]
    rfl

/-! ## Rows of the program -/

section
variable (p : FullProgram) (l : Layout)

/-- Gate `k` of the program. -/
def gateAt (k : Nat) : Gate := gateLane (p.chunkAt (l.gatesRow + k / 4)) (k % 4)
/-- Sum `k` of the program. -/
def dotAt (k : Nat) : Dot := dotLane (p.chunkAt (l.dotsRow + k / 2)) (k % 2)
/-- Seventh power `k` of the program. -/
def sboxAt (k : Nat) : Sbox := sboxLane (p.chunkAt (l.sboxesRow + k / 4)) (k % 4)
/-- Digit row `k` of the program. -/
def digitAt (k : Nat) : Option DigitRow := digitFields (p.chunkAt (l.digitsRow + k))

/-- The next evidence is a gate that passes this test. The result is a cell of the gate. -/
def takeGate (ok : Gate → Bool) (cell : Gate → Nat) : Replay Nat := fun ev =>
  match ev with
  | .gate k :: rest =>
    let g := gateAt p l k
    bif Nat.blt k (4 * l.gates) && ok g then force (cell g) fun c => some (c, rest) else none
  | _ => none

/-- The next evidence is a sum that passes this test. The result is its output. -/
def takeDot (ok : Dot → Bool) : Replay Nat := fun ev =>
  match ev with
  | .dot k :: rest =>
    let d := dotAt p l k
    bif Nat.blt k (2 * l.dots) && ok d then force d.out fun c => some (c, rest) else none
  | _ => none

/-- The next evidence is a seventh power that passes this test. The result is its output. -/
def takeSbox (ok : Sbox → Bool) : Replay Nat := fun ev =>
  match ev with
  | .sbox k :: rest =>
    let s := sboxAt p l k
    bif Nat.blt k (4 * l.sboxes) && ok s then force s.out fun c => some (c, rest) else none
  | _ => none

/-- The next evidence is a digit row that passes this test. The result is its output. -/
def takeDigit (ok : DigitRow → Bool) : Replay Nat := fun ev =>
  match ev with
  | .digit k :: rest =>
    match digitAt p l k with
    | some d => bif Nat.blt k l.digits && ok d then force d.output fun c => some (c, rest) else none
    | none => none
  | _ => none

end

/-! ## Operations -/

section
variable (p : FullProgram) (l : Layout)

/-- The cell of a constant, `Circuit::base`. Zero and one are fixed cells. -/
def checkConst (v : Nat) : Replay Nat := fun ev =>
  force v fun v =>
    bif Nat.beq v 0 then some (0, ev) else
    bif Nat.beq v 1 then some (1, ev) else
    match ev with
    | .constant i :: rest =>
      bif Nat.blt i (16 * l.constants) && Nat.beq (p.constant l i) v then
        force (16 + i) fun c => some (c, rest)
      else none
    | _ => none

/-- The cell of a public word. -/
def checkPublic (i : Nat) : Replay Nat := fun ev =>
  match ev with
  | .publicWord k :: rest =>
    bif Nat.beq k i && Nat.blt k 9 then force (4 + k) fun c => some (c, rest) else none
  | _ => none

/-- One of the cells with `0`, `1`, `u` and `u²`. -/
def checkFixed (i : Nat) : Replay Nat := fun ev =>
  match ev with
  | .fixed k :: rest =>
    bif Nat.beq k i && Nat.blt k 4 then force k fun c => some (c, rest) else none
  | _ => none

/-- The same two wires, in any order. -/
def sameWires (x y x' y' : Nat) : Bool :=
  Nat.beq x x' && Nat.beq y y' || Nat.beq x y' && Nat.beq y x'

/-- `Circuit::fma`: the cell of `x y + d`. -/
def checkFma (x y d : Nat) : Replay Nat :=
  bif Nat.beq x 0 || Nat.beq y 0 then pure d else
  bif Nat.beq d 0 && Nat.beq x 1 then pure y else
  bif Nat.beq d 0 && Nat.beq y 1 then pure x else
  takeGate p l (fun g => Nat.beq g.d d && sameWires g.a g.b x y) Gate.out

/-- `Arith::mul`. -/
def checkMul (x y : Nat) : Replay Nat := checkFma p l x y 0

/-- `Arith::add`. -/
def checkAdd (x y : Nat) : Replay Nat := checkFma p l 1 x y

/-- `Arith::sub`. -/
def checkSub (x y : Nat) : Replay Nat := do
  let minus ← checkConst p l 18446744069414584320
  checkFma p l minus y x

/-- `Circuit::equal`. -/
def checkEq (x y : Nat) : Replay Unit := do
  let _ ← takeGate p l
    (fun g => Nat.beq g.a x && Nat.beq g.b 1 && Nat.beq g.d 0 && Nat.beq g.out y) Gate.out

/-- `Circuit::inverse`. The result is the cell of the inverse. -/
def checkInverse (x : Nat) : Replay Nat :=
  takeGate p l (fun g => Nat.beq g.a x && Nat.beq g.d 0 && Nat.beq g.out 1) Gate.b

/-- `Circuit::seventh`: the cell of `(x + k)^7`. -/
def checkSeventh (x k : Nat) : Replay Nat := do
  let c ← checkConst p l k
  takeSbox p l fun s => Nat.beq s.x x && Nat.beq s.y c

end

/-! ## Sums of products -/

/-- The products without the zero cell. -/
def dropZeros : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | q :: qs => bif Nat.beq q.1 0 || Nat.beq q.2 0 then dropZeros qs else q :: dropZeros qs

/-- The last element comes first. `Vec::swap_remove` fills the gap with it. -/
def lastFirst : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | q :: qs =>
    match lastFirst qs with
    | [] => [q]
    | r :: rs => r :: q :: rs

/-- Take out the first product with the unit cell, and return its other factor. -/
def takeUnit : List (Nat × Nat) → Option (Nat × List (Nat × Nat))
  | [] => none
  | q :: qs =>
    bif Nat.beq q.1 1 then some (q.2, lastFirst qs) else
    bif Nat.beq q.2 1 then some (q.1, lastFirst qs) else
    match takeUnit qs with
    | some (s, rest) => some (s, q :: rest)
    | none => none

section
variable (p : FullProgram) (l : Layout)

/-- Three products in one dot, in this order. An absent one has two zero wires. -/
def checkThree (q r s : Nat × Nat) (d : Nat) : Replay Nat :=
  takeDot p l fun g => Nat.beq g.d d && sameWires g.a₀ g.b₀ q.1 q.2 && sameWires g.a₁ g.b₁ r.1 r.2 &&
    sameWires g.a₂ g.b₂ s.1 s.2

/-- Three products at a time. A single product at the end is a gate. -/
def checkParts : List (Nat × Nat) → Nat → Replay Nat
  | [], d => pure d
  | [q], d => checkFma p l q.1 q.2 d
  | [q, r], d => checkThree p l q r (0, 0) d
  | q :: r :: s :: rest, d => do
    let out ← checkThree p l q r s d
    checkParts rest out

/-- `Circuit::dot`: the cell of `Σ x y + d`. -/
def checkDot (pairs : List (Nat × Nat)) (d : Nat) : Replay Nat :=
  let pairs := dropZeros pairs
  bif Nat.beq d 0 then
    match takeUnit pairs with
    | some (s, rest) => checkParts p l rest s
    | none => checkParts p l pairs 0
  else checkParts p l pairs d

/-- Products of the unit cell with these cells. -/
def units : List Nat → List (Nat × Nat)
  | [] => []
  | c :: cs => (1, c) :: units cs

/-- `Arith::sum`. -/
def checkSum : List Nat → Replay Nat
  | [] => pure 0
  | c :: cs => checkDot p l (units cs) c

/-- The cells of the constants of some terms, in their order. -/
def checkFactors : List (Nat × Nat) → Replay (List (Nat × Nat))
  | [] => pure []
  | t :: ts => do
    let c ← checkConst p l t.1
    let rest ← checkFactors ts
    pure ((c, t.2) :: rest)

/-- `Arith::linear`: the cell of `Σ v x + d`, for constants `v`. -/
def checkLinear (terms : List (Nat × Nat)) (d : Nat) : Replay Nat := do
  let pairs ← checkFactors p l terms
  checkDot p l pairs d

end

/-! ## Soundness -/

section
variable {p : FullProgram} {l : Layout} {words : Nat → Fp} {a : Assignment}

private theorem blt_iff {m n : Nat} : Nat.blt m n = true ↔ m < n :=
  ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

private theorem beq_iff {m n : Nat} : Nat.beq m n = true ↔ m = n :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl m⟩

theorem realizes_zero (h : p.Realizes l words a) : a 0 = 0 := h.fixed _ (.head _)
theorem realizes_one (h : p.Realizes l words a) : a 1 = 1 := h.fixed _ (.tail _ (.head _))
theorem realizes_u (h : p.Realizes l words a) : a 2 = Ef.U ∧ a 3 = Ef.U2 :=
  ⟨h.fixed _ (.tail _ (.tail _ (.head _))), h.fixed _ (.tail _ (.tail _ (.tail _ (.head _))))⟩

theorem gate_at_holds (h : p.Realizes l words a) {k : Nat} (hk : k < 4 * l.gates) :
    (gateAt p l k).Holds a :=
  h.gates (k / 4) (by omega) _ (gate_lane_mem _ _ (Nat.mod_lt _ (by decide)))

theorem dot_at_holds (h : p.Realizes l words a) {k : Nat} (hk : k < 2 * l.dots) :
    (dotAt p l k).Holds a :=
  h.dots (k / 2) (by omega) _ (dot_lane_mem _ _ (Nat.mod_lt _ (by decide)))

theorem sbox_at_holds (h : p.Realizes l words a) {k : Nat} (hk : k < 4 * l.sboxes) :
    (sboxAt p l k).Holds a :=
  h.sboxes (k / 4) (by omega) _ (sbox_lane_mem _ _ (Nat.mod_lt _ (by decide)))

theorem takeGate_sound (h : p.Realizes l words a) (ok : Gate → Bool) (cell : Gate → Nat) :
    (takeGate p l ok cell).Ensures fun c => ∃ g : Gate, g.Holds a ∧ ok g = true ∧ c = cell g := by
  intro ev x rest e
  unfold takeGate at e
  split at e
  · next k tail =>
    dsimp only at e
    rw [force_eq] at e
    cases t : Nat.blt k (4 * l.gates) && ok (gateAt p l k) <;> rw [t] at e
    · cases e
    · have ⟨lt, pass⟩ := Bool.and_eq_true _ _ ▸ t
      cases e
      exact ⟨_, gate_at_holds h (blt_iff.1 lt), pass, rfl⟩
  · cases e

theorem takeDot_sound (h : p.Realizes l words a) (ok : Dot → Bool) :
    (takeDot p l ok).Ensures fun c => ∃ g : Dot, g.Holds a ∧ ok g = true ∧ c = g.out := by
  intro ev x rest e
  unfold takeDot at e
  split at e
  · next k tail =>
    dsimp only at e
    rw [force_eq] at e
    cases t : Nat.blt k (2 * l.dots) && ok (dotAt p l k) <;> rw [t] at e
    · cases e
    · have ⟨lt, pass⟩ := Bool.and_eq_true _ _ ▸ t
      cases e
      exact ⟨_, dot_at_holds h (blt_iff.1 lt), pass, rfl⟩
  · cases e

theorem takeSbox_sound (h : p.Realizes l words a) (ok : Sbox → Bool) :
    (takeSbox p l ok).Ensures fun c => ∃ g : Sbox, g.Holds a ∧ ok g = true ∧ c = g.out := by
  intro ev x rest e
  unfold takeSbox at e
  split at e
  · next k tail =>
    dsimp only at e
    rw [force_eq] at e
    cases t : Nat.blt k (4 * l.sboxes) && ok (sboxAt p l k) <;> rw [t] at e
    · cases e
    · have ⟨lt, pass⟩ := Bool.and_eq_true _ _ ▸ t
      cases e
      exact ⟨_, sbox_at_holds h (blt_iff.1 lt), pass, rfl⟩
  · cases e

theorem takeDigit_sound (h : p.Realizes l words a) (ok : DigitRow → Bool) :
    (takeDigit p l ok).Ensures fun c => ∃ d : DigitRow, d.Holds a ∧ ok d = true ∧ c = d.output := by
  intro ev x rest e
  unfold takeDigit at e
  split at e
  · next k tail =>
    split at e
    · next d fields =>
      rw [force_eq] at e
      cases t : Nat.blt k l.digits && ok d <;> rw [t] at e
      · cases e
      · have ⟨lt, pass⟩ := Bool.and_eq_true _ _ ▸ t
        cases e
        obtain ⟨d', decode, holds⟩ := h.digits k (blt_iff.1 lt)
        obtain rfl := Option.some.inj ((digit_fields_sound fields).symm.trans decode)
        exact ⟨d, holds, pass, rfl⟩
    · cases e
  · cases e

theorem checkConst_sound (h : p.Realizes l words a) (v : Nat) :
    (checkConst p l v).Ensures fun c => Denotes a c (value v) := by
  intro ev x rest e
  unfold checkConst at e
  rw [force_eq] at e
  cases zero : Nat.beq v 0 <;> rw [zero] at e
  · cases one : Nat.beq v 1 <;> rw [one] at e
    · dsimp only [Bool.cond_false] at e
      split at e
      · next i tail =>
        rw [force_eq] at e
        cases t : Nat.blt i (16 * l.constants) && Nat.beq (p.constant l i) v <;> rw [t] at e
        · cases e
        · have ⟨lt, same⟩ := Bool.and_eq_true _ _ ▸ t
          cases e
          have := h.constants i (blt_iff.1 lt)
          rwa [beq_iff.1 same] at this
      · cases e
    · cases e
      rw [beq_iff.1 one]
      exact realizes_one h
  · cases e
    rw [beq_iff.1 zero]
    exact realizes_zero h

theorem checkPublic_sound (h : p.Realizes l words a) (i : Nat) :
    (checkPublic i).Ensures fun c => Denotes a c (Ef.ofBase (words i)) := by
  intro ev x rest e
  unfold checkPublic at e
  split at e
  · next k tail =>
    rw [force_eq] at e
    cases t : Nat.beq k i && Nat.blt k 9 <;> rw [t] at e
    · cases e
    · have ⟨same, lt⟩ := Bool.and_eq_true _ _ ▸ t
      cases e
      exact beq_iff.1 same ▸ h.publicCells k (blt_iff.1 lt)
  · cases e

theorem checkFixed_sound (h : p.Realizes l words a) (i : Nat) : (checkFixed i).Ensures fun c =>
    i < 4 ∧ Denotes a c (if i = 0 then 0 else if i = 1 then 1 else if i = 2 then Ef.U else Ef.U2) := by
  intro ev x rest e
  unfold checkFixed at e
  split at e
  · next k tail =>
    rw [force_eq] at e
    cases t : Nat.beq k i && Nat.blt k 4 <;> rw [t] at e
    · cases e
    · have ⟨same, lt⟩ := Bool.and_eq_true _ _ ▸ t
      obtain rfl := beq_iff.1 same
      cases e
      have lt := blt_iff.1 lt
      refine ⟨lt, ?_⟩
      match x, lt with
      | 0, _ => exact realizes_zero h
      | 1, _ => exact realizes_one h
      | 2, _ => exact (realizes_u h).1
      | 3, _ => exact (realizes_u h).2
  · cases e

private theorem same_wires {x y x' y' : Nat} (h : sameWires x y x' y' = true) :
    a x * a y = a x' * a y' := by
  simp only [sameWires, Bool.or_eq_true, Bool.and_eq_true, beq_iff] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Lean.Grind.CommSemiring.mul_comm _ _

theorem checkFma_sound (h : p.Realizes l words a) (x y d : Nat) :
    (checkFma p l x y d).Ensures fun c => Denotes a c (a x * a y + a d) := by
  have zero := realizes_zero h
  have one := realizes_one h
  unfold checkFma Denotes
  cases dropped : Nat.beq x 0 || Nat.beq y 0
  · cases left : Nat.beq d 0 && Nat.beq x 1
    · cases right : Nat.beq d 0 && Nat.beq y 1
      · simp only [Bool.cond_false]
        refine (takeGate_sound h _ _).mono fun c ⟨g, holds, ok, out⟩ => ?_
        have ⟨same, wires⟩ := Bool.and_eq_true _ _ ▸ ok
        rw [out, ← holds, same_wires wires, beq_iff.1 same]
      · simp only [Bool.and_eq_true, beq_iff] at right
        obtain ⟨rfl, rfl⟩ := right
        refine .pure ?_
        rw [zero, one]
        grobner
    · simp only [Bool.and_eq_true, beq_iff] at left
      obtain ⟨rfl, rfl⟩ := left
      refine .pure ?_
      rw [zero, one]
      grobner
  · simp only [Bool.or_eq_true, beq_iff] at dropped
    refine .pure ?_
    rcases dropped with rfl | rfl <;> rw [zero] <;> grobner

theorem checkMul_sound (h : p.Realizes l words a) (x y : Nat) :
    (checkMul p l x y).Ensures fun c => Denotes a c (a x * a y) :=
  (checkFma_sound h x y 0).mono fun c e => by
    unfold Denotes at e ⊢
    rw [e, realizes_zero h, Semiring.add_zero]

theorem checkAdd_sound (h : p.Realizes l words a) (x y : Nat) :
    (checkAdd p l x y).Ensures fun c => Denotes a c (a x + a y) :=
  (checkFma_sound h 1 x y).mono fun c e => by
    unfold Denotes at e ⊢
    rw [e, realizes_one h, Semiring.one_mul]

/-- The constant `-1`. -/
theorem value_minus_one : value 18446744069414584320 = -1 := by decide
theorem value_one : value 1 = 1 := rfl
theorem value_zero : value 0 = 0 := rfl

theorem checkSub_sound (h : p.Realizes l words a) (x y : Nat) :
    (checkSub p l x y).Ensures fun c => Denotes a c (a x - a y) :=
  (checkConst_sound h _).bind fun minus m => (checkFma_sound h minus y x).mono fun c e => by
    unfold Denotes at m e ⊢
    rw [e, m, value_minus_one]
    grobner

theorem checkEq_sound (h : p.Realizes l words a) (x y : Nat) :
    (checkEq p l x y).Ensures fun _ => a x = a y := by
  refine (takeGate_sound h _ _).bind fun c ⟨g, holds, ok, _⟩ => .pure ?_
  simp only [Bool.and_eq_true, beq_iff] at ok
  obtain ⟨⟨⟨rfl, unit⟩, zero⟩, rfl⟩ := ok
  have holds : _ = _ := holds
  rw [unit, zero, realizes_one h, realizes_zero h] at holds
  rw [← holds]
  grobner

theorem checkInverse_sound (h : p.Realizes l words a) (x : Nat) :
    (checkInverse p l x).Ensures fun c => a x * a c = 1 := by
  refine (takeGate_sound h _ _).mono fun c ⟨g, holds, ok, out⟩ => ?_
  simp only [Bool.and_eq_true, beq_iff] at ok
  obtain ⟨⟨rfl, zero⟩, unit⟩ := ok
  have holds : _ = _ := holds
  rw [unit, zero, realizes_one h, realizes_zero h, Semiring.add_zero] at holds
  rw [out, holds]

theorem checkSeventh_sound (h : p.Realizes l words a) (x k : Nat) :
    (checkSeventh p l x k).Ensures fun c => Denotes a c ((a x + value k) ^ 7) := by
  refine (checkConst_sound h k).bind fun c e => (takeSbox_sound h _).mono fun o ⟨g, holds, ok, out⟩ => ?_
  simp only [Bool.and_eq_true, beq_iff] at ok
  unfold Denotes at e ⊢
  rw [out, holds, ok.1, ok.2, e]

/-! ### Sums of products -/

private theorem drop_zeros (zero : a 0 = 0) : ∀ qs, pairSum a (dropZeros qs) = pairSum a qs
  | [] => rfl
  | q :: qs => by
    rw [dropZeros, pairSum]
    cases t : Nat.beq q.1 0 || Nat.beq q.2 0
    · rw [Bool.cond_false, pairSum, drop_zeros zero qs]
    · rw [Bool.cond_true, drop_zeros zero qs]
      simp only [Bool.or_eq_true, beq_iff] at t
      rcases t with t | t <;> rw [t, zero] <;> grobner

private theorem last_first : ∀ qs, pairSum a (lastFirst qs) = pairSum a qs
  | [] => rfl
  | q :: qs => by
    have ih := last_first qs
    rw [lastFirst]
    split
    · next e =>
      rw [e] at ih
      rw [pairSum, ih]
      rfl
    · next r rs e =>
      rw [e] at ih
      rw [pairSum, pairSum, pairSum, ← ih, pairSum]
      grobner

private theorem take_unit (one : a 1 = 1) : ∀ {qs : List (Nat × Nat)} {s : Nat}
    {rest : List (Nat × Nat)}, takeUnit qs = some (s, rest) → pairSum a qs = a s + pairSum a rest
  | [], _, _, h => by cases h
  | q :: qs, s, rest, h => by
    rw [takeUnit] at h
    cases left : Nat.beq q.1 1 <;> rw [left] at h
    · cases right : Nat.beq q.2 1 <;> rw [right] at h
      · rw [Bool.cond_false, Bool.cond_false] at h
        split at h
        · next s' rest' e =>
          cases h
          rw [pairSum, pairSum, take_unit one e]
          grobner
        · cases h
      · cases h
        rw [pairSum, last_first, beq_iff.1 right, one]
        grobner
    · cases h
      rw [pairSum, last_first, beq_iff.1 left, one]
      grobner

theorem checkThree_sound (h : p.Realizes l words a) (q r s : Nat × Nat) (d : Nat) :
    (checkThree p l q r s d).Ensures fun c => Denotes a c (pairSum a [q, r, s] + a d) := by
  refine (takeDot_sound h _).mono fun c ⟨g, holds, ok, out⟩ => ?_
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨same, w₀⟩, w₁⟩, w₂⟩ := ok
  unfold Denotes
  rw [out, ← holds, same_wires w₀, same_wires w₁, same_wires w₂, beq_iff.1 same]
  simp only [pairSum]
  grobner

theorem checkParts_sound (h : p.Realizes l words a) : ∀ (qs : List (Nat × Nat)) (d : Nat),
    (checkParts p l qs d).Ensures fun c => Denotes a c (pairSum a qs + a d)
  | [], d => .pure (by
    unfold Denotes
    rw [pairSum]
    grobner)
  | [q], d => (checkFma_sound h q.1 q.2 d).mono fun c e => by
    unfold Denotes at e ⊢
    rw [e, pairSum, pairSum]
    grobner
  | [q, r], d => (checkThree_sound h q r (0, 0) d).mono fun c e => by
    unfold Denotes at e ⊢
    simp only [e, pairSum, realizes_zero h]
    grobner
  | q :: r :: s :: rest, d => (checkThree_sound h q r s d).bind fun o first =>
    (checkParts_sound h rest o).mono fun c e => by
      unfold Denotes at first e ⊢
      simp only [e, first, pairSum]
      grobner

theorem checkDot_sound (h : p.Realizes l words a) (pairs : List (Nat × Nat)) (d : Nat) :
    (checkDot p l pairs d).Ensures fun c => Denotes a c (pairSum a pairs + a d) := by
  have zero := realizes_zero h
  unfold checkDot
  dsimp only
  rw [← drop_zeros zero pairs]
  cases start : Nat.beq d 0
  · exact checkParts_sound h _ d
  · obtain rfl := beq_iff.1 start
    dsimp only [Bool.cond_true]
    split
    · next s rest e =>
      refine (checkParts_sound h rest s).mono fun c o => ?_
      unfold Denotes at o ⊢
      rw [o, take_unit (realizes_one h) e, zero]
      grobner
    · exact checkParts_sound h _ 0

private theorem pair_sum_units (one : a 1 = 1) : ∀ cs, pairSum a (units cs) = cellSum a cs
  | [] => rfl
  | c :: cs => by rw [units, pairSum, cellSum, pair_sum_units one cs, one, Semiring.one_mul]

theorem checkSum_sound (h : p.Realizes l words a) : ∀ cells : List Nat,
    (checkSum p l cells).Ensures fun c => Denotes a c (cellSum a cells)
  | [] => .pure (realizes_zero h)
  | c :: cs => (checkDot_sound h (units cs) c).mono fun o e => by
    unfold Denotes at e ⊢
    rw [e, pair_sum_units (realizes_one h), cellSum]
    grobner

theorem checkFactors_sound (h : p.Realizes l words a) : ∀ terms : List (Nat × Nat),
    (checkFactors p l terms).Ensures fun pairs => pairSum a pairs = termSum a terms
  | [] => .pure rfl
  | t :: ts => (checkConst_sound h t.1).bind fun c e => (checkFactors_sound h ts).bind fun rest r =>
    .pure (by
      unfold Denotes at e
      rw [pairSum, termSum, r, e])

theorem checkLinear_sound (h : p.Realizes l words a) (terms : List (Nat × Nat)) (d : Nat) :
    (checkLinear p l terms d).Ensures fun c => Denotes a c (termSum a terms + a d) :=
  (checkFactors_sound h terms).bind fun pairs e => (checkDot_sound h pairs d).mono fun c o => by
    unfold Denotes at o ⊢
    rw [o, e]

end

end Rvm.Reflect
