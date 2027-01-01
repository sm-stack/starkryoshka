import Rvm.ProgramTrace
import Rvm.Reflect.Evidence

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
noncomputable section

namespace Rvm.Reflect

open Lean.Grind (Semiring)

/-! ## Evidence -/

/-- A check that reads evidence from the front of a list. It fails or returns a result and the
evidence that is left. -/
def Replay (α : Type) : Type := List Evidence → Option (α × List Evidence)

namespace Replay
variable {α β : Type} {m : Replay α} {f : α → Replay β} {Q Q' : α → Prop} {R : β → Prop}

/-- One check after another. -/
protected def bind (m : Replay α) (f : α → Replay β) : Replay β := fun ev =>
  Option.rec (motive := fun _ => Option (β × List Evidence)) none
    (Prod.rec (motive := fun _ => Option (β × List Evidence)) f) (m ev)

instance : Monad Replay where
  pure x := fun ev => some (x, ev)
  bind := Replay.bind

def fail : Replay α := fun _ => none

/-- The check succeeds only if `b` holds. -/
def require (b : Bool) : Replay Unit := fun ev => select b (some ((), ev)) none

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
  have e : Replay.bind m f ev = some (y, rest) := e
  unfold Replay.bind at e
  cases first : m ev with
  | none => rw [first] at e; cases e
  | some r => rw [first] at e; exact next r.1 (h ev r.1 r.2 first) r.2 y rest e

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
def at' (a : Assignment) (cells : List Nat) (i : Nat) : Ef := a (nth 0 cells i)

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
def gateAt (k : Nat) : Gate := gateLane (p.chunkAt (Nat.add l.gatesRow (Nat.div k 4))) (Nat.mod k 4)
/-- Sum `k` of the program. -/
def dotAt (k : Nat) : Dot := dotLane (p.chunkAt (Nat.add l.dotsRow (Nat.div k 2))) (Nat.mod k 2)
/-- Seventh power `k` of the program. -/
def sboxAt (k : Nat) : Sbox :=
  sboxLane (p.chunkAt (Nat.add l.sboxesRow (Nat.div k 4))) (Nat.mod k 4)
/-- Digit row `k` of the program. -/
def digitAt (k : Nat) : Option DigitRow := digitFields (p.chunkAt (l.digitsRow + k))

/-- The result `c` and the evidence that is left, if the test holds. -/
def keep (ok : Bool) (c : Nat) (rest : List Evidence) : Option (Nat × List Evidence) :=
  select ok (force c fun c => some (c, rest)) none

/-- A check that reads the next evidence. `on` has one case for each kind of evidence. -/
def readNext (on : List Evidence → Evidence → Option (Nat × List Evidence)) : Replay Nat :=
  List.rec (motive := fun _ => Option (Nat × List Evidence)) none fun e rest _ => on rest e

/-- The next evidence is a gate that passes this test. The result is a cell of the gate. -/
def takeGate (ok : Gate → Bool) (cell : Gate → Nat) : Replay Nat := readNext fun rest =>
  Evidence.rec (motive := fun _ => Option (Nat × List Evidence))
    (fun k => keep (andThen (Nat.blt k (Nat.mul 4 l.gates)) (ok (gateAt p l k)))
      (cell (gateAt p l k)) rest)
    (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => none)

/-- The next evidence is a sum that passes this test. The result is its output. -/
def takeDot (ok : Dot → Bool) : Replay Nat := readNext fun rest =>
  Evidence.rec (motive := fun _ => Option (Nat × List Evidence)) (fun _ => none)
    (fun k => keep (andThen (Nat.blt k (Nat.mul 2 l.dots)) (ok (dotAt p l k))) (dotAt p l k).out rest)
    (fun _ => none) (fun _ => none) (fun _ => none)

/-- The next evidence is a seventh power that passes this test. The result is its output. -/
def takeSbox (ok : Sbox → Bool) : Replay Nat := readNext fun rest =>
  Evidence.rec (motive := fun _ => Option (Nat × List Evidence)) (fun _ => none) (fun _ => none)
    (fun k => keep (andThen (Nat.blt k (Nat.mul 4 l.sboxes)) (ok (sboxAt p l k)))
      (sboxAt p l k).out rest)
    (fun _ => none) (fun _ => none)

/-- The next evidence is a digit row that passes this test. The result is its output. -/
def takeDigit (ok : DigitRow → Bool) : Replay Nat := readNext fun rest =>
  Evidence.rec (motive := fun _ => Option (Nat × List Evidence)) (fun _ => none) (fun _ => none)
    (fun _ => none)
    (fun k => Option.rec (motive := fun _ => Option (Nat × List Evidence)) none
      (fun d => keep (andThen (Nat.blt k l.digits) (ok d)) d.output rest) (digitAt p l k))
    (fun _ => none)

end

/-! ## Operations -/

section
variable (p : FullProgram) (l : Layout)

/-- The cell of a constant, `Circuit::base`. Zero and one are fixed cells. They, `u`, `u²` and
the public words have the same address in every program, so a use of one is no reference to a
row and reads no evidence. `realizes_zero`, `realizes_one`, `realizes_u` and
`FullProgram.Realizes.publicCells` have their values. -/
def checkConst (v : Nat) : Replay Nat := fun ev => force v fun v =>
  select (Nat.beq v 0) (some (0, ev)) (select (Nat.beq v 1) (some (1, ev)) (readNext (fun rest =>
    Evidence.rec (motive := fun _ => Option (Nat × List Evidence)) (fun _ => none) (fun _ => none)
      (fun _ => none) (fun _ => none)
      (fun i => keep (andThen (Nat.blt i (Nat.mul 16 l.constants))
        (Nat.beq (p.wordAt (Nat.add l.constantsRow (Nat.div i 4)) (Nat.mod i 4)) v))
        (Nat.add 16 i) rest)) ev))

/-- The word of gate `k`: its wires `a`, `b`, `d` and `out` with 16 bits each, from the lowest. -/
def gateWord (k : Nat) : Nat := Nat.mod (p.wordAt (Nat.add l.gatesRow (Nat.div k 4))
  (Nat.mod (Nat.succ (Nat.mod k 4)) 4)) 18446744069414584321

/-- These 48 bits are the wires `x`, `y` and `d`, with the first two in any order. -/
def sameWires (bits x y d : Nat) : Bool :=
  orElse (Nat.beq bits (Nat.add x (Nat.add (Nat.mul 65536 y) (Nat.mul 4294967296 d))))
    (Nat.beq bits (Nat.add y (Nat.add (Nat.mul 65536 x) (Nat.mul 4294967296 d))))

/-- The next evidence is the gate `x y + d`. The kernel compares its wires as one numeral. -/
def takeProduct (x y d : Nat) : Replay Nat := readNext fun rest =>
  Evidence.rec (motive := fun _ => Option (Nat × List Evidence))
    (fun k => force (gateWord p l k) fun w => keep (andThen (Nat.blt k (Nat.mul 4 l.gates))
      (andThen (Nat.ble (Nat.lor x y) 65535) (sameWires (Nat.mod w 281474976710656) x y d)))
        (Nat.div w 281474976710656) rest)
    (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => none)

/-- `Circuit::fma`: the cell of `x y + d`. -/
def checkFma (x y d : Nat) : Replay Nat :=
  select (Nat.beq (Nat.mul x y) 0) (pure d) (select (Nat.beq d 0)
    (select (Nat.beq x 1) (pure y) (select (Nat.beq y 1) (pure x) (takeProduct p l x y d)))
    (takeProduct p l x y d))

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
    (fun g => andThen (Nat.beq g.a x) (andThen (Nat.beq g.b 1) (andThen (Nat.beq g.d 0)
      (Nat.beq g.out y)))) Gate.out

/-- `Circuit::inverse`. The result is the cell of the inverse. -/
def checkInverse (x : Nat) : Replay Nat :=
  takeGate p l (fun g => andThen (Nat.beq g.a x) (andThen (Nat.beq g.d 0) (Nat.beq g.out 1))) Gate.b

/-- `Circuit::seventh`: the cell of `(x + k)^7`. -/
def checkSeventh (x k : Nat) : Replay Nat := do
  let c ← checkConst p l k
  takeSbox p l fun s => andThen (Nat.beq s.x x) (Nat.beq s.y c)

end

/-! ## Sums of products -/

/-- The products without the zero cell. -/
def dropZeros (qs : List (Nat × Nat)) : List (Nat × Nat) :=
  List.rec (motive := fun _ => List (Nat × Nat)) []
    (fun q _ rest => select (Nat.beq (Nat.mul q.1 q.2) 0) rest (q :: rest)) qs

/-- The last element comes first. `Vec::swap_remove` fills the gap with it. -/
def lastFirst (qs : List (Nat × Nat)) : List (Nat × Nat) :=
  List.rec (motive := fun _ => List (Nat × Nat)) []
    (fun q _ rest => List.rec (motive := fun _ => List (Nat × Nat)) [q]
      (fun r rs _ => r :: q :: rs) rest) qs

/-- Take out the first product with the unit cell, and return its other factor. -/
def takeUnit (qs : List (Nat × Nat)) : Option (Nat × List (Nat × Nat)) :=
  List.rec (motive := fun _ => Option (Nat × List (Nat × Nat))) none
    (fun q qs rest => select (Nat.beq q.1 1) (some (q.2, lastFirst qs))
      (select (Nat.beq q.2 1) (some (q.1, lastFirst qs))
        (Option.rec (motive := fun _ => Option (Nat × List (Nat × Nat))) none
          (fun r => some (r.1, q :: r.2)) rest))) qs

section
variable (p : FullProgram) (l : Layout)

/-- Word `i` of sum `k`, which has four of its wires: the first factors of two products and then
`a₂`, `b₂`, `d` and `out`. -/
def dotWord (k i : Nat) : Nat := Nat.mod (p.wordAt (Nat.add l.dotsRow (Nat.div k 2))
  (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod k 2)) i) 4)) 18446744069414584321

/-- These 32 bits are the two factors, in any order. -/
def samePair (bits : Nat) (q : Nat × Nat) : Bool :=
  orElse (Nat.beq bits (Nat.add q.1 (Nat.mul 65536 q.2)))
    (Nat.beq bits (Nat.add q.2 (Nat.mul 65536 q.1)))

/-- All factors are 16-bit numerals. -/
def smallPairs (q r s : Nat × Nat) : Bool :=
  Nat.ble (Nat.lor (Nat.lor q.1 q.2) (Nat.lor (Nat.lor r.1 r.2) (Nat.lor s.1 s.2))) 65535

/-- Three products in one dot, in this order. An absent one has two zero wires. The kernel
compares the wires of a product as one numeral. -/
def checkThree (q r s : Nat × Nat) (d : Nat) : Replay Nat := readNext fun rest =>
  Evidence.rec (motive := fun _ => Option (Nat × List Evidence)) (fun _ => none)
    (fun k => force (dotWord p l k 1) fun v => force (dotWord p l k 2) fun w =>
      keep (andThen (Nat.blt k (Nat.mul 2 l.dots)) (andThen (smallPairs q r s)
        (andThen (samePair (Nat.mod v 4294967296) q) (andThen (samePair (Nat.div v 4294967296) r)
          (andThen (samePair (Nat.mod w 4294967296) s)
            (Nat.beq (Nat.mod (Nat.div w 4294967296) 65536) d))))))
        (Nat.div w 281474976710656) rest)
    (fun _ => none) (fun _ => none) (fun _ => none)

/-- `checkParts` after the products `before`, of which there are at most two. The last one comes
first. -/
def partsAfter (qs : List (Nat × Nat)) : List (Nat × Nat) → Nat → Replay Nat :=
  List.rec (motive := fun _ => List (Nat × Nat) → Nat → Replay Nat)
    (fun before d => List.rec (motive := fun _ => Replay Nat) (pure d)
      (fun r before _ => List.rec (motive := fun _ => Replay Nat) (checkFma p l r.1 r.2 d)
        (fun q _ _ => checkThree p l q r (0, 0) d) before) before)
    (fun s _ next before d => List.rec (motive := fun _ => Replay Nat) (next [s] d)
      (fun r before _ => List.rec (motive := fun _ => Replay Nat) (next [s, r] d)
        (fun q _ _ => do
          let out ← checkThree p l q r s d
          next [] out) before) before) qs

/-- Three products at a time. A single product at the end is a gate. -/
def checkParts (qs : List (Nat × Nat)) (d : Nat) : Replay Nat := partsAfter p l qs [] d

/-- `Circuit::dot`: the cell of `Σ x y + d`. -/
def checkDot (pairs : List (Nat × Nat)) (d : Nat) : Replay Nat :=
  select (Nat.beq d 0)
    (Option.rec (motive := fun _ => Replay Nat) (checkParts p l (dropZeros pairs) 0)
      (fun r => checkParts p l r.2 r.1) (takeUnit (dropZeros pairs)))
    (checkParts p l (dropZeros pairs) d)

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

private theorem keep_some {ok : Bool} {c x : Nat} {rest left : List Evidence}
    (e : keep ok c rest = some (x, left)) : ok = true ∧ x = c := by
  rw [keep, force_eq] at e
  cases ok
  · cases e
  · cases e
    exact ⟨rfl, rfl⟩

theorem takeGate_sound (h : p.Realizes l words a) (ok : Gate → Bool) (cell : Gate → Nat) :
    (takeGate p l ok cell).Ensures fun c => ∃ g : Gate, g.Holds a ∧ ok g = true ∧ c = cell g := by
  intro ev x rest e
  match ev with
  | .gate k :: _ =>
    have ⟨t, out⟩ := keep_some e
    have ⟨lt, pass⟩ := andThen_iff.1 t
    exact ⟨_, gate_at_holds h (blt_iff.1 lt), pass, out⟩
  | [] | .dot _ :: _ | .sbox _ :: _ | .digit _ :: _ | .constant _ :: _ => cases e

theorem takeDot_sound (h : p.Realizes l words a) (ok : Dot → Bool) :
    (takeDot p l ok).Ensures fun c => ∃ g : Dot, g.Holds a ∧ ok g = true ∧ c = g.out := by
  intro ev x rest e
  match ev with
  | .dot k :: _ =>
    have ⟨t, out⟩ := keep_some e
    have ⟨lt, pass⟩ := andThen_iff.1 t
    exact ⟨_, dot_at_holds h (blt_iff.1 lt), pass, out⟩
  | [] | .gate _ :: _ | .sbox _ :: _ | .digit _ :: _ | .constant _ :: _ => cases e

theorem takeSbox_sound (h : p.Realizes l words a) (ok : Sbox → Bool) :
    (takeSbox p l ok).Ensures fun c => ∃ g : Sbox, g.Holds a ∧ ok g = true ∧ c = g.out := by
  intro ev x rest e
  match ev with
  | .sbox k :: _ =>
    have ⟨t, out⟩ := keep_some e
    have ⟨lt, pass⟩ := andThen_iff.1 t
    exact ⟨_, sbox_at_holds h (blt_iff.1 lt), pass, out⟩
  | [] | .gate _ :: _ | .dot _ :: _ | .digit _ :: _ | .constant _ :: _ => cases e

theorem takeDigit_sound (h : p.Realizes l words a) (ok : DigitRow → Bool) :
    (takeDigit p l ok).Ensures fun c => ∃ d : DigitRow, d.Holds a ∧ ok d = true ∧ c = d.output := by
  intro ev x rest e
  match ev with
  | .digit k :: left =>
    have e : Option.rec (motive := fun _ => Option (Nat × List Evidence)) none
      (fun d => keep (andThen (Nat.blt k l.digits) (ok d)) d.output left) (digitAt p l k) =
        some (x, rest) := e
    cases fields : digitAt p l k with
    | none => rw [fields] at e; cases e
    | some d =>
      rw [fields] at e
      have ⟨t, out⟩ := keep_some e
      have ⟨lt, pass⟩ := andThen_iff.1 t
      obtain ⟨d', decode, holds⟩ := h.digits k (blt_iff.1 lt)
      obtain rfl := Option.some.inj ((digit_fields_sound fields).symm.trans decode)
      exact ⟨d, holds, pass, out⟩
  | [] | .gate _ :: _ | .dot _ :: _ | .sbox _ :: _ | .constant _ :: _ => cases e

theorem checkConst_sound (h : p.Realizes l words a) (v : Nat) :
    (checkConst p l v).Ensures fun c => Denotes a c (value v) := by
  intro ev x rest e
  rw [checkConst, force_eq, select_eq, select_eq] at e
  cases zero : Nat.beq v 0 <;> rw [zero] at e
  · cases one : Nat.beq v 1 <;> rw [one] at e
    · match ev with
      | .constant i :: _ =>
        have ⟨t, out⟩ := keep_some e
        have ⟨lt, same⟩ := andThen_iff.1 t
        have same : p.constant l i = v :=
          (p.wordAt_eq _ (Nat.mod_lt _ (by decide))).symm.trans (beq_iff.1 same)
        have := h.constants i (blt_iff.1 lt)
        rw [same] at this
        rw [out]
        exact this
      | [] | .gate _ :: _ | .dot _ :: _ | .sbox _ :: _ | .digit _ :: _ => cases e
    · cases e
      rw [beq_iff.1 one]
      exact realizes_one h
  · cases e
    rw [beq_iff.1 zero]
    exact realizes_zero h

private theorem lor_lt {x y n : Nat} (h : x ||| y < n) : x < n ∧ y < n :=
  ⟨Nat.lt_of_le_of_lt Nat.left_le_or h, Nat.lt_of_le_of_lt Nat.right_le_or h⟩

/-- The entries of a word that is reduced. -/
private theorem entries (w : Nat) : entry16 w 0 = w % 18446744069414584321 % 65536 ∧
    entry16 w 1 = w % 18446744069414584321 / 65536 % 65536 ∧
    entry16 w 2 = w % 18446744069414584321 / 4294967296 % 65536 ∧
    entry16 w 3 = w % 18446744069414584321 / 281474976710656 % 65536 := by
  refine ⟨?_, rfl, rfl, rfl⟩
  show w % 18446744069414584321 / 1 % 65536 = _
  rw [Nat.div_one]

/-! Digits of a word. They are in lemmas of their own, because `omega` is fast only if it has few
facts. -/

private theorem top_digit {w : Nat} (h : w < 18446744069414584321) :
    w / 281474976710656 % 65536 = w / 281474976710656 := by omega

private theorem three_digits {w x y d : Nat} (hx : x < 65536) (hy : y < 65536)
    (h : w % 281474976710656 = x + (65536 * y + 4294967296 * d)) :
    w % 65536 = x ∧ w / 65536 % 65536 = y ∧ w / 4294967296 % 65536 = d := by omega

private theorem low_half (v : Nat) : v % 4294967296 % 65536 = v % 65536 ∧
    v % 4294967296 / 65536 = v / 65536 % 65536 := by omega

private theorem high_half {v : Nat} (h : v < 18446744069414584321) :
    v / 4294967296 / 65536 = v / 281474976710656 % 65536 := by omega

private theorem middle_word (k : Nat) :
    (2 * (k % 2) + 1) % 4 = 2 * (k % 2) + 1 ∧ 2 * (k % 2) + 1 < 4 := by omega

private theorem takeProduct_sound (h : p.Realizes l words a) (x y d : Nat) :
    (takeProduct p l x y d).Ensures fun c => Denotes a c (a x * a y + a d) := by
  intro ev c rest e
  match ev with
  | .gate k :: left =>
    simp only [takeProduct, readNext, force_eq] at e
    have ⟨t, out⟩ := keep_some e
    have ⟨lt, t⟩ := andThen_iff.1 t
    have ⟨small, same⟩ := andThen_iff.1 t
    have ⟨hx, hy⟩ := lor_lt (Nat.lt_succ_of_le (Nat.le_of_ble_eq_true small))
    have holds : a (gateAt p l k).out = a (gateAt p l k).a * a (gateAt p l k).b + a (gateAt p l k).d :=
      (gate_at_holds h (blt_iff.1 lt)).symm
    rw [gateAt, gateLane, force_eq] at holds
    have ⟨e₀, e₁, e₂, e₃⟩ := entries ((p.chunkAt (Nat.add l.gatesRow (Nat.div k 4))).word
      (Nat.mod (Nat.succ (Nat.mod k 4)) 4))
    simp only [e₀, e₁, e₂, e₃] at holds
    have top : gateWord p l k < 18446744069414584321 := Nat.mod_lt _ (by decide)
    have read : (p.chunkAt (Nat.add l.gatesRow (Nat.div k 4))).word
        (Nat.mod (Nat.succ (Nat.mod k 4)) 4) % 18446744069414584321 = gateWord p l k :=
      congrArg (· % 18446744069414584321) (p.wordAt_eq _ (Nat.mod_lt _ (by decide))).symm
    rw [read] at holds
    change a (gateWord p l k / 281474976710656 % 65536) = a (gateWord p l k % 65536) *
      a (gateWord p l k / 65536 % 65536) + a (gateWord p l k / 4294967296 % 65536) at holds
    have out : c = gateWord p l k / 281474976710656 := out
    rw [Denotes, out]
    generalize gateWord p l k = w at *
    simp only [sameWires, orElse_eq, Bool.or_eq_true, beq_iff] at same
    rw [top_digit top] at holds
    rw [holds]
    rcases same with same | same
    · have ⟨e₁, e₂, e₃⟩ := three_digits hx hy same
      rw [e₁, e₂, e₃]
    · have ⟨e₁, e₂, e₃⟩ := three_digits hy hx same
      rw [e₁, e₂, e₃, Lean.Grind.CommSemiring.mul_comm (a x)]
  | [] | .dot _ :: _ | .sbox _ :: _ | .digit _ :: _ | .constant _ :: _ => cases e

private theorem product_zero {x y : Nat} : Nat.beq (Nat.mul x y) 0 = true ↔ x = 0 ∨ y = 0 :=
  beq_iff.trans Nat.mul_eq_zero

theorem checkFma_sound (h : p.Realizes l words a) (x y d : Nat) :
    (checkFma p l x y d).Ensures fun c => Denotes a c (a x * a y + a d) := by
  have zero := realizes_zero h
  have one := realizes_one h
  unfold checkFma
  simp only [select_eq]
  have gate := takeProduct_sound h x y d
  cases dropped : Nat.beq (Nat.mul x y) 0
  · cases start : Nat.beq d 0
    · exact gate
    · obtain rfl := beq_iff.1 start
      cases left : Nat.beq x 1
      · cases right : Nat.beq y 1
        · exact gate
        · obtain rfl := beq_iff.1 right
          refine .pure ?_
          rw [Denotes, zero, one]
          grobner
      · obtain rfl := beq_iff.1 left
        refine .pure ?_
        rw [Denotes, zero, one]
        grobner
  · refine .pure ?_
    rw [Denotes]
    rcases product_zero.1 dropped with rfl | rfl <;> rw [zero] <;> grobner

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
  simp only [andThen_iff, beq_iff] at ok
  obtain ⟨rfl, unit, zero, rfl⟩ := ok
  have holds : _ = _ := holds
  rw [unit, zero, realizes_one h, realizes_zero h] at holds
  rw [← holds]
  grobner

theorem checkInverse_sound (h : p.Realizes l words a) (x : Nat) :
    (checkInverse p l x).Ensures fun c => a x * a c = 1 := by
  refine (takeGate_sound h _ _).mono fun c ⟨g, holds, ok, out⟩ => ?_
  simp only [andThen_iff, beq_iff] at ok
  obtain ⟨rfl, zero, unit⟩ := ok
  have holds : _ = _ := holds
  rw [unit, zero, realizes_one h, realizes_zero h, Semiring.add_zero] at holds
  rw [out, holds]

theorem checkSeventh_sound (h : p.Realizes l words a) (x k : Nat) :
    (checkSeventh p l x k).Ensures fun c => Denotes a c ((a x + value k) ^ 7) := by
  refine (checkConst_sound h k).bind fun c e => (takeSbox_sound h _).mono fun o ⟨g, holds, ok, out⟩ => ?_
  simp only [andThen_iff, beq_iff] at ok
  unfold Denotes at e ⊢
  rw [out, holds, ok.1, ok.2, e]

/-! ### Sums of products -/

private theorem drop_zeros (zero : a 0 = 0) : ∀ qs, pairSum a (dropZeros qs) = pairSum a qs
  | [] => rfl
  | q :: qs => by
    have step : dropZeros (q :: qs) =
        bif Nat.beq (Nat.mul q.1 q.2) 0 then dropZeros qs else q :: dropZeros qs := select_eq _ _ _
    rw [step, pairSum]
    cases t : Nat.beq (Nat.mul q.1 q.2) 0
    · rw [Bool.cond_false, pairSum, drop_zeros zero qs]
    · rw [Bool.cond_true, drop_zeros zero qs]
      rcases product_zero.1 t with t | t <;> rw [t, zero] <;> grobner

private theorem last_first : ∀ qs, pairSum a (lastFirst qs) = pairSum a qs
  | [] => rfl
  | q :: qs => by
    have ih := last_first qs
    show pairSum a (List.rec (motive := fun _ => List (Nat × Nat)) [q] (fun r rs _ => r :: q :: rs)
      (lastFirst qs)) = _
    cases e : lastFirst qs with
    | nil =>
      rw [e] at ih
      rw [pairSum, ih, pairSum]
    | cons r rs =>
      rw [e] at ih
      rw [pairSum, pairSum, pairSum, ← ih, pairSum]
      grobner

private theorem take_unit (one : a 1 = 1) : ∀ {qs : List (Nat × Nat)} {s : Nat}
    {rest : List (Nat × Nat)}, takeUnit qs = some (s, rest) → pairSum a qs = a s + pairSum a rest
  | [], _, _, h => by cases h
  | q :: qs, s, rest, h => by
    have step : takeUnit (q :: qs) = bif Nat.beq q.1 1 then some (q.2, lastFirst qs) else
        bif Nat.beq q.2 1 then some (q.1, lastFirst qs) else
        match takeUnit qs with
        | some (s, rest) => some (s, q :: rest)
        | none => none := by
      rw [← select_eq, ← select_eq]
      show select _ _ (select _ _ (Option.rec (motive := fun _ => Option (Nat × List (Nat × Nat)))
        none (fun r => some (r.1, q :: r.2)) (takeUnit qs))) = _
      cases takeUnit qs <;> rfl
    rw [step] at h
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

private theorem same_pair {bits : Nat} {q : Nat × Nat} (h : samePair bits q = true)
    (small : q.1 < 65536 ∧ q.2 < 65536) :
    a (bits % 65536) * a (bits / 65536) = a q.1 * a q.2 := by
  simp only [samePair, orElse_eq, Bool.or_eq_true, beq_iff] at h
  have ⟨h₁, h₂⟩ := small
  rcases h with h | h
  · have h : bits = q.1 + 65536 * q.2 := h
    rw [show bits % 65536 = q.1 by omega, show bits / 65536 = q.2 by omega]
  · have h : bits = q.2 + 65536 * q.1 := h
    rw [show bits % 65536 = q.2 by omega, show bits / 65536 = q.1 by omega]
    exact Lean.Grind.CommSemiring.mul_comm _ _

theorem checkThree_sound (h : p.Realizes l words a) (q r s : Nat × Nat) (d : Nat) :
    (checkThree p l q r s d).Ensures fun c => Denotes a c (pairSum a [q, r, s] + a d) := by
  intro ev c rest e
  match ev with
  | .dot k :: left =>
    simp only [checkThree, readNext, force_eq] at e
    have ⟨t, out⟩ := keep_some e
    simp only [andThen_iff] at t
    obtain ⟨lt, small, w₀, w₁, w₂, same⟩ := t
    have ⟨hq, small⟩ := lor_lt (Nat.lt_succ_of_le (Nat.le_of_ble_eq_true small))
    have ⟨hr, hs⟩ := lor_lt small
    have hq := lor_lt hq
    have hr := lor_lt hr
    have hs := lor_lt hs
    have holds : a (dotAt p l k).out = _ := (dot_at_holds h (blt_iff.1 lt)).symm
    rw [dotAt, dotLane, force_eq, force_eq] at holds
    have ⟨e₀, e₁, e₂, e₃⟩ := entries ((p.chunkAt (Nat.add l.dotsRow (Nat.div k 2))).word
      (Nat.succ (Nat.mul 2 (Nat.mod k 2))))
    have ⟨f₀, f₁, f₂, f₃⟩ := entries ((p.chunkAt (Nat.add l.dotsRow (Nat.div k 2))).word
      (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod k 2)) 2) 4))
    simp only [e₀, e₁, e₂, e₃, f₀, f₁, f₂, f₃] at holds
    have first : (p.chunkAt (Nat.add l.dotsRow (Nat.div k 2))).word
        (Nat.succ (Nat.mul 2 (Nat.mod k 2))) % 18446744069414584321 = dotWord p l k 1 := by
      have : Nat.mod (Nat.add (Nat.mul 2 (Nat.mod k 2)) 1) 4 = Nat.succ (Nat.mul 2 (Nat.mod k 2)) :=
        (middle_word k).1
      have small : Nat.succ (Nat.mul 2 (Nat.mod k 2)) < 4 := (middle_word k).2
      rw [dotWord, this, p.wordAt_eq _ small]
      rfl
    have second : (p.chunkAt (Nat.add l.dotsRow (Nat.div k 2))).word
        (Nat.mod (Nat.add (Nat.mul 2 (Nat.mod k 2)) 2) 4) % 18446744069414584321 =
          dotWord p l k 2 :=
      congrArg (· % 18446744069414584321) (p.wordAt_eq _ (Nat.mod_lt _ (by decide))).symm
    rw [first, second] at holds
    have hv : dotWord p l k 1 < 18446744069414584321 := Nat.mod_lt _ (by decide)
    have hw : dotWord p l k 2 < 18446744069414584321 := Nat.mod_lt _ (by decide)
    have out : c = dotWord p l k 2 / 281474976710656 := out
    have same : dotWord p l k 2 / 4294967296 % 65536 = d := beq_iff.1 same
    have w₀ := same_pair (a := a) w₀ hq
    have w₁ := same_pair (a := a) w₁ hr
    have w₂ := same_pair (a := a) w₂ hs
    change a (dotWord p l k 1 % 4294967296 % 65536) * a (dotWord p l k 1 % 4294967296 / 65536) = _ at w₀
    change a (dotWord p l k 1 / 4294967296 % 65536) * a (dotWord p l k 1 / 4294967296 / 65536) = _ at w₁
    change a (dotWord p l k 2 % 4294967296 % 65536) * a (dotWord p l k 2 % 4294967296 / 65536) = _ at w₂
    rw [Denotes, out]
    generalize dotWord p l k 1 = v at *
    generalize dotWord p l k 2 = w at *
    rw [(low_half v).1, (low_half v).2] at w₀
    rw [high_half hv] at w₁
    rw [(low_half w).1, (low_half w).2] at w₂
    rw [top_digit hw, w₀, w₁, w₂, same] at holds
    rw [holds]
    simp only [pairSum]
    grobner
  | [] | .gate _ :: _ | .sbox _ :: _ | .digit _ :: _ | .constant _ :: _ => cases e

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
  rw [checkDot, select_eq, ← drop_zeros zero pairs]
  cases start : Nat.beq d 0
  · exact checkParts_sound h _ d
  · obtain rfl := beq_iff.1 start
    cases e : takeUnit (dropZeros pairs) with
    | none => exact checkParts_sound h _ 0
    | some r =>
      refine (checkParts_sound h r.2 r.1).mono fun c o => ?_
      unfold Denotes at o ⊢
      rw [o, take_unit (realizes_one h) e, zero]
      grobner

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
