import Rvm.Reflect.Bus

/-! Replaying the lookup terms that are not ports, and the lookup equations.

`checkTerms` joins the functions `rate`, `requests`, `instructions`, `program_hash` and `chains` of
`core/rvm/src/air.rs` with the ports of `Rvm.Reflect.Bus`, and `checkLookups` is `lookups`. Every
function adds to slots that others have begun, so each theorem here is about one addition. -/
noncomputable section

namespace Rvm.Reflect

open Replay Bus
open Lean.Grind (Semiring)

section
variable (p : FullProgram) (l : Layout)

/-! ## The next input block -/

/-- A base leaf reads two more triples, in the slots of ports zero and one. -/
def checkTail (c : AirCells) (beta : List Nat) (base k : Nat) (x y z : Nat) (t : Slot) :
    Replay Slot := do
  let d₀ ← checkSub p l (c.main (3 * k)) x
  let d₁ ← checkSub p l (c.main (3 * k + 1)) y
  let d₂ ← checkSub p l (c.main (3 * k + 2)) z
  let offset ← checkConst p l (4 + k)
  let address ← checkSum p l [offset, c.main 52]
  let less ← checkConst p l 18446744069414584320
  let address ← checkMul p l less address
  let correction ← checkDot p l [(nth 0 beta 1, address), (nth 0 beta 2, d₀), (nth 0 beta 3, d₁),
    (nth 0 beta 4, d₂)] 0
  let num ← checkSum p l [t.num, base]
  let den ← checkFma p l (c.sel Sel.TO_CHAIN) correction t.den
  pure ⟨num, den⟩

/-- Cell `j` of the next input block. -/
def checkRateCell (c : AirCells) (beta : List Nat) (gamma less reads address j : Nat) :
    Replay Nat := do
  let offset ← checkConst p l j
  let tuple ← checkDot p l [(nth 0 beta 1, offset), (nth 0 beta 2, c.next (3 * j)),
    (nth 0 beta 3, c.next (3 * j + 1)), (nth 0 beta 4, c.next (3 * j + 2))] 1
  let on ← checkMul p l less reads
  let place ← checkMul p l less (nth 0 beta 1)
  checkDot p l [(place, address), (on, tuple)] gamma

/-- `rate`: the first two ports and the slots from 16 to 19. -/
def checkRate (inner : Layout) (c : AirCells) (g : GroupCells) (beta : List Nat) (gamma reads : Nat)
    (t₀ t₁ : Slot) : Replay (Slot × Slot × List Slot) := do
  let chain := c.sel Sel.TO_CHAIN
  let fresh ← checkMul p l chain g.stop
  let base ← checkMul p l fresh (c.main 59)
  let tag ← checkConst p l 0x4c45414600000002
  let tail ← checkSub p l (c.next 15) tag
  let t₀ ← checkTail p l c beta base 0 (c.next 12) (c.next 13) (c.next 14) t₀
  let t₁ ← checkTail p l c beta base 1 tail 0 0 t₁
  let block ← checkTapeBlock p l inner g
  let first ← checkConst p l inner.tapeIn
  let address ← checkSum p l [block, first]
  let tapeIn ← checkMul p l (c.sel Sel.TRANSCRIPT) address
  let less ← checkConst p l 18446744069414584320
  let node ← checkMul p l chain (c.main 61)
  let count ← checkFma p l less node reads
  let address ← checkFma p l chain (c.main 52) tapeIn
  let d₀ ← checkRateCell p l c beta gamma less reads address 0
  let d₁ ← checkRateCell p l c beta gamma less reads address 1
  let d₂ ← checkRateCell p l c beta gamma less reads address 2
  let d₃ ← checkRateCell p l c beta gamma less reads address 3
  pure (t₀, t₁, [⟨count, d₀⟩, ⟨count, d₁⟩, ⟨count, d₂⟩, ⟨count, d₃⟩])

/-! ## Additions to one slot -/

/-- Add a cell to the numerator, and `off` times a tuple to the denominator. -/
def checkAddition (num off tuple : Nat) (t : Slot) : Replay Slot := do
  let n ← checkSum p l [t.num, num]
  let d ← checkFma p l off tuple t.den
  pure ⟨n, d⟩

/-- The three requests of a fold to chain `i`. -/
def checkRequest (c : AirCells) (beta : List Nat) (four less begins ends on i : Nat)
    (t₀ t₁ t₂ : Slot) : Replay (Slot × Slot × Slot) := do
  let b := fun i => nth 0 beta i
  let d := fun k => c.main (3 * (8 + 2 * i) + k)
  let off ← checkMul p l less on
  let place ← checkDot p l [(b 1, c.main (50 + i)), (b 2, c.main (54 + i))] 0
  let begins ← checkSum p l [begins, place]
  let ends ← checkDot p l [(b 1, c.main (52 + i)), (b 3, d 0), (b 4, d 1), (b 5, d 2), (b 6, d 3)] ends
  let start ← checkSum p l [place, four]
  let start ← checkFma p l (b 3) (c.sel (Sel.BASE + 1)) start
  let t₀ ← checkAddition p l on off begins t₀
  let t₁ ← checkAddition p l off off ends t₁
  let t₂ ← checkAddition p l off off start t₂
  pure (t₀, t₁, t₂)

/-- `requests`, on the slots from 21 on and from 16 on. -/
def checkRequests (c : AirCells) (g : GroupCells) (beta : List Nat)
    (t₀ t₁ t₂ u₀ u₁ u₂ : Slot) : Replay ((Slot × Slot × Slot) × (Slot × Slot × Slot)) := do
  let b := fun i => nth 0 beta i
  let base := c.sel (Sel.BASE + 1)
  let four ← checkConst p l 4
  let shift ← checkConst p l 7
  let tag ← checkConst p l 3
  let sponge ← checkSub p l 1 base
  let begins ← checkDot p l [(b 2, four), (b 3, sponge), (b 4, c.main 21), (b 5, shift),
    (b 6, c.main 36)] tag
  let tag ← checkConst p l 5
  let root ← checkConst p l 17293822564807737345
  let ends ← checkDot p l [(b 2, c.main 19), (b 7, root)] tag
  let less ← checkConst p l 18446744069414584320
  let t ← checkRequest p l c beta four less begins ends g.fold 0 t₀ t₁ t₂
  let u ← checkRequest p l c beta four less begins ends base 1 u₀ u₁ u₂
  pure (t, u)

/-- Four columns as one word. -/
def checkWord (m : Nat → Nat) (i : Nat) : Replay Nat :=
  checkLinear p l [(65536, m (i + 1)), (4294967296, m (i + 2)), (281474976710656, m (i + 3))] (m i)

/-- `instructions`. -/
def checkInstruction (inner : Layout) (c : AirCells) (g : GroupCells) (beta : List Nat) (t : Slot) :
    Replay Slot := do
  let b := fun i => nth 0 beta i
  let w₀ ← checkWord p l c.main 60
  let w₁ ← checkWord p l c.main 48
  let w₂ ← checkWord p l c.main 52
  let w₃ ← checkWord p l c.main 56
  let tag ← checkConst p l 2
  let position ← checkConst p l (minus inner.programStart)
  let position ← checkSum p l [c.sel Sel.INDEX, position]
  let tuple ← checkDot p l [(b 1, position), (b 2, w₀)] tag
  let second ← checkSum p l [g.wired, g.fold, c.sel Sel.DIGITS]
  let less ← checkConst p l 18446744069414584320
  let off ← checkMul p l less g.program
  let s₁ ← checkMul p l (b 3) second
  let s₂ ← checkMul p l (b 4) second
  let s₃ ← checkMul p l (b 5) g.wired
  let rest ← checkDot p l [(s₁, w₁), (s₂, w₂), (s₃, w₃)] 0
  let num ← checkSum p l [t.num, g.program]
  let den ← checkDot p l [(off, tuple), (less, rest)] t.den
  pure ⟨num, den⟩

/-- `program_hash`: chunk `j` of a row of constants. -/
def checkConstantChunk (inner : Layout) (c : AirCells) (beta : List Nat) (two off four j : Nat)
    (t : Slot) : Replay Slot := do
  let b := fun i => nth 0 beta i
  let shift ← checkConst p l
    ((inner.programRows + minus (4 * (inner.memoryStart + 1)) + j) % 18446744069414584321)
  let chunk ← checkFma p l four (c.sel Sel.INDEX) shift
  let tuple ← checkDot p l [(b 1, chunk), (b 2, c.main (12 * j)), (b 3, c.main (12 * j + 3)),
    (b 4, c.main (12 * j + 6)), (b 5, c.main (12 * j + 9))] two
  checkAddition p l (c.sel Sel.CONSTANT) off tuple t

/-- `program_hash`: chunk `j` that the next permutation absorbs. -/
def checkHashChunk (c : AirCells) (beta : List Nat) (two off j : Nat) (t : Slot) : Replay Slot := do
  let b := fun i => nth 0 beta i
  let shift ← checkConst p l ((minus 2 + j) % 18446744069414584321)
  let chunk ← checkSum p l [c.sel Sel.INDEX, shift]
  let tuple ← checkDot p l [(b 1, chunk), (b 2, c.next (4 * j)), (b 3, c.next (4 * j + 1)),
    (b 4, c.next (4 * j + 2)), (b 5, c.next (4 * j + 3))] two
  checkAddition p l off off tuple t

/-- Add a product to the numerator, and `off` times a tuple to the denominator. -/
def checkProduct (x y off tuple : Nat) (t : Slot) : Replay Slot := do
  let n ← checkFma p l x y t.num
  let d ← checkFma p l off tuple t.den
  pure ⟨n, d⟩

/-- `chains`: the state and the end of this permutation. -/
def checkOwnState (c : AirCells) (g : GroupCells) (beta : List Nat) (t₀ t₂ : Slot) :
    Replay (Slot × Slot) := do
  let b := fun i => nth 0 beta i
  let m := c.main
  let less ← checkConst p l 18446744069414584320
  let off ← checkMul p l less (c.sel Sel.CHAIN)
  let tag ← checkConst p l 3
  let state ← checkDot p l [(b 1, g.index), (b 2, m 53), (b 3, m 54), (b 4, m 55), (b 5, m 56),
    (b 6, m 57)] tag
  let t₀ ← checkAddition p l off off state t₀
  let tag ← checkConst p l 5
  let d₀ ← checkSum p l [m 36, m 16]
  let d₁ ← checkSum p l [m 37, m 17]
  let d₂ ← checkSum p l [m 38, m 18]
  let d₃ ← checkSum p l [m 39, m 19]
  let ends ← checkDot p l [(b 1, g.index), (b 2, m 56), (b 3, d₀), (b 4, d₁), (b 5, d₂), (b 6, d₃),
    (b 7, m 57)] tag
  let t₂ ← checkProduct p l (c.sel Sel.CHAIN) g.stop off ends t₂
  pure (t₀, t₂)

/-- `chains`: the state and the start of the next permutation. -/
def checkNextState (c : AirCells) (g : GroupCells) (beta : List Nat) (t₁ t₃ : Slot) :
    Replay (Slot × Slot) := do
  let b := fun i => nth 0 beta i
  let m := c.main
  let chain := c.sel Sel.TO_CHAIN
  let less ← checkConst p l 18446744069414584320
  let off ← checkMul p l less chain
  let change ← checkLinear p l [(13835058052060938240, m 55), (4611686017353646080, m 62),
    (9223372034707292160, m 63)] 0
  let index ← checkFma p l (m 61) change (m 55)
  let next ← checkSum p l [g.index, 1]
  let place ← checkDot p l [(b 1, next), (b 2, m 52)] 0
  let four ← checkConst p l 4
  let tag ← checkConst p l 3
  let state ← checkDot p l [(b 2, four), (b 3, m 60), (b 4, index), (b 5, m 58), (b 6, m 59),
    (1, place)] tag
  let go ← checkSub p l 1 g.stop
  let t₁ ← checkProduct p l chain go off state t₁
  let start ← checkSum p l [place, four]
  let start ← checkFma p l (b 3) (m 59) start
  let t₃ ← checkProduct p l chain g.stop off start t₃
  pure (t₁, t₃)

end

/-! ## Soundness -/

section
variable {p : FullProgram} {l : Layout} {words : Nat → Fp} {a : Assignment}
  {s m n : Nat → Ef} {c : AirCells} {g : GroupCells} {beta : List Nat} {b gamma : Ef} {inner : Layout}

private theorem numerals : value 2 = 2 ∧ value 3 = 3 ∧ value 4 = 4 ∧ value 5 = 5 ∧
    value 7 = SHIFT ∧ value 17293822564807737345 = Ef.ofBase ROOT16 ∧
    value 0x4c45414600000002 = Ef.ofBase LEAF16 := by decide

/-- The fingerprint of a port after `rate`. -/
theorem checkTail_sound (h : p.Realizes l words a) (air : c.Have a s m n)
    (powers : Powers a beta b 8) {base k x y z : Nat} {t : Slot} {num print X Y Z B : Ef}
    (begun : t.Is a gamma num print) (hx : a x = X) (hy : a y = Y) (hz : a z = Z) (hb : a base = B) :
    (checkTail p l c beta base k x y z t).Ensures fun t => t.Is a gamma (num + B)
      (print + s Sel.TO_CHAIN * (b * (((4 + k : Nat) : Ef) + m 52) + b ^ 2 * (X - m (3 * k)) +
        b ^ 3 * (Y - m (3 * k + 1)) + b ^ 4 * (Z - m (3 * k + 2)))) := by
  obtain ⟨_, b₁, b₂, b₃, b₄, _⟩ := powers.beta
  refine (checkSub_sound h _ _).bind fun d₀ e₁ => ?_
  refine (checkSub_sound h _ _).bind fun d₁ e₂ => ?_
  refine (checkSub_sound h _ _).bind fun d₂ e₃ => ?_
  refine (checkConst_sound h _).bind fun offset e₄ => ?_
  refine (cell_two h _ _).bind fun address e₅ => ?_
  refine (checkConst_sound h _).bind fun less e₆ => ?_
  refine (checkMul_sound h _ _).bind fun address' e₇ => ?_
  refine (checkDot_sound h _ _).bind fun correction e₈ => ?_
  refine (cell_two h _ _).bind fun num e₉ => ?_
  refine (checkFma_sound h _ _ _).bind fun den e => .pure ⟨?_, ?_⟩
  · rw [e₉, begun.num, hb]
  · unfold Denotes at *
    rw [value_minus_one] at e₆
    rw [value_nat] at e₄
    simp only [e, air.sel Sel.TO_CHAIN (by decide), e₈, pairSum, e₇, e₆, e₅, e₄, e₃, e₂, e₁, b₁, b₂, b₃,
      b₄, air.main, hx, hy, hz, begun.den, realizes_zero h]
    grobner

private theorem rate_cell (h : p.Realizes l words a) (air : c.Have a s m n)
    (powers : Powers a beta b 8) {g less reads address : Nat} (hg : a g = gamma) (hl : a less = -1)
    (hr : a reads = s Sel.TRANSCRIPT + s Sel.TO_CHAIN)
    (ha : a address = s Sel.TO_CHAIN * m 52 + s Sel.TRANSCRIPT *
      (tapeBlock inner s + (inner.tapeIn : Ef))) (j : Nat) :
    (checkRateCell p l c beta g less reads address j).Ensures fun o =>
      a o = gamma - fingerprint b (rateTerm inner s m n j).entry := by
  obtain ⟨_, b₁, b₂, b₃, b₄, _⟩ := powers.beta
  refine (checkConst_sound h _).bind fun offset e₁ => ?_
  refine (checkDot_sound h _ _).bind fun tuple e₂ => ?_
  refine (checkMul_sound h _ _).bind fun on e₃ => ?_
  refine (checkMul_sound h _ _).bind fun place e₄ => ?_
  refine (checkDot_sound h _ _).mono fun o e => ?_
  unfold Denotes at *
  rw [value_nat] at e₁
  rw [show (rateTerm inner s m n j).entry = Bus.tuple _ from rfl, fingerprint_tuple]
  simp only [listBatch, e, pairSum, e₄, e₃, e₂, e₁, b₁, b₂, b₃, b₄, hg, hl, hr, ha, air.next, realizes_one h]
  grobner

/-- What `rate` leaves in the slots. -/
structure RateSlots (a : Assignment) (inner : Layout) (s m n : Nat → Ef) (b gamma : Ef)
    (r : Slot × Slot × List Slot) : Prop where
  first : r.1.Is a gamma (portTerm inner s m n 0).num (fingerprint b (portTerm inner s m n 0).entry)
  second : r.2.1.Is a gamma (portTerm inner s m n 1).num
    (fingerprint b (portTerm inner s m n 1).entry)
  rest : ∀ j < 4, (nth ⟨0, 0⟩ r.2.2 j).Is a gamma (rateTerm inner s m n j).num
    (fingerprint b (rateTerm inner s m n j).entry)

private theorem port_print {k : Nat} (hk : k < 2) : fingerprint b (portTerm inner s m n k).entry =
    portPrint inner s m b k + s Sel.TO_CHAIN * (b * (((4 + k : Nat) : Ef) + m 52) +
      b ^ 2 * (Bus.tail n k 0 - m (3 * k)) + b ^ 3 * (Bus.tail n k 1 - m (3 * k + 1)) +
      b ^ 4 * (Bus.tail n k 2 - m (3 * k + 2))) := by
  rw [show (portTerm inner s m n k).entry = Bus.tuple _ from rfl, fingerprint_tuple, ite_eq_left hk,
    portPrint]
  simp only [listBatch]
  grobner

/-- The ports from the second on are not touched. -/
theorem port_print_rest {k : Nat} (hk : ¬k < 2) :
    (portTerm inner s m n k).num = portReads s k - s Sel.MEMORY * m (48 + k) ∧
    fingerprint b (portTerm inner s m n k).entry = portPrint inner s m b k := by
  constructor
  · rw [portTerm, ite_eq_right hk, Semiring.add_zero]
  · rw [show (portTerm inner s m n k).entry = Bus.tuple _ from rfl, fingerprint_tuple,
      ite_eq_right hk, portPrint]
    simp only [listBatch]
    grobner

theorem checkRate_sound (h : p.Realizes l words a) (air : c.Have a s m n) (groups : g.Have a s m)
    (powers : Powers a beta b 8) {cell reads : Nat} (hg : a cell = gamma)
    (hr : a reads = s Sel.TRANSCRIPT + s Sel.TO_CHAIN) {t₀ t₁ : Slot}
    (port₀ : t₀.Is a gamma (portReads s 0 - s Sel.MEMORY * m 48) (portPrint inner s m b 0))
    (port₁ : t₁.Is a gamma (portReads s 1 - s Sel.MEMORY * m 49) (portPrint inner s m b 1)) :
    (checkRate p l inner c g beta cell reads t₀ t₁).Ensures (RateSlots a inner s m n b gamma) := by
  have zero := realizes_zero h
  have chain := air.sel Sel.TO_CHAIN (by decide)
  refine (checkMul_sound h _ _).bind fun fresh e₁ => ?_
  refine (checkMul_sound h _ _).bind fun base e₂ => ?_
  refine (checkConst_sound h _).bind fun tag e₃ => ?_
  refine (checkSub_sound h _ _).bind fun tail e₄ => ?_
  have hb : a base = s Sel.TO_CHAIN * Bus.stop m * m 59 := by
    unfold Denotes at e₁ e₂
    rw [e₂, e₁, chain, groups.stop, air.main]
  have ht : a tail = n 15 - Ef.ofBase LEAF16 := by
    unfold Denotes at e₃ e₄
    rw [e₄, e₃, air.next]
    rfl
  refine (checkTail_sound h air powers port₀ (air.next 12) (air.next 13) (air.next 14) hb).bind
    fun t₀ r₀ => ?_
  refine (checkTail_sound h air powers port₁ ht zero zero hb).bind fun t₁ r₁ => ?_
  refine (checkTapeBlock_sound h inner groups).bind fun block e₅ => ?_
  refine (checkConst_sound h _).bind fun first e₆ => ?_
  refine (cell_two h _ _).bind fun address e₇ => ?_
  refine (checkMul_sound h _ _).bind fun tapeIn e₈ => ?_
  refine (checkConst_sound h _).bind fun less e₉ => ?_
  refine (checkMul_sound h _ _).bind fun node e₁₀ => ?_
  refine (checkFma_sound h _ _ _).bind fun count e₁₁ => ?_
  refine (checkFma_sound h _ _ _).bind fun place e₁₂ => ?_
  have hl : a less = -1 := e₉.trans value_minus_one
  have hc : a count = s Sel.TRANSCRIPT + s Sel.TO_CHAIN - s Sel.TO_CHAIN * m 61 := by
    unfold Denotes at e₁₀ e₁₁
    rw [e₁₁, e₁₀, hl, hr, chain, air.main]
    grobner
  have hp : a place = s Sel.TO_CHAIN * m 52 + s Sel.TRANSCRIPT *
      (tapeBlock inner s + (inner.tapeIn : Ef)) := by
    unfold Denotes at e₆ e₈ e₁₂
    rw [e₁₂, e₈, e₇, e₆, e₅, chain, air.main, air.sel _ (by decide)]
    rfl
  have cell := rate_cell h air powers hg hl hr hp
  refine (cell 0).bind fun d₀ q₀ => ?_
  refine (cell 1).bind fun d₁ q₁ => ?_
  refine (cell 2).bind fun d₂ q₂ => ?_
  refine (cell 3).bind fun d₃ q₃ => .pure ⟨⟨r₀.num, ?_⟩, ⟨r₁.num, ?_⟩, fun j hj => ?_⟩
  · rw [port_print (by decide)]
    exact r₀.den
  · rw [port_print (by decide)]
    exact r₁.den
  · match j, hj with
    | 0, _ => exact ⟨hc, q₀⟩
    | 1, _ => exact ⟨hc, q₁⟩
    | 2, _ => exact ⟨hc, q₂⟩
    | 3, _ => exact ⟨hc, q₃⟩

/-! ### Additions -/

theorem checkAddition_sound (h : p.Realizes l words a) {num off tuple : Nat} {t : Slot}
    {N D : Ef} (begun : t.Is a gamma N D) {on print : Ef} (ho : a off = -on)
    (ht : a tuple = print) : (checkAddition p l num off tuple t).Ensures fun t =>
      t.Is a gamma (N + a num) (D + on * print) := by
  refine (cell_two h _ _).bind fun x e₁ => (checkFma_sound h _ _ _).bind fun y e₂ => .pure ⟨?_, ?_⟩
  · rw [e₁, begun.num]
  · unfold Denotes at e₂
    rw [e₂, ho, ht, begun.den]
    grobner

theorem checkProduct_sound (h : p.Realizes l words a) {x y off tuple : Nat} {t : Slot}
    {N D : Ef} (begun : t.Is a gamma N D) {on print : Ef} (ho : a off = -on)
    (ht : a tuple = print) : (checkProduct p l x y off tuple t).Ensures fun t =>
      t.Is a gamma (N + a x * a y) (D + on * print) := by
  refine (checkFma_sound h _ _ _).bind fun z e₁ => (checkFma_sound h _ _ _).bind fun w e₂ =>
    .pure ⟨?_, ?_⟩
  · unfold Denotes at e₁
    rw [e₁, begun.num, Semiring.add_comm]
  · unfold Denotes at e₂
    rw [e₂, ho, ht, begun.den]
    grobner

private theorem check_request (h : p.Realizes l words a) (air : c.Have a s m n)
    (powers : Powers a beta b 8) {four less begins ends on i : Nat}
    (hf : a four = 4) (hl : a less = -1)
    (hb : a begins = 3 + b ^ 2 * 4 + b ^ 3 * (1 - s (Sel.BASE + 1)) + b ^ 4 * m 21 + b ^ 5 * SHIFT +
      b ^ 6 * m 36)
    (he : a ends = 5 + b ^ 2 * m 19 + b ^ 7 * Ef.ofBase ROOT16) {t₀ t₁ t₂ : Slot}
    {N₀ N₁ N₂ D₀ D₁ D₂ : Ef} (begun₀ : t₀.Is a gamma N₀ D₀) (begun₁ : t₁.Is a gamma N₁ D₁)
    (begun₂ : t₂.Is a gamma N₂ D₂) :
    (checkRequest p l c beta four less begins ends on i t₀ t₁ t₂).Ensures fun r =>
      r.1.Is a gamma (N₀ + a on) (D₀ + a on * fingerprint b (request s m i 0)) ∧
      r.2.1.Is a gamma (N₁ + -a on) (D₁ + a on * fingerprint b (request s m i 1)) ∧
      r.2.2.Is a gamma (N₂ + -a on) (D₂ + a on * fingerprint b (request s m i 2)) := by
  obtain ⟨_, b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := powers.beta
  refine (checkMul_sound h _ _).bind fun off e₁ => ?_
  refine (checkDot_sound h _ _).bind fun place e₂ => ?_
  refine (cell_two h _ _).bind fun begins' e₃ => ?_
  refine (checkDot_sound h _ _).bind fun ends' e₄ => ?_
  refine (cell_two h _ _).bind fun start e₅ => ?_
  refine (checkFma_sound h _ _ _).bind fun start' e₆ => ?_
  unfold Denotes at *
  have ho : a off = -a on := by
    rw [e₁, hl]
    grobner
  have f₀ : a begins' = fingerprint b (request s m i 0) := by
    rw [show request s m i 0 = Bus.tuple _ from rfl, fingerprint_tuple]
    simp only [listBatch, e₃, e₂, hb, pairSum, b₁, b₂, air.main, realizes_zero h]
    grobner
  have f₁ : a ends' = fingerprint b (request s m i 1) := by
    rw [show request s m i 1 = Bus.tuple _ from rfl, fingerprint_tuple]
    simp only [listBatch, e₄, he, pairSum, b₁, b₃, b₄, b₅, b₆, air.main]
    grobner
  have f₂ : a start' = fingerprint b (request s m i 2) := by
    rw [show request s m i 2 = Bus.tuple _ from rfl, fingerprint_tuple]
    simp only [listBatch, e₆, e₅, e₂, hf, pairSum, b₁, b₂, b₃, air.main, air.sel (Sel.BASE + 1) (by decide),
      realizes_zero h]
    grobner
  refine (checkAddition_sound h begun₀ ho f₀).bind fun t₀ r₀ => ?_
  refine (checkAddition_sound h begun₁ ho f₁).bind fun t₁ r₁ => ?_
  refine (checkAddition_sound h begun₂ ho f₂).bind fun t₂ r₂ => .pure ⟨r₀, ?_, ?_⟩
  · exact ho ▸ r₁
  · exact ho ▸ r₂

theorem checkRequests_sound (h : p.Realizes l words a) (air : c.Have a s m n)
    (groups : g.Have a s m) (powers : Powers a beta b 8) {t₀ t₁ t₂ u₀ u₁ u₂ : Slot}
    {N₀ N₁ N₂ D₀ D₁ D₂ M₀ M₁ M₂ E₀ E₁ E₂ : Ef} (ht₀ : t₀.Is a gamma N₀ D₀)
    (ht₁ : t₁.Is a gamma N₁ D₁) (ht₂ : t₂.Is a gamma N₂ D₂) (hu₀ : u₀.Is a gamma M₀ E₀)
    (hu₁ : u₁.Is a gamma M₁ E₁) (hu₂ : u₂.Is a gamma M₂ E₂) :
    (checkRequests p l c g beta t₀ t₁ t₂ u₀ u₁ u₂).Ensures fun r =>
      let on := Bus.fold s
      let base := s (Sel.BASE + 1)
      (r.1.1.Is a gamma (N₀ + on) (D₀ + on * fingerprint b (request s m 0 0)) ∧
        r.1.2.1.Is a gamma (N₁ + -on) (D₁ + on * fingerprint b (request s m 0 1)) ∧
        r.1.2.2.Is a gamma (N₂ + -on) (D₂ + on * fingerprint b (request s m 0 2))) ∧
      (r.2.1.Is a gamma (M₀ + base) (E₀ + base * fingerprint b (request s m 1 0)) ∧
        r.2.2.1.Is a gamma (M₁ + -base) (E₁ + base * fingerprint b (request s m 1 1)) ∧
        r.2.2.2.Is a gamma (M₂ + -base) (E₂ + base * fingerprint b (request s m 1 2))) := by
  obtain ⟨_, b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := powers.beta
  have ⟨_, v₃, v₄, v₅, v₇, vr, _⟩ := numerals
  have sb := air.sel (Sel.BASE + 1) (by decide)
  refine (checkConst_sound h _).bind fun four e₁ => ?_
  refine (checkConst_sound h _).bind fun shift e₂ => ?_
  refine (checkConst_sound h _).bind fun tag e₃ => ?_
  refine (checkSub_sound h _ _).bind fun sponge e₄ => ?_
  refine (checkDot_sound h _ _).bind fun begins e₅ => ?_
  refine (checkConst_sound h _).bind fun tag' e₆ => ?_
  refine (checkConst_sound h _).bind fun root e₇ => ?_
  refine (checkDot_sound h _ _).bind fun ends e₈ => ?_
  refine (checkConst_sound h _).bind fun less e₉ => ?_
  unfold Denotes at *
  have hb : a begins = 3 + b ^ 2 * 4 + b ^ 3 * (1 - s (Sel.BASE + 1)) + b ^ 4 * m 21 +
      b ^ 5 * SHIFT + b ^ 6 * m 36 := by
    simp only [e₅, pairSum, e₁, e₂, e₃, e₄, v₃, v₄, v₇, b₂, b₃, b₄, b₅, b₆, air.main, sb,
      realizes_one h]
    grobner
  have he : a ends = 5 + b ^ 2 * m 19 + b ^ 7 * Ef.ofBase ROOT16 := by
    simp only [e₈, pairSum, e₆, e₇, v₅, vr, b₂, b₇, air.main]
    grobner
  have hl : a less = -1 := e₉.trans value_minus_one
  refine (check_request h air powers (e₁.trans v₄) hl hb he ht₀ ht₁ ht₂).bind fun t r₁ => ?_
  refine (check_request h air powers (e₁.trans v₄) hl hb he hu₀ hu₁ hu₂).bind fun u r₂ => .pure ⟨?_, ?_⟩
  · rw [groups.fold] at r₁
    exact r₁
  · rw [sb] at r₂
    exact r₂

private theorem word_values : value 65536 = ((2 ^ 16 : Nat) : Ef) ∧
    value 4294967296 = ((2 ^ 32 : Nat) : Ef) ∧ value 281474976710656 = ((2 ^ 48 : Nat) : Ef) :=
  ⟨rfl, rfl, rfl⟩

theorem checkWord_sound (h : p.Realizes l words a) {f : Nat → Nat} (main : ∀ i, a (f i) = m i)
    (i : Nat) : (checkWord p l f i).Ensures fun o => a o = Bus.word m i :=
  (checkLinear_sound h _ _).mono fun o e => by
    have ⟨v₁, v₂, v₃⟩ := word_values
    unfold Denotes at e
    simp only [e, termSum, v₁, v₂, v₃, main, Bus.word]
    generalize ((2 ^ 16 : Nat) : Ef) = x₁
    generalize ((2 ^ 32 : Nat) : Ef) = x₂
    generalize ((2 ^ 48 : Nat) : Ef) = x₃
    grobner

theorem checkInstruction_sound (h : p.Realizes l words a) (air : c.Have a s m n)
    (groups : g.Have a s m) (powers : Powers a beta b 8) {t : Slot} {N D : Ef}
    (begun : t.Is a gamma N D) : (checkInstruction p l inner c g beta t).Ensures fun t =>
      t.Is a gamma (N + Bus.program s) (D + fingerprint b (instruction inner s m)) := by
  obtain ⟨_, b₁, b₂, b₃, b₄, b₅, _⟩ := powers.beta
  have ⟨v₂, _⟩ := numerals
  refine (checkWord_sound h air.main _).bind fun w₀ e₁ => ?_
  refine (checkWord_sound h air.main _).bind fun w₁ e₂ => ?_
  refine (checkWord_sound h air.main _).bind fun w₂ e₃ => ?_
  refine (checkWord_sound h air.main _).bind fun w₃ e₄ => ?_
  refine (checkConst_sound h _).bind fun tag e₅ => ?_
  refine (checkConst_sound h _).bind fun start e₆ => ?_
  refine (cell_two h _ _).bind fun position e₇ => ?_
  refine (checkDot_sound h _ _).bind fun tuple e₈ => ?_
  refine (checkSum_sound h _).bind fun second e₉ => ?_
  refine (checkConst_sound h _).bind fun less e₁₀ => ?_
  refine (checkMul_sound h _ _).bind fun off e₁₁ => ?_
  refine (checkMul_sound h _ _).bind fun s₁ e₁₂ => ?_
  refine (checkMul_sound h _ _).bind fun s₂ e₁₃ => ?_
  refine (checkMul_sound h _ _).bind fun s₃ e₁₄ => ?_
  refine (checkDot_sound h _ _).bind fun rest e₁₅ => ?_
  refine (cell_two h _ _).bind fun num e₁₆ => ?_
  refine (checkDot_sound h _ _).bind fun den e₁₇ => .pure ⟨?_, ?_⟩
  · rw [e₁₆, begun.num, groups.program]
  · unfold Denotes at *
    rw [value_minus_one] at e₁₀
    rw [value_minus] at e₆
    rw [show instruction inner s m = Bus.tuple _ from rfl, fingerprint_tuple]
    simp only [listBatch, e₁₇, pairSum, e₁₅, e₁₄, e₁₃, e₁₂, e₁₁, e₁₀, e₉, cellSum, e₈, e₇, e₆, e₅, e₄, e₃,
      e₂, e₁, v₂, b₁, b₂, b₃, b₄, b₅, groups.program, groups.wired, groups.fold, begun.den,
      air.sel Sel.INDEX (by decide), air.sel Sel.DIGITS (by decide), realizes_zero h]
    generalize Bus.word m 60 = y₀
    generalize Bus.word m 48 = y₁
    generalize Bus.word m 52 = y₂
    generalize Bus.word m 56 = y₃
    grobner

theorem checkConstantChunk_sound (h : p.Realizes l words a) (air : c.Have a s m n)
    (powers : Powers a beta b 8) {two off four : Nat} (h₂ : a two = 2) (h₄ : a four = 4)
    (ho : a off = -s Sel.CONSTANT) (j : Nat) {t : Slot} {N D : Ef} (begun : t.Is a gamma N D) :
    (checkConstantChunk p l inner c beta two off four j t).Ensures fun t =>
      t.Is a gamma (N + s Sel.CONSTANT)
        (D + s Sel.CONSTANT * fingerprint b (constantChunk inner s m j)) := by
  obtain ⟨_, b₁, b₂, b₃, b₄, b₅, _⟩ := powers.beta
  refine (checkConst_sound h _).bind fun shift e₁ => ?_
  refine (checkFma_sound h _ _ _).bind fun chunk e₂ => ?_
  refine (checkDot_sound h _ _).bind fun tuple e₃ => ?_
  have f : a tuple = fingerprint b (constantChunk inner s m j) := by
    unfold Denotes at *
    rw [value_mod, Ef.natCast_add, Ef.natCast_add, ← value_nat (minus _), value_minus] at e₁
    rw [show constantChunk inner s m j = Bus.tuple _ from rfl, fingerprint_tuple]
    simp only [listBatch, e₃, pairSum, e₂, e₁, h₂, h₄, b₁, b₂, b₃, b₄, b₅, air.main,
      air.sel Sel.INDEX (by decide)]
    generalize ((4 * (inner.memoryStart + 1) : Nat) : Ef) = x
    grobner
  have := checkAddition_sound (num := c.sel Sel.CONSTANT) h begun ho f
  rw [air.sel Sel.CONSTANT (by decide)] at this
  exact this

theorem checkHashChunk_sound (h : p.Realizes l words a) (air : c.Have a s m n)
    (powers : Powers a beta b 8) {two off : Nat} (h₂ : a two = 2)
    (ho : a off = -s Sel.HASH) (j : Nat) {t : Slot} {N D : Ef} (begun : t.Is a gamma N D) :
    (checkHashChunk p l c beta two off j t).Ensures fun t =>
      t.Is a gamma (N + -s Sel.HASH) (D + s Sel.HASH * fingerprint b (hashChunk s n j)) := by
  obtain ⟨_, b₁, b₂, b₃, b₄, b₅, _⟩ := powers.beta
  refine (checkConst_sound h _).bind fun shift e₁ => ?_
  refine (cell_two h _ _).bind fun chunk e₂ => ?_
  refine (checkDot_sound h _ _).bind fun tuple e₃ => ?_
  have f : a tuple = fingerprint b (hashChunk s n j) := by
    unfold Denotes at *
    rw [value_mod, Ef.natCast_add, ← value_nat (minus _), value_minus] at e₁
    have v : ((2 : Nat) : Ef) = 2 := rfl
    rw [show hashChunk s n j = Bus.tuple _ from rfl, fingerprint_tuple]
    simp only [listBatch, e₃, pairSum, e₂, e₁, v, h₂, b₁, b₂, b₃, b₄, b₅, air.next,
      air.sel Sel.INDEX (by decide)]
    grobner
  have := checkAddition_sound (num := off) h begun ho f
  rw [ho] at this
  exact this

theorem checkOwnState_sound (h : p.Realizes l words a) (air : c.Have a s m n) (groups : g.Have a s m)
    (powers : Powers a beta b 8) {t₀ t₂ : Slot} {N₀ N₂ D₀ D₂ : Ef} (ht₀ : t₀.Is a gamma N₀ D₀)
    (ht₂ : t₂.Is a gamma N₂ D₂) : (checkOwnState p l c g beta t₀ t₂).Ensures fun r =>
      r.1.Is a gamma (N₀ + -s Sel.CHAIN) (D₀ + s Sel.CHAIN * fingerprint b (ownState s m)) ∧
      r.2.Is a gamma (N₂ + s Sel.CHAIN * Bus.stop m) (D₂ + s Sel.CHAIN * fingerprint b (ownEnd s m)) := by
  obtain ⟨_, b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := powers.beta
  have ⟨_, v₃, _, v₅, _⟩ := numerals
  have own := air.sel Sel.CHAIN (by decide)
  refine (checkConst_sound h _).bind fun less e₁ => ?_
  refine (checkMul_sound h _ _).bind fun off e₂ => ?_
  refine (checkConst_sound h _).bind fun tag e₃ => ?_
  refine (checkDot_sound h _ _).bind fun state e₄ => ?_
  unfold Denotes at *
  rw [value_minus_one] at e₁
  have ho : a off = -s Sel.CHAIN := by
    rw [e₂, e₁, own]
    grobner
  have f₀ : a state = fingerprint b (ownState s m) := by
    rw [show ownState s m = Bus.tuple _ from rfl, fingerprint_tuple]
    simp only [listBatch, e₄, pairSum, e₃, v₃, b₁, b₂, b₃, b₄, b₅, b₆, air.main, groups.index]
    grobner
  refine (checkAddition_sound h ht₀ ho f₀).bind fun t₀ r₀ => ?_
  refine (checkConst_sound h _).bind fun tag' e₅ => ?_
  refine (cell_two h _ _).bind fun d₀ e₆ => ?_
  refine (cell_two h _ _).bind fun d₁ e₇ => ?_
  refine (cell_two h _ _).bind fun d₂ e₈ => ?_
  refine (cell_two h _ _).bind fun d₃ e₉ => ?_
  refine (checkDot_sound h _ _).bind fun ends e₁₀ => ?_
  unfold Denotes at *
  have f₂ : a ends = fingerprint b (ownEnd s m) := by
    rw [show ownEnd s m = Bus.tuple _ from rfl, fingerprint_tuple]
    simp only [listBatch, e₁₀, pairSum, e₅, e₆, e₇, e₈, e₉, v₅, b₁, b₂, b₃, b₄, b₅, b₆, b₇, air.main,
      groups.index]
    grobner
  refine (checkProduct_sound h ht₂ ho f₂).bind fun t₂ r₂ => .pure ⟨ho ▸ r₀, ?_⟩
  rw [own, groups.stop] at r₂
  exact r₂

private theorem quarter_values :
    value 13835058052060938240 = Ef.ofBase Digits.HALF * Ef.ofBase Digits.HALF - 1 ∧
    value 4611686017353646080 = -(Ef.ofBase Digits.HALF * Ef.ofBase Digits.HALF) ∧
    value 9223372034707292160 = -Ef.ofBase Digits.HALF := by decide

theorem checkNextState_sound (h : p.Realizes l words a) (air : c.Have a s m n) (groups : g.Have a s m)
    (powers : Powers a beta b 8) {t₁ t₃ : Slot} {N₁ N₃ D₁ D₃ : Ef} (ht₁ : t₁.Is a gamma N₁ D₁)
    (ht₃ : t₃.Is a gamma N₃ D₃) : (checkNextState p l c g beta t₁ t₃).Ensures fun r =>
      r.1.Is a gamma (N₁ + s Sel.TO_CHAIN * (1 - Bus.stop m))
        (D₁ + s Sel.TO_CHAIN * fingerprint b (nextState s m)) ∧
      r.2.Is a gamma (N₃ + s Sel.TO_CHAIN * Bus.stop m)
        (D₃ + s Sel.TO_CHAIN * fingerprint b (nextStart s m)) := by
  obtain ⟨_, b₁, b₂, b₃, b₄, b₅, b₆, _⟩ := powers.beta
  have ⟨_, v₃, v₄, _⟩ := numerals
  have ⟨q₁, q₂, q₃⟩ := quarter_values
  have chain := air.sel Sel.TO_CHAIN (by decide)
  have one := realizes_one h
  have zero := realizes_zero h
  refine (checkConst_sound h _).bind fun less e₁ => ?_
  refine (checkMul_sound h _ _).bind fun off e₂ => ?_
  refine (checkLinear_sound h _ _).bind fun change e₃ => ?_
  refine (checkFma_sound h _ _ _).bind fun index e₄ => ?_
  refine (cell_two h _ _).bind fun next e₅ => ?_
  refine (checkDot_sound h _ _).bind fun place e₆ => ?_
  refine (checkConst_sound h _).bind fun four e₇ => ?_
  refine (checkConst_sound h _).bind fun tag e₈ => ?_
  refine (checkDot_sound h _ _).bind fun state e₉ => ?_
  refine (checkSub_sound h _ _).bind fun go e₁₀ => ?_
  unfold Denotes at *
  rw [value_minus_one] at e₁
  have ho : a off = -s Sel.TO_CHAIN := by
    rw [e₂, e₁, chain]
    grobner
  have f₁ : a state = fingerprint b (nextState s m) := by
    rw [show nextState s m = Bus.tuple _ from rfl, fingerprint_tuple]
    simp only [listBatch, e₉, pairSum, e₈, e₇, e₆, e₅, e₄, e₃, termSum, q₁, q₂, q₃, v₃, v₄, b₁, b₂, b₃, b₄, b₅,
      b₆, one, zero, air.main, groups.index]
    generalize Ef.ofBase Digits.HALF = half
    grobner
  refine (checkProduct_sound h ht₁ ho f₁).bind fun t₁ r₁ => ?_
  refine (cell_two h _ _).bind fun start e₁₁ => ?_
  refine (checkFma_sound h _ _ _).bind fun start' e₁₂ => ?_
  unfold Denotes at *
  have f₃ : a start' = fingerprint b (nextStart s m) := by
    rw [show nextStart s m = Bus.tuple _ from rfl, fingerprint_tuple]
    simp only [listBatch, e₁₂, e₁₁, pairSum, e₇, e₆, e₅, v₄, b₁, b₂, b₃, one, zero, air.main, groups.index]
    grobner
  refine (checkProduct_sound h ht₃ ho f₃).bind fun t₃ r₃ => .pure ⟨?_, ?_⟩
  · rw [chain, e₁₀, one, groups.stop] at r₁
    exact r₁
  · rw [chain, groups.stop] at r₃
    exact r₃

end

end Rvm.Reflect
