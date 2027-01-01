import Rvm.Poseidon2
import Rvm.Reflect.Checks
import Rvm.Reflect.Equality
import Rvm.Reflect.Selectors
import Rvm.Reflect.Tape

/-! A small program that the kernel checks as a whole.

It has the kinds of rows and of expressions that a compiled verifier has, in the order and with
the sharing of `core/rvm/src/circuit.rs`: 104 gates, 6 sums, a seventh power, 3 digit rows, an
equality row and 3 folds, in 48 chunks. They compute

- 64 squarings of one cell with a comparison, and the digit rows for the same cell,
- the indicator of one row and of a range of rows at a point of eight coordinates,
- one partial round of Poseidon2 on sixteen cells,
- eight factors of an equality product.

This is not a program of a production key. It shows that the parts fit together: the kernel
evaluates the checks (`mini_program_canonical`, `mini_checks`), and their theorems give the
values of the cells in an accepted trace (`mini_accepted`), without a hypothesis about any
row. -/
namespace Rvm.Reflect.Feasibility

open Replay
open Lean.Grind (Semiring)

/-! ## A partial round of Poseidon2 -/

section
variable (p : FullProgram) (l : Layout)

/-- `x d + total` for each cell and the constant at its position. -/
def checkDiagonal (total : Nat) : List Nat → List Nat → Replay (List Nat)
  | x :: xs, d :: ds => do
    let c ← checkConst p l d
    let y ← checkFma p l x c total
    let ys ← checkDiagonal total xs ds
    pure (y :: ys)
  | _, _ => pure []

/-- A partial round on the cells of a state. -/
def checkPartialRound (key : Nat) (diag : List Nat) : List Nat → Replay (List Nat)
  | [] => fail
  | x :: xs => do
    let z ← checkSeventh p l x key
    let total ← checkSum p l (z :: xs)
    checkDiagonal p l total (z :: xs) diag

end

section
variable {p : FullProgram} {l : Layout} {words : Nat → Fp} {a : Assignment}

private theorem check_diagonal (h : p.Realizes l words a) (total : Nat) : ∀ xs ds : List Nat,
    (checkDiagonal p l total xs ds).Ensures fun ys => ∀ i < xs.length, i < ds.length →
      at' a ys i = at' a xs i * value (ds.getD i 0) + a total
  | [], _ => fun _ _ _ _ _ hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, [] => fun _ _ _ _ _ _ hi => absurd hi (Nat.not_lt_zero _)
  | x :: xs, d :: ds => (checkConst_sound h d).bind fun c e => (checkFma_sound h x c total).bind
    fun y f => (check_diagonal h total xs ds).bind fun ys all => .pure fun i hx hd => by
      unfold Denotes at e f
      cases i with
      | zero =>
        rw [e] at f
        exact f
      | succ i => exact all i (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hd)

/-- The cells have the state after partial round `j`. -/
theorem checkPartialRound_sound (h : p.Realizes l words a) (j : Nat) {cells : List Nat}
    (size : cells.length = 16) :
    (checkPartialRound p l (Compiled.Poseidon2.keys.getD (64 + j) 0) Compiled.Poseidon2.diag
      cells).Ensures fun out => ∀ i : Fin 16,
        at' a out i = Poseidon2.partialRound j (fun i => at' a cells i) i := by
  match cells, size with
  | x :: xs, size =>
    refine (checkSeventh_sound h _ _).bind fun z e => (checkSum_sound h _).bind fun total s =>
      (check_diagonal h total _ _).mono fun out all i => ?_
    unfold Denotes at e s
    have cell (i : Fin 16) : at' a (z :: xs) i = Poseidon2.replace (fun i => at' a (x :: xs) i)
        (((fun i : Fin 16 => at' a (x :: xs) i) 0 + Poseidon2.partialKey j) ^ 7) i := by
      unfold Poseidon2.replace
      match i with
      | ⟨0, _⟩ => exact e
      | ⟨i + 1, hi⟩ =>
        rw [ite_eq_right fun c => Nat.succ_ne_zero i (congrArg Fin.val c)]
        rfl
    have length : (z :: xs).length = 16 := size
    rw [all i (Nat.lt_of_lt_of_eq i.isLt length.symm) i.isLt, s, cell_sum_eq, length, cell,
      Poseidon2.partialRound, Poseidon2.internal]
    have sum : sumTo (at' a (z :: xs)) 16 = sumTo (Poseidon2.get (Poseidon2.replace
        (fun i => at' a (x :: xs) i)
        (((fun i : Fin 16 => at' a (x :: xs) i) 0 + Poseidon2.partialKey j) ^ 7))) 16 :=
      sumTo_congr fun i hi =>
        (cell ⟨i, hi⟩).trans (Poseidon2.get_val _ ⟨i, hi⟩).symm
    rw [sum]
    show _ * Poseidon2.diag i + _ = _
    grobner

end

/-! ## The program -/

/-- The blocks of the small machine. -/
def layout : Layout := ⟨8, 16, 1, 8, 1, 2, 3, 1, 3, 1, 26, 2, 15⟩

/-- Its chunks. -/
def program : FullProgram where
  program := [0, 0, 0, 0]
  fixed := [(0, 0, 0, 0), (1, 1, 0, 0), (2, 0, 1, 0), (3, 0, 0, 1)]
  publicCells := [4, 5, 6, 7, 8, 9, 10, 11, 12]
  chunks := .node 16 (.page [
    (949201600717, 0, 0, 0),
    (281474991456477, 5629576858239197, 59392100555620371, 0),
    (205, 0, 0, 0),
    (281474991587549, 94489280733, 880468295703, 0),
    (205, 0, 0, 0),
    (281474991587549, 103079215325, 880468295705, 0),
    (10158235, 281479271743489, 65537, 0),
    (10223772, 281479271743489, 65537, 0),
    (10289309, 0, 0, 0),
    (57139806825152593, 0, 0, 0),
    (51229223154876417, 43910165096628241, 44473712040214528, 18858827738906625),
    (51792181698625537, 19703252669235201, 51510702426750977, 20547677599563777),
    (52355140242374657, 21392102529892353, 52073660970500097, 22236527460220929),
    (0, 65, 19, 181),
    (26458647816896605, 25614222884339768, 25895697863344219, 26177172840120412),
    (27584547724001377, 26740122793672798, 27021597770448991, 27303072747225184)])
    (.node 16 (.page [
    (28710447631106149, 27866022700777570, 28147497677553763, 28428972654329956),
    (29836347538210921, 28991922607882342, 29273397584658535, 29554872561434728),
    (30962247445315693, 30117822514987114, 30399297491763307, 30680772468539500),
    (32088147352420465, 31243722422091886, 31525197398868079, 31806672375644272),
    (33214047259525237, 32369622329196658, 32651097305972851, 32932572282749044),
    (34339947166630009, 33495522236301430, 33776997213077623, 34058472189853816),
    (35465847073734781, 34621422143406202, 34902897120182395, 35184372096958588),
    (36591746980839553, 35747322050510974, 36028797027287167, 36310272004063360),
    (37717646887944325, 36873221957615746, 37154696934391939, 37436171911168132),
    (38843546795049097, 37999121864720518, 38280596841496711, 38562071818272904),
    (39969446702153869, 39125021771825290, 39406496748601483, 39687971725377676),
    (41095346609258641, 40250921678930062, 40532396655706255, 40813871632482448),
    (42221246516363413, 41376821586034834, 41658296562811027, 41939771539587220),
    (43347146423468185, 42502721493139606, 42784196469915799, 43065671446691992),
    (45036000572473362, 43347146413506682, 44473046320349240, 44754525595697170),
    (46161900479578130, 45317475549249554, 45598950526025746, 45880425502801938)])
    (.page [
    (47287796091256999, 46443375456354322, 46724850433130514, 47006321121165369),
    (48413696005046443, 47569271068033192, 47850746051494057, 48132221021585578),
    (49539866495484069, 48695170975137964, 48976907944591523, 49258120935768126),
    (50666256028860434, 49821345767227558, 50102545865965631, 50384295720779942),
    (53481044440383556, 52636619510120629, 52918094485585986, 53199569463607363),
    (54606944347488328, 53762519417159749, 54043994393935942, 54325469370712135),
    (55732844254593100, 54888419324264521, 55169894301040714, 55451369277816907),
    (56858744161697872, 56014319231369293, 56295794208145486, 56577269184921679),
    (268435456, 72057594037927936, 18446744069414584320, 2949845317987848448),
    (18446744069414584319, 2, 9223372034707292161, 3),
    (4, 9223372034707292160, 18446744069414584318, 18446744069414584317),
    (16140901060737761281, 17293822565076172801, 17870283317245378561, 2305843008676823040),
    (1152921504338411520, 576460752169205760, 18446744065119617026, 0),
    (0, 0, 0, 0),
    (0, 0, 0, 0),
    (0, 0, 0, 0)]))

def powersEvidence : List Evidence := [
    .gate 0, .gate 1, .gate 2, .gate 3, .gate 4, .gate 5, .gate 6, .gate 7, .gate 8, .gate 9,
    .gate 10, .gate 11, .gate 12, .gate 13, .gate 14, .gate 15, .gate 16, .gate 17, .gate 18,
    .gate 19, .gate 20, .gate 21, .gate 22, .gate 23, .gate 24, .gate 25, .gate 26, .gate 27,
    .gate 28, .gate 29, .gate 30, .gate 31, .gate 32, .gate 33, .gate 34, .gate 35, .gate 36,
    .gate 37, .gate 38, .gate 39, .gate 40, .gate 41, .gate 42, .gate 43, .gate 44, .gate 45,
    .gate 46, .gate 47, .gate 48, .gate 49, .gate 50, .gate 51, .gate 52, .gate 53, .gate 54,
    .gate 55, .gate 56, .gate 57, .gate 58, .gate 59, .gate 60, .gate 61, .gate 62, .gate 63,
    .gate 64]

def digitsEvidence : List Evidence := [
    .digit 0, .digit 1, .digit 2, .constant 0, .constant 1, .dot 0, .gate 65]

def rowsEvidence : List Evidence := [
    .constant 2, .gate 66, .constant 2, .gate 67, .constant 2, .gate 68, .constant 2, .gate 69,
    .constant 2, .gate 70, .constant 2, .gate 71, .constant 2, .gate 72, .constant 2, .gate 73,
    .gate 74, .gate 75, .gate 76, .gate 77, .gate 78, .gate 79, .gate 80, .gate 81, .gate 82,
    .gate 83, .gate 84, .gate 81, .gate 82, .gate 85, .gate 86, .constant 2, .gate 87]

def roundEvidence : List Evidence := [
    .constant 3, .sbox 0, .dot 1, .dot 2, .dot 3, .dot 4, .dot 5, .constant 4, .gate 88,
    .gate 89, .constant 5, .gate 90, .constant 6, .gate 91, .constant 7, .gate 92, .constant 8,
    .gate 93, .constant 9, .gate 94, .constant 10, .gate 95, .constant 11, .gate 96,
    .constant 12, .gate 97, .constant 13, .gate 98, .constant 14, .gate 99, .constant 15,
    .gate 100, .constant 16, .gate 101, .constant 17, .gate 102, .constant 18, .gate 103]

/-! ## The checks -/

/-- The indicator of row 173 and of the rows from 40 to 103, at the point in the cells 57
to 64. -/
def checkRows : Replay (Nat × Nat) := do
  let complements ← checkComplements program layout (cells (57 + ·) 8)
  let comp := fun b => complements.getD b 0
  let row ← checkAt program layout (57 + ·) comp 173 8
  let low ← checkFrom program layout (57 + ·) comp 8 40
  let high ← checkFrom program layout (57 + ·) comp 8 104
  let range ← checkSub program layout low high
  pure (row, range)

/-- The chunks are canonical: all words and entries, the folds, the digit rows and the Merkle
chains, also those of the two folds that nothing uses. -/
theorem mini_program_canonical : program.Canonical layout :=
  FullProgram.canonical_check_sound (by decide +kernel)

/-- All five certificates, evaluated by the kernel. -/
theorem mini_checks :
    (checkBasePower program layout 56).run powersEvidence (fun _ => true) = true ∧
    (checkBaseElement program layout 56).run digitsEvidence (fun _ => true) = true ∧
    checkRows.run rowsEvidence (fun r => Nat.beq r.1 173 && Nat.beq r.2 180) = true ∧
    (checkPartialRound program layout (Compiled.Poseidon2.keys.getD 64 0) Compiled.Poseidon2.diag
      (cells (65 + ·) 16)).run roundEvidence (fun s => s == cells (187 + ·) 16) = true ∧
    (checkChain program layout (fun k => k) 81 ((8 + 7) / 8) 0 89 90).run [] (Nat.beq · 203) =
      true := by
  decide +kernel

/-- The values of the cells of the program. -/
structure Computes (a : Assignment) : Prop where
  powers : pow2 (a 56) 64 = pow2 (a 56) 32
  digits : Digits.BaseElement (a 56)
  row : a 173 = rowAtPoint (fun b => a (57 + b)) 173 8
  range : a 180 = fromPoint (fun b => a (57 + b)) 8 40 - fromPoint (fun b => a (57 + b)) 8 104
  round : ∀ i : Fin 16, a (187 + i) = Poseidon2.partialRound 0 (fun i => a (65 + i)) i
  equality : a 203 = a 90 * equalityProduct (fun i => a (81 + i)) (a 89) 8

theorem mini_computes {words : Nat → Fp} {a : Assignment} (h : program.Realizes layout words a) :
    Computes a := by
  have ⟨powers, digits, rows, round, equality⟩ := mini_checks
  obtain ⟨_, _, powers⟩ := run_sound powers (checkBasePower_sound h 56)
  obtain ⟨_, _, digits⟩ := run_sound digits (checkBaseElement_sound h 56)
  have sound : checkRows.Ensures fun r => a r.1 = rowAtPoint (fun b => a (57 + b)) 173 8 ∧
      a r.2 = fromPoint (fun b => a (57 + b)) 8 40 - fromPoint (fun b => a (57 + b)) 8 104 := by
    refine (checkComplements_sound h _).bind fun complements all => ?_
    rw [cells_length] at all
    have comps (b : Nat) (hb : b < 8) : a (complements.getD b 0) = 1 - a (57 + b) :=
      (all b hb).trans (by rw [at_cells _ hb])
    refine (checkAt_sound (comp := fun b => complements.getD b 0) h comps 173 8
      (Nat.le_refl _)).bind fun row e => ?_
    refine (checkFrom_sound (comp := fun b => complements.getD b 0) h comps 40).bind
      fun low e₁ => ?_
    refine (checkFrom_sound (comp := fun b => complements.getD b 0) h comps 104).bind
      fun high e₂ => ?_
    refine (checkSub_sound h _ _).bind fun range e₃ => .pure ⟨e, ?_⟩
    unfold Denotes at e₃
    rw [e₃, e₁, e₂]
  obtain ⟨⟨_, _⟩, same, row, range⟩ := run_sound rows sound
  rw [Bool.and_eq_true] at same
  obtain rfl := Nat.eq_of_beq_eq_true same.1
  obtain rfl := Nat.eq_of_beq_eq_true same.2
  obtain ⟨_, same, round⟩ := run_sound round (checkPartialRound_sound h 0 (cells_length _ _))
  obtain rfl := eq_of_beq same
  obtain ⟨_, same, chain, value⟩ := run_sound equality (checkChain_sound h (fun k => k) 81 8 89 90)
  obtain rfl := Nat.eq_of_beq_eq_true same
  refine ⟨powers, digits, row, range, fun i => ?_, ?_⟩
  · have := round i
    rw [at_cells _ i.isLt] at this
    rw [this]
    exact congrArg (fun s => Poseidon2.partialRound 0 s i) (funext fun i => at_cells _ i.isLt)
  · have ⟨holds, _⟩ := chain.holds 0 (by decide)
    have point := chain.point 0 (by decide)
    have weight := chain.weight 0 (by decide)
    have coins := chain.coins 0 (by decide)
    rw [ite_eq_left rfl] at point weight
    rw [point, weight] at holds
    rw [value]
    refine holds.trans (congrArg _ ?_)
    have same : ∀ n ≤ 8, equalityProduct (fun i => a ((equalityAt program layout 0).coins + i))
        (a 89) n = equalityProduct (fun i => a (81 + i)) (a 89) n := by
      intro n
      induction n with
      | zero => exact fun _ => rfl
      | succ n ih =>
        intro hn
        rw [equalityProduct, equalityProduct, ih (by omega), coins n hn]
    exact same 8 (Nat.le_refl 8)

/-- The layout is one that the verifier accepts, so the next theorem is not about an empty
set of machines for a trivial reason. -/
theorem mini_layout_valid : layout.Valid := by decide +kernel

/-- From an accepted trace of the small machine to all values, without a hypothesis about its
rows. The program hash absorbs the chunks of this program. -/
theorem mini_accepted {T : Trace} {restarts : List Nat} {key words : Nat → Fp}
    (h : T.Accepted layout restarts key words) (absorbs : T.AbsorbsFull layout program) :
    Computes (T.memory layout) :=
  mini_computes (Trace.full_program_sound h absorbs mini_program_canonical)

end Rvm.Reflect.Feasibility
