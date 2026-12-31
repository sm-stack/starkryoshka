import Rvm.Memory
import Rvm.Production

/-! From an accepted trace to the contracts of `Rvm.Circuit` and `Rvm.Production`.

The program rows send their packed control columns on the bus and the constants send
their cells. The program hash receives each chunk where it absorbs it. So the control
columns (`program_row`) and the constants (`constant_row`) are the chunks in the hash
input. An address that a chip reads is a cell, hence below `2^15`, and `unpack_pack`
recovers it from the packed word although no equation bounds the column. With the chips
and `Accepted.memory_bus_coherent` this gives the contract of every gate, dot and digit
row (`gate_row`, `dot_row`, `digit_row`) and of the pinned cells (`pinned`).

`slice_satisfies` puts these together. Its one hypothesis about rows is that the fold rows
hold. A fold takes the digest of its leaf from a chain of permutations, and no theorem
here follows such a chain. `program_digest` says that the claimed program digest is the
sponge hash of the absorbed chunks. That these are the chunks of one known program is the
collision resistance of that sponge, which is no theorem either. -/
namespace Rvm

open Lean.Grind (Semiring)

namespace Bus

/-- The rows and slots with the tag of a program chunk. -/
private theorem code_slots : ∀ K ∈ kinds, ∀ k < TERMS, tag (ofKind K) k = 2 →
    20 ≤ k ∧ ofKind K 5 = 0 ∧ ofKind K 6 = 0 := by decide +kernel

private theorem code_first : ∀ K ∈ kinds, tag (ofKind K) 20 = 2 →
    (program (ofKind K) = 1 ∧ ofKind K 19 = 0 ∧ ofKind K 3 = 0) ∨
    (K = [18, 19] ∨ K = [3]) := by decide +kernel

private theorem code_rest : ∀ K ∈ kinds, ∀ k < TERMS, 21 ≤ k → tag (ofKind K) k = 2 →
    K = [18, 19] ∨ K = [3] ∧ k < 23 := by decide +kernel

private theorem code_program : ∀ K ∈ kinds, ∀ b < 18, 9 ≤ b → ofKind K b = 1 →
    program (ofKind K) = 1 ∧ ofKind K 19 = 0 ∧ ofKind K 3 = 0 ∧ ofKind K 6 = 0 := by decide +kernel

private theorem wired_kinds : ∀ K ∈ kinds, (ofKind K 15 = 1 → K = [15]) ∧
    (ofKind K 17 = 1 → K = [17]) ∧ (ofKind K 13 = 1 → K = [13]) := by decide +kernel

private theorem code_constant : ∀ K ∈ kinds, ofKind K 19 = 1 → K = [18, 19] := by decide +kernel

/-- The rows of the program are the ones of its blocks. -/
private theorem program_eq {s : Nat → Ef} {K : List Nat} (h : IsKind s K) :
    program s = program (ofKind K) ∧ wired s = wired (ofKind K) := by
  have v := fun i m => h i m
  constructor <;>
    simp only [program, leaf, wired, fold, Sel.GATE, Sel.DOT, Sel.SBOX, Sel.EQUALITY, Sel.BASE,
      Sel.EXT, Sel.DIGITS, Nat.reduceAdd, v 9 (by decide), v 10 (by decide), v 11 (by decide),
      v 12 (by decide), v 13 (by decide), v 14 (by decide), v 15 (by decide), v 16 (by decide),
      v 17 (by decide)]

end Bus

namespace Trace
variable {l : Layout} {restarts : List Nat} {T : Trace} {program words : Nat → Fp}

/-! ## The program bus -/

/-- The blocks of the program and the memory. -/
theorem isSet_block {r b : Nat} (hb : 9 ≤ b ∧ b < 19) : l.isSet r b ↔
    ¬r < 3 * l.permutations ∧ l.programStart ≤ r ∧ l.block r = some b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hb.1
  have : c < 10 := by omega
  match c with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => exact Iff.rfl
  | c + 10 => omega

theorem selector_block (valid : l.Valid) (restarts : List Nat) {r b : Nat} (hb : 9 ≤ b ∧ b < 19)
    (start : l.programStart ≤ r) (block : l.block r = some b) : markedAtRow l restarts r b = 1 := by
  have := valid.order
  rw [selector_eq _ _ _ (by unfold Sel.HASH_LAST Sel.INDEX; omega)]
  exact flag_true ((isSet_block hb).2 ⟨by omega, start, block⟩)

private theorem next_eq {r : Nat} (h : r + 1 < l.rows) : T.next l r = T.row (r + 1) :=
  ite_eq_left h

/-- Chunk `i` in the input of the program hash. Permutation `i / 3 + 1` absorbs it. -/
def absorbed (T : Trace) (i : Nat) : Chunk := fun j => T.main (3 * (i / 3) + 3) (4 * (i % 3) + j)

/-- The program hash receives chunk `i`. -/
private def Receives (l : Layout) (T : Trace) (t : Bus.Term) : Prop :=
  ∃ i < 3 * l.hash, t.entry 1 = (i : Ef) ∧ ∀ j : Fin 4, t.entry (2 + j) = Ef.ofBase (T.absorbed i j)

/-- What is left of the slots after 20 if the row is no program row. -/
private theorem code_entries {r : Nat} (chain : markedAtRow l restarts r Sel.TO_CHAIN = 0)
    (own : markedAtRow l restarts r Sel.CHAIN = 0) (none : Bus.program (markedAtRow l restarts r) = 0)
    (wired : Bus.wired (markedAtRow l restarts r) = 0)
    (fold : Bus.fold (markedAtRow l restarts r) = 0)
    (digits : markedAtRow l restarts r Sel.DIGITS = 0) {j : Nat} (hj : j < 4) :
    (T.term l restarts r (20 + j)).num = markedAtRow l restarts r 19 -
      (if j < 3 then markedAtRow l restarts r 3 else 0) ∧
    ∀ i < 6, (T.term l restarts r (20 + j)).entry i =
      markedAtRow l restarts r 19 * Bus.constantChunk l (markedAtRow l restarts r) (T.row r) j i +
      (if j < 3 then markedAtRow l restarts r 3 *
        Bus.hashChunk (markedAtRow l restarts r) (T.next l r) j i else 0) := by
  have first (i : Nat) (hi : i < 6) : Bus.instruction l (markedAtRow l restarts r) (T.row r) i = 0 := by
    simp only [Bus.instruction, none, wired, fold, digits, Bus.tuple]
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      grobner
    | i + 6 => omega
  match j with
  | 0 | 1 | 2 | 3 =>
    simp only [term, Bus.term, Nat.reduceLT, ite_false, Nat.reduceAdd, Bus.otherTerm, chain, own,
      none, fold, ite_true, Sel.CONSTANT, Sel.HASH]
    exact ⟨by grobner, fun i hi => by first | rw [first i hi]; grobner | grobner⟩
  | j + 4 => omega

private theorem Accepted.code_terms (h : T.Accepted l restarts program words) {t : Bus.Term}
    (mem : t ∈ T.terms l restarts words) (first : t.entry 0 = 2) :
    (t.num = 0 ∨ t.num = 1) ∨ Receives l T t := by
  rcases mem_terms.1 mem with ⟨i, _, rfl⟩ | ⟨r, hr, k, hk, rfl⟩
  · exact .inl (.inr rfl)
  obtain ⟨K, hK, kind⟩ := Bus.row_kind h.valid restarts r
  have s := fun i m => kind i m
  rw [show (T.term l restarts r k).entry 0 = _ from Bus.tag_eq l _ _ _ hk, (kind.closed k).2.1]
    at first
  have ⟨low, chain, own⟩ := Bus.code_slots K hK k hk first
  rw [← s _ (by decide)] at chain own
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le low
  have small : j < 4 := by unfold Bus.TERMS at hk; omega
  have cases : (j = 0 ∧ Bus.program (Bus.ofKind K) = 1 ∧ Bus.ofKind K 19 = 0 ∧ Bus.ofKind K 3 = 0) ∨
      K = [18, 19] ∨ K = [3] ∧ j < 3 := by
    by_cases zero : j = 0
    · subst zero
      rcases Bus.code_first K hK first with e | e | e
      · exact .inl ⟨rfl, e⟩
      · exact .inr (.inl e)
      · exact .inr (.inr ⟨e, by decide⟩)
    · exact .inr ((Bus.code_rest K hK _ hk (by omega) first).imp_right fun e => ⟨e.1, by omega⟩)
  have program := Bus.program_eq kind
  have fold := (kind.closed 0).2.2
  rcases cases with ⟨rfl, one, constant, hash⟩ | rfl | ⟨rfl, lt⟩
  · refine .inl (.inr ?_)
    show Bus.program _ + markedAtRow l restarts r 19 - markedAtRow l restarts r 3 -
      markedAtRow l restarts r 6 = 1
    rw [program.1, s 19 (by decide), s 3 (by decide), one, constant, hash, own]
    decide
  · refine .inl (.inr ?_)
    rw [(code_entries (T := T) chain own program.1 program.2 fold (s 13 (by decide)) small).1,
      s 19 (by decide),
      s 3 (by decide)]
    split <;> decide
  · refine .inr ?_
    have entry := (code_entries (T := T) chain own program.1 program.2 fold (s 13 (by decide)) small).2
    rw [s 19 (by decide), s 3 (by decide)] at entry
    simp only [lt, ite_true] at entry
    have ⟨⟨perm, two⟩, turn⟩ : l.isSet r 3 :=
      flag_one ((selector_eq l restarts r (by decide)).symm.trans (s 3 (by decide)))
    have order := h.valid.order
    have row : r + 1 = 3 * ((r - 2 + j) / 3) + 3 := by omega
    have after := next_eq (T := T) (l := l) (r := r) (by omega)
    have value (i : Nat) (hi : i < 6) : (T.term l restarts r (20 + j)).entry i =
        Bus.hashChunk (markedAtRow l restarts r) (T.next l r) j i := by
      rw [entry i hi, show Bus.ofKind [3] 19 = 0 from rfl, show Bus.ofKind [3] 3 = 1 from rfl]
      grobner
    refine ⟨r - 2 + j, by omega, ?_, fun i => ?_⟩
    · rw [value 1 (by decide)]
      show (r : Ef) + ((j : Ef) - 2) = _
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ r by omega)
      rw [Nat.add_sub_cancel_left, Ef.natCast_add, Ef.natCast_add,
        show ((2 : Nat) : Ef) = 2 from rfl]
      grobner
    · rw [value _ (by omega), absorbed, ← row, show (r - 2 + j) % 3 = j by omega, after]
      match i with
      | 0 | 1 | 2 | 3 => rfl

/-- A term with multiplicity one and the tag of a chunk is in the input of the program hash. -/
private theorem Accepted.code_read (h : T.Accepted l restarts program words) {t : Bus.Term}
    (mem : t ∈ T.terms l restarts words) (one : t.num = 1) (tag : t.entry 0 = 2) :
    Receives l T t := by
  obtain ⟨u, _, same, i, lt, position, value⟩ := h.supplier mem one (S := Receives l T)
    fun u mu same => h.code_terms mu ((same 0 (by decide)).trans tag)
  exact ⟨i, lt, (same 1 (by decide)).symm.trans position, fun j =>
    (same (2 + j) (by unfold Bus.WIDTH; omega)).symm.trans (value j)⟩

/-- The packed columns of program row `i` are chunk `i` of the program hash. The columns
that a kind of row does not use are not packed, and the chunk has zeros there. -/
theorem Accepted.program_row (h : T.Accepted l restarts program words) {r : Nat}
    (low : l.programStart ≤ r) (high : r < l.memoryStart) :
    let s := markedAtRow l restarts r
    let second := Bus.wired s + Bus.fold s + s Sel.DIGITS
    let w := fun j => Ef.ofBase (T.absorbed (r - l.programStart) j)
    w 0 = Bus.word (T.row r) 60 ∧ w 1 = second * Bus.word (T.row r) 48 ∧
      w 2 = second * Bus.word (T.row r) 52 ∧ w 3 = Bus.wired s * Bus.word (T.row r) 56 := by
  have order := h.valid.order
  obtain ⟨K, hK, kind⟩ := Bus.row_kind h.valid restarts r
  have s := fun i m => kind i m
  obtain ⟨b, block, b9, b18, _⟩ : ∃ b, l.block r = some b ∧ 9 ≤ b ∧ b < 18 ∧ r < l.memoryStart := by
    rcases Bus.block_range h.valid low with ⟨_, h⟩ | ⟨_, h, _⟩ | h
    · omega
    · omega
    · exact h
  have bit := selector_block h.valid restarts ⟨b9, by omega⟩ low block
  rw [s b ((show ∀ b < 18, 9 ≤ b → b ∈ Bus.used by decide) b b18 b9)] at bit
  have ⟨one, constant, hash, own⟩ := Bus.code_program K hK b b18 b9 bit
  rw [← s _ (by decide)] at constant hash own
  rw [← (Bus.program_eq kind).1] at one
  have entry (i : Nat) : (T.term l restarts r 20).entry i =
      Bus.instruction l (markedAtRow l restarts r) (T.row r) i := by
    show Bus.instruction l _ _ i + markedAtRow l restarts r 19 * _ + markedAtRow l restarts r 3 * _ +
      markedAtRow l restarts r 6 * _ = _
    rw [constant, hash, own]
    grobner
  obtain ⟨i, _, position, value⟩ := h.code_read (t := T.term l restarts r 20)
    (mem_terms.2 (.inr ⟨r, by omega, 20, by decide, rfl⟩))
    (by
      show Bus.program _ + markedAtRow l restarts r 19 - markedAtRow l restarts r 3 -
        markedAtRow l restarts r 6 = 1
      rw [one, constant, hash, own]
      decide)
    (by
      rw [entry]
      show Bus.program _ * 2 = 2
      rw [one]
      decide)
  have : r - l.programStart = i := by
    have := h.valid.rows_le
    have := P_val
    have hash := h.valid.2.2.2.2.2.2.2.2.2
    rw [entry] at position
    refine (Ef.natCast_inj (by omega) (by omega)).1 (Eq.trans ?_ position)
    show _ = Bus.program _ * ((r : Ef) - (l.programStart : Ef))
    rw [one]
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le low
    rw [Nat.add_sub_cancel_left, Ef.natCast_add]
    grobner
  rw [this]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (value 0).symm.trans ((entry _).trans ?_)
    show Bus.program _ * _ = _
    rw [one, Semiring.one_mul]
  · refine (value 1).symm.trans ((entry _).trans ?_)
    rfl
  · refine (value 2).symm.trans ((entry _).trans ?_)
    rfl
  · refine (value 3).symm.trans ((entry _).trans ?_)
    rfl

/-- The constants are the last chunks of the program hash. -/
theorem Accepted.constant_row (h : T.Accepted l restarts program words) {q j : Nat}
    (hq : q < l.constants) (hj : j < 4) (i : Fin 4) :
    T.main (l.memoryStart + (1 + q)) (3 * (4 * j + i)) = T.absorbed (l.programRows + 4 * q + j) i := by
  have order := h.valid.order
  obtain ⟨K, hK, kind⟩ := Bus.row_kind h.valid restarts (l.memoryStart + (1 + q))
  have s := fun i m => kind i m
  have bit : markedAtRow l restarts (l.memoryStart + (1 + q)) 19 = 1 :=
    (selector_eq _ _ _ (by decide)).trans (flag_true ⟨by omega, by omega⟩)
  obtain rfl := Bus.code_constant K hK ((s 19 (by decide)).symm.trans bit)
  have program := Bus.program_eq kind
  have ⟨num, entry⟩ := code_entries (T := T) (s 5 (by decide)) (s 6 (by decide)) program.1
    program.2 (kind.closed 0).2.2 (s 13 (by decide)) hj
  rw [bit, s 3 (by decide), show Bus.ofKind [18, 19] 3 = 0 from rfl] at num entry
  have entry (i : Nat) (hi : i < 6) := (entry i hi).trans (show _ = Bus.constantChunk l
    (markedAtRow l restarts (l.memoryStart + (1 + q))) (T.row (l.memoryStart + (1 + q))) j i by
      split <;> grobner)
  obtain ⟨c, _, position, value⟩ := h.code_read
    (mem_terms.2 (.inr ⟨_, by omega, 20 + j, by unfold Bus.TERMS; omega, rfl⟩))
    (num.trans (by split <;> decide)) (entry 0 (by decide))
  have : l.programRows + 4 * q + j = c := by
    have := h.valid.rows_le
    have := P_val
    have hash := h.valid.2.2.2.2.2.2.2.2.2
    simp only [Layout.CHUNKS_PER_PERM, Layout.CHUNK] at hash
    refine (Ef.natCast_inj (by omega) (by omega)).1 (Eq.trans ?_ ((entry 1 (by decide)).symm.trans position))
    show _ = 4 * ((l.memoryStart + (1 + q) : Nat) : Ef) +
      ((l.programRows : Ef) - ((4 * (l.memoryStart + 1) : Nat) : Ef) + (j : Ef))
    simp only [Ef.natCast_add, Ef.natCast_mul]
    rw [show ((4 : Nat) : Ef) = 4 from rfl, show ((1 : Nat) : Ef) = 1 from rfl]
    grobner
  rw [this]
  refine Ef.ofBase_inj.1 (Eq.trans ?_ ((entry (2 + i) (by omega)).symm.trans (value i)))
  match i with
  | 0 => exact congrArg (T.row _) (show 3 * (4 * j + 0) = 12 * j by omega)
  | 1 => exact congrArg (T.row _) (show 3 * (4 * j + 1) = 12 * j + 3 by omega)
  | 2 => exact congrArg (T.row _) (show 3 * (4 * j + 2) = 12 * j + 6 by omega)
  | 3 => exact congrArg (T.row _) (show 3 * (4 * j + 3) = 12 * j + 9 by omega)

/-! ## Rows of the program -/

private theorem word_pack (r c : Nat) : Bus.word (T.row r) c = Ef.ofBase (packWord
    (T.main r c).val (T.main r (c + 1)).val (T.main r (c + 2)).val (T.main r (c + 3)).val) := by
  have pow (n : Nat) : ((n : Nat) : Ef) = Ef.ofBase (Fp.ofNat n) := rfl
  simp only [Bus.word, packWord, Fp.ofNat_val, row, pow, ← Ef.ofBase_mul, ← Ef.ofBase_add]
  congr 1
  rw [show Fp.ofNat (2 ^ 32) = Fp.ofNat (2 ^ 16) * Fp.ofNat (2 ^ 16) by decide,
    show Fp.ofNat (2 ^ 48) = Fp.ofNat (2 ^ 16) * Fp.ofNat (2 ^ 16) * Fp.ofNat (2 ^ 16) by decide]
  grobner

private theorem cell_small (valid : l.Valid) {n : Nat} (h : n < 16 * l.memory) : n < 2 ^ 15 :=
  Nat.lt_of_lt_of_le h valid.2.2.2.2.2.2.2.1

/-- The address columns of row `r`. -/
def addresses (T : Trace) (r k : Nat) : Nat := (T.main r (48 + k)).val

/-- A gate or dot row: its addresses are the entries of its chunk, and every port has the
value of the cell that its address names. -/
private theorem Accepted.wired_row (h : T.Accepted l restarts program words) {r b : Nat}
    (hb : b = 15 ∨ b = 17) (low : l.programStart ≤ r) (high : r < l.memoryStart)
    (block : l.block r = some b) :
    (unpackControl (T.absorbed (r - l.programStart)) = fun k : Fin 16 => T.addresses r k) ∧
      Chips.Reads (T.memory l) (T.row r) (T.addresses r) := by
  have order := h.valid.order
  obtain ⟨K, hK, kind⟩ := Bus.row_kind h.valid restarts r
  have s := fun i m => kind i m
  have bit := selector_block h.valid restarts (by omega) low block
  have single : K = [b] := by
    rcases hb with rfl | rfl
    · exact (Bus.wired_kinds K hK).1 ((s _ (by decide)).symm.trans bit)
    · exact (Bus.wired_kinds K hK).2.1 ((s _ (by decide)).symm.trans bit)
  subst single
  have off (i : Nat) (hi : i ∈ [4, 5, 9, 10, 11, 12, 13, 14, 18]) : markedAtRow l restarts r i = 0 := by
    rw [s i ((show ∀ i ∈ [4, 5, 9, 10, 11, 12, 13, 14, 18], i ∈ Bus.used by decide) i hi)]
    rcases hb with rfl | rfl <;> revert i <;> decide
  have gate := s 17 (by decide)
  have dot := s 15 (by decide)
  have sbox := s 16 (by decide)
  have sum : markedAtRow l restarts r 17 + markedAtRow l restarts r 15 = 1 ∧
      markedAtRow l restarts r 16 = 0 := by
    rw [gate, dot, sbox]
    rcases hb with rfl | rfl <;> decide
  have wired : Bus.wired (markedAtRow l restarts r) = 1 := by
    show markedAtRow l restarts r 17 + markedAtRow l restarts r 15 + markedAtRow l restarts r 16 = 1
    rw [sum.1, sum.2]
    decide
  have fold : Bus.fold (markedAtRow l restarts r) = 0 := by
    show markedAtRow l restarts r 10 + markedAtRow l restarts r 12 = 0
    rw [off 10 (by decide), off 12 (by decide)]
    decide
  have read (k : Nat) (hk : k < 16) := h.port_read (r := r) (by omega) hk (off 18 (by decide))
    (off 5 (by decide)) (a := T.main r (48 + k))
    (by
      simp only [Bus.portReads, wired, fold, Sel.EQUALITY, Sel.GATE, Sel.DOT, Sel.TRANSCRIPT,
        Sel.BASE, Sel.EXT, Sel.DIGITS, Nat.reduceAdd, off 4 (by decide), off 9 (by decide),
        off 10 (by decide), off 11 (by decide), off 13 (by decide), off 14 (by decide), sum.1]
      repeat' split
      all_goals decide)
    (by
      simp only [Bus.portAddress, wired, fold, Sel.EQUALITY, Sel.GATE, Sel.DOT, Sel.TRANSCRIPT,
        Sel.BASE, Sel.EXT, Sel.DIGITS, Sel.MEMORY, Nat.reduceAdd, off 4 (by decide),
        off 9 (by decide), off 10 (by decide), off 11 (by decide), off 13 (by decide),
        off 14 (by decide), off 18 (by decide), sum.1, Semiring.zero_mul, Ef.zero_add,
        Semiring.add_zero, ite_self, Semiring.one_mul]
      rfl)
  have valid : ValidControl fun k : Fin 16 => T.addresses r k := fun k =>
    cell_small h.valid (read k k.isLt).1
  refine ⟨?_, fun k hk => (read k hk).2⟩
  have ⟨w0, w1, w2, w3⟩ := h.program_row low high
  rw [← unpack_pack valid]
  congr 1
  funext j
  refine Ef.ofBase_inj.1 ?_
  have second : Bus.wired (markedAtRow l restarts r) + Bus.fold (markedAtRow l restarts r) +
      markedAtRow l restarts r Sel.DIGITS = 1 := by
    rw [wired, fold, show markedAtRow l restarts r Sel.DIGITS = 0 from off 13 (by decide)]
    decide
  rw [second, Semiring.one_mul] at w1 w2
  rw [wired, Semiring.one_mul] at w3
  match j with
  | 0 => exact w0.trans (word_pack r 60)
  | 1 => exact w1.trans (word_pack r 48)
  | 2 => exact w2.trans (word_pack r 52)
  | 3 => exact w3.trans (word_pack r 56)

/-- Every gate of a gate row holds on the memory. The gates are read from the chunk that
the program hash absorbs. -/
theorem Accepted.gate_row (h : T.Accepted l restarts program words) {r : Nat}
    (low : l.gatesStart ≤ r) (high : r < l.memoryStart) :
    ∀ g ∈ decodeGateRow (T.absorbed (r - l.programStart)), g.Holds (T.memory l) := by
  have order := h.valid.order
  have block : l.block r = some 17 := by
    unfold Layout.block
    repeat' split
    all_goals first | rfl | omega
  have ⟨control, reads⟩ := h.wired_row (.inr rfl) (by omega) high block
  have lanes := (Chips.gate_equations_iff reads).1 fun i hi => by
    have e := h.chips r (by omega) (0 + i) (by unfold Chips.COUNT; omega)
    rw [chip_block h.valid h.restartsValid (by omega) (by omega) block (by decide),
      flag_false (by decide), flag_false (by decide), flag_false (by decide), flag_false (by decide),
      flag_true rfl, flag_false (by omega), flag_false (by omega)] at e
    simpa only [Semiring.zero_mul, Semiring.one_mul, Ef.zero_add, Semiring.add_zero,
      piece_at _ hi] using e
  unfold decodeGateRow
  rw [control]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨lanes 0 (by decide), lanes 1 (by decide), lanes 2 (by decide), lanes 3 (by decide)⟩

/-- Both sums of a dot row hold on the memory. -/
theorem Accepted.dot_row (h : T.Accepted l restarts program words) {r : Nat}
    (low : l.dotsStart ≤ r) (high : r < l.sboxesStart) :
    ∀ g ∈ decodeDotRow (T.absorbed (r - l.programStart)), g.Holds (T.memory l) := by
  have order := h.valid.order
  have block : l.block r = some 15 := by
    unfold Layout.block
    repeat' split
    all_goals first | rfl | omega
  have ⟨control, reads⟩ := h.wired_row (.inl rfl) (by omega) (by omega) block
  have lanes := (Chips.dot_equations_iff reads).1 fun i hi => by
    have e := h.chips r (by omega) (0 + i) (by unfold Chips.COUNT; omega)
    rw [chip_block h.valid h.restartsValid (by omega) (by omega) block (by decide),
      flag_false (by decide), flag_false (by decide), flag_true rfl, flag_false (by decide),
      flag_false (by decide), flag_false (by omega), flag_false (by omega)] at e
    simpa only [Semiring.zero_mul, Semiring.one_mul, Ef.zero_add, Semiring.add_zero,
      piece_at _ hi] using e
  unfold decodeDotRow
  rw [control]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨lanes 0 (by decide), lanes 1 (by decide)⟩

/-- A digit row checks its input and output cells for the width in its chunk. Its flags are
bits and its unused columns are zero by its own equations. -/
theorem Accepted.digit_row (h : T.Accepted l restarts program words) {r : Nat}
    (low : l.digitsStart ≤ r) (high : r < l.equalityStart) {d : DigitRow}
    (decode : decodeDigitRow (T.absorbed (r - l.programStart)) = some d) :
    d.Holds (T.memory l) := by
  have order := h.valid.order
  have block : l.block r = some 13 := by
    unfold Layout.block
    repeat' split
    all_goals first | rfl | omega
  have satisfied : Digits.Satisfied (T.row r) := fun i hi => by
    have e := h.chips r (by omega) (0 + i) (by unfold Chips.COUNT; omega)
    rw [chip_block h.valid h.restartsValid (by omega) (by omega) block (by decide),
      flag_true rfl, flag_false (by decide), flag_false (by decide), flag_false (by decide),
      flag_false (by decide), flag_false (by omega), flag_false (by omega)] at e
    simpa only [Semiring.zero_mul, Semiring.one_mul, Ef.zero_add, Semiring.add_zero,
      piece_at _ hi] using e
  obtain ⟨K, hK, kind⟩ := Bus.row_kind h.valid restarts r
  have s := fun i m => kind i m
  obtain rfl := (Bus.wired_kinds K hK).2.2 ((s _ (by decide)).symm.trans
    (selector_block h.valid restarts (by decide) (by omega) block))
  have wired : Bus.wired (markedAtRow l restarts r) = 0 := (Bus.program_eq kind).2
  have fold : Bus.fold (markedAtRow l restarts r) = 0 := (kind.closed 0).2.2
  have read (k : Nat) (hk : k < 2) := h.port_read (r := r) (k := k) (by omega) (by omega)
    (s 18 (by decide)) (s 5 (by decide)) (a := T.main r (60 + k))
    ((kind.closed k).1.trans (by
      match k with
      | 0 | 1 => decide
      | k + 2 => omega))
    (by
      simp only [Bus.portAddress, wired, fold, Sel.EQUALITY, Sel.BASE, Sel.EXT, Sel.DIGITS,
        Sel.MEMORY, Nat.reduceAdd, s 9 (by decide), s 10 (by decide), s 11 (by decide),
        s 13 (by decide), s 14 (by decide), s 18 (by decide)]
      match k with
      | 0 | 1 =>
        simp only [Bus.ofKind, List.contains_cons, List.contains_nil, Nat.reduceBEq, Bool.or_false,
          Bool.false_eq_true, ite_false, ite_true, Nat.reduceLT, row, Nat.one_ne_zero, Nat.add_zero]
        grobner
      | k + 2 => omega)
  have ⟨small₀, input⟩ := read 0 (by decide)
  have ⟨small₁, output⟩ := read 1 (by decide)
  replace small₀ := cell_small h.valid small₀
  replace small₁ := cell_small h.valid small₁
  -- The entries of the chunk that no address bounds.
  have bit (i : Nat) (hi : i < 6) : (T.main r (48 + i)).val = 0 ∨ (T.main r (48 + i)).val = 1 := by
    have e := satisfied (35 + i) (by omega)
    rw [Digits.equation] at e
    simp only [show ¬35 + i < 32 by omega, show ¬35 + i = 32 by omega, show ¬35 + i = 33 by omega,
      show ¬35 + i = 34 by omega, show 35 + i < 41 by omega, ite_false, ite_true,
      Nat.add_sub_cancel_left] at e
    rcases Ef.mul_eq_zero e with e | e
    · exact .inl (congrArg Fp.val (Ef.ofBase_inj.1 (e : Ef.ofBase _ = Ef.ofBase 0)))
    · replace e : T.row r (48 + i) + -1 = 0 := e
      have : T.row r (48 + i) = 1 := Ef.sub_eq_zero (by grobner)
      exact .inr (congrArg Fp.val (Ef.ofBase_inj.1 (this : Ef.ofBase _ = Ef.ofBase 1)))
  have unused (i : Nat) (hi : i < 6) : (T.main r (Digits.unused.getD i 0)).val = 0 := by
    have e := satisfied (41 + i) (by omega)
    rw [Digits.equation] at e
    simp only [show ¬41 + i < 32 by omega, show ¬41 + i = 32 by omega, show ¬41 + i = 33 by omega,
      show ¬41 + i = 34 by omega, show ¬41 + i < 41 by omega, ite_false,
      Nat.add_sub_cancel_left] at e
    exact congrArg Fp.val (Ef.ofBase_inj.1 (e : Ef.ofBase _ = Ef.ofBase 0))
  have u54 : (T.main r 54).val = 0 := unused 2 (by decide)
  have u55 : (T.main r 55).val = 0 := unused 3 (by decide)
  have u62 : (T.main r 62).val = 0 := unused 4 (by decide)
  have u63 : (T.main r 63).val = 0 := unused 5 (by decide)
  let c : Control := fun k =>
    if k.val < 8 ∨ 12 ≤ k.val then (T.main r (48 + k)).val else 0
  have valid : ValidControl c := by
    intro ⟨k, hk⟩
    show (if k < 8 ∨ 12 ≤ k then (T.main r (48 + k)).val else 0) < 2 ^ 15
    split
    · by_cases flag : k < 6
      · have := bit k flag
        omega
      obtain rfl | rfl | rfl | rfl | rfl | rfl :
        k = 6 ∨ k = 7 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
      · exact Nat.lt_of_le_of_lt (Nat.le_of_eq u54) (by decide)
      · exact Nat.lt_of_le_of_lt (Nat.le_of_eq u55) (by decide)
      · exact small₀
      · exact small₁
      · exact Nat.lt_of_le_of_lt (Nat.le_of_eq u62) (by decide)
      · exact Nat.lt_of_le_of_lt (Nat.le_of_eq u63) (by decide)
    · decide
  have control : unpackControl (T.absorbed (r - l.programStart)) = c := by
    have ⟨w0, w1, w2, w3⟩ := h.program_row (r := r) (by omega) (by omega)
    rw [← unpack_pack valid]
    congr 1
    funext j
    refine Ef.ofBase_inj.1 ?_
    have second : Bus.wired (markedAtRow l restarts r) + Bus.fold (markedAtRow l restarts r) +
        markedAtRow l restarts r Sel.DIGITS = 1 := by
      rw [wired, fold, show markedAtRow l restarts r Sel.DIGITS = 1 from s 13 (by decide)]
      decide
    rw [second, Semiring.one_mul] at w1 w2
    rw [wired, Semiring.zero_mul] at w3
    match j with
    | 0 => exact w0.trans (word_pack r 60)
    | 1 => exact w1.trans (word_pack r 48)
    | 2 => exact w2.trans (word_pack r 52)
    | 3 => exact w3.trans (show (0 : Ef) = Ef.ofBase (packWord 0 0 0 0) by decide)
  unfold decodeDigitRow at decode
  rw [control] at decode
  dsimp only at decode
  split at decode
  · rename_i unary
    obtain rfl := Option.some.inj decode
    have flags := unary.1
    simp only [List.range, List.range.loop, List.map_cons, List.map_nil, List.cons.injEq,
      and_true] at flags
    generalize c 0 + c 1 + c 2 + c 3 + c 4 + c 5 = w at flags ⊢
    refine ⟨T.row r, satisfied, fun i hi => ?_, ?_, ?_⟩
    · have value : (T.main r (48 + i)).val = if i < w then 1 else 0 := by
        have hi : i < 6 := hi
        match i with
        | 0 => exact flags.1
        | 1 => exact flags.2.1
        | 2 => exact flags.2.2.1
        | 3 => exact flags.2.2.2.1
        | 4 => exact flags.2.2.2.2.1
        | 5 => exact flags.2.2.2.2.2
        | i + 6 => omega
      show Ef.ofBase (T.main r (48 + i)) = _
      rw [← Ef.ofBase_val, value]
      by_cases lt : i < w
      · rw [ite_eq_left lt, ite_eq_left (Nat.add_lt_add_left lt _)]
        rfl
      · rw [ite_eq_right lt, ite_eq_right fun h => lt (Nat.lt_of_add_lt_add_left h)]
        rfl
    · rw [show T.memory l (c 12) = port (T.row r) 0 from input.symm,
        show port (T.row r) 0 = _ from triple_base (T.main r) 0]
      exact ⟨rfl, rfl, rfl⟩
    · rw [show T.memory l (c 13) = port (T.row r) 1 from output.symm,
        show port (T.row r) 1 = _ from triple_base (T.main r) 3]
      exact ⟨rfl, rfl, rfl⟩
  · cases decode

/-! ## Pinned cells and whole programs -/

/-- The cells that every program fixes. -/
def FIXED_CELLS : List (Nat × Nat × Nat × Nat) :=
  [(0, 0, 0, 0), (1, 1, 0, 0), (2, 0, 1, 0), (3, 0, 0, 1)]

private theorem Accepted.fixed_lanes (h : T.Accepted l restarts program words) :
    ∀ c ∈ FIXED_CELLS, T.memory l c.1 = ⟨Fp.ofNat c.2.1, Fp.ofNat c.2.2.1, Fp.ofNat c.2.2.2⟩ := by
  have ⟨h0, h1, h2, h3⟩ := h.fixed_cells
  simp only [FIXED_CELLS, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  exact ⟨h0, h1, h2, h3⟩

/-- Constant `i` of the memory is word `i % 4` of its chunk. -/
theorem Accepted.constant_word (h : T.Accepted l restarts program words) {i : Nat}
    (hi : i < 16 * l.constants) : T.memory l (16 + i) =
      Ef.ofBase (T.absorbed (l.programRows + i / 4) ⟨i % 4, Nat.mod_lt _ (by decide)⟩) := by
  have cell := h.constant_cells (q := i / 16) (k := i % 16) (by omega) (by omega)
  have word := h.constant_row (q := i / 16) (j := i % 16 / 4) (by omega) (by omega)
    ⟨i % 4, Nat.mod_lt _ (by decide)⟩
  rw [show 16 * (1 + i / 16) + i % 16 = 16 + i by omega] at cell
  rw [show 4 * (i % 16 / 4) + i % 4 = i % 16 by omega,
    show l.programRows + 4 * (i / 16) + i % 16 / 4 = l.programRows + i / 4 by omega] at word
  rw [cell, word]

/-- An accepted trace pins the fixed cells, the public words and the constants of a
program whose constants the program hash absorbs. -/
theorem Accepted.pinned (h : T.Accepted l restarts program words) {p : Program}
    (fixed : ∀ c ∈ p.fixed, c ∈ FIXED_CELLS)
    (publicCells : p.publicCells = (List.range 9).map (Bus.PUBLIC_CELL + ·))
    (constants : ∀ c ∈ p.constants, ∃ i < 16 * l.constants, c.1 = 16 + i ∧ Fp.ofNat c.2 =
      T.absorbed (l.programRows + i / 4) ⟨i % 4, Nat.mod_lt _ (by decide)⟩) :
    p.Pinned words (T.memory l) where
  fixed c m := h.fixed_lanes c (fixed c m)
  publicCells i hi := by
    rw [publicCells, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    exact h.public_cells hi
  constants c m := by
    obtain ⟨i, hi, cell, value⟩ := constants c m
    rw [cell, value, h.constant_word hi]

/-- The program hash absorbs the chunks of a slice at their positions, and the slice names
the fixed and public cells of every program. -/
structure Absorbs (l : Layout) (T : Trace) (s : ProductionSlice) : Prop where
  fixed : ∀ c ∈ s.fixed, c ∈ FIXED_CELLS
  publicCells : s.publicCells = (List.range 9).map (Bus.PUBLIC_CELL + ·)
  constants : ∀ i < s.constants.length,
    T.absorbed (s.constantRow + i) = (s.constants.getD i (0, 0, 0, 0)).chunk
  digits : ∀ r ∈ s.digits, T.absorbed r.index = r.words.chunk
  dots : ∀ r ∈ s.dots, T.absorbed r.index = r.words.chunk
  gates : ∀ r ∈ s.gates, T.absorbed r.index = r.words.chunk

private theorem values_getD : ∀ (cs : List Packed) (i : Nat) (_ : i < 4 * cs.length),
    Fp.ofNat ((cs.flatMap Packed.words).getD i 0) =
      (cs.getD (i / 4) (0, 0, 0, 0)).chunk ⟨i % 4, Nat.mod_lt _ (by decide)⟩
  | [], _, h => absurd h (by rw [List.length_nil]; omega)
  | c :: cs, i, h => by
    rw [List.length_cons] at h
    match i with
    | 0 | 1 | 2 | 3 => rfl
    | i + 4 =>
      have ih := values_getD cs i (by omega)
      have index : (i + 4) / 4 = i / 4 + 1 := by omega
      have lane : (⟨(i + 4) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) =
          ⟨i % 4, Nat.mod_lt _ (by decide)⟩ := Fin.ext (show (i + 4) % 4 = i % 4 by omega)
      rw [index, lane]
      exact ih

private theorem values_length : ∀ cs : List Packed, (cs.flatMap Packed.words).length = 4 * cs.length
  | [] => rfl
  | c :: cs => by
    rw [List.flatMap_cons, List.length_append, values_length cs, List.length_cons]
    show 4 + _ = _
    omega

/-- An accepted trace satisfies every row of a slice that its program hash absorbs. The
fold rows are the one hypothesis that is left. -/
theorem Accepted.slice_satisfies (h : T.Accepted l restarts program words) {s : ProductionSlice}
    (canonical : s.Canonical l) (absorbs : T.Absorbs l s) {C : Compression} {F : Folding}
    (folds : ∀ r ∈ s.foldRows, ∃ f, r = some f ∧ f.Holds C F (T.memory l)) :
    s.Satisfies C F words (T.memory l) := by
  have order := h.valid.order
  have back (i : Nat) : l.programStart + i - l.programStart = i := Nat.add_sub_cancel_left _ _
  constructor
  · exact fun c m => h.fixed_lanes c (absorbs.fixed c m)
  · intro i hi
    rw [absorbs.publicCells, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    exact h.public_cells hi
  · intro i hi
    have length : i < 4 * s.constants.length := Nat.lt_of_lt_of_eq hi (values_length _)
    have ⟨start, size⟩ := canonical.constants
    simp only [Layout.CHUNK] at size
    rw [show Layout.PORTS + i = 16 + i from rfl, h.constant_word (by omega), ← start,
      absorbs.constants _ (by omega)]
    exact congrArg _ (values_getD s.constants i length).symm
  · exact folds
  · intro r m
    obtain ⟨c, mc, rfl⟩ := List.mem_map.1 m
    have ⟨low, high⟩ := canonical.digits c mc
    match e : decodeDigitRow c.words.chunk with
    | none => exact absurd (e ▸ m) canonical.decodes.2
    | some d =>
      refine ⟨d, rfl, h.digit_row low high ?_⟩
      rw [back, absorbs.digits c mc, e]
  · intro d m
    obtain ⟨c, mc, md⟩ := List.mem_flatMap.1 m
    have ⟨low, high⟩ := canonical.dots c mc
    refine h.dot_row low high d ?_
    rw [back, absorbs.dots c mc]
    exact md
  · intro g m
    obtain ⟨c, mc, mg⟩ := List.mem_flatMap.1 m
    have ⟨low, high⟩ := canonical.gates c mc
    refine h.gate_row low high g ?_
    rw [back, absorbs.gates c mc]
    exact mg

/-! ## Permutations and the program digest -/

/-- The end of the program hash is the only third row where `hash_end` is not zero. -/
private theorem hash_end_zero (valid : l.Valid) (hr : RestartsValid l restarts) {r : Nat}
    (lt : r < l.rows) (ne : r ≠ turn l 0) : hashEnd l restarts (markedAtRow l restarts r) = 0 := by
  rw [(hash_end_exact valid hr).2 r lt, ite_eq_right ne]

/-- The first two rows of a permutation have no selectors of a third row. -/
private theorem early_capacity {r : Nat} (early : r % 3 ≠ 2) (i : Nat) :
    piece 52 4 (Chips.capacityEquation (markedAtRow l restarts r)
      (Chips.thirdRow (T.row r) (T.next l r))) i = 0 := by
  have zero : ∀ j ∈ [3, 4, 5, 7], markedAtRow l restarts r j = 0 := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      exact (selector_eq _ _ _ (by decide)).trans (flag_false fun h => early h.1.2)
  have last : markedAtRow l restarts r Sel.HASH_LAST = 0 := by
    rw [markedAtRow, ite_eq_right, Layout.selectorsAtRow, ite_eq_right (by decide)]
    · exact flag_false fun h => early h.1.2
    · rintro ⟨-, m⟩
      obtain ⟨b, _, rfl⟩ := List.mem_map.1 m
      unfold turn at early
      omega
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at zero
  obtain ⟨h3, h4, h5, h7⟩ := zero
  refine piece_zero fun j _ => ?_
  simp only [Chips.capacityEquation, Sel.TO_CHAIN, Sel.HASH, Sel.TRANSCRIPT, Sel.HASH_FIRST, h3, h4,
    h5, h7, last]
  split <;> grobner

/-- Rows `3 p` to `3 p + 2` prove permutation `p`: the last sixteen columns that the third
row constrains are the Poseidon2 permutation of the first sixteen of the first row. -/
theorem Accepted.permutation (h : T.Accepted l restarts program words) {p : Nat}
    (hp : p < l.permutations) :
    Poseidon2.IsTrace (T.row (3 * p)) (T.row (3 * p + 1)) (T.row (3 * p + 2)) := by
  have order := h.valid.order
  refine Poseidon2.equations_iff.1 ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have e := h.chips (3 * p) (by omega) i hi
    rwa [chip_permutation h.valid (by omega), early_capacity (by omega),
      hash_end_zero h.valid h.restartsValid (by omega) (by unfold turn; omega),
      flag_true (by omega), flag_false (by omega), flag_false (by omega),
      next_eq (by omega), Semiring.zero_mul, Semiring.zero_mul, Semiring.zero_mul,
      Semiring.one_mul, Semiring.add_zero, Semiring.add_zero, Semiring.add_zero,
      Semiring.add_zero] at e
  · have e := h.chips (3 * p + 1) (by omega) i (by unfold Chips.COUNT; omega)
    rwa [chip_permutation h.valid (by omega), early_capacity (by omega),
      hash_end_zero h.valid h.restartsValid (by omega) (by unfold turn; omega),
      flag_false (by omega), flag_true (by omega), flag_false (by omega),
      next_eq (by omega), Semiring.zero_mul, Semiring.zero_mul, Semiring.zero_mul,
      Semiring.one_mul, Ef.zero_add, Semiring.add_zero, Semiring.add_zero, Semiring.add_zero] at e
  · have e := h.chips (3 * p + 2) (by omega) i (by unfold Chips.COUNT; omega)
    rwa [chip_permutation h.valid (by omega), flag_false (by omega), flag_false (by omega),
      flag_true (by omega), piece_off _ (by omega), piece_off _ (by omega), piece_off _ (by omega),
      piece_off _ (by omega), Semiring.zero_mul, Semiring.zero_mul, Semiring.mul_zero,
      Semiring.one_mul, Ef.zero_add, Ef.zero_add, Semiring.add_zero, Semiring.add_zero,
      Semiring.add_zero, Semiring.add_zero] at e

/-- The input of permutation `p + 1` of the program hash: chunks `3 p` to `3 p + 2` in the
rate, and in the capacity the tag of the hash or what the last permutation left there. -/
def hashInput (w : Nat → Chunk) : Nat → Poseidon2.State
  | 0 => fun i => if i.val < 12 then Ef.ofBase (w (i / 4) ⟨i % 4, Nat.mod_lt _ (by decide)⟩)
      else if i = 12 then Ef.ofBase HASH_TAG else 0
  | p + 1 => fun i =>
      if i.val < 12 then Ef.ofBase (w (3 * (p + 1) + i / 4) ⟨i % 4, Nat.mod_lt _ (by decide)⟩)
      else Poseidon2.permute (hashInput w p) i

/-- The sponge hash of the first `3 n` chunks: the first four lanes after `n` permutations. -/
def sponge (w : Nat → Chunk) (n : Nat) (i : Fin 4) : Ef :=
  Poseidon2.permute (hashInput w (n - 1)) ⟨i, by omega⟩

private theorem Accepted.capacity (h : T.Accepted l restarts program words) {p i : Nat}
    (hp : p < l.hash) (hi : i < 4) : T.row (3 * p + 3) (12 + i) =
      if p = 0 then (if i = 0 then Ef.ofBase HASH_TAG else 0) else T.row (3 * p + 2) (48 + i) := by
  have order := h.valid.order
  have e := h.chips (3 * p + 2) (by omega) (52 + i) (by unfold Chips.COUNT; omega)
  have s3 : markedAtRow l restarts (3 * p + 2) 3 = 1 := (selector_eq _ _ _ (by decide)).trans
    (flag_true ⟨⟨by omega, by omega⟩, by omega⟩)
  have s4 : markedAtRow l restarts (3 * p + 2) 4 = 0 := (selector_eq _ _ _ (by decide)).trans
    (flag_false fun h => by have := h.2.1; omega)
  have s5 : markedAtRow l restarts (3 * p + 2) 5 = 0 := (selector_eq _ _ _ (by decide)).trans
    (flag_false fun h => by have := h.2.1; omega)
  have s7 : markedAtRow l restarts (3 * p + 2) 7 = if p = 0 then 1 else 0 :=
    (selector_eq _ _ _ (by decide)).trans ((flag_congr
      ⟨fun h => by have := h.2; omega, fun h => ⟨⟨by omega, by omega⟩, by omega⟩⟩).trans rfl)
  have s8 : markedAtRow l restarts (3 * p + 2) 8 = 0 := by
    rw [markedAtRow, ite_eq_right, Layout.selectorsAtRow, ite_eq_right (by decide)]
    · exact flag_false fun h => by have := h.2; omega
    · rintro ⟨-, m⟩
      obtain ⟨b, _, e⟩ := List.mem_map.1 m
      unfold turn at e
      omega
  rw [chip_permutation h.valid (by omega), flag_false (by omega), flag_false (by omega),
    flag_true (by omega), Poseidon2.thirdEquation, piece_off _ (by omega), piece_off _ (by omega),
    piece_off _ (by omega), piece_off _ (by omega), piece_at _ hi, piece_off _ (by omega),
    next_eq (by omega)] at e
  simp only [Chips.capacityEquation, Chips.thirdRow, Sel.TO_CHAIN, Sel.HASH, Sel.TRANSCRIPT,
    Sel.HASH_FIRST, Sel.HASH_LAST, s3, s4, s5, s7, s8, ← Nat.add_assoc, Nat.reduceAdd] at e
  by_cases zero : p = 0
  · rw [ite_eq_left zero] at e ⊢
    split at e <;> rename_i c
    · rw [ite_eq_left c]
      grobner
    · rw [ite_eq_right c]
      grobner
  · rw [ite_eq_right zero] at e ⊢
    split at e <;> grobner

/-- The program hash is a sponge over the absorbed chunks. -/
theorem Accepted.hash_input (h : T.Accepted l restarts program words) : ∀ {p : Nat}, p < l.hash →
    Poseidon2.columns (T.row (3 * p + 3)) 0 = hashInput T.absorbed p := by
  have order := h.valid.order
  have rate (p : Nat) (i : Fin 16) (hi : i.val < 12) : T.row (3 * p + 3) (0 + i) =
      Ef.ofBase (T.absorbed (3 * p + i / 4) ⟨i % 4, Nat.mod_lt _ (by decide)⟩) := by
    show _ = Ef.ofBase (T.main (3 * ((3 * p + i / 4) / 3) + 3) (4 * ((3 * p + i / 4) % 3) + i % 4))
    rw [show (3 * p + i.val / 4) / 3 = p by omega,
      show 4 * ((3 * p + i.val / 4) % 3) + i % 4 = 0 + i by omega]
    rfl
  intro p
  induction p with
  | zero =>
    intro hp
    funext i
    unfold hashInput
    by_cases low : i.val < 12
    · rw [ite_eq_left low]
      exact (rate 0 i low).trans (by rw [Nat.mul_zero, Nat.zero_add])
    · rw [ite_eq_right low]
      have e := h.capacity (i := i - 12) hp (by omega)
      rw [ite_eq_left rfl, show 12 + (i.val - 12) = 0 + i by omega] at e
      refine e.trans ?_
      by_cases first : i = 12
      · rw [ite_eq_left first, ite_eq_left (by rw [first]; rfl)]
      · rw [ite_eq_right first, ite_eq_right fun e => first (Fin.ext (show i.val = 12 by omega))]
  | succ p ih =>
    intro hp
    funext i
    unfold hashInput
    by_cases low : i.val < 12
    · rw [ite_eq_left low]
      exact rate (p + 1) i low
    · rw [ite_eq_right low, ← ih (by omega)]
      have out := congrFun (h.permutation (p := p + 1) (by omega)).output.1 i
      have e := h.capacity (i := i - 12) hp (by omega)
      rw [ite_eq_right (Nat.succ_ne_zero p), show 12 + (i.val - 12) = 0 + i by omega,
        show 48 + (i.val - 12) = 36 + i by omega] at e
      exact e.trans out

/-- The claimed program digest is the sponge hash of the absorbed chunks. -/
theorem Accepted.program_digest (h : T.Accepted l restarts program words) (i : Fin 4) :
    Ef.ofBase (program i) = sponge T.absorbed l.hash i := by
  have order := h.valid.order
  have pos : 0 < l.hash := h.valid.2.2.1
  have e := h.chips (turn l 0) (by unfold turn; omega) (56 + i) (by unfold Chips.COUNT; omega)
  rw [chip_permutation h.valid (by unfold turn; omega), flag_false (by unfold turn; omega),
    flag_false (by unfold turn; omega), flag_true (by unfold turn; omega), Poseidon2.thirdEquation,
    piece_off _ (by omega), piece_off _ (by omega), piece_off _ (by omega), piece_off _ (by omega),
    piece_off _ (by omega), piece_at _ i.isLt,
    (hash_end_exact h.valid h.restartsValid).2 _ (show _ < l.rows by unfold turn; omega),
    ite_eq_left rfl] at e
  have out := congrFun (h.permutation (p := l.hash) (by omega)).output.1 ⟨i, by omega⟩
  have input := h.hash_input (p := l.hash - 1) (by omega)
  rw [show 3 * (l.hash - 1) + 3 = 3 * l.hash by omega] at input
  rw [input] at out
  refine Eq.trans ?_ out
  replace out : T.row (turn l 0) (36 + i) = _ := out
  show _ = T.row (turn l 0) (36 + i)
  grobner

end Trace

/-! ## The production aggregates -/

section
open Compiled.Production ProductionSlice
variable {T : Trace} {words : Nat → Fp} {C : Compression} {F : Folding} {program : Nat → Fp}

/-- An accepted trace of the machine of `Aggregate::KEY` whose program hash absorbs the
chunks of its commitment, and whose fold rows hold, commits to the statements of both
children. -/
theorem accepted_commits2 (h : T.Accepted Compiled.Two.machine.layout Compiled.Two.machine.restarts
      program words) (absorbs : T.Absorbs Compiled.Two.machine.layout Two.slice)
    (folds : ∀ r ∈ Two.slice.foldRows, ∃ f, r = some f ∧
      f.Holds C F (T.memory Compiled.Two.machine.layout)) :
    CommitSpec C (T.memory Compiled.Two.machine.layout) words Two.ports :=
  production_commit2_sound (h.slice_satisfies aggregate_commit_slices_canonical.1.1 absorbs folds)

/-- The same for `Aggregate4::KEY` and four children. -/
theorem accepted_commits4 (h : T.Accepted Compiled.Four.machine.layout
      Compiled.Four.machine.restarts program words)
    (absorbs : T.Absorbs Compiled.Four.machine.layout Four.slice)
    (folds : ∀ r ∈ Four.slice.foldRows, ∃ f, r = some f ∧
      f.Holds C F (T.memory Compiled.Four.machine.layout)) :
    CommitSpec C (T.memory Compiled.Four.machine.layout) words Four.ports :=
  production_commit4_sound (h.slice_satisfies aggregate_commit_slices_canonical.2.1 absorbs folds)

end

end Rvm
