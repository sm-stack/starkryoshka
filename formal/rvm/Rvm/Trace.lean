import Rvm.Memory
import Rvm.Production

/-! From an accepted trace to the contracts of `Rvm.Circuit` and `Rvm.Production`.

The program rows send their packed control columns on the bus and the constants send
their cells. The program hash receives each chunk where it absorbs it. So the control
columns (`program_row`) and the constants (`constant_row`) are the chunks in the hash
input. An address that a chip reads is a cell, hence below `2^15`, and `unpack_pack`
recovers it from the packed word although no equation bounds the column. With the chips
and `Accepted.memory_bus_coherent` this gives the contract of every gate, dot and digit
row (`gate_row`, `dot_row`, `digit_row`), of the two rows of an extension fold
(`fold_row`) and of the pinned cells (`pinned`).

A fold takes the point and the digest of its leaf from a chain of permutations. No theorem
here follows such a chain, so `fold_row` has what the chain delivers as its hypothesis,
`ChainEnds`. `slice_satisfies` puts all rows together, and `ChainsEnd` is its one
hypothesis about rows. `program_digest` says that the claimed program digest is the sponge
hash of the absorbed chunks. That these are the chunks of one known program, `Absorbs`,
follows from the collision resistance of that sponge, which is no theorem either. -/
namespace Rvm

open Lean.Grind (Semiring)
open ProductionSlice (FIXED_CELLS)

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

private theorem fold_kinds : ∀ K ∈ kinds, (ofKind K 11 = 1 → K = [11]) ∧
    (ofKind K 12 = 1 → K = [12]) := by decide +kernel

/-- The slots with the tag of a chain state: the requests of both folds, the state of a
chain permutation, and what a chain passes on. -/
private theorem state_slots : ∀ K ∈ kinds, ∀ k < TERMS, tag (ofKind K) k = 3 →
    k = 16 ∨ k = 20 ∨ k = 21 := by decide +kernel

private theorem state_kinds : ∀ K ∈ kinds,
    (tag (ofKind K) 16 = 3 → ofKind K 10 = 1 ∧ ofKind K 4 = 0 ∧ ofKind K 5 = 0) ∧
    (tag (ofKind K) 20 = 3 →
      ofKind K 6 = 1 ∧ program (ofKind K) = 0 ∧ ofKind K 19 = 0 ∧ ofKind K 3 = 0) ∧
    (tag (ofKind K) 21 = 3 → ofKind K 19 = 0 ∧ ofKind K 3 = 0 ∧
      (fold (ofKind K) = 1 ∧ ofKind K 5 = 0 ∨ fold (ofKind K) = 0 ∧ ofKind K 5 = 1)) := by
  decide +kernel

section
variable {s m : Nat → Ef}

/-- The first row of an extension fold reads one leaf. -/
private theorem first_fold_ports (kind : IsKind s [11]) (l : Layout) (k : Nat) :
    portAddress l s m k = m 60 + (k : Ef) := by
  have h (i : Nat) (hi : i ∈ used) (ne : (i == 11) = false) : s i = 0 := by
    rw [kind i hi, ofKind, List.contains_cons, ne]
    rfl
  have one : s 11 = 1 := kind 11 (by decide)
  simp only [portAddress, wired, fold, Sel.MEMORY, Sel.GATE, Sel.DOT, Sel.SBOX, Sel.TRANSCRIPT,
    Sel.EQUALITY, Sel.BASE, Sel.EXT, Sel.DIGITS, Nat.reduceAdd, h 4 (by decide) rfl,
    h 9 (by decide) rfl, h 10 (by decide) rfl, h 12 (by decide) rfl, h 13 (by decide) rfl,
    h 14 (by decide) rfl, h 15 (by decide) rfl, h 16 (by decide) rfl, h 17 (by decide) rfl,
    h 18 (by decide) rfl, one, Semiring.zero_mul, Semiring.one_mul, Ef.zero_add, Semiring.add_zero,
    ite_self]

/-- The second row reads four coins, the value with its point, the index, the digest and
the generator. -/
private theorem second_fold_ports (kind : IsKind s [12]) (l : Layout) (k : Nat) :
    portAddress l s m k = if k = 0 then 0 else if k < 5 then m 60 + ((k - 1 : Nat) : Ef)
      else if k = 5 then m 61 else if k = 7 then m 62 else if k = 8 then m 48
      else if k = 9 then m 48 + 1 else if k = 12 then m 63 else if k = 13 then m 61 + 1 else 0 := by
  have h (i : Nat) (hi : i ∈ used) (ne : (i == 12) = false) : s i = 0 := by
    rw [kind i hi, ofKind, List.contains_cons, ne]
    rfl
  have one : s 12 = 1 := kind 12 (by decide)
  simp only [portAddress, wired, fold, Sel.MEMORY, Sel.GATE, Sel.DOT, Sel.SBOX, Sel.TRANSCRIPT,
    Sel.EQUALITY, Sel.BASE, Sel.EXT, Sel.DIGITS, Nat.reduceAdd, h 4 (by decide) rfl,
    h 9 (by decide) rfl, h 10 (by decide) rfl, h 11 (by decide) rfl, h 13 (by decide) rfl,
    h 14 (by decide) rfl, h 15 (by decide) rfl, h 16 (by decide) rfl, h 17 (by decide) rfl,
    h 18 (by decide) rfl, one, Semiring.zero_mul, Semiring.one_mul, Ef.zero_add, Semiring.add_zero,
    ite_self]

end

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

/-! ## Fold rows

The two rows of an extension fold share the equations of `Chips.folds`. The reads bound
every pointer but those of the chain, which are its first and last permutation and its
leaf. The first permutation shares a packed word with the pointer to the digest, so
`fold_row` needs a bound for it. It is the number of a permutation, because the state that
starts the chain needs a supplier on the bus (`chain_start`). -/

/-- The equations of a row of an extension fold. -/
private theorem Accepted.fold_equations (h : T.Accepted l restarts program words) {r b : Nat}
    (hb : b = 11 ∨ b = 12) (low : l.programStart ≤ r) (high : r < l.memoryStart)
    (block : l.block r = some b) : ∀ i < Chips.COUNT,
      Chips.folds (markedAtRow l restarts r) (T.row r) (T.next l r) i = 0 := by
  intro i hi
  have order := h.valid.order
  have off (j : Nat) (hj : 13 ≤ j ∧ j < 19) : flag (l.isSet r j) = 0 := by
    refine flag_false fun set => ?_
    have := Option.some.inj (block.symm.trans ((isSet_block (by omega)).1 set).2.2)
    omega
  have e := h.chips r (by omega) i hi
  rw [chip_program h.valid h.restartsValid (by omega) (by omega), off _ (by decide),
    off _ (by decide), off _ (by decide), off _ (by decide), off _ (by decide),
    flag_false (p := l.isSet r Sel.FIXED) (show ¬r = l.memoryStart by omega),
    flag_false (p := l.isSet r Sel.CONSTANT)
      (show ¬(l.memoryStart + 1 ≤ r ∧ r ≤ l.memoryStart + l.constants) by omega)] at e
  simpa only [Semiring.zero_mul, Semiring.add_zero] using e

/-- The number of the permutation that a third row ends. -/
private theorem index_eq {r : Nat} (third : r % 3 = 2) :
    Bus.index (markedAtRow l restarts r) = ((r / 3 : Nat) : Ef) := by
  have inverse : Ef.ofBase Bus.THIRD * 3 = 1 := by decide
  show Ef.ofBase Bus.THIRD * (r : Ef) - 2 * Ef.ofBase Bus.THIRD = _
  rw [show (r : Ef) = ((3 * (r / 3) + 2 : Nat) : Ef) from congrArg _ (by omega), Ef.natCast_add,
    Ef.natCast_mul, show ((3 : Nat) : Ef) = 3 from rfl, show ((2 : Nat) : Ef) = 2 from rfl]
  grobner

/-- A chain that a fold starts begins at a permutation of the trace. -/
private theorem Accepted.chain_start (h : T.Accepted l restarts program words) {r : Nat}
    (hr : r < l.rows) (kind : Bus.IsKind (markedAtRow l restarts r) [12]) :
    (T.main r 50).val < l.permutations := by
  have fold : Bus.fold (markedAtRow l restarts r) = 1 := (kind.closed 0).2.2
  have s19 : markedAtRow l restarts r 19 = 0 := kind 19 (by decide)
  have s3 : markedAtRow l restarts r 3 = 0 := kind 3 (by decide)
  have s5 : markedAtRow l restarts r 5 = 0 := kind 5 (by decide)
  let u := T.term l restarts r 21
  obtain ⟨t, _, same, p, hp, position⟩ := h.supplier (u := u)
    (mem_terms.2 (.inr ⟨r, hr, 21, by decide, rfl⟩))
    (by
      show Bus.fold _ + markedAtRow l restarts r 19 - markedAtRow l restarts r 3 +
        markedAtRow l restarts r 5 * _ = 1
      rw [fold, s19, s3, s5]
      grobner)
    (S := fun t => ∃ p < l.permutations, t.entry 1 = (p : Ef)) fun t mem same => by
      have first : t.entry 0 = 3 := (same 0 (by decide)).trans
        ((Bus.tag_eq l _ _ _ (by decide)).trans ((kind.closed 21).2.1.trans (by decide)))
      rcases mem_terms.1 mem with ⟨i, _, rfl⟩ | ⟨r', hr', k, hk, rfl⟩
      · exact absurd first (by show (1 : Ef) ≠ 3; decide)
      obtain ⟨K', hK', kind'⟩ := Bus.row_kind h.valid restarts r'
      have s' := fun i m => kind' i m
      rw [show (T.term l restarts r' k).entry 0 = _ from Bus.tag_eq l _ _ _ hk,
        (kind'.closed k).2.1] at first
      have ⟨second, state, pass⟩ := Bus.state_kinds K' hK'
      rcases Bus.state_slots K' hK' k hk first with rfl | rfl | rfl
      · have ⟨base, tape, chain⟩ := second first
        rw [← s' _ (by decide)] at base tape chain
        refine .inl (.inr ?_)
        show markedAtRow l restarts r' 4 + markedAtRow l restarts r' 5 -
          markedAtRow l restarts r' 5 * _ + markedAtRow l restarts r' 10 = 1
        rw [base, tape, chain]
        grobner
      · have ⟨own, empty, constant, hash⟩ := state first
        rw [← s' _ (by decide)] at own constant hash
        rw [← (Bus.program_eq kind').1] at empty
        have ⟨⟨perm, third⟩, _⟩ : l.isSet r' 6 :=
          flag_one ((selector_eq l restarts r' (by decide)).symm.trans own)
        refine .inr ⟨r' / 3, by omega, ?_⟩
        show Bus.program _ * _ + markedAtRow l restarts r' 19 * _ +
          markedAtRow l restarts r' 3 * _ + markedAtRow l restarts r' 6 * Bus.index (markedAtRow l restarts r') = _
        rw [empty, constant, hash, own, index_eq third]
        grobner
      · have ⟨constant, hash, use⟩ := pass first
        rw [← (kind'.closed 0).2.2, ← s' _ (by decide)] at use
        rw [← s' _ (by decide)] at constant hash
        refine .inl ?_
        show Bus.fold _ + markedAtRow l restarts r' 19 - markedAtRow l restarts r' 3 +
            markedAtRow l restarts r' 5 * (1 - Bus.stop _) = 0 ∨
          Bus.fold _ + markedAtRow l restarts r' 19 - markedAtRow l restarts r' 3 +
            markedAtRow l restarts r' 5 * (1 - Bus.stop _) = 1
        rw [constant, hash]
        rcases use with ⟨fold', chain⟩ | ⟨fold', chain⟩ <;> rw [fold', chain]
        · exact .inr (by grobner)
        · rcases (h.stop hr' chain).2 with e | e <;> rw [e]
          · exact .inr (by grobner)
          · exact .inl (by grobner)
  have entry : u.entry 1 = T.row r 50 := by
    show Bus.fold _ * T.row r 50 + markedAtRow l restarts r 19 * _ +
      markedAtRow l restarts r 3 * _ + markedAtRow l restarts r 5 * _ = _
    rw [fold, s19, s3, s5]
    grobner
  have := h.valid.rows_le
  have := h.valid.order
  have := P_val
  have : (T.main r 50).val = p := by
    refine (Ef.natCast_inj (T.main r 50).val_lt (by omega)).1 ?_
    rw [Ef.ofBase_val, ← position, same 1 (by decide), entry]
    rfl
  omega

/-- What the Merkle chain of the fold row `f` has to deliver to its second row `r`. If `f`
is a compression, then column 19, the point that the chain computed for the leaf, is `7`,
and columns 24 to 27, the digest that the chain computed, are the compression of the first
eight leaf cells. These columns are entries of the tuple with tag 5 that row `r` takes from
the bus at the last permutation of the chain. No theorem follows a chain from its leaf to
this tuple, so this is a hypothesis. -/
def ChainEnds (l : Layout) (T : Trace) (C : Compression) (r : Nat) (f : FoldRow) : Prop :=
  f.Compresses (T.memory l) →
    T.row r 19 = 7 ∧ triple (T.row r) 24 = (C fun i => T.memory l (f.leaf + i)).1 ∧
      T.main r 27 = (C fun i => T.memory l (f.leaf + i)).2

/-- The two rows of an extension fold satisfy the fold row in their chunks, with
`Chips.compressionFolding` for the fold, if the Merkle chain delivers the point and the
digest. The reads of the leaf, the coins, the value, the point, the index, the generator and
the digest cells come from the bus, and the value and the point from the equations. -/
theorem Accepted.fold_row (h : T.Accepted l restarts program words) {r : Nat} (even : r % 2 = 0)
    (low : l.extStart ≤ r) (high : r + 1 < l.digitsStart) {f : FoldRow} {C : Compression}
    (decode : decodeFoldRow (T.absorbed (r - l.programStart))
      (T.absorbed (r + 1 - l.programStart)) = some f) (chain : T.ChainEnds l C (r + 1) f) :
    f.Holds C Chips.compressionFolding (T.memory l) := by
  have order := h.valid.order
  have block : l.block r = some 11 := by
    unfold Layout.block
    rw [ite_eq_right (by omega), ite_eq_left (by omega), even]
    rfl
  have block' : l.block (r + 1) = some 12 := by
    unfold Layout.block
    rw [ite_eq_right (by omega), ite_eq_left (by omega), show (r + 1) % 2 = 1 by omega]
    rfl
  have equations := h.fold_equations (.inl rfl) (by omega) (by omega) block
  have equations' := h.fold_equations (.inr rfl) (by omega) (by omega) block'
  rw [next_eq (by omega)] at equations
  obtain ⟨K, hK, kind⟩ := Bus.row_kind h.valid restarts r
  obtain rfl := (Bus.fold_kinds K hK).1 ((kind 11 (by decide)).symm.trans
    (selector_block h.valid restarts (by decide) (by omega) block))
  obtain ⟨K', hK', kind'⟩ := Bus.row_kind h.valid restarts (r + 1)
  obtain rfl := (Bus.fold_kinds K' hK').2 ((kind' 12 (by decide)).symm.trans
    (selector_block h.valid restarts (by decide) (by omega) block'))
  have first : markedAtRow l restarts r Sel.EXT = 1 ∧ markedAtRow l restarts r Sel.BASE = 0 ∧
      markedAtRow l restarts r (Sel.BASE + 1) = 0 ∧ markedAtRow l restarts r (Sel.EXT + 1) = 0 :=
    ⟨kind 11 (by decide), kind 9 (by decide), kind 10 (by decide), kind 12 (by decide)⟩
  have second : markedAtRow l restarts (r + 1) (Sel.EXT + 1) = 1 ∧
      markedAtRow l restarts (r + 1) Sel.BASE = 0 ∧
      markedAtRow l restarts (r + 1) (Sel.BASE + 1) = 0 ∧
      markedAtRow l restarts (r + 1) Sel.EXT = 0 :=
    ⟨kind' 12 (by decide), kind' 9 (by decide), kind' 10 (by decide), kind' 11 (by decide)⟩
  have ⟨unused, unused'⟩ := Chips.extension_fold_unused first second equations equations'
  have zero {r c : Nat} (e : T.row r c = 0) : (T.main r c).val = 0 :=
    congrArg Fp.val (Ef.ofBase_inj.1 (e : Ef.ofBase _ = Ef.ofBase 0))
  have prime := P_val
  -- A pointer is below `2^15`, so its address does not wrap around.
  have offset {a : Fp} (small : a.val < 2 ^ 15) {i : Nat} (hi : i < 16) :
      Ef.ofBase a + (i : Ef) = Ef.ofBase (Fp.ofNat (a.val + i)) ∧
        (Fp.ofNat (a.val + i)).val = a.val + i :=
    ⟨by rw [← Ef.ofBase_val, ← Ef.natCast_add]; rfl, Fp.val_ofNat_lt (by omega)⟩
  -- The first row reads the leaf.
  have reads : ∀ k < 16, Bus.portReads (Bus.ofKind [11]) k = 1 := by decide +kernel
  have leaf (k : Nat) (hk : k < 16) {a : Fp} (address : T.row r 60 + (k : Ef) = Ef.ofBase a) :=
    h.port_read (r := r) (k := k) (by omega) hk (kind 18 (by decide)) (kind 5 (by decide))
      ((kind.closed k).1.trans (reads k hk)) ((Bus.first_fold_ports kind l k).trans address)
  have small := cell_small h.valid (leaf 0 (by decide) (a := T.main r 60)
    (Semiring.add_zero (T.row r 60))).1
  have leaf (k : Nat) (hk : k < 16) :
      port (T.row r) k = T.memory l ((T.main r 60).val + k) := by
    have ⟨address, value⟩ := offset small hk
    rw [(leaf k hk address).2, value]
  -- The second row reads the other cells.
  have reads' : ∀ k ∈ [1, 2, 3, 4, 5, 7, 8, 9, 12, 13], Bus.portReads (Bus.ofKind [12]) k = 1 := by
    decide +kernel
  have cell (k : Nat) (hk : k ∈ [1, 2, 3, 4, 5, 7, 8, 9, 12, 13]) {a : Fp}
      (address : Bus.portAddress l (markedAtRow l restarts (r + 1)) (T.row (r + 1)) k =
        Ef.ofBase a) :=
    h.port_read (r := r + 1) (k := k) (by omega)
      ((show ∀ k ∈ [1, 2, 3, 4, 5, 7, 8, 9, 12, 13], k < 16 by decide) k hk)
      (kind' 18 (by decide)) (kind' 5 (by decide)) ((kind'.closed k).1.trans (reads' k hk)) address
  have ports := Bus.second_fold_ports (m := T.row (r + 1)) kind' l
  have coin := cell 1 (by decide) (a := T.main (r + 1) 60)
    ((ports 1).trans (Semiring.add_zero (T.row (r + 1) 60)))
  have value := cell 5 (by decide) (a := T.main (r + 1) 61) (ports 5)
  have index := cell 7 (by decide) (a := T.main (r + 1) 62) (ports 7)
  have digest := cell 8 (by decide) (a := T.main (r + 1) 48) (ports 8)
  have generator := cell 12 (by decide) (a := T.main (r + 1) 63) (ports 12)
  have small₀ := cell_small h.valid coin.1
  have small₁ := cell_small h.valid value.1
  have small₂ := cell_small h.valid index.1
  have small₃ := cell_small h.valid generator.1
  have small₄ := cell_small h.valid digest.1
  have coins (i : Nat) (hi : i < 4) :
      port (T.row (r + 1)) (1 + i) = T.memory l ((T.main (r + 1) 60).val + i) := by
    have ⟨address, wrap⟩ := offset small₀ (i := i) (by omega)
    have := (cell (1 + i) (by match i with | 0 | 1 | 2 | 3 => decide | i + 4 => omega)
      ((ports (1 + i)).trans (by
        rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
        exact address))).2
    rwa [wrap] at this
  have point : port (T.row (r + 1)) 13 = T.memory l ((T.main (r + 1) 61).val + 1) := by
    have ⟨address, wrap⟩ := offset small₁ (i := 1) (by decide)
    have := (cell 13 (by decide) ((ports 13).trans address)).2
    rwa [wrap] at this
  have lane : port (T.row (r + 1)) 9 = T.memory l ((T.main (r + 1) 48).val + 1) := by
    have ⟨address, wrap⟩ := offset small₄ (i := 1) (by decide)
    have := (cell 9 (by decide) ((ports 9).trans address)).2
    rwa [wrap] at this
  -- The entries of both chunks.
  have ⟨w0, _⟩ := h.program_row (r := r) (by omega) (by omega)
  have ⟨v0, v1, _⟩ := h.program_row (r := r + 1) (by omega) (by omega)
  have on : Bus.wired (markedAtRow l restarts (r + 1)) + Bus.fold (markedAtRow l restarts (r + 1)) +
      markedAtRow l restarts (r + 1) Sel.DIGITS = 1 := by
    rw [(Bus.program_eq kind').2, (kind'.closed 0).2.2,
      show markedAtRow l restarts (r + 1) Sel.DIGITS = 0 from kind' 13 (by decide)]
    decide
  rw [on, Semiring.one_mul] at v1
  replace w0 := Ef.ofBase_inj.1 (w0.trans (word_pack r 60))
  replace v0 := Ef.ofBase_inj.1 (v0.trans (word_pack (r + 1) 60))
  replace v1 := Ef.ofBase_inj.1 (v1.trans (word_pack (r + 1) 48))
  have start := h.chain_start (by omega) kind'
  have bound : l.permutations ≤ 2 ^ 15 := h.valid.2.2.2.2.2.2.2.2.1
  have c12 : unpackControl (T.absorbed (r - l.programStart)) 12 = (T.main r 60).val :=
    (congrArg (limb16 · 0) w0).trans (limbs_pack small
      (by rw [zero (unused 0 (by decide))]; decide) (by rw [zero (unused 1 (by decide))]; decide)
      (by rw [zero (unused 2 (by decide))]; decide)).1
  have ⟨d12, d13, d14, d15⟩ := limbs_pack small₀ small₁ small₂ small₃
  rw [← v0] at d12 d13 d14 d15
  have d0 : unpackControl (T.absorbed (r + 1 - l.programStart)) 0 = (T.main (r + 1) 48).val :=
    (congrArg (limb16 · 0) v1).trans (limbs_pack small₄
      (by rw [zero (unused' 0 (by decide))]; decide) (Nat.lt_of_lt_of_le start bound)
      (by rw [zero (unused' 1 (by decide))]; decide)).1
  unfold decodeFoldRow at decode
  dsimp only at decode
  split at decode
  · have fields := Option.some.inj decode
    rw [c12, d0, show unpackControl (T.absorbed (r + 1 - l.programStart)) 12 = _ from d12,
      show unpackControl (T.absorbed (r + 1 - l.programStart)) 13 = _ from d13,
      show unpackControl (T.absorbed (r + 1 - l.programStart)) 14 = _ from d14,
      show unpackControl (T.absorbed (r + 1 - l.programStart)) 15 = _ from d15] at fields
    subst fields
    intro compresses
    have ⟨shift, root, last⟩ := chain compresses
    refine ⟨⟨digest.2.symm.trans root, ?_⟩, Chips.extension_fold_compresses first second equations
      equations' leaf (fun i hi => coins i hi) value.2 point shift compresses⟩
    refine (congrArg Ef.c0 lane.symm).trans (Eq.trans ?_ last)
    exact congrArg Ef.c0 (triple_base (T.main (r + 1)) 27)
  · cases decode

/-! ## Pinned cells and whole programs -/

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

/-- The program hash absorbs every chunk of a slice at its position. This is only about the
trace. `ProductionSlice.PinsFixedPublic` has what the slice itself must satisfy. -/
structure Absorbs (T : Trace) (s : ProductionSlice) : Prop where
  constants : ∀ i < s.constants.length,
    T.absorbed (s.constantRow + i) = (s.constants.getD i (0, 0, 0, 0)).chunk
  folds : ∀ r ∈ s.folds, T.absorbed r.index = r.first.chunk ∧
    T.absorbed (r.index + 1) = r.second.chunk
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

/-- `ChainEnds` for every fold of a slice. The second row of the fold at chunk `i` is row
`programStart + i + 1` of the machine. -/
def ChainsEnd (l : Layout) (T : Trace) (C : Compression) (s : ProductionSlice) : Prop :=
  ∀ r ∈ s.folds, ∀ f, decodeFoldRow r.first.chunk r.second.chunk = some f →
    T.ChainEnds l C (l.programStart + r.index + 1) f

/-- An accepted trace satisfies every row of a slice that its program hash absorbs. The
Merkle chains of the folds are the one hypothesis about rows that is left. -/
theorem Accepted.slice_satisfies (h : T.Accepted l restarts program words) {s : ProductionSlice}
    {C : Compression} (canonical : s.Canonical l) (pins : s.PinsFixedPublic) (absorbs : T.Absorbs s)
    (chains : T.ChainsEnd l C s) : s.Satisfies C Chips.compressionFolding words (T.memory l) := by
  have order := h.valid.order
  have back (i : Nat) : l.programStart + i - l.programStart = i := Nat.add_sub_cancel_left _ _
  constructor
  · exact fun c m => h.fixed_lanes c (pins.fixed ▸ m)
  · intro i hi
    rw [pins.publicCells, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    exact h.public_cells hi
  · intro i hi
    have length : i < 4 * s.constants.length := Nat.lt_of_lt_of_eq hi (values_length _)
    have ⟨start, size⟩ := canonical.constants
    simp only [Layout.CHUNK] at size
    rw [show Layout.PORTS + i = 16 + i from rfl, h.constant_word (by omega), ← start,
      absorbs.constants _ (by omega)]
    exact congrArg _ (values_getD s.constants i length).symm
  · intro r m
    obtain ⟨c, mc, rfl⟩ := List.mem_map.1 m
    have ⟨even, low, high⟩ := canonical.folds c mc
    have ⟨first, second⟩ := absorbs.folds c mc
    match e : decodeFoldRow c.first.chunk c.second.chunk with
    | none => exact absurd (e ▸ m) canonical.decodes.1
    | some f =>
      refine ⟨f, rfl, h.fold_row (r := l.programStart + c.index) (by omega) low high ?_
        (chains c mc f e)⟩
      rw [back, Nat.add_assoc, back, first, second, e]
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

/-- Rows `3 p` to `3 p + 2` prove permutation `p`: columns 36 to 51 of the third row are the
Poseidon2 permutation of columns 0 to 15 of the first. -/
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

/-! ## The production aggregates

The claimed digest is the one of the key. By `Accepted.program_digest` it is then the
sponge hash of the chunks that the trace absorbs. `Absorbs` says that these are the chunks
of the key. If they are not, they and the program of the key collide in the sponge. -/

section
open Compiled.Production ProductionSlice
variable {T : Trace} {words : Nat → Fp} {C : Compression}

/-- An accepted trace of the machine of `Aggregate::KEY` with its program digest commits to
the statements of both children, if its program hash absorbs the chunks of the commitment
and the Merkle chains of the folds deliver their digests. -/
theorem accepted_commits2 (h : T.Accepted Compiled.Two.machine.layout Compiled.Two.machine.restarts
      (fun i => Fp.ofNat (Compiled.Two.program.getD i 0)) words) (absorbs : T.Absorbs Two.slice)
    (chains : T.ChainsEnd Compiled.Two.machine.layout C Two.slice) :
    CommitSpec C (T.memory Compiled.Two.machine.layout) words Two.ports :=
  production_commit2_sound (h.slice_satisfies aggregate_commit_slices_canonical.1.1
    aggregate_commit_slices_pin_cells.1 absorbs chains)

/-- The same for `Aggregate4::KEY` and four children. -/
theorem accepted_commits4 (h : T.Accepted Compiled.Four.machine.layout
      Compiled.Four.machine.restarts (fun i => Fp.ofNat (Compiled.Four.program.getD i 0)) words)
    (absorbs : T.Absorbs Four.slice)
    (chains : T.ChainsEnd Compiled.Four.machine.layout C Four.slice) :
    CommitSpec C (T.memory Compiled.Four.machine.layout) words Four.ports :=
  production_commit4_sound (h.slice_satisfies aggregate_commit_slices_canonical.2.1
    aggregate_commit_slices_pin_cells.2 absorbs chains)

end

end Rvm
