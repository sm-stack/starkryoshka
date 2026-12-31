import Rvm.Chain
import Rvm.Production

/-! From an accepted trace to the contracts of `Rvm.Circuit` and `Rvm.Production`.

The program rows send their packed control columns on the bus and the constants send
their cells. The program hash receives each chunk where it absorbs it. So the control
columns (`program_row`) and the constants (`constant_row`) are the chunks in the hash
input. An address that a chip reads is a cell, hence below `2^15`, and `unpack_pack`
recovers it from the packed word although no equation bounds the column. With the chips
and `Accepted.memory_bus_coherent` this gives the contract of every gate, dot, digit,
seventh power and equality row (`gate_row`, `dot_row`, `digit_row`, `sbox_row`,
`equality_row`) and of the pinned cells (`pinned`).

The two rows of a fold take the point and the digest of each leaf from a Merkle chain.
With `Accepted.chain_sound` a base fold authenticates its two leaves and folds their
combination, for any number of levels (`base_fold_row`). An extension fold authenticates
`4 * blocks` cells and folds sixteen from the same cell on (`extension_fold_row`). These are
the same cells only if `blocks = 4`. `chain_sound` needs that no chain starts in the
half-open interval `(first, last]` of the permutations of this one. `Accepted.alone` derives
this for every fold of a program, because the chunks of the program name disjoint chains.

`slice_satisfies` puts all rows of the commitment together. `program_digest` says that the
claimed program digest is the sponge hash of the absorbed chunks. That these are the chunks
of one known program is the hypothesis `Absorbs`. It follows from the collision resistance
of that sponge, which is no theorem. -/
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

/-- The block of a program row is its kind. -/
private theorem single_kinds : ∀ K ∈ kinds, ∀ b < 18, 9 ≤ b → ofKind K b = 1 → K = [b] := by
  decide +kernel

private theorem code_constant : ∀ K ∈ kinds, ofKind K 19 = 1 → K = [18, 19] := by decide +kernel

section
variable {s m : Nat → Ef}

private theorem IsKind.off {b : Nat} (kind : IsKind s [b]) (i : Nat) (hi : i ∈ used)
    (ne : i ≠ b) : s i = 0 := by
  rw [kind i hi, ofKind, List.contains_cons, beq_false_of_ne ne]
  rfl

/-- The first row of a fold reads the leaf of an extension fold, or both leaves of a base
fold and the coin that batches them. -/
private theorem first_fold_ports {base : Bool} (kind : IsKind s [if base then 9 else 11])
    (l : Layout) (k : Nat) : portAddress l s m k =
      if base then (if k < 6 then m 60 + (k : Ef) else if k < 12 then m 61 + ((k - 6 : Nat) : Ef)
        else if k = 12 then m 62 else 0) else m 60 + (k : Ef) := by
  cases base
  · have h := kind.off
    have one : s 11 = 1 := kind 11 (by decide)
    simp only [Bool.false_eq_true, ite_false] at h ⊢
    simp only [portAddress, wired, fold, Sel.MEMORY, Sel.GATE, Sel.DOT, Sel.SBOX, Sel.TRANSCRIPT,
      Sel.EQUALITY, Sel.BASE, Sel.EXT, Sel.DIGITS, Nat.reduceAdd, h 4 (by decide) (by decide),
      h 9 (by decide) (by decide), h 10 (by decide) (by decide), h 12 (by decide) (by decide),
      h 13 (by decide) (by decide), h 14 (by decide) (by decide), h 15 (by decide) (by decide),
      h 16 (by decide) (by decide), h 17 (by decide) (by decide), h 18 (by decide) (by decide), one,
      Semiring.zero_mul, Semiring.one_mul, Ef.zero_add, Semiring.add_zero, ite_self]
  · have h := kind.off
    have one : s 9 = 1 := kind 9 (by decide)
    simp only [ite_true] at h ⊢
    simp only [portAddress, wired, fold, Sel.MEMORY, Sel.GATE, Sel.DOT, Sel.SBOX, Sel.TRANSCRIPT,
      Sel.EQUALITY, Sel.BASE, Sel.EXT, Sel.DIGITS, Nat.reduceAdd, h 4 (by decide) (by decide),
      h 10 (by decide) (by decide), h 11 (by decide) (by decide), h 12 (by decide) (by decide),
      h 13 (by decide) (by decide), h 14 (by decide) (by decide), h 15 (by decide) (by decide),
      h 16 (by decide) (by decide), h 17 (by decide) (by decide), h 18 (by decide) (by decide), one,
      Semiring.zero_mul, Semiring.one_mul, Ef.zero_add, Semiring.add_zero, ite_self]

/-- The second row reads four coins, the value with its point, the index, the generator and
one digest, or two for a base fold. -/
private theorem second_fold_ports {base : Bool} (kind : IsKind s [if base then 10 else 12])
    (l : Layout) (k : Nat) (hk : k ≠ 10 ∧ k ≠ 11) : portAddress l s m k =
      if k = 0 then 0 else if k < 5 then m 60 + ((k - 1 : Nat) : Ef)
      else if k = 5 then m 61 else if k = 7 then m 62 else if k = 8 then m 48
      else if k = 9 then m 48 + 1 else if k = 12 then m 63 else if k = 13 then m 61 + 1 else 0 := by
  have h := kind.off
  have one : fold s = 1 := (kind.closed 0).2.2.trans (by cases base <;> decide)
  have wired : wired s = 0 := kind.program.2.trans (by cases base <;> decide)
  have zero (i : Nat) (hi : i ∈ [4, 9, 11, 13, 14, 15, 17, 18]) : s i = 0 :=
    h i ((show ∀ i ∈ [4, 9, 11, 13, 14, 15, 17, 18], i ∈ used by decide) i hi)
      ((show ∀ i ∈ [4, 9, 11, 13, 14, 15, 17, 18], i ≠ if base then 10 else 12 by
        cases base <;> decide) i hi)
  simp only [portAddress, wired, one, Sel.MEMORY, Sel.GATE, Sel.DOT, Sel.TRANSCRIPT, Sel.EQUALITY,
    Sel.BASE, Sel.EXT, Sel.DIGITS, zero 4 (by decide), zero 9 (by decide), zero 11 (by decide),
    zero 13 (by decide), zero 14 (by decide), zero 15 (by decide), zero 17 (by decide),
    zero 18 (by decide), hk.1, hk.2, Semiring.zero_mul, Semiring.mul_zero, Semiring.one_mul,
    Ef.zero_add, Semiring.add_zero, ite_self, ite_false]

/-- The second digest of a base fold. -/
private theorem second_digest_ports (kind : IsKind s [10]) (l : Layout) :
    portAddress l s m 10 = m 49 ∧ portAddress l s m 11 = m 49 + 1 := by
  have h := kind.off
  have one : s 10 = 1 := kind 10 (by decide)
  constructor <;>
    simp only [portAddress, Bus.wired, fold, Sel.MEMORY, Sel.GATE, Sel.DOT, Sel.SBOX, Sel.TRANSCRIPT,
      Sel.EQUALITY, Sel.BASE, Sel.EXT, Sel.DIGITS, Nat.reduceAdd, Nat.reduceLT, Nat.reduceEqDiff,
      h 4 (by decide) (by decide), h 9 (by decide) (by decide), h 11 (by decide) (by decide),
      h 12 (by decide) (by decide), h 13 (by decide) (by decide), h 14 (by decide) (by decide),
      h 15 (by decide) (by decide), h 16 (by decide) (by decide), h 17 (by decide) (by decide),
      h 18 (by decide) (by decide), one, Semiring.zero_mul, Semiring.mul_zero, Semiring.one_mul,
      Ef.zero_add, Semiring.add_zero, ite_self, ite_false, ite_true]

end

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
  have program := kind.program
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
  rw [← kind.program.1] at one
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
  have program := kind.program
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

/-- A gate, dot or seventh power row: its addresses are the entries of its chunk, and every
port has the value of the cell that its address names. The last four ports of a seventh
power row are not wired. -/
private theorem Accepted.wired_row (h : T.Accepted l restarts program words) {r b : Nat}
    (hb : b = 15 ∨ b = 16 ∨ b = 17) (low : l.programStart ≤ r) (high : r < l.memoryStart)
    (block : l.block r = some b) :
    ∀ k : Fin 16, (k.val < 12 ∨ b ≠ 16) →
      unpackControl (T.absorbed (r - l.programStart)) k = T.addresses r k ∧
        port (T.row r) k = T.memory l (T.addresses r k) := by
  have order := h.valid.order
  obtain ⟨K, hK, kind⟩ := Bus.row_kind h.valid restarts r
  have s := fun i m => kind i m
  have bit := selector_block h.valid restarts (by omega) low block
  have single : K = [b] := Bus.single_kinds K hK b (by omega) (by omega)
    ((s _ (by rcases hb with rfl | rfl | rfl <;> decide)).symm.trans bit)
  subst single
  have off (i : Nat) (hi : i ∈ [4, 5, 9, 10, 11, 12, 13, 14, 18]) : markedAtRow l restarts r i = 0 := by
    rw [s i ((show ∀ i ∈ [4, 5, 9, 10, 11, 12, 13, 14, 18], i ∈ Bus.used by decide) i hi)]
    rcases hb with rfl | rfl | rfl <;> revert i <;> decide
  have wired : Bus.wired (markedAtRow l restarts r) = 1 :=
    kind.program.2.trans (by rcases hb with rfl | rfl | rfl <;> decide)
  have fold : Bus.fold (markedAtRow l restarts r) = 0 :=
    (kind.closed 0).2.2.trans (by rcases hb with rfl | rfl | rfl <;> decide)
  have sum (k : Nat) (hk : k < 12 ∨ b ≠ 16) :
      (if k < 12 then 1 else markedAtRow l restarts r 17 + markedAtRow l restarts r 15) = 1 := by
    split
    · rfl
    · rename_i c
      rw [s 17 (by decide), s 15 (by decide)]
      rcases hb with rfl | rfl | rfl
      · decide
      · exact absurd rfl (hk.resolve_left c)
      · decide
  have read (k : Nat) (hk : k < 16) (use : k < 12 ∨ b ≠ 16) := h.port_read (r := r) (by omega) hk
    (off 18 (by decide)) (off 5 (by decide)) (a := T.main r (48 + k))
    (by
      simp only [Bus.portReads, wired, fold, Sel.EQUALITY, Sel.GATE, Sel.DOT, Sel.TRANSCRIPT,
        Sel.BASE, Sel.EXT, Sel.DIGITS, Nat.reduceAdd, off 4 (by decide), off 9 (by decide),
        off 10 (by decide), off 11 (by decide), off 13 (by decide), off 14 (by decide),
        Semiring.add_zero, ite_self]
      exact sum k use)
    (by
      simp only [Bus.portAddress, wired, fold, Sel.EQUALITY, Sel.GATE, Sel.DOT, Sel.TRANSCRIPT,
        Sel.BASE, Sel.EXT, Sel.DIGITS, Sel.MEMORY, Nat.reduceAdd, off 4 (by decide),
        off 9 (by decide), off 10 (by decide), off 11 (by decide), off 13 (by decide),
        off 14 (by decide), off 18 (by decide), Semiring.zero_mul, Ef.zero_add,
        Semiring.add_zero, ite_self, sum k use, Semiring.one_mul]
      rfl)
  intro k use
  refine ⟨?_, (read k k.isLt use).2⟩
  have small (i : Nat) (hi : i < 4) : (T.main r (48 + (4 * (k.val / 4) + i))).val < 2 ^ 15 :=
    cell_small h.valid (read _ (by omega) (use.imp_left (by omega))).1
  have second : Bus.wired (markedAtRow l restarts r) + Bus.fold (markedAtRow l restarts r) +
      markedAtRow l restarts r Sel.DIGITS = 1 := by
    rw [wired, fold, show markedAtRow l restarts r Sel.DIGITS = 0 from off 13 (by decide)]
    decide
  have ⟨w0, w1, w2, w3⟩ := h.program_row low high
  rw [second, Semiring.one_mul] at w1 w2
  rw [wired, Semiring.one_mul] at w3
  have word : T.absorbed (r - l.programStart) ⟨(k.val / 4 + 1) % 4, Nat.mod_lt _ (by decide)⟩ =
      packWord (T.main r (48 + 4 * (k.val / 4))).val (T.main r (48 + 4 * (k.val / 4) + 1)).val
        (T.main r (48 + 4 * (k.val / 4) + 2)).val (T.main r (48 + 4 * (k.val / 4) + 3)).val := by
    refine Ef.ofBase_inj.1 (Eq.trans ?_ (word_pack r _))
    obtain c | c | c | c : k.val / 4 = 0 ∨ k.val / 4 = 1 ∨ k.val / 4 = 2 ∨ k.val / 4 = 3 := by omega
    all_goals simp only [c]
    · exact w1
    · exact w2
    · exact w3
    · exact w0
  have ⟨l0, l1, l2, l3⟩ := limbs_pack (small 0 (by decide)) (small 1 (by decide))
    (small 2 (by decide)) (small 3 (by decide))
  unfold unpackControl
  rw [word]
  have last : k.val = 4 * (k.val / 4) + k.val % 4 := by omega
  show limb16 _ _ = (T.main r (48 + k)).val
  rw [show 48 + k.val = 48 + (4 * (k.val / 4) + k.val % 4) by omega]
  obtain c | c | c | c : k.val % 4 = 0 ∨ k.val % 4 = 1 ∨ k.val % 4 = 2 ∨ k.val % 4 = 3 := by omega
  · rw [c]; exact l0
  · rw [c]; exact l1
  · rw [c]; exact l2
  · rw [c]; exact l3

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
  have entries := fun k => h.wired_row (.inr (.inr rfl)) (by omega) high block k (.inr (by decide))
  have control : unpackControl (T.absorbed (r - l.programStart)) = fun k : Fin 16 => T.addresses r k :=
    funext fun k => (entries k).1
  have reads : Chips.Reads (T.memory l) (T.row r) (T.addresses r) := fun k hk => (entries ⟨k, hk⟩).2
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
  have entries := fun k => h.wired_row (.inl rfl) (by omega) (by omega) block k (.inr (by decide))
  have control : unpackControl (T.absorbed (r - l.programStart)) = fun k : Fin 16 => T.addresses r k :=
    funext fun k => (entries k).1
  have reads : Chips.Reads (T.memory l) (T.row r) (T.addresses r) := fun k hk => (entries ⟨k, hk⟩).2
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

/-- Every lane of a seventh power row holds on the memory. The cubes are in the ports 12 to
15, which name no cells. -/
theorem Accepted.sbox_row (h : T.Accepted l restarts program words) {r : Nat}
    (low : l.sboxesStart ≤ r) (high : r < l.gatesStart) :
    (∀ g ∈ decodeSboxRow (T.absorbed (r - l.programStart)), g.Holds (T.memory l)) ∧
      ∀ i < 4, port (T.row r) (12 + i) = (port (T.row r) i + port (T.row r) (4 + i)) ^ 3 := by
  have order := h.valid.order
  have block : l.block r = some 16 := by
    unfold Layout.block
    repeat' split
    all_goals first | rfl | omega
  have entry := fun k (hk : k.val < 12) =>
    h.wired_row (.inr (.inl rfl)) (by omega) (by omega) block k (.inl hk)
  have lanes := Chips.sbox_equations_iff.1 fun i hi => by
    have e := h.chips r (by omega) (0 + i) (by unfold Chips.COUNT; omega)
    rw [chip_block h.valid h.restartsValid (by omega) (by omega) block (by decide),
      flag_false (by decide), flag_false (by decide), flag_false (by decide), flag_true rfl,
      flag_false (by decide), flag_false (by omega), flag_false (by omega)] at e
    simpa only [Semiring.zero_mul, Semiring.one_mul, Ef.zero_add, Semiring.add_zero,
      piece_at _ hi] using e
  have lane (i : Nat) (hi : i < 4) : Sbox.Holds (T.memory l)
      ⟨unpackControl (T.absorbed (r - l.programStart)) ⟨i, by omega⟩,
        unpackControl (T.absorbed (r - l.programStart)) ⟨4 + i, by omega⟩,
        unpackControl (T.absorbed (r - l.programStart)) ⟨8 + i, by omega⟩⟩ := by
    have x := entry ⟨i, by omega⟩ (show i < 12 by omega)
    have y := entry ⟨4 + i, by omega⟩ (show 4 + i < 12 by omega)
    have z := entry ⟨8 + i, by omega⟩ (show 8 + i < 12 by omega)
    show T.memory l (unpackControl _ _) = (T.memory l (unpackControl _ _) + T.memory l (unpackControl _ _)) ^ 7
    rw [x.1, y.1, z.1, ← x.2, ← y.2, ← z.2]
    exact (lanes i hi).2
  refine ⟨?_, fun i hi => (lanes i hi).1⟩
  unfold decodeSboxRow
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨lane 0 (by decide), lane 1 (by decide), lane 2 (by decide), lane 3 (by decide)⟩

/-- A pointer is below `2^15`, so its address does not wrap around. -/
private theorem offset {a : Fp} (small : a.val < 2 ^ 15) {i : Nat} (hi : i < 16) :
    Ef.ofBase a + (i : Ef) = Ef.ofBase (Fp.ofNat (a.val + i)) ∧
      (Fp.ofNat (a.val + i)).val = a.val + i := by
  have prime := P_val
  exact ⟨by rw [← Ef.ofBase_val, ← Ef.natCast_add]; rfl, Fp.val_ofNat_lt (by omega)⟩

/-- An equality row holds on the memory. -/
theorem Accepted.equality_row (h : T.Accepted l restarts program words) {r : Nat}
    (low : l.equalityStart ≤ r) (high : r < l.dotsStart) :
    (decodeEqualityRow (T.absorbed (r - l.programStart))).Holds (T.memory l) := by
  have order := h.valid.order
  have block : l.block r = some 14 := by
    unfold Layout.block
    repeat' split
    all_goals first | rfl | omega
  obtain ⟨K, hK, kind⟩ := Bus.row_kind h.valid restarts r
  have s := fun i m => kind i m
  obtain rfl := Bus.single_kinds K hK 14 (by decide) (by decide) ((s _ (by decide)).symm.trans
    (selector_block h.valid restarts (by decide) (by omega) block))
  have ⟨weight, point⟩ := Chips.equality_row_sound (m := T.row r) fun i hi => by
    have e := h.chips r (by omega) (0 + i) (by unfold Chips.COUNT; omega)
    rw [chip_block h.valid h.restartsValid (by omega) (by omega) block (by decide),
      flag_false (by decide), flag_true rfl, flag_false (by decide), flag_false (by decide),
      flag_false (by decide), flag_false (by omega), flag_false (by omega)] at e
    simpa only [Semiring.zero_mul, Semiring.one_mul, Ef.zero_add, Semiring.add_zero,
      piece_at _ hi] using e
  have wired : Bus.wired (markedAtRow l restarts r) = 0 := kind.program.2
  have fold : Bus.fold (markedAtRow l restarts r) = 0 := (kind.closed 0).2.2
  have reads : ∀ k < 12, Bus.portReads (Bus.ofKind [14]) k = 1 := by decide +kernel
  have cell (k : Nat) (hk : k < 12) {a : Fp} (address : (if k < 8 then T.row r 60 + (k : Ef)
      else if k < 11 then T.row r (60 + (k - 7)) else T.row r 63 + 1) = Ef.ofBase a) :=
    h.port_read (r := r) (k := k) (by omega) (by omega) (s 18 (by decide)) (s 5 (by decide))
      ((kind.closed k).1.trans (reads k hk)) (Eq.trans (by
        simp only [Bus.portAddress, wired, fold, Sel.EQUALITY, Sel.BASE, Sel.EXT, Sel.DIGITS,
          Sel.MEMORY, Sel.TRANSCRIPT, Nat.reduceAdd, s 9 (by decide), s 10 (by decide),
          s 11 (by decide), s 13 (by decide), s 18 (by decide), hk, ite_true,
          show markedAtRow l restarts r 14 = 1 from s 14 (by decide)]
        simp only [Bus.ofKind, List.contains_cons, List.contains_nil, Nat.reduceBEq, Bool.or_false,
          Bool.false_eq_true, ite_false, Semiring.zero_mul, Ef.zero_add, Semiring.add_zero,
          Semiring.one_mul]
        by_cases c : k < 11
        · simp only [c, ite_true]
        · simp only [show k = 11 by omega, ite_true]) address)
  have small (k : Nat) (hk : k < 4) : (T.main r (60 + k)).val < 2 ^ 15 := by
    match k, hk with
    | 0, _ => exact cell_small h.valid (cell 0 (by decide) (a := T.main r 60)
        (Semiring.add_zero (T.row r 60))).1
    | 1, _ => exact cell_small h.valid (cell 8 (by decide) (a := T.main r 61) rfl).1
    | 2, _ => exact cell_small h.valid (cell 9 (by decide) (a := T.main r 62) rfl).1
    | 3, _ => exact cell_small h.valid (cell 10 (by decide) (a := T.main r 63) rfl).1
  have coins (k : Nat) (hk : k < 8) : port (T.row r) k = T.memory l ((T.main r 60).val + k) := by
    have ⟨address, value⟩ := offset (small 0 (by decide)) (show k < 16 by omega)
    rw [(cell k (by omega) ((ite_eq_left hk).trans address)).2, value]
  have next : port (T.row r) 11 = T.memory l ((T.main r 63).val + 1) := by
    have ⟨address, value⟩ := offset (small 3 (by decide)) (show 1 < 16 by decide)
    rw [(cell 11 (by decide) address).2, value]
  have ⟨w0, _⟩ := h.program_row (r := r) (by omega) (by omega)
  have ⟨c0, c1, c2, c3⟩ := limbs_pack (small 0 (by decide)) (small 1 (by decide))
    (small 2 (by decide)) (small 3 (by decide))
  rw [← Ef.ofBase_inj.1 (w0.trans (word_pack r 60))] at c0 c1 c2 c3
  have decode : decodeEqualityRow (T.absorbed (r - l.programStart)) =
      ⟨(T.main r 60).val, (T.main r 61).val, (T.main r 62).val, (T.main r 63).val⟩ := by
    unfold decodeEqualityRow
    dsimp only
    rw [show unpackControl (T.absorbed (r - l.programStart)) 12 = _ from c0,
      show unpackControl (T.absorbed (r - l.programStart)) 13 = _ from c1,
      show unpackControl (T.absorbed (r - l.programStart)) 14 = _ from c2,
      show unpackControl (T.absorbed (r - l.programStart)) 15 = _ from c3]
  rw [decode]
  have product : equalityProduct (port (T.row r)) (port (T.row r) 8) 8 = equalityProduct
      (fun i => T.memory l ((T.main r 60).val + i)) (port (T.row r) 8) 8 := by
    simp only [equalityProduct, coins 0 (by decide), coins 1 (by decide), coins 2 (by decide),
      coins 3 (by decide), coins 4 (by decide), coins 5 (by decide), coins 6 (by decide),
      coins 7 (by decide)]
  rw [product, (cell 8 (by decide) (a := T.main r 61) rfl).2,
    (cell 9 (by decide) (a := T.main r 62) rfl).2,
    (cell 10 (by decide) (a := T.main r 63) rfl).2] at weight
  rw [next, (cell 8 (by decide) (a := T.main r 61) rfl).2] at point
  unfold EqualityRow.Holds
  dsimp only
  exact ⟨weight, point⟩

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
  obtain rfl := Bus.single_kinds K hK 13 (by decide) (by decide) ((s _ (by decide)).symm.trans
    (selector_block h.valid restarts (by decide) (by omega) block))
  have wired : Bus.wired (markedAtRow l restarts r) = 0 := kind.program.2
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

The two rows of both kinds of folds share the equations of `Chips.folds`. The reads bound
every pointer but those of the chains, and `Accepted.chain_bounds` bounds these. So all
control columns are the entries of the two chunks (`fold_reads`). The chains then
authenticate the leaves (`Accepted.chain_sound`), and the equations fold them. -/

/-- The equations of a row of a fold. -/
private theorem Accepted.fold_equations (h : T.Accepted l restarts program words) {r b : Nat}
    (hb : 9 ≤ b ∧ b < 13) (low : l.programStart ≤ r) (high : r < l.memoryStart)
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

/-- What the bus and the program hash say about the rows `r` and `r + 1` of a fold. -/
private structure FoldReads (l : Layout) (T : Trace) (base : Bool) (r : Nat) : Prop where
  requests : ∀ i ≤ (if base then 1 else 0), Requests l base (r + 1) i
  /-- The entries of both chunks. -/
  first : ∀ k : Fin 16, 12 ≤ k.val →
    unpackControl (T.absorbed (r - l.programStart)) k = T.addresses r k
  second : ∀ k : Fin 16, k.val < 8 ∨ 12 ≤ k.val →
    unpackControl (T.absorbed (r + 1 - l.programStart)) k = T.addresses (r + 1) k
  leaf : if base then
      (∀ k < 6, port (T.row r) k = T.memory l (T.addresses r 12 + k)) ∧
        (∀ k < 6, port (T.row r) (6 + k) = T.memory l (T.addresses r 13 + k)) ∧
          port (T.row r) 12 = T.memory l (T.addresses r 14)
    else ∀ k < 16, port (T.row r) k = T.memory l (T.addresses r 12 + k)
  coins : ∀ i < 4, port (T.row (r + 1)) (1 + i) = T.memory l (T.addresses (r + 1) 12 + i)
  value : port (T.row (r + 1)) 5 = T.memory l (T.addresses (r + 1) 13)
  point : port (T.row (r + 1)) 13 = T.memory l (T.addresses (r + 1) 13 + 1)
  index : T.main (r + 1) 21 = (T.memory l (T.addresses (r + 1) 14)).c0
  generator : T.main (r + 1) 36 = (T.memory l (T.addresses (r + 1) 15)).c0
  digest : ∀ i ≤ (if base then 1 else 0), ∀ k < 4, T.main (r + 1) (3 * (8 + 2 * i) + k) =
    Digest.lane (T.memory l (T.addresses (r + 1) i), (T.memory l (T.addresses (r + 1) i + 1)).c0) k
  /-- The equations of the two rows. -/
  fold : port (T.row (r + 1)) 5 = Chips.cosetFold (Chips.foldValues base (T.row r))
      (T.row (r + 1) 19) (fun j => port (T.row (r + 1)) (1 + j)) ∧
    port (T.row (r + 1)) 13 = T.row (r + 1) 19 ^ 16

private theorem fold_blocks (valid : l.Valid) {base : Bool} {r : Nat}
    (block : l.block r = some (if base then 9 else 11)) :
    l.block (r + 1) = some (if base then 10 else 12) ∧ r + 1 < l.memoryStart := by
  have order := valid.order
  unfold Layout.block at block ⊢
  cases base <;> simp only [Sel.BASE, Sel.EXT, Sel.DIGITS, Sel.EQUALITY, Sel.DOT, Sel.SBOX, Sel.GATE,
    Sel.MEMORY, Bool.false_eq_true, ite_false, ite_true] at block ⊢
  · split at block
    · have := Option.some.inj block
      omega
    · split at block
      · have := Option.some.inj block
        rw [ite_eq_right (by omega), ite_eq_left (by omega), show (r + 1) % 2 = 1 by omega]
        exact ⟨rfl, by omega⟩
      · repeat' split at block
        all_goals first | exact absurd (Option.some.inj block) (by decide) | cases block
  · split at block
    · have := Option.some.inj block
      rw [ite_eq_left (by omega), show (r + 1) % 2 = 1 by omega]
      exact ⟨rfl, by omega⟩
    · split at block
      · have := Option.some.inj block
        omega
      · repeat' split at block
        all_goals first | exact absurd (Option.some.inj block) (by decide) | cases block

private theorem Accepted.fold_reads (h : T.Accepted l restarts program words) {base : Bool} {r : Nat}
    (low : l.programStart ≤ r) (block : l.block r = some (if base then 9 else 11)) :
    T.FoldReads l base r := by
  have order := h.valid.order
  have ⟨block', high⟩ := fold_blocks h.valid block
  have in₁ : 9 ≤ (if base then 9 else 11) ∧ (if base then 9 else 11) < 13 := by cases base <;> decide
  have in₂ : 9 ≤ (if base then 10 else 12) ∧ (if base then 10 else 12) < 13 := by
    cases base <;> decide
  have equations := h.fold_equations in₁ low (by omega) block
  have equations' := h.fold_equations in₂ (by omega) high block'
  rw [next_eq (by omega)] at equations
  have used : ∀ b < 13, 9 ≤ b → b ∈ Bus.used := by decide
  have kind : Bus.IsKind (markedAtRow l restarts r) [if base then 9 else 11] := by
    obtain ⟨K, hK, kind⟩ := Bus.row_kind h.valid restarts r
    exact Bus.single_kinds K hK _ (by omega) in₁.1 ((kind _ (used _ in₁.2 in₁.1)).symm.trans
      (selector_block h.valid restarts (by omega) low block)) ▸ kind
  have kind' : Bus.IsKind (markedAtRow l restarts (r + 1)) [if base then 10 else 12] := by
    obtain ⟨K, hK, kind⟩ := Bus.row_kind h.valid restarts (r + 1)
    exact Bus.single_kinds K hK _ (by omega) in₂.1 ((kind _ (used _ in₂.2 in₂.1)).symm.trans
      (selector_block h.valid restarts (by omega) (by omega) block')) ▸ kind
  have requests (i : Nat) (hi : i ≤ if base then 1 else 0) : Requests l base (r + 1) i :=
    ⟨by omega, block', hi⟩
  -- Columns that a kind does not use are zero.
  have zero {r c : Nat} (e : T.row r c = 0) : (T.main r c).val < 2 ^ 15 := by
    rw [show T.main r c = 0 from Ef.ofBase_inj.1 e]
    decide
  have last : (T.main r 63).val < 2 ^ 15 := zero (by
    have e := equations (5 + 2) (by decide)
    have ext' : markedAtRow l restarts r (Sel.EXT + 1) = 0 :=
      (kind 12 (by decide)).trans (by cases base <;> decide)
    have one : markedAtRow l restarts r Sel.BASE + markedAtRow l restarts r Sel.EXT = 1 := by
      rw [show markedAtRow l restarts r Sel.BASE = _ from kind 9 (by decide),
        show markedAtRow l restarts r Sel.EXT = _ from kind 11 (by decide)]
      cases base <;> decide
    simp only [Chips.folds, piece_at _ (show 2 < 3 by decide), ext', one] at e
    rw [piece_off _ (by omega), piece_off _ (by omega), piece_off _ (by omega)] at e
    simpa only [Nat.reduceEqDiff, ite_false, Semiring.mul_zero, Semiring.zero_mul, Semiring.add_zero,
      Ef.zero_add, Semiring.one_mul] using e)
  have unused (ext : base = false) := by
    subst ext
    exact Chips.extension_fold_unused
      ⟨kind 11 (by decide), kind 9 (by decide), kind 10 (by decide), kind 12 (by decide)⟩
      ⟨kind' 12 (by decide), kind' 9 (by decide), kind' 10 (by decide), kind' 11 (by decide)⟩
      equations equations'
  -- The first row.
  have reads : ∀ k < 16, (base = true → k < 13) →
      Bus.portReads (Bus.ofKind [if base then 9 else 11]) k = 1 := by
    cases base <;> decide +kernel
  have cell (k : Nat) (hk : k < 16) (use : base = true → k < 13) {a : Fp} (address :
      Bus.portAddress l (markedAtRow l restarts r) (T.row r) k = Ef.ofBase a) :=
    h.port_read (r := r) (k := k) (by omega) hk ((kind 18 (by decide)).trans (by cases base <;> decide))
      ((kind 5 (by decide)).trans (by cases base <;> decide))
      ((kind.closed k).1.trans (reads k hk use)) address
  have ports := Bus.first_fold_ports (m := T.row r) kind l
  have small₀ : (T.main r 60).val < 2 ^ 15 := cell_small h.valid (cell 0 (by decide)
    (fun _ => by decide) (a := T.main r 60) ((ports 0).trans (by
      cases base <;> exact Semiring.add_zero (T.row r 60)))).1
  have smalls : (T.main r 61).val < 2 ^ 15 ∧ (T.main r 62).val < 2 ^ 15 := by
    match base, cell, ports, unused with
    | true, cell, ports, _ =>
      exact ⟨cell_small h.valid (cell 6 (by decide) (fun _ => by decide) (a := T.main r 61)
          ((ports 6).trans (Semiring.add_zero (T.row r 61)))).1,
        cell_small h.valid (cell 12 (by decide) (fun _ => by decide) (a := T.main r 62) (ports 12)).1⟩
    | false, _, _, unused => exact ⟨zero ((unused rfl).1 0 (by decide)), zero ((unused rfl).1 1 (by decide))⟩
  have leaf : if base then
      (∀ k < 6, port (T.row r) k = T.memory l (T.addresses r 12 + k)) ∧
        (∀ k < 6, port (T.row r) (6 + k) = T.memory l (T.addresses r 13 + k)) ∧
          port (T.row r) 12 = T.memory l (T.addresses r 14)
      else ∀ k < 16, port (T.row r) k = T.memory l (T.addresses r 12 + k) := by
    match base, cell, ports with
    | true, cell, ports =>
      refine ⟨fun k hk => ?_, fun k hk => ?_, (cell 12 (by decide) (fun _ => by decide)
        (a := T.main r 62) (ports 12)).2⟩
      · have ⟨address, value⟩ := offset small₀ (show k < 16 by omega)
        have := (cell k (by omega) (fun _ => by omega) ((ports k).trans (by
          rw [ite_eq_left rfl, ite_eq_left hk]; exact address))).2
        rwa [value] at this
      · have ⟨address, value⟩ := offset smalls.1 (show k < 16 by omega)
        have := (cell (6 + k) (by omega) (fun _ => by omega) ((ports (6 + k)).trans (by
          rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left (by omega),
            Nat.add_sub_cancel_left]; exact address))).2
        rwa [value] at this
    | false, cell, ports =>
      intro k hk
      have ⟨address, value⟩ := offset small₀ hk
      have := (cell k hk (fun c => absurd c (by decide)) ((ports k).trans address)).2
      rwa [value] at this
  -- The second row.
  have reads' : ∀ k ∈ [1, 2, 3, 4, 5, 7, 8, 9, 12, 13],
      Bus.portReads (Bus.ofKind [if base then 10 else 12]) k = 1 := by
    cases base <;> decide +kernel
  have cell' (k : Nat) (hk : k ∈ [1, 2, 3, 4, 5, 7, 8, 9, 12, 13]) {a : Fp} (address :
      Bus.portAddress l (markedAtRow l restarts (r + 1)) (T.row (r + 1)) k = Ef.ofBase a) :=
    h.port_read (r := r + 1) (k := k) (by omega)
      ((show ∀ k ∈ [1, 2, 3, 4, 5, 7, 8, 9, 12, 13], k < 16 by decide) k hk)
      ((kind' 18 (by decide)).trans (by cases base <;> decide))
      ((kind' 5 (by decide)).trans (by cases base <;> decide))
      ((kind'.closed k).1.trans (reads' k hk)) address
  have ports' (k : Nat) (hk : k ∈ [1, 2, 3, 4, 5, 7, 8, 9, 12, 13]) :=
    Bus.second_fold_ports (m := T.row (r + 1)) kind' l k
      ((show ∀ k ∈ [1, 2, 3, 4, 5, 7, 8, 9, 12, 13], k ≠ 10 ∧ k ≠ 11 by decide) k hk)
  have coin := cell' 1 (by decide) (a := T.main (r + 1) 60)
    ((ports' 1 (by decide)).trans (Semiring.add_zero (T.row (r + 1) 60)))
  have value := cell' 5 (by decide) (a := T.main (r + 1) 61) (ports' 5 (by decide))
  have index := cell' 7 (by decide) (a := T.main (r + 1) 62) (ports' 7 (by decide))
  have digest := cell' 8 (by decide) (a := T.main (r + 1) 48) (ports' 8 (by decide))
  have generator := cell' 12 (by decide) (a := T.main (r + 1) 63) (ports' 12 (by decide))
  have next (k : Nat) {c : Nat} (small : (T.main (r + 1) c).val < 2 ^ 15)
      (hk : k ∈ [1, 2, 3, 4, 5, 7, 8, 9, 12, 13]) {i : Nat} (hi : i < 16) (address : Bus.portAddress l
        (markedAtRow l restarts (r + 1)) (T.row (r + 1)) k = T.row (r + 1) c + (i : Ef)) :
      port (T.row (r + 1)) k = T.memory l ((T.main (r + 1) c).val + i) := by
    have ⟨wrap, value⟩ := offset small hi
    have := (cell' k hk (address.trans wrap)).2
    rwa [value] at this
  have c0 {k : Nat} {x : Ef} (e : port (T.row (r + 1)) k = x) : T.main (r + 1) (3 * k) = x.c0 := by
    rw [← e]
    exact (congrArg Ef.c0 (triple_base (T.main (r + 1)) (3 * k))).symm
  -- The digests, and the pointer to the second one.
  have lanes {i : Nat} {x y : Ef} (hx : port (T.row (r + 1)) (8 + 2 * i) = x)
      (hy : port (T.row (r + 1)) (8 + 2 * i + 1) = y) :
      ∀ k < 4, T.main (r + 1) (3 * (8 + 2 * i) + k) = Digest.lane (x, y.c0) k := by
    intro k hk
    rw [← hx, ← hy, show port (T.row (r + 1)) (8 + 2 * i) = _ from triple_base (T.main (r + 1)) _,
      show port (T.row (r + 1)) (8 + 2 * i + 1) = _ from triple_base (T.main (r + 1)) _]
    match k, hk with
    | 0, _ | 1, _ | 2, _ => rfl
    | 3, _ => exact congrArg (T.main (r + 1)) (show 3 * (8 + 2 * i) + 3 = 3 * (8 + 2 * i + 1) by omega)
  have digests : (T.main (r + 1) 49).val < 2 ^ 15 ∧ ∀ i ≤ (if base then 1 else 0), ∀ k < 4,
      T.main (r + 1) (3 * (8 + 2 * i) + k) = Digest.lane (T.memory l (T.addresses (r + 1) i),
        (T.memory l (T.addresses (r + 1) i + 1)).c0) k := by
    have zeroth := lanes (i := 0) digest.2 (next 9 (cell_small h.valid digest.1) (by decide)
      (i := 1) (by decide) (ports' 9 (by decide)))
    match base, kind', unused with
    | true, kind', _ =>
      have ⟨a, b⟩ := Bus.second_digest_ports (m := T.row (r + 1)) kind' l
      have read (k : Nat) (hk : k = 10 ∨ k = 11) {a : Fp} (address : Bus.portAddress l
          (markedAtRow l restarts (r + 1)) (T.row (r + 1)) k = Ef.ofBase a) :=
        h.port_read (r := r + 1) (k := k) (by omega) (by omega) (kind' 18 (by decide))
          (kind' 5 (by decide)) ((kind'.closed k).1.trans (by rcases hk with rfl | rfl <;> decide)) address
      have first := read 10 (.inl rfl) (a := T.main (r + 1) 49) a
      have small := cell_small h.valid first.1
      have ⟨wrap, value⟩ := offset small (show 1 < 16 by decide)
      have second := (read 11 (.inr rfl) (b.trans wrap)).2
      rw [value] at second
      refine ⟨small, fun i hi => ?_⟩
      match i, hi with
      | 0, _ => exact zeroth
      | 1, _ => exact lanes (i := 1) first.2 second
      | _ + 2, hi => exact absurd hi (by rw [ite_eq_left rfl]; omega)
    | false, _, unused =>
      refine ⟨zero ((unused rfl).2 0 (by decide)), fun i hi => ?_⟩
      obtain rfl : i = 0 := Nat.le_zero.1 hi
      exact zeroth
  have chain := h.chain_bounds (requests 0 (Nat.zero_le _))
  have chain' : (T.main (r + 1) 51).val < 2 ^ 15 ∧ (T.main (r + 1) 53).val < 2 ^ 15 ∧
      (T.main (r + 1) 55).val < 2 ^ 15 := by
    match base, requests, unused with
    | true, requests, _ => exact h.chain_bounds (requests 1 (Nat.le_refl _))
    | false, _, unused => exact ⟨zero ((unused rfl).2 1 (by decide)),
        zero ((unused rfl).2 2 (by decide)), zero ((unused rfl).2 3 (by decide))⟩
  -- The entries of both chunks.
  have ⟨w0, _⟩ := h.program_row (r := r) (by omega) (by omega)
  have ⟨v0, v1, v2, _⟩ := h.program_row (r := r + 1) (by omega) high
  have on : Bus.wired (markedAtRow l restarts (r + 1)) + Bus.fold (markedAtRow l restarts (r + 1)) +
      markedAtRow l restarts (r + 1) Sel.DIGITS = 1 := by
    rw [kind'.program.2, (kind'.closed 0).2.2,
      show markedAtRow l restarts (r + 1) Sel.DIGITS = _ from kind' 13 (by decide)]
    cases base <;> decide
  rw [on, Semiring.one_mul] at v1 v2
  replace w0 := Ef.ofBase_inj.1 (w0.trans (word_pack r 60))
  replace v0 := Ef.ofBase_inj.1 (v0.trans (word_pack (r + 1) 60))
  replace v1 := Ef.ofBase_inj.1 (v1.trans (word_pack (r + 1) 48))
  replace v2 := Ef.ofBase_inj.1 (v2.trans (word_pack (r + 1) 52))
  have l0 := limbs_pack small₀ smalls.1 smalls.2 last
  have m0 := limbs_pack (cell_small h.valid coin.1) (cell_small h.valid value.1)
    (cell_small h.valid index.1) (cell_small h.valid generator.1)
  have m1 := limbs_pack (cell_small h.valid digest.1) digests.1
    (show (T.main (r + 1) 50).val < 2 ^ 15 from chain.1) chain'.1
  have m2 := limbs_pack (show (T.main (r + 1) 52).val < 2 ^ 15 from chain.2.1) chain'.2.1
    (show (T.main (r + 1) 54).val < 2 ^ 15 from chain.2.2) chain'.2.2
  rw [← w0] at l0
  rw [← v0] at m0
  rw [← v1] at m1
  rw [← v2] at m2
  refine ⟨requests, fun k hk => ?_, fun k hk => ?_, leaf, fun i hi => ?_, value.2, ?_, ?_, ?_,
    digests.2, ?_⟩
  · match k, hk with
    | 12, _ => exact l0.1
    | 13, _ => exact l0.2.1
    | 14, _ => exact l0.2.2.1
    | 15, _ => exact l0.2.2.2
    | ⟨k + 16, h⟩, _ => omega
  · match k, hk with
    | 0, _ => exact m1.1
    | 1, _ => exact m1.2.1
    | 2, _ => exact m1.2.2.1
    | 3, _ => exact m1.2.2.2
    | 4, _ => exact m2.1
    | 5, _ => exact m2.2.1
    | 6, _ => exact m2.2.2.1
    | 7, _ => exact m2.2.2.2
    | 12, _ => exact m0.1
    | 13, _ => exact m0.2.1
    | 14, _ => exact m0.2.2.1
    | 15, _ => exact m0.2.2.2
    | ⟨k + 16, h⟩, _ => omega
  · have mem : 1 + i ∈ [1, 2, 3, 4, 5, 7, 8, 9, 12, 13] := by
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ => decide
    refine next (1 + i) (cell_small h.valid coin.1) mem (by omega) ((ports' _ mem).trans ?_)
    rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · exact next 13 (cell_small h.valid value.1) (by decide) (i := 1) (by decide) (ports' 13 (by decide))
  · exact c0 index.2
  · exact c0 generator.2
  · refine Chips.fold_rows (base := base) ?_ ?_ equations equations'
    · refine ⟨(kind 9 (by decide)).trans ?_, (kind 11 (by decide)).trans ?_,
        (kind 10 (by decide)).trans ?_, (kind 12 (by decide)).trans ?_⟩ <;> cases base <;> decide
    · refine ⟨(kind' 9 (by decide)).trans ?_, (kind' 11 (by decide)).trans ?_,
        (kind' 10 (by decide)).trans ?_, (kind' 12 (by decide)).trans ?_⟩ <;> cases base <;> decide

/-- The chain of tree `i` of a fold authenticates its leaf for the cells of the row. -/
private theorem FoldReads.authenticates {base : Bool} {r i blocks : Nat} {path : List Level}
    (reads : T.FoldReads l base r) (hi : i ≤ if base then 1 else 0)
    (opens : T.Opens l base (r + 1) i blocks path) :
    Authenticates (T.memory l) (T.addresses (r + 1) i) (T.addresses (r + 1) 14)
      (T.addresses (r + 1) 15)
      (chainLeaf base (fun c => T.memory l (T.chainCell (r + 1) i + c)) blocks) path where
  root := Digest.ext_lane fun k hk => (reads.digest i hi k hk).symm.trans (opens.root k hk)
  index := (congrArg Fp.val reads.index).symm.trans opens.index
  generator := reads.generator ▸ opens.generator

/-- The value of a fold is the fold of its first row at the point of the chain. -/
private theorem FoldReads.folds {base : Bool} {r i blocks : Nat} {path : List Level}
    (reads : T.FoldReads l base r) (opens : T.Opens l base (r + 1) i blocks path) {v : Nat → Ef}
    (values : ∀ k < 16, Chips.foldValues base (T.row r) k = v k) :
    Folds (T.memory l) (T.addresses (r + 1) 12) (T.addresses (r + 1) 13) (T.addresses (r + 1) 15)
      (pathIndex path) v := by
  have point := opens.point
  rw [reads.generator] at point
  replace point : T.row (r + 1) 19 = _ := congrArg Ef.ofBase point
  exact ⟨(reads.value.symm.trans reads.fold.1).trans (Chips.cosetFold_congr values point reads.coins),
    (reads.point.symm.trans reads.fold.2).trans (congrArg (· ^ 16) point)⟩

/-- The two rows of an extension fold. The Merkle chain authenticates `4 * blocks` cells from
the leaf cell on, at the index cell, for any number of blocks and levels. The value is the
fold of the sixteen cells from the same cell on, so of the authenticated ones only if
`blocks = 4`. -/
theorem Accepted.extension_fold_row (h : T.Accepted l restarts program words) {r : Nat}
    (low : l.programStart ≤ r) (block : l.block r = some 11) {f : FoldRow}
    (decode : decodeFoldRow (T.absorbed (r - l.programStart))
      (T.absorbed (r + 1 - l.programStart)) = some f) (alone : T.Alone l (r + 1) 0) :
    ∃ blocks path, f.Opens (T.memory l) blocks path := by
  have reads := h.fold_reads (base := false) low block
  have second (k : Fin 16) (hk : k.val < 8 ∨ 12 ≤ k.val) := reads.second k hk
  have c12 : unpackControl (T.absorbed (r - l.programStart)) 12 = T.addresses r 12 :=
    reads.first 12 (by decide)
  have d0 : _ = T.addresses (r + 1) 0 := second 0 (by decide)
  have d2 : _ = T.chainFirst (r + 1) 0 := second 2 (by decide)
  have d4 : _ = T.chainLast (r + 1) 0 := second 4 (by decide)
  have d6 : _ = T.chainCell (r + 1) 0 := second 6 (by decide)
  have d12 : _ = T.addresses (r + 1) 12 := second 12 (by decide)
  have d13 : _ = T.addresses (r + 1) 13 := second 13 (by decide)
  have d14 : _ = T.addresses (r + 1) 14 := second 14 (by decide)
  have d15 : _ = T.addresses (r + 1) 15 := second 15 (by decide)
  unfold decodeFoldRow foldChain at decode
  dsimp only at decode
  rw [d0, d2, d4, d6, d12, d13, d14, d15, c12] at decode
  split at decode
  · rename_i c
    have ⟨_, _, same, order⟩ := c
    have fields := Option.some.inj decode
    subst fields
    obtain ⟨blocks, path, opens⟩ := h.chain_sound (reads.requests 0 (Nat.zero_le _)) order alone
    have chain := reads.authenticates (Nat.zero_le _) opens
    rw [chainLeaf, ite_eq_right (by decide), same] at chain
    have length := opens.length
    exact ⟨blocks, path, ⟨opens.some, by dsimp only; omega⟩, chain, reads.folds opens reads.leaf⟩
  · cases decode

/-- The two rows of a base fold. Both Merkle chains authenticate their leaf at the index cell,
for any number of levels, and the value is the fold of the batched leaves. -/
theorem Accepted.base_fold_row (h : T.Accepted l restarts program words) {r : Nat}
    (low : l.programStart ≤ r) (block : l.block r = some 9) {f : BaseFoldRow}
    (decode : decodeBaseFoldRow (T.absorbed (r - l.programStart))
      (T.absorbed (r + 1 - l.programStart)) = some f) (alone : ∀ i ≤ 1, T.Alone l (r + 1) i) :
    ∃ path₀ path₁, f.Opens (T.memory l) path₀ path₁ := by
  have reads := h.fold_reads (base := true) low block
  have second (k : Fin 16) (hk : k.val < 8 ∨ 12 ≤ k.val) := reads.second k hk
  have c12 : unpackControl (T.absorbed (r - l.programStart)) 12 = T.addresses r 12 :=
    reads.first 12 (by decide)
  have c13 : _ = T.addresses r 13 := reads.first 13 (by decide)
  have c14 : _ = T.addresses r 14 := reads.first 14 (by decide)
  have d0 : _ = T.addresses (r + 1) 0 := second 0 (by decide)
  have d1 : _ = T.addresses (r + 1) 1 := second 1 (by decide)
  have d2 : _ = T.chainFirst (r + 1) 0 := second 2 (by decide)
  have d3 : _ = T.chainFirst (r + 1) 1 := second 3 (by decide)
  have d4 : _ = T.chainLast (r + 1) 0 := second 4 (by decide)
  have d5 : _ = T.chainLast (r + 1) 1 := second 5 (by decide)
  have d6 : _ = T.chainCell (r + 1) 0 := second 6 (by decide)
  have d7 : _ = T.chainCell (r + 1) 1 := second 7 (by decide)
  have d12 : _ = T.addresses (r + 1) 12 := second 12 (by decide)
  have d13 : _ = T.addresses (r + 1) 13 := second 13 (by decide)
  have d14 : _ = T.addresses (r + 1) 14 := second 14 (by decide)
  have d15 : _ = T.addresses (r + 1) 15 := second 15 (by decide)
  unfold decodeBaseFoldRow at decode
  dsimp only at decode
  rw [d0, d1, d2, d3, d4, d5, d6, d7, d12, d13, d14, d15, c12, c13, c14] at decode
  split at decode
  · rename_i c
    have ⟨same₀, same₁, order₀, order₁⟩ := c
    have fields := Option.some.inj decode
    subst fields
    obtain ⟨blocks₀, path₀, opens₀⟩ :=
      h.chain_sound (reads.requests 0 (by decide)) order₀ (alone 0 (by decide))
    obtain ⟨blocks₁, path₁, opens₁⟩ :=
      h.chain_sound (reads.requests 1 (by decide)) order₁ (alone 1 (by decide))
    have ⟨one₀, base₀⟩ := opens₀.leaf rfl
    have ⟨one₁, base₁⟩ := opens₁.leaf rfl
    have chain₀ := reads.authenticates (by decide) opens₀
    have chain₁ := reads.authenticates (by decide) opens₁
    rw [chainLeaf, ite_eq_left rfl, same₀] at chain₀
    rw [chainLeaf, ite_eq_left rfl, same₁] at chain₁
    rw [same₀] at base₀
    rw [same₁] at base₁
    have length₀ := opens₀.length
    have length₁ := opens₁.length
    have ⟨leaf₀, leaf₁, batch⟩ : (∀ k < 6, port (T.row r) k = T.memory l (T.addresses r 12 + k)) ∧
        (∀ k < 6, port (T.row r) (6 + k) = T.memory l (T.addresses r 13 + k)) ∧
          port (T.row r) 12 = T.memory l (T.addresses r 14) := reads.leaf
    -- Column `3 k + j` is limb `j` of port `k`.
    have limb (k j : Nat) (hj : j < 3) : T.main r (3 * k + j) = (port (T.row r) k).limb j := by
      rw [show port (T.row r) k = _ from triple_base (T.main r) (3 * k)]
      match j, hj with
      | 0, _ | 1, _ | 2, _ => rfl
    refine ⟨path₀, path₁, ⟨by dsimp only; omega, by dsimp only; omega⟩, ⟨base₀, base₁⟩, chain₀, chain₁,
      reads.folds opens₀ fun k hk => ?_⟩
    have e₀ : T.main r k = baseLeaf (T.memory l) (T.addresses r 12) k := by
      rw [baseLeaf, ← leaf₀ _ (by omega), ← limb _ _ (by omega)]
      exact congrArg _ (by omega)
    have e₁ : T.main r (18 + k) = baseLeaf (T.memory l) (T.addresses r 13) k := by
      rw [baseLeaf, ← leaf₁ _ (by omega), ← limb _ _ (by omega)]
      exact congrArg _ (by omega)
    rw [Chips.foldValues, ite_eq_left rfl, batch, ← e₀, ← e₁]
    rfl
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

/-- The program hash absorbs every chunk of a slice at its position: the chunks of the
commitment, and in `chains` the second row of every fold of the whole program, also of the
child verifiers. Those rows say which permutations each Merkle chain has, so they show that
all chains are disjoint. This is only about the trace. `ProductionSlice.Canonical` and
`ProductionSlice.PinsFixedPublic` have what the slice itself must satisfy. -/
structure Absorbs (T : Trace) (s : ProductionSlice) : Prop where
  constants : ∀ i < s.constants.length,
    T.absorbed (s.constantRow + i) = (s.constants.getD i (0, 0, 0, 0)).chunk
  folds : ∀ r ∈ s.folds, T.absorbed r.index = r.first.chunk ∧
    T.absorbed (r.index + 1) = r.second.chunk
  digits : ∀ r ∈ s.digits, T.absorbed r.index = r.words.chunk
  dots : ∀ r ∈ s.dots, T.absorbed r.index = r.words.chunk
  gates : ∀ r ∈ s.gates, T.absorbed r.index = r.words.chunk
  chains : ∀ r ∈ s.chains, T.absorbed r.index = r.words.chunk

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

/-- The second row of a fold is an odd row of its block. -/
private theorem Requests.position {base : Bool} {r i : Nat} (req : Requests l base r i)
    (valid : l.Valid) : ∃ j, r = l.programStart + 2 * j + 1 ∧
      l.block (l.programStart + 2 * j) = some (if base then 9 else 11) ∧
      if base then j < l.baseFolds else l.baseFolds ≤ j ∧ j < l.baseFolds + l.extFolds := by
  have order := valid.order
  obtain ⟨low, block, -⟩ := req
  have ext : l.extStart = l.programStart + 2 * l.baseFolds := rfl
  have digits : l.digitsStart = l.extStart + 2 * l.extFolds := rfl
  unfold Layout.block at block ⊢
  split at block
  · have := Option.some.inj block
    refine ⟨(r - l.programStart) / 2, ?_⟩
    rw [ite_eq_left (by omega)]
    cases base <;> simp only [Sel.BASE, Bool.false_eq_true, ite_false, ite_true] at this ⊢
    · omega
    · exact ⟨by omega, congrArg some (by omega), by omega⟩
  · split at block
    · have := Option.some.inj block
      refine ⟨(r - l.programStart) / 2, ?_⟩
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      cases base <;> simp only [Sel.EXT, Bool.false_eq_true, ite_false, ite_true] at this ⊢
      · exact ⟨by omega, congrArg some (by omega), by omega, by omega⟩
      · omega
    · repeat' split at block
      all_goals first
        | exact absurd (Option.some.inj block) (by cases base <;> decide)
        | cases block

/-- In a list of disjoint ranges in order, no range starts inside another one. -/
private theorem disjoint_alone : ∀ {ps : List (Nat × Nat)}, (∀ p ∈ ps, p.1 ≤ p.2) →
    (∀ p ∈ ps.zip ps.tail, p.1.2 < p.2.1) → ∀ p ∈ ps, ∀ q ∈ ps, ¬(p.1 < q.1 ∧ q.1 ≤ p.2)
  | [], _, _ => fun _ h => absurd h List.not_mem_nil
  | x :: ps, le, next => by
    have le' : ∀ p ∈ ps, p.1 ≤ p.2 := fun p h => le p (.tail _ h)
    have next' : ∀ p ∈ ps.zip ps.tail, p.1.2 < p.2.1 := by
      cases ps with
      | nil => exact fun _ h => absurd h List.not_mem_nil
      | cons y ps => exact fun p h => next p (.tail _ h)
    -- The first range ends before all later ones.
    have after : ∀ {ps : List (Nat × Nat)} (x : Nat × Nat), (∀ p ∈ ps, p.1 ≤ p.2) →
        (∀ p ∈ (x :: ps).zip ps, p.1.2 < p.2.1) → ∀ q ∈ ps, x.2 < q.1 := by
      intro ps
      induction ps with
      | nil => exact fun _ _ _ _ h => absurd h List.not_mem_nil
      | cons y ps ih =>
        intro x le next q h
        have first : x.2 < y.1 := next (x, y) (.head _)
        rcases List.mem_cons.1 h with rfl | h
        · exact first
        · have := ih y (fun p h => le p (.tail _ h)) (fun p h => next p (.tail _ h)) q h
          have := le y (.head _)
          omega
    have after := after x le' next
    intro p hp q hq
    have := le x (.head _)
    rcases List.mem_cons.1 hp with rfl | mp <;> rcases List.mem_cons.1 hq with rfl | mq
    · omega
    · have := after q mq
      omega
    · have := after p mp
      omega
    · exact disjoint_alone le' next' p mp q mq

/-- The Merkle chains of all folds of a program are the ranges that its slice names. -/
private theorem Accepted.request_span (h : T.Accepted l restarts program words)
    {s : ProductionSlice} (canonical : s.Canonical l) (absorbs : T.Absorbs s) {base : Bool}
    {r i : Nat} (req : Requests l base r i) :
    (T.chainFirst r i, T.chainLast r i) ∈ s.spans l.baseFolds := by
  obtain ⟨j, rfl, block, range⟩ := req.position h.valid
  have reads := h.fold_reads (Nat.le_add_right _ _) block
  have length : s.chains.length = l.baseFolds + l.extFolds := by
    have := congrArg List.length canonical.complete
    rwa [List.length_map, List.length_map, List.length_range] at this
  have lt : j < s.chains.length := by
    cases base
    · exact length ▸ range.2
    · have : j < l.baseFolds := range
      omega
  have index : s.chains[j].index = 2 * j + 1 := by
    have := List.getElem_of_eq canonical.complete (i := j) (by rwa [List.length_map])
    rwa [List.getElem_map, List.getElem_map, List.getElem_range] at this
  have chunk := absorbs.chains _ (List.getElem_mem lt)
  rw [index] at chunk
  have second (k : Fin 16) (hk : k.val < 8) : unpackControl s.chains[j].words.chunk k =
      T.addresses (l.programStart + 2 * j + 1) k := by
    rw [← chunk, ← reads.second k (.inl hk)]
    exact congrArg (fun q => unpackControl (T.absorbed q) k) (by omega)
  have d2 : _ = T.chainFirst (l.programStart + 2 * j + 1) 0 := second 2 (by decide)
  have d3 : _ = T.chainFirst (l.programStart + 2 * j + 1) 1 := second 3 (by decide)
  have d4 : _ = T.chainLast (l.programStart + 2 * j + 1) 0 := second 4 (by decide)
  have d5 : _ = T.chainLast (l.programStart + 2 * j + 1) 1 := second 5 (by decide)
  refine ProductionSlice.mem_merge ?_
  have le := req.2.2
  cases base
  · obtain rfl : i = 0 := Nat.le_zero.1 le
    have range : l.baseFolds ≤ j ∧ j < l.baseFolds + l.extFolds := range
    refine .inr (List.mem_map.2 ⟨s.chains[j], List.mem_drop_iff_getElem.2
      ⟨j - l.baseFolds, by omega, ?_⟩, ?_⟩)
    · congr 1
      omega
    · rw [foldChain, d2, d4]
  · have range : j < l.baseFolds := range
    refine .inl (List.mem_flatMap.2 ⟨s.chains[j], List.mem_take_iff_getElem.2
      ⟨j, by omega, rfl⟩, ?_⟩)
    rw [foldChain, d2, d3, d4, d5]
    match i, le with
    | 0, _ => exact .head _
    | 1, _ => exact .tail _ (.head _)
    | i + 2, le => exact absurd (show i + 2 ≤ 1 from le) (by omega)

/-- In a program with disjoint chains, no chain starts inside another one. This holds for the
folds of the commitment and for those of the child verifiers. -/
theorem Accepted.alone (h : T.Accepted l restarts program words) {s : ProductionSlice}
    (canonical : s.Canonical l) (absorbs : T.Absorbs s) {base : Bool} {r i : Nat}
    (req : Requests l base r i) : T.chainFirst r i ≤ T.chainLast r i ∧ T.Alone l r i := by
  have ⟨le, next⟩ := canonical.disjoint
  have mem := h.request_span canonical absorbs req
  exact ⟨le _ mem, fun _ _ _ other => disjoint_alone le next _ mem _
    (h.request_span canonical absorbs other)⟩

/-- Every Merkle chain of every fold of such a program authenticates its leaf. -/
theorem Accepted.program_chain_sound (h : T.Accepted l restarts program words)
    {s : ProductionSlice} (canonical : s.Canonical l) (absorbs : T.Absorbs s) {base : Bool}
    {r i : Nat} (req : Requests l base r i) : ∃ blocks path, T.Opens l base r i blocks path :=
  have ⟨order, alone⟩ := h.alone canonical absorbs req
  h.chain_sound req order alone

/-- An accepted trace satisfies every row of a slice that its program hash absorbs. The folds
of the slice are compressions with `quaternaryLeaf8`. -/
theorem Accepted.slice_satisfies (h : T.Accepted l restarts program words) {s : ProductionSlice}
    (canonical : s.Canonical l) (pins : s.PinsFixedPublic) (absorbs : T.Absorbs s) :
    s.Satisfies quaternaryLeaf8 Chips.compressionFolding words (T.memory l) := by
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
      have block : l.block (l.programStart + c.index) = some 11 := by
        unfold Layout.block
        rw [ite_eq_right (by omega), ite_eq_left (by omega),
          show (l.programStart + c.index) % 2 = 0 by omega]
        rfl
      have block' := (fold_blocks (base := false) h.valid block).1
      obtain ⟨_, _, opens⟩ := h.extension_fold_row (Nat.le_add_right _ _) block
        (by rw [back, Nat.add_assoc, back, first, second, e])
        (h.alone canonical absorbs ⟨by omega, block', Nat.zero_le _⟩).2
      exact ⟨f, rfl, opens.holds⟩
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
variable {T : Trace} {words : Nat → Fp}

/-- An accepted trace of the machine of `Aggregate::KEY` with its program digest commits to
the statements of both children with the quaternary tree hash, if its program hash absorbs
the chunks of the slice. -/
theorem accepted_commits2 (h : T.Accepted Compiled.Two.machine.layout Compiled.Two.machine.restarts
      (fun i => Fp.ofNat (Compiled.Two.program.getD i 0)) words) (absorbs : T.Absorbs Two.slice) :
    CommitSpec quaternaryLeaf8 (T.memory Compiled.Two.machine.layout) words Two.ports :=
  production_commit2_sound (h.slice_satisfies aggregate_commit_slices_canonical.1.1
    aggregate_commit_slices_pin_cells.1 absorbs)

/-- The same for `Aggregate4::KEY` and four children. -/
theorem accepted_commits4 (h : T.Accepted Compiled.Four.machine.layout
      Compiled.Four.machine.restarts (fun i => Fp.ofNat (Compiled.Four.program.getD i 0)) words)
    (absorbs : T.Absorbs Four.slice) :
    CommitSpec quaternaryLeaf8 (T.memory Compiled.Four.machine.layout) words Four.ports :=
  production_commit4_sound (h.slice_satisfies aggregate_commit_slices_canonical.2.1
    aggregate_commit_slices_pin_cells.2 absorbs)

end

end Rvm
