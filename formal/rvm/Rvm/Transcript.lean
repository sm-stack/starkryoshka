import Rvm.Trace

/-! The transcript of an accepted trace.

`Circuit::absorb` appends blocks of four cells to a tape, and `Circuit::draw` reads
challenges from a second tape. The permutations after the program hash join the two:
permutation `hash + 1 + b` absorbs block `b` of the first tape, and the third row of the
permutation before it writes block `b` of the second. So a challenge drawn after block `b`
is in block `b + 1`. Block zero of the second tape has lanes of the program hash, which
no challenge uses, and the output of the last permutation is nowhere on the tape.

`Accepted.transcript_tape` is the result: the cells are those of an overwrite sponge that
starts again at every restart. `transcriptInput_segment` says that the part from one
restart to the next is a transcript of its own. -/
namespace Rvm

open Lean.Grind (Semiring)
open Poseidon2 (State permute)

/-- The input of the permutation that absorbs block `b` of a tape: four cells in the rate,
and in the capacity the state of an empty transcript or what the last permutation left. -/
def transcriptInput (tape : Nat → Ef) (restarts : List Nat) : Nat → State
  | 0 => fun i => if i.val < 12 then Ef.ofBase ((tape (i / 3)).limb (i % 3)) else emptyCapacity (i - 12)
  | b + 1 => fun i =>
    if i.val < 12 then Ef.ofBase ((tape (4 * (b + 1) + i / 3)).limb (i % 3))
    else if restarts.contains (b + 1) then emptyCapacity (i - 12)
    else permute (transcriptInput tape restarts b) i

/-- Challenge `j` of a state: three lanes of its rate. -/
def challenge (s : State) (j : Nat) : Ef := triple (Poseidon2.get s) (3 * j)

/-- From a restart to the next one the tape is a transcript of its own. -/
theorem transcriptInput_segment (tape : Nat → Ef) {restarts : List Nat} {s : Nat}
    (start : s = 0 ∨ s ∈ restarts) : ∀ {k : Nat}, (∀ b, s < b → b ≤ s + k → b ∉ restarts) →
      transcriptInput tape restarts (s + k) = transcriptInput (fun c => tape (4 * s + c)) [] k
  | 0, _ => by
    funext i
    cases s with
    | zero =>
      unfold transcriptInput
      rw [Nat.mul_zero, Nat.zero_add]
    | succ s =>
      have mem : s + 1 ∈ restarts := start.resolve_left (Nat.succ_ne_zero s)
      rw [Nat.add_zero]
      unfold transcriptInput
      rw [ite_eq_left (List.contains_iff_mem.2 mem)]
  | k + 1, free => by
    funext i
    have ih := transcriptInput_segment tape start (k := k) fun b low high => free b low (by omega)
    rw [show s + (k + 1) = s + k + 1 from rfl]
    unfold transcriptInput
    rw [ih, ite_eq_right fun c => free _ (by omega) (by omega) (List.contains_iff_mem.1 c),
      ite_eq_right fun c => List.not_mem_nil (List.contains_iff_mem.1 c),
      show 4 * (s + k + 1) + i.val / 3 = 4 * s + (4 * (k + 1) + i.val / 3) by omega]

private theorem tape_kinds : ∀ K ∈ Bus.kinds, Bus.ofKind K 4 = 1 → K = [4] := by decide +kernel

namespace Trace
variable {l : Layout} {restarts : List Nat} {T : Trace} {program words : Nat → Fp}

private theorem tape_row (valid : l.Valid) (restarts : List Nat) {b : Nat} (hb : b < l.transcript) :
    Bus.IsKind (markedAtRow l restarts (turn l b)) [4] := by
  obtain ⟨K, hK, kind⟩ := Bus.row_kind valid restarts (turn l b)
  exact tape_kinds K hK ((kind 4 (by decide)).symm.trans (transcript_row_selectors valid hb).1) ▸ kind

private theorem tape_block {b : Nat} (restarts : List Nat) (c : Nat) :
    Bus.tapeBlock l (markedAtRow l restarts (turn l b)) + (c : Ef) = ((c + 4 * b : Nat) : Ef) := by
  rw [Bus.tapeBlock, index_eq (by unfold turn; omega), show turn l b / 3 = l.hash + b by
    unfold turn; omega, Ef.natCast_add, Ef.natCast_add, Ef.natCast_mul, Ef.natCast_mul,
    show ((4 : Nat) : Ef) = 4 from rfl]
  grobner

/-- Block `b` of the second tape has the rate of the permutation before block `b` of the
first tape. For `b = 0` that is the last permutation of the program hash. -/
theorem Accepted.tape_outputs (h : T.Accepted l restarts program words) {b j : Nat}
    (hb : b < l.transcript) (hj : j < 4) :
    T.memory l (l.tapeOut + 4 * b + j) = challenge (permute (T.input (l.hash + b))) j := by
  have order := h.valid.order
  have kind := tape_row h.valid restarts hb
  have wired : Bus.wired (markedAtRow l restarts (turn l b)) = 0 := kind.program.2
  have fold : Bus.fold (markedAtRow l restarts (turn l b)) = 0 := (kind.closed 0).2.2
  have small : l.tapeOut + 4 * b + j < P := by
    have cells := h.valid.2.2.2.2.2.2
    have heap : l.heap = l.tapeOut + 4 * l.transcript := rfl
    simp only [Layout.MAX_CELLS] at cells
    have := P_val
    omega
  have value := (h.port_read (r := turn l b) (k := 12 + j) (a := Fp.ofNat (l.tapeOut + 4 * b + j))
    (by unfold turn; omega) (by omega) (kind 18 (by decide)) (kind 5 (by decide))
    ((kind.closed _).1.trans (by
      match j, hj with
      | 0, _ | 1, _ | 2, _ | 3, _ => decide))
    (by
      simp only [Bus.portAddress, wired, fold, Sel.EQUALITY, Sel.BASE, Sel.EXT, Sel.DIGITS,
        Sel.MEMORY, Sel.TRANSCRIPT, Sel.GATE, Sel.DOT, Nat.reduceAdd, kind 9 (by decide),
        kind 10 (by decide), kind 11 (by decide), kind 13 (by decide), kind 14 (by decide),
        kind 15 (by decide), kind 17 (by decide), kind 18 (by decide),
        show markedAtRow l restarts (turn l b) 4 = 1 from kind 4 (by decide),
        show ¬12 + j < 12 by omega, Nat.add_sub_cancel_left, tape_block]
      simp only [Bus.ofKind, List.contains_cons, List.contains_nil, Nat.reduceBEq, Bool.or_false,
        Bool.false_eq_true, ite_false, Semiring.zero_mul, Ef.zero_add, Semiring.add_zero,
        Semiring.one_mul]
      rw [← Ef.natCast_add]
      rfl)).2
  rw [Fp.val_ofNat_lt small] at value
  rw [← value]
  have out := (h.permutation (p := l.hash + b) (by omega)).output.1
  have lane (i : Nat) (hi : i < 16) : T.row (turn l b) (36 + i) =
      Poseidon2.get (permute (T.input (l.hash + b))) i :=
    (congrFun out ⟨i, hi⟩).trans (Poseidon2.get_val _ ⟨i, hi⟩).symm
  rw [port, challenge, triple, triple, show 3 * (12 + j) = 36 + 3 * j by omega,
    show 36 + 3 * j + 1 = 36 + (3 * j + 1) from rfl, show 36 + 3 * j + 2 = 36 + (3 * j + 2) from rfl,
    lane _ (by omega), lane _ (by omega), lane _ (by omega)]

/-- The permutation after the third row `turn l b` absorbs block `b` of the tape. -/
private theorem Accepted.tape_rate (h : T.Accepted l restarts program words) {b : Nat}
    (hb : b < l.transcript) {i : Nat} (hi : i < 12) :
    T.row (3 * (l.hash + 1 + b)) i =
      Ef.ofBase ((T.memory l (l.tapeIn + 4 * b + i / 3)).limb (i % 3)) := by
  have order := h.valid.order
  have kind := tape_row h.valid restarts hb
  have tape : markedAtRow l restarts (turn l b) 4 = 1 := kind 4 (by decide)
  have chain : markedAtRow l restarts (turn l b) 5 = 0 := kind 5 (by decide)
  have base : markedAtRow l restarts (turn l b) (9 + 1) = 0 := kind 10 (by decide)
  have next : T.next l (turn l b) = T.row (3 * (l.hash + 1 + b)) :=
    (next_eq (by unfold turn; omega)).trans (congrArg T.row (by unfold turn; omega))
  have hj : i / 3 < 4 := by omega
  have same : (T.term l restarts (turn l b) (16 + i / 3)).num =
      (Bus.rateTerm l (markedAtRow l restarts (turn l b)) (T.row (turn l b))
        (T.next l (turn l b)) (i / 3)).num ∧ ∀ k,
      (T.term l restarts (turn l b) (16 + i / 3)).entry k =
        (Bus.rateTerm l (markedAtRow l restarts (turn l b)) (T.row (turn l b))
          (T.next l (turn l b)) (i / 3)).entry k := by
    match i / 3, hj with
    | 0, _ | 1, _ | 2, _ =>
      simp only [Trace.term, Bus.term, Nat.reduceLT, ite_false, Nat.reduceAdd, Bus.otherTerm, Sel.BASE,
        base]
      exact ⟨by grobner, fun k => by grobner⟩
    | 3, _ => exact ⟨rfl, fun _ => rfl⟩
  have term : (T.term l restarts (turn l b) (16 + i / 3)).num = 1 ∧ ∀ k,
      (T.term l restarts (turn l b) (16 + i / 3)).entry k = Bus.tuple [1,
        ((l.tapeIn + 4 * b : Nat) : Ef) + ((i / 3 : Nat) : Ef),
        T.row (3 * (l.hash + 1 + b)) (3 * (i / 3)), T.row (3 * (l.hash + 1 + b)) (3 * (i / 3) + 1),
        T.row (3 * (l.hash + 1 + b)) (3 * (i / 3) + 2)] k := by
    refine ⟨same.1.trans ?_, fun k => (same.2 k).trans ?_⟩
    · show markedAtRow l restarts (turn l b) 4 + markedAtRow l restarts (turn l b) 5 -
        markedAtRow l restarts (turn l b) 5 * _ = 1
      rw [tape, chain]
      grobner
    · simp only [Bus.rateTerm, Sel.TRANSCRIPT, Sel.TO_CHAIN, tape, chain, next, tape_block,
        Ef.zero_add, Semiring.zero_mul, Semiring.one_mul, Semiring.add_zero]
  obtain ⟨c, lt, position, value⟩ := h.memory_bus_coherent
    (mem_terms.2 (.inr ⟨turn l b, by unfold turn; omega, 16 + i / 3, by unfold Bus.TERMS; omega, rfl⟩))
    term.1 (term.2 0)
  rw [term.2, term.2, term.2] at value
  have : l.tapeIn + 4 * b + i / 3 = c := by
    have cells := h.valid.2.2.2.2.2.2
    have heap : l.heap = l.tapeIn + 4 * l.transcript + 4 * l.transcript := rfl
    simp only [Layout.PORTS, Layout.MAX_CELLS] at cells
    have := P_val
    exact (Ef.natCast_inj (by omega) (by omega)).1
      ((Ef.natCast_add _ _).trans ((term.2 1).symm.trans position))
  subst this
  have := limb_row value (i % 3) (Nat.mod_lt _ (by decide))
  rwa [show 3 * (i / 3) + i % 3 = i by omega] at this

/-- The capacity of a block: empty at the start and at every restart, else carried on. -/
private theorem Accepted.tape_capacity (h : T.Accepted l restarts program words) {b i : Nat}
    (hb : b < l.transcript) (hi : i < 4) : T.row (3 * (l.hash + 1 + b)) (12 + i) =
      if b = 0 ∨ b ∈ restarts then emptyCapacity i else T.row (turn l b) (48 + i) := by
  have order := h.valid.order
  have ⟨s4, s3, s7, s5⟩ := transcript_row_selectors (restarts := restarts) h.valid hb
  have s8 : markedAtRow l restarts (turn l b) 8 = if b = 0 ∨ b ∈ restarts then 1 else 0 := by
    unfold markedAtRow
    by_cases m : b ∈ restarts
    · rw [ite_eq_left ⟨rfl, List.mem_map.2 ⟨b, m, rfl⟩⟩, ite_eq_left (.inr m)]
    · rw [ite_eq_right (by
        rintro ⟨-, e⟩
        obtain ⟨c, mem, e⟩ := List.mem_map.1 e
        have : c = b := by
          unfold turn at e
          omega
        exact m (this ▸ mem)), Layout.selectorsAtRow, ite_eq_right (by decide)]
      refine (flag_congr ?_).trans rfl
      show ((_ ∧ _) ∧ _) ↔ _
      unfold turn
      constructor
      · intro h
        exact .inl (by omega)
      · intro h
        have := h.resolve_right m
        omega
  have e := h.chips (turn l b) (by unfold turn; omega) (52 + i) (by unfold Chips.COUNT; omega)
  rw [chip_permutation h.valid (by unfold turn; omega), flag_false (by unfold turn; omega),
    flag_false (by unfold turn; omega), flag_true (by unfold turn; omega), Poseidon2.thirdEquation,
    piece_off _ (by omega), piece_off _ (by omega), piece_off _ (by omega), piece_off _ (by omega),
    piece_at _ hi, piece_off _ (by omega), next_eq (by unfold turn; omega),
    show turn l b + 1 = 3 * (l.hash + 1 + b) by unfold turn; omega] at e
  simp only [Sel.TRANSCRIPT, Sel.HASH, Sel.HASH_FIRST, Sel.TO_CHAIN] at s3 s4 s5 s7
  simp only [Chips.capacityEquation, Chips.thirdRow, Sel.TO_CHAIN, Sel.HASH, Sel.TRANSCRIPT,
    Sel.HASH_FIRST, Sel.HASH_LAST, s3, s4, s5, s7, s8, ← Nat.add_assoc, Nat.reduceAdd] at e
  by_cases fresh : b = 0 ∨ b ∈ restarts
  · rw [ite_eq_left fresh] at e ⊢
    unfold emptyCapacity
    split at e <;> rename_i c
    · rw [ite_eq_left c]
      grobner
    · rw [ite_eq_right c]
      grobner
  · rw [ite_eq_right fresh] at e ⊢
    split at e <;> grobner

/-- The transcript of an accepted trace. The permutation of block `b` has the input of an
overwrite sponge over the tape, which starts again at each restart. The next block of the
second tape, if there is one, has its output: four challenges, which depend on nothing
but the cells that were absorbed since the last restart (`transcriptInput_segment`). -/
theorem Accepted.transcript_tape (h : T.Accepted l restarts program words) :
    ∀ {b : Nat}, b < l.transcript →
      T.input (l.hash + 1 + b) = transcriptInput (fun c => T.memory l (l.tapeIn + c)) restarts b ∧
      (b + 1 < l.transcript → ∀ j < 4, T.memory l (l.tapeOut + 4 * (b + 1) + j) =
        challenge (permute (transcriptInput (fun c => T.memory l (l.tapeIn + c)) restarts b)) j) := by
  have order := h.valid.order
  have input : ∀ {b : Nat}, b < l.transcript →
      T.input (l.hash + 1 + b) = transcriptInput (fun c => T.memory l (l.tapeIn + c)) restarts b := by
    intro b
    induction b with
    | zero =>
      intro hb
      funext i
      unfold transcriptInput
      by_cases low : i.val < 12
      · rw [ite_eq_left low]
        have := h.tape_rate hb low
        rw [Nat.mul_zero, Nat.add_zero] at this
        exact (congrArg (T.row _) (Nat.zero_add _)).trans this
      · rw [ite_eq_right low]
        have := h.tape_capacity (i := i - 12) hb (by omega)
        rw [ite_eq_left (.inl rfl), show 12 + (i.val - 12) = 0 + i by omega] at this
        exact this
    | succ b ih =>
      intro hb
      funext i
      unfold transcriptInput
      by_cases low : i.val < 12
      · rw [ite_eq_left low]
        have := h.tape_rate hb low
        rw [Nat.add_assoc l.tapeIn] at this
        exact (congrArg (T.row _) (Nat.zero_add _)).trans this
      · rw [ite_eq_right low, ← ih (by omega)]
        have := h.tape_capacity (i := i - 12) hb (by omega)
        rw [show 12 + (i.val - 12) = 0 + i by omega, show 48 + (i.val - 12) = 36 + i by omega] at this
        refine Eq.trans this ?_
        have out := congrFun (h.permutation (p := l.hash + 1 + b) (by omega)).output.1 i
        rw [show 3 * (l.hash + 1 + b) + 2 = turn l (b + 1) by unfold turn; omega] at out
        by_cases fresh : b + 1 ∈ restarts
        · rw [ite_eq_left (.inr fresh), ite_eq_left (List.contains_iff_mem.2 fresh)]
        · rw [ite_eq_right (by
            rintro (e | e)
            · exact absurd e (Nat.succ_ne_zero b)
            · exact fresh e), ite_eq_right fun c => fresh (List.contains_iff_mem.1 c)]
          exact out
  intro b hb
  refine ⟨input hb, fun more j hj => ?_⟩
  rw [h.tape_outputs more hj, show l.hash + (b + 1) = l.hash + 1 + b by omega, input hb]

end Trace

end Rvm
