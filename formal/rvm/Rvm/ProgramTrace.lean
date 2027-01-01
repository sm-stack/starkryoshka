import Rvm.FullProgram
import Rvm.Trace

/-! From an accepted trace to every row of a compiled program.

`Trace.slice_satisfies` is about the rows of the commitment. Here the hypothesis is that the
program hash absorbs every chunk of a `FullProgram` (`Trace.AbsorbsFull`). Then the memory of
an accepted trace satisfies every row of the program (`full_program_sound`): the pinned cells,
all lanes of every digit, equality, dot, seventh power and gate row, and for every fold there
are Merkle paths with which it opens its leaves. The folds also include those that only fill
a block of the layout.

`Accepted.alone` needs the chains of all folds of the program. They are the second rows of
its folds (`FullProgram.chainSlice`). `FullProgram.Covers` is how a slice of the same program
relates to its chunks, so that the theorems about the commitment apply as well. -/
noncomputable section

namespace Rvm

open Reflect

namespace FullProgram

/-- The assignment satisfies every chunk of the program for these public words. -/
structure Realizes (p : FullProgram) (l : Layout) (words : Nat → Fp) (a : Assignment) : Prop where
  /-- The cells `0` to `3` hold `0`, `1`, `u` and `u²`, as in every machine. -/
  fixed : ∀ c ∈ ProductionSlice.FIXED_CELLS, a c.1 = ⟨Fp.ofNat c.2.1, Fp.ofNat c.2.2.1, Fp.ofNat c.2.2.2⟩
  publicCells : ∀ i < 9, a (Bus.PUBLIC_CELL + i) = Ef.ofBase (words i)
  constants : ∀ i < Layout.PORTS * l.constants,
    a (Layout.PORTS + i) = Ef.ofBase (Fp.ofNat (p.constant l i))
  /-- Every base fold opens both of its leaves. -/
  baseFolds : ∀ j < l.baseFolds, ∃ f,
    decodeBaseFoldRow (p.chunkAt (2 * j)).chunk (p.chunkAt (2 * j + 1)).chunk = some f ∧
      ∃ path₀ path₁, f.Opens a path₀ path₁
  extFolds : ∀ j < l.extFolds, ∃ f, decodeFoldRow (p.chunkAt (2 * (l.baseFolds + j))).chunk
    (p.chunkAt (2 * (l.baseFolds + j) + 1)).chunk = some f ∧ ∃ blocks path, f.Opens a blocks path
  digits : ∀ i < l.digits, ∃ d,
    decodeDigitRow (p.chunkAt (l.digitsRow + i)).chunk = some d ∧ d.Holds a
  equality : ∀ i < l.equality, (decodeEqualityRow (p.chunkAt (l.equalityRow + i)).chunk).Holds a
  dots : ∀ i < l.dots, ∀ d ∈ decodeDotRow (p.chunkAt (l.dotsRow + i)).chunk, d.Holds a
  sboxes : ∀ i < l.sboxes, ∀ s ∈ decodeSboxRow (p.chunkAt (l.sboxesRow + i)).chunk, s.Holds a
  gates : ∀ i < l.gates, ∀ g ∈ decodeGateRow (p.chunkAt (l.gatesRow + i)).chunk, g.Holds a

/-! ## The chains of all folds -/

/-- The chunks of all constants, and the second row of every fold. The commitment of
`Compiled/Production` has the same two lists. -/
def chainSlice (p : FullProgram) (l : Layout) : ProductionSlice where
  program := p.program
  fixed := p.fixed
  publicCells := p.publicCells
  constantRow := l.programRows
  constants := (List.range (Layout.CHUNK * l.constants)).map fun i => p.chunkAt (l.constantsRow + i)
  folds := []
  digits := []
  dots := []
  gates := []
  chains := (List.range (l.baseFolds + l.extFolds)).map fun j => ⟨2 * j + 1, p.chunkAt (2 * j + 1)⟩

private theorem chain_spans (p : FullProgram) (l : Layout) :
    (p.chainSlice l).spans l.baseFolds = p.spans l := by
  unfold ProductionSlice.spans chainSlice spans
  dsimp only
  rw [← List.map_take, List.take_range, Nat.min_eq_left (Nat.le_add_right _ _),
    List.range_eq_range' (n := l.baseFolds + l.extFolds), ← List.map_drop, List.drop_range',
    List.flatMap_map, List.map_map, List.range'_eq_map_range, List.map_map]
  have size : l.baseFolds + l.extFolds - l.baseFolds = l.extFolds := Nat.add_sub_cancel_left _ _
  rw [size]
  refine congrArg _ (List.map_congr_left fun j _ => ?_)
  show foldChain (p.chunkAt (2 * (0 + l.baseFolds * 1 + j) + 1)).chunk = p.extChain l j
  rw [Nat.zero_add, Nat.mul_one]
  rfl

private theorem rows_le (l : Layout) : 2 * (l.baseFolds + l.extFolds) ≤ l.constantsRow ∧
    l.constantsRow + Layout.CHUNK * l.constants = l.chunks := by
  refine ⟨?_, rfl⟩
  unfold Layout.constantsRow Layout.gatesRow Layout.sboxesRow Layout.dotsRow Layout.equalityRow
    Layout.digitsRow
  omega

/-- `chainSlice` is canonical, so `Trace.Accepted.alone` applies to it. -/
theorem Canonical.chain_slice {p : FullProgram} {l : Layout} (c : p.Canonical l) :
    (p.chainSlice l).Canonical l := by
  have ⟨folds, top⟩ := rows_le l
  have pair {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x :=
    fun _ h => absurd h List.not_mem_nil
  have chain {r : RowChunk} (m : r ∈ (p.chainSlice l).chains) :
      ∃ i < l.constantsRow, r.words = p.chunkAt i := by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 m
    have := List.mem_range.1 hj
    exact ⟨2 * j + 1, by omega, rfl⟩
  constructor
  · intro w m
    rw [List.mem_append, List.mem_append] at m
    rcases m with (m | m) | m
    · obtain ⟨x, mx, mw⟩ := List.mem_flatMap.1 m
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 mx
      have := List.mem_range.1 hi
      exact c.words _ (by omega) w mw
    · exact absurd m List.not_mem_nil
    · obtain ⟨r, mr, mw⟩ := List.mem_flatMap.1 m
      obtain ⟨i, hi, e⟩ := chain mr
      exact c.words i (by omega) w (e ▸ mw)
  · exact pair
  · intro r m
    obtain ⟨i, hi, e⟩ := chain m
    exact e ▸ c.entries i hi
  · exact ⟨List.not_mem_nil, List.not_mem_nil⟩
  · exact pair
  · exact pair
  · exact pair
  · exact pair
  · exact ⟨pair, pair, pair, pair⟩
  · exact ⟨rfl, by rw [chainSlice, List.length_map, List.length_range]⟩
  · rw [chainSlice, List.map_map]
    rfl
  · exact pair
  · rw [chain_spans]
    exact c.region
  · rw [chain_spans]
    exact c.disjoint

/-! ## Slices of the program -/

/-- Every chunk of the slice is the chunk of the program at its position. -/
structure Covers (p : FullProgram) (l : Layout) (s : ProductionSlice) : Prop where
  constants : s.constantRow = l.constantsRow ∧ s.constants.length = Layout.CHUNK * l.constants ∧
    ∀ i < s.constants.length, p.chunkAt (s.constantRow + i) = s.constants.getD i (0, 0, 0, 0)
  folds : ∀ r ∈ s.folds, r.index + 1 < l.chunks ∧ p.chunkAt r.index = r.first ∧
    p.chunkAt (r.index + 1) = r.second
  rows : ∀ r ∈ s.digits ++ s.dots ++ s.gates ++ s.chains,
    r.index < l.chunks ∧ p.chunkAt r.index = r.words

private def packedEq (x y : Packed) : Bool :=
  Nat.beq x.1 y.1 && Nat.beq x.2.1 y.2.1 && Nat.beq x.2.2.1 y.2.2.1 && Nat.beq x.2.2.2 y.2.2.2

private theorem packed_eq {x y : Packed} (h : packedEq x y = true) : x = y := by
  simp only [packedEq, Bool.and_eq_true] at h
  exact Prod.ext (Nat.eq_of_beq_eq_true h.1.1.1) (Prod.ext (Nat.eq_of_beq_eq_true h.1.1.2)
    (Prod.ext (Nat.eq_of_beq_eq_true h.1.2) (Nat.eq_of_beq_eq_true h.2)))

/-- The chunks from position `i` on are the ones of the list. -/
private def sameFrom (p : FullProgram) : List Packed → Nat → Bool
  | [], _ => true
  | x :: xs, i => packedEq (p.chunkAt i) x && force (i + 1) (sameFrom p xs)

private theorem same_from {p : FullProgram} : ∀ {xs : List Packed} {s : Nat},
    sameFrom p xs s = true → ∀ i < xs.length, p.chunkAt (s + i) = xs.getD i (0, 0, 0, 0)
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | x :: xs, s, all, i, h => by
    rw [sameFrom, force_eq, Bool.and_eq_true] at all
    cases i with
    | zero => exact packed_eq all.1
    | succ i =>
      have := same_from all.2 i (Nat.lt_of_succ_lt_succ h)
      rwa [Nat.add_assoc, Nat.add_comm 1 i] at this

/-- The Boolean form of `Covers`. -/
def coversCheck (p : FullProgram) (l : Layout) (s : ProductionSlice) : Bool :=
  Nat.beq s.constantRow l.constantsRow && Nat.beq s.constants.length (Layout.CHUNK * l.constants) &&
    sameFrom p s.constants s.constantRow &&
    s.folds.all (fun r => Nat.blt (r.index + 1) l.chunks && packedEq (p.chunkAt r.index) r.first &&
      packedEq (p.chunkAt (r.index + 1)) r.second) &&
    (s.digits ++ s.dots ++ s.gates ++ s.chains).all fun r =>
      Nat.blt r.index l.chunks && packedEq (p.chunkAt r.index) r.words

theorem covers_check_sound {p : FullProgram} {l : Layout} {s : ProductionSlice}
    (h : p.coversCheck l s = true) : p.Covers l s := by
  simp only [coversCheck, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨start, size⟩, constants⟩, folds⟩, rows⟩ := h
  exact ⟨⟨Nat.eq_of_beq_eq_true start, Nat.eq_of_beq_eq_true size, same_from constants⟩,
    fun r m => ⟨Nat.le_of_ble_eq_true (folds r m).1.1, packed_eq (folds r m).1.2,
      packed_eq (folds r m).2⟩,
    fun r m => ⟨Nat.le_of_ble_eq_true (rows r m).1, packed_eq (rows r m).2⟩⟩

/-- A program covers the slice of all its chains. -/
theorem covers_chain_slice (p : FullProgram) (l : Layout) : p.Covers l (p.chainSlice l) := by
  have ⟨folds, top⟩ := rows_le l
  have size : (p.chainSlice l).constants.length = Layout.CHUNK * l.constants := by
    rw [chainSlice, List.length_map, List.length_range]
  have start : (p.chainSlice l).constantRow = l.constantsRow := l.chunk_rows.2.2.2.2.2.2.2
  refine ⟨⟨start, size, fun i hi => ?_⟩, fun _ h => absurd h List.not_mem_nil, fun r m => ?_⟩
  · rw [size] at hi
    rw [start, chainSlice, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    rfl
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (show r ∈ (p.chainSlice l).chains from m)
    have := List.mem_range.1 hj
    exact ⟨show 2 * j + 1 < _ by omega, rfl⟩

end FullProgram

namespace Trace
variable {l : Layout} {restarts : List Nat} {T : Trace} {p : FullProgram} {key words : Nat → Fp}

/-- The program hash absorbs the chunks of the program, every one at its position. By
`Accepted.program_digest` the claimed digest is the sponge hash of what it absorbs, so for
the digest of the program this follows from the collision resistance of the sponge, which is
no theorem. -/
def AbsorbsFull (T : Trace) (l : Layout) (p : FullProgram) : Prop :=
  ∀ i < 3 * l.hash, T.absorbed i = (p.chunkAt i).chunk

/-- Then it absorbs every slice of the program. -/
theorem AbsorbsFull.slice {s : ProductionSlice} (absorbs : T.AbsorbsFull l p) (valid : l.Valid)
    (covers : p.Covers l s) : T.Absorbs s := by
  have row {r : RowChunk} (m : r ∈ s.digits ++ s.dots ++ s.gates ++ s.chains) :
      T.absorbed r.index = r.words.chunk := by
    have ⟨lt, same⟩ := covers.rows r m
    rw [absorbs _ (valid.chunks_eq ▸ lt), same]
  have all := valid.chunks_eq
  have ⟨start, size, constants⟩ := covers.constants
  constructor
  · intro i hi
    rw [← constants i hi]
    refine absorbs _ ?_
    unfold Layout.chunks at all
    omega
  · intro r m
    have ⟨lt, first, second⟩ := covers.folds r m
    exact ⟨by rw [absorbs _ (by omega), first], by rw [absorbs _ (by omega), second]⟩
  · exact fun r m => row (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ m)))
  · exact fun r m => row (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ m)))
  · exact fun r m => row (List.mem_append_left _ (List.mem_append_right _ m))
  · exact fun r m => row (List.mem_append_right _ m)

/-- In a canonical program that the trace absorbs, no Merkle chain starts inside another one. -/
theorem Accepted.full_alone (h : T.Accepted l restarts key words) (absorbs : T.AbsorbsFull l p)
    (canonical : p.Canonical l) {base : Bool} {r i : Nat} (req : Requests l base r i) :
    T.chainFirst r i ≤ T.chainLast r i ∧ T.Alone l r i :=
  h.alone canonical.chain_slice (absorbs.slice h.valid (p.covers_chain_slice l)) req

/-- A row of a block, by its position in the block. In a lemma of its own, because `omega` is fast
only if it has few facts. -/
private theorem at_row {start a b n i lo hi top : Nat} (first : lo = start + a) (last : hi = start + b)
    (size : b = a + n) (fits : b ≤ top) (h : i < n) :
    lo ≤ start + (a + i) ∧ start + (a + i) < hi ∧ a + i < top := by omega

/-- The memory of an accepted trace satisfies every row of a canonical program whose chunks
its program hash absorbs. -/
theorem full_program_sound (h : T.Accepted l restarts key words) (absorbs : T.AbsorbsFull l p)
    (canonical : p.Canonical l) : p.Realizes l words (T.memory l) := by
  have order := h.valid.order
  have ⟨ext, digits, equality, dots, sboxes, gates, memory, rows⟩ := l.chunk_rows
  have all := h.valid.chunks_eq
  have ⟨fits₁, fits₂, fits₃, fits₄, fits₅⟩ : l.equalityRow ≤ 3 * l.hash ∧ l.dotsRow ≤ 3 * l.hash ∧
      l.sboxesRow ≤ 3 * l.hash ∧ l.gatesRow ≤ 3 * l.hash ∧ l.constantsRow ≤ 3 * l.hash := by
    rw [← all]
    clear order rows memory gates sboxes dots equality digits ext
    unfold Layout.chunks Layout.constantsRow Layout.gatesRow Layout.sboxesRow Layout.dotsRow
    omega
  have back (i : Nat) : l.programStart + i - l.programStart = i := Nat.add_sub_cancel_left _ _
  have fold := canonical.chain_slice
  have pinned := h.slice_satisfies fold ⟨canonical.pins.1, canonical.pins.2⟩
    (absorbs.slice h.valid (p.covers_chain_slice l))
  have alone {base : Bool} {r i : Nat} (req : Requests l base r i) := h.full_alone absorbs canonical req
  simp only [Layout.chunks, Layout.CHUNK] at all
  have step₁ : l.digitsRow = 2 * (l.baseFolds + l.extFolds) := rfl
  have inside : l.digitsRow ≤ l.equalityRow := Nat.le_add_right _ _
  constructor
  · exact fun c m => pinned.fixed c (show c ∈ p.fixed from canonical.pins.1 ▸ m)
  · exact fun i hi => h.public_cells hi
  · intro i hi
    simp only [Layout.PORTS] at hi ⊢
    rw [h.constant_word hi, rows, absorbs _ (by omega), Packed.chunk_word]
    rfl
  · intro j hj
    obtain ⟨f, e⟩ := canonical.baseFolds j hj
    have at₀ : l.block (l.programStart + 2 * j) = some 9 :=
      (Layout.block_iff h.valid _).1.2 (by omega)
    have at₁ : l.block (l.programStart + 2 * j + 1) = some 10 :=
      (Layout.block_iff h.valid _).2.1.2 (by omega)
    obtain ⟨path₀, path₁, opens⟩ := h.base_fold_row (f := f) (Nat.le_add_right _ _) at₀
      (by rw [back, Nat.add_assoc, back, absorbs _ (by omega), absorbs _ (by omega), e])
      fun i hi => (alone (base := true) ⟨by omega, at₁, hi⟩).2
    exact ⟨f, e, path₀, path₁, opens⟩
  · intro j hj
    obtain ⟨f, e⟩ := canonical.extFolds j hj
    have at₀ : l.block (l.programStart + 2 * (l.baseFolds + j)) = some 11 :=
      (Layout.block_iff h.valid _).2.2.1.2 (by omega)
    have at₁ : l.block (l.programStart + 2 * (l.baseFolds + j) + 1) = some 12 :=
      (Layout.block_iff h.valid _).2.2.2.1.2 (by omega)
    obtain ⟨blocks, path, opens⟩ := h.extension_fold_row (f := f) (Nat.le_add_right _ _) at₀
      (by rw [back, Nat.add_assoc, back, absorbs _ (by omega), absorbs _ (by omega), e])
      (alone (base := false) ⟨by omega, at₁, Nat.zero_le _⟩).2
    exact ⟨f, e, blocks, path, opens⟩
  · intro i hi
    obtain ⟨d, e⟩ := canonical.digits i hi
    have ⟨low, high, lt⟩ := at_row digits equality rfl fits₁ hi
    refine ⟨d, e, h.digit_row low high ?_⟩
    rw [back, absorbs _ lt, e]
  · intro i hi
    have ⟨low, high, lt⟩ := at_row equality dots rfl fits₂ hi
    have := h.equality_row low high
    rwa [back, absorbs _ lt] at this
  · intro i hi d m
    have ⟨low, high, lt⟩ := at_row dots sboxes rfl fits₃ hi
    refine h.dot_row low high d ?_
    rwa [back, absorbs _ lt]
  · intro i hi s m
    have ⟨low, high, lt⟩ := at_row sboxes gates rfl fits₄ hi
    refine (h.sbox_row low high).1 s ?_
    rwa [back, absorbs _ lt]
  · intro i hi g m
    have ⟨low, high, lt⟩ := at_row gates memory rfl fits₅ hi
    refine h.gate_row low high g ?_
    rwa [back, absorbs _ lt]

/-- The rows of the commitment, from the hypothesis about the whole program. With the slices
of `Compiled/Production` this gives the hypotheses of `production_commit2_sound` and
`production_commit4_sound`. -/
theorem Accepted.covered_slice_satisfies (h : T.Accepted l restarts key words)
    (absorbs : T.AbsorbsFull l p) {s : ProductionSlice} (covers : p.Covers l s)
    (canonical : s.Canonical l) (pins : s.PinsFixedPublic) :
    s.Satisfies quaternaryLeaf8 Chips.compressionFolding words (T.memory l) :=
  h.slice_satisfies canonical pins (absorbs.slice h.valid covers)

end Trace

end Rvm
