import Rvm.Production
import Rvm.Reflect.Table

/-! All chunks of a compiled program.

`Compiled/Production` has the chunks of the commitment only. A `FullProgram` has every chunk
that the program hash absorbs, in a table with pages: the two rows of each fold, the digit,
equality, dot, seventh power and gate rows, and the constants. Chunk `i` is the program row
`programStart + i` of the machine, and the constants follow the last row.

`Canonical` is what the kernel checks about the exported data, and `Realizes` what an
assignment satisfies if it satisfies every row. `canonicalCheck` is a Boolean form of
`Canonical` that the kernel evaluates on numerals. It walks the table once. -/
noncomputable section

namespace Rvm

open Reflect

namespace Layout

/-! ## Positions of the chunks -/

/-- Position of the first digit row among the chunks. The folds come before it. -/
def digitsRow (l : Layout) : Nat := 2 * (l.baseFolds + l.extFolds)
def equalityRow (l : Layout) : Nat := l.digitsRow + l.digits
def dotsRow (l : Layout) : Nat := l.equalityRow + l.equality
def sboxesRow (l : Layout) : Nat := l.dotsRow + l.dots
def gatesRow (l : Layout) : Nat := l.sboxesRow + l.sboxes
def constantsRow (l : Layout) : Nat := l.gatesRow + l.gates
/-- The number of chunks. -/
def chunks (l : Layout) : Nat := l.constantsRow + CHUNK * l.constants

/-- The positions are those of the machine rows from `programStart` on. -/
theorem chunk_rows (l : Layout) : l.extStart = l.programStart + 2 * l.baseFolds ∧
    l.digitsStart = l.programStart + l.digitsRow ∧
    l.equalityStart = l.programStart + l.equalityRow ∧ l.dotsStart = l.programStart + l.dotsRow ∧
    l.sboxesStart = l.programStart + l.sboxesRow ∧ l.gatesStart = l.programStart + l.gatesRow ∧
    l.memoryStart = l.programStart + l.constantsRow ∧ l.programRows = l.constantsRow := by
  refine ⟨rfl, ?_⟩
  simp only [programRows, memoryStart, gatesStart, sboxesStart, dotsStart, equalityStart,
    digitsStart, extStart, constantsRow, gatesRow, sboxesRow, dotsRow, equalityRow, digitsRow]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The program hash absorbs as many chunks as there are. -/
theorem Valid.chunks_eq {l : Layout} (h : l.Valid) : l.chunks = 3 * l.hash := by
  have := h.2.2.2.2.2.2.2.2.2
  have := l.chunk_rows
  unfold chunks
  simp only [CHUNKS_PER_PERM] at *
  omega

end Layout

/-- Every chunk of a program, with its digest and its pinned cells.

The field `program` is metadata of the exporter. Neither `canonicalCheck` nor
`Trace.AbsorbsFull` reads it, so nothing here says that it is the digest of the chunks. What a
trace claims as its digest is the sponge hash of the chunks that it absorbs
(`Trace.Accepted.program_digest`). -/
structure FullProgram where
  /-- The claimed digest of the program. No theorem connects it to `chunks`. -/
  program : List Nat
  /-- Cells that every program fixes, with their three lanes. -/
  fixed : List (Nat × Nat × Nat × Nat)
  /-- Cells of the nine public words. -/
  publicCells : List Nat
  /-- The chunks in the order of `Finished::chunks`. -/
  chunks : Table

/-! ## Rows of a chunk, on numerals

Those of a digit row are in `Rvm.Pack`. -/

private theorem blt_iff {m n : Nat} : Nat.blt m n = true ↔ m < n :=
  ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

private theorem of_bif {α : Type} {c : Bool} {u v : α}
    (h : (bif c then some u else none) = some v) : c = true ∧ u = v := by
  cases c
  · cases h
  · exact ⟨rfl, Option.some.inj h⟩

/-- An extension fold, if the entries that it does not use are zero. -/
def foldFields (x y : Packed) : Option FoldRow :=
  bif Nat.blt x.1 65536 && Nat.beq x.2.1 0 && Nat.beq x.2.2.1 0 && Nat.beq x.2.2.2 0 &&
      Nat.beq y.2.2.2 0 && Nat.beq (entry16 y.2.1 1) 0 && Nat.beq (entry16 y.2.1 3) 0 &&
      Nat.beq (entry16 y.2.2.1 1) 0 && Nat.beq (entry16 y.2.2.1 3) 0 &&
      Nat.beq (entry16 y.2.2.1 2) (entry16 x.1 0) &&
      Nat.ble (entry16 y.2.1 2) (entry16 y.2.2.1 0) then
    some ⟨entry16 x.1 0, entry16 y.2.1 0, entry16 y.1 0, entry16 y.1 1, entry16 y.1 2,
      entry16 y.1 3, entry16 y.2.2.1 0 + 1 - entry16 y.2.1 2⟩
  else none

theorem fold_fields_sound {x y : Packed} {f : FoldRow} (h : foldFields x y = some f) :
    decodeFoldRow x.chunk y.chunk = some f := by
  obtain ⟨x₀, x₁, x₂, x₃⟩ := x
  obtain ⟨y₀, y₁, y₂, y₃⟩ := y
  have ⟨t, e⟩ := of_bif h
  simp only [Bool.and_eq_true] at t
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨small, a⟩, b⟩, c⟩, d⟩, y₁₁⟩, y₁₃⟩, y₂₁⟩, y₂₃⟩, same⟩, le⟩ := t
  obtain rfl := Nat.eq_of_beq_eq_true a
  obtain rfl := Nat.eq_of_beq_eq_true b
  obtain rfl := Nat.eq_of_beq_eq_true c
  obtain rfl := Nat.eq_of_beq_eq_true d
  have small : x₀ < 65536 := blt_iff.1 small
  have high (k : Nat) (hk : 65536 ≤ 2 ^ (16 * k)) : limb16 (Fp.ofNat x₀) k = 0 := by
    show x₀ % 18446744069414584321 / 2 ^ (16 * k) % 65536 = 0
    rw [Nat.div_eq_of_lt (by omega)]
  rw [← e]
  refine ite_eq_left ⟨?_, ?_, Nat.eq_of_beq_eq_true same, Nat.le_of_ble_eq_true le⟩
  · let z := limb16 (Fp.ofNat 0)
    show [z 0, z 1, z 2, z 3, z 0, z 1, z 2, z 3, z 0, z 1, z 2, z 3, limb16 (Fp.ofNat x₀) 1,
      limb16 (Fp.ofNat x₀) 2, limb16 (Fp.ofNat x₀) 3] = _
    rw [high 1 (by decide), high 2 (by decide), high 3 (by decide)]
    decide
  · let z := limb16 (Fp.ofNat 0)
    show [entry16 y₁ 1, entry16 y₁ 3, entry16 y₂ 1, entry16 y₂ 3, z 0, z 1, z 2, z 3] = _
    rw [Nat.eq_of_beq_eq_true y₁₁, Nat.eq_of_beq_eq_true y₁₃, Nat.eq_of_beq_eq_true y₂₁,
      Nat.eq_of_beq_eq_true y₂₃]
    decide

/-- A base fold, if both rows name the same leaves. -/
def baseFoldFields (x y : Packed) : Option BaseFoldRow :=
  bif Nat.beq (entry16 y.2.2.1 2) (entry16 x.1 0) && Nat.beq (entry16 y.2.2.1 3) (entry16 x.1 1) &&
      Nat.ble (entry16 y.2.1 2) (entry16 y.2.2.1 0) &&
      Nat.ble (entry16 y.2.1 3) (entry16 y.2.2.1 1) then
    some ⟨entry16 x.1 0, entry16 x.1 1, entry16 x.1 2, entry16 y.2.1 0, entry16 y.2.1 1,
      entry16 y.1 0, entry16 y.1 1, entry16 y.1 2, entry16 y.1 3,
      entry16 y.2.2.1 0 + 1 - entry16 y.2.1 2, entry16 y.2.2.1 1 + 1 - entry16 y.2.1 3⟩
  else none

theorem base_fold_fields_sound {x y : Packed} {f : BaseFoldRow} (h : baseFoldFields x y = some f) :
    decodeBaseFoldRow x.chunk y.chunk = some f := by
  have ⟨t, e⟩ := of_bif h
  simp only [Bool.and_eq_true] at t
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := t
  rw [← e]
  exact ite_eq_left ⟨Nat.eq_of_beq_eq_true a, Nat.eq_of_beq_eq_true b,
    Nat.le_of_ble_eq_true c, Nat.le_of_ble_eq_true d⟩

/-- Word `i` of a chunk. -/
def Packed.word (w : Packed) (i : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) w.1 (fun i _ => Nat.rec (motive := fun _ => Nat) w.2.1
    (fun i _ => Nat.rec (motive := fun _ => Nat) w.2.2.1 (fun _ _ => w.2.2.2) i) i) i

theorem Packed.chunk_word (w : Packed) : ∀ {i : Nat} (h : i < 4), w.chunk ⟨i, h⟩ = Fp.ofNat (w.word i)
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

/-- Gate `k` of a gate row. -/
def gateLane (w : Packed) (k : Nat) : Gate :=
  force (w.word (Nat.mod (Nat.succ k) 4)) fun x => ⟨entry16 x 0, entry16 x 1, entry16 x 2, entry16 x 3⟩

/-- Sum `k` of a dot row. -/
def dotLane (w : Packed) (k : Nat) : Dot :=
  force (w.word (Nat.succ (Nat.mul 2 k))) fun x =>
    force (w.word (Nat.mod (Nat.add (Nat.mul 2 k) 2) 4)) fun y =>
    ⟨entry16 x 0, entry16 x 1, entry16 x 2, entry16 x 3, entry16 y 0, entry16 y 1, entry16 y 2,
      entry16 y 3⟩

/-- Lane `k` of a seventh power row. -/
def sboxLane (w : Packed) (k : Nat) : Sbox :=
  ⟨entry16 w.2.1 k, entry16 w.2.2.1 k, entry16 w.2.2.2 k⟩

def equalityLane (w : Packed) : EqualityRow :=
  ⟨entry16 w.1 0, entry16 w.1 1, entry16 w.1 2, entry16 w.1 3⟩

theorem gate_lane_mem (w : Packed) (k : Nat) (hk : k < 4) :
    gateLane w k ∈ decodeGateRow w.chunk := by
  rw [gateLane, force_eq]
  match k, hk with
  | 0, _ => exact .head _
  | 1, _ => exact .tail _ (.head _)
  | 2, _ => exact .tail _ (.tail _ (.head _))
  | 3, _ => exact .tail _ (.tail _ (.tail _ (.head _)))

theorem dot_lane_mem (w : Packed) (k : Nat) (hk : k < 2) : dotLane w k ∈ decodeDotRow w.chunk := by
  rw [dotLane, force_eq, force_eq]
  match k, hk with
  | 0, _ => exact .head _
  | 1, _ => exact .tail _ (.head _)

theorem sbox_lane_mem (w : Packed) : ∀ k < 4, sboxLane w k ∈ decodeSboxRow w.chunk
  | 0, _ => .head _
  | 1, _ => .tail _ (.head _)
  | 2, _ => .tail _ (.tail _ (.head _))
  | 3, _ => .tail _ (.tail _ (.tail _ (.head _)))

theorem equality_lane_eq (w : Packed) : equalityLane w = decodeEqualityRow w.chunk := rfl

/-! ## Merging -/

namespace ProductionSlice

/-- A merge has the ranges of both lists, each as often as they have it. -/
theorem merge_perm : ∀ xs ys : List (Nat × Nat), (merge xs ys).Perm (xs ++ ys)
  | [], ys => .refl ys
  | x :: xs, ys => by
    rw [merge]
    refine List.perm_middle.trans (.cons x ?_)
    refine ((merge_perm xs _).append_left _).trans ?_
    rw [← List.append_assoc]
    refine (List.perm_append_comm.append_right _).trans ?_
    rw [List.append_assoc, List.takeWhile_append_dropWhile]
    exact .refl _

end ProductionSlice

/-! ## The program -/

namespace FullProgram

/-- Chunk `i`, in the numerals of the export. -/
def chunkAt (p : FullProgram) (i : Nat) : Packed := p.chunks.get i

/-- Word `j` of chunk `i`, for `j < 4`. The kernel reads no other word for it. -/
def wordAt (p : FullProgram) (i j : Nat) : Nat := p.chunks.word i j

theorem wordAt_eq (p : FullProgram) (i : Nat) : ∀ {j : Nat}, j < 4 → p.wordAt i j = (p.chunkAt i).word j
  | 0, _ => (p.chunks.word_eq i).1
  | 1, _ => (p.chunks.word_eq i).2.1
  | 2, _ => (p.chunks.word_eq i).2.2.1
  | 3, _ => (p.chunks.word_eq i).2.2.2

/-- Constant `i`, which is word `i % 4` of its chunk. -/
def constant (p : FullProgram) (l : Layout) (i : Nat) : Nat :=
  (p.chunkAt (Nat.add l.constantsRow (Nat.div i 4))).word (Nat.mod i 4)

/-- The Merkle chains of base fold `j`: first and last permutation of both. -/
def baseChains (p : FullProgram) (j : Nat) : List (Nat × Nat) :=
  let d := unpackControl (p.chunkAt (2 * j + 1)).chunk
  [(d 2, d 4), (d 3, d 5)]

/-- The Merkle chain of extension fold `j`. -/
def extChain (p : FullProgram) (l : Layout) (j : Nat) : Nat × Nat :=
  foldChain (p.chunkAt (2 * (l.baseFolds + j) + 1)).chunk

/-- The chains of all folds in the order of the rows, also of folds that only fill a block. -/
def chains (p : FullProgram) (l : Layout) : List (Nat × Nat) :=
  (List.range l.baseFolds).flatMap p.baseChains ++ (List.range l.extFolds).map (p.extChain l)

/-- The same chains in the order of their permutations, if each kind of fold has this order. -/
def spans (p : FullProgram) (l : Layout) : List (Nat × Nat) :=
  ProductionSlice.merge ((List.range l.baseFolds).flatMap p.baseChains)
    ((List.range l.extFolds).map (p.extChain l))

/-- The exported chunks are canonical, they fill the layout, and every one has a meaning. -/
structure Canonical (p : FullProgram) (l : Layout) : Prop where
  /-- The program pins the cells that every machine pins. -/
  pins : p.fixed = ProductionSlice.FIXED_CELLS ∧
    p.publicCells = (List.range 9).map (Bus.PUBLIC_CELL + ·)
  /-- The table has the chunks of the layout and no others. -/
  size : p.chunks.fits l.chunks = true
  /-- All words are below the modulus, also those of the constants. -/
  words : ∀ i < l.chunks, ∀ w ∈ (p.chunkAt i).words, w < P
  /-- All control entries are below `2^15`, so `pack_injective` applies. -/
  entries : ∀ i < l.constantsRow, ValidControl (unpackControl (p.chunkAt i).chunk)
  /-- Every fold and digit row has a meaning. A row of another kind always has one. -/
  baseFolds : ∀ j < l.baseFolds,
    ∃ f, decodeBaseFoldRow (p.chunkAt (2 * j)).chunk (p.chunkAt (2 * j + 1)).chunk = some f
  extFolds : ∀ j < l.extFolds, ∃ f, decodeFoldRow (p.chunkAt (2 * (l.baseFolds + j))).chunk
    (p.chunkAt (2 * (l.baseFolds + j) + 1)).chunk = some f
  digits : ∀ i < l.digits, ∃ d, decodeDigitRow (p.chunkAt (l.digitsRow + i)).chunk = some d
  /-- All chains are ranges of chain permutations. -/
  region : ∀ c ∈ p.spans l, 1 + l.hash + l.transcript ≤ c.1 ∧ c.2 < l.permutations
  /-- They are disjoint. `chains_disjoint` says this about the folds in any order. -/
  disjoint : (∀ c ∈ p.spans l, c.1 ≤ c.2) ∧
    ∀ c ∈ (p.spans l).zip (p.spans l).tail, c.1.2 < c.2.1

private theorem sorted_pairwise : ∀ {ps : List (Nat × Nat)}, (∀ p ∈ ps, p.1 ≤ p.2) →
    (∀ p ∈ ps.zip ps.tail, p.1.2 < p.2.1) → ps.Pairwise fun x y => x.2 < y.1
  | [], _, _ => .nil
  | [x], _, _ => List.pairwise_singleton _ x
  | x :: y :: ps, le, next => by
    have rest := sorted_pairwise (ps := y :: ps) (fun p h => le p (.tail _ h))
      fun p h => next p (.tail _ h)
    have first : x.2 < y.1 := next (x, y) (.head _)
    refine .cons (fun z m => ?_) rest
    rcases List.mem_cons.1 m with rfl | m
    · exact first
    · have := List.rel_of_pairwise_cons rest m
      have := le y (.tail _ (.head _))
      omega

/-- No two chains of a canonical program share a permutation, whichever folds they belong
to. -/
theorem Canonical.chains_disjoint {p : FullProgram} {l : Layout} (c : p.Canonical l) :
    (p.chains l).Pairwise fun x y => x.2 < y.1 ∨ y.2 < x.1 :=
  (ProductionSlice.merge_perm _ _).pairwise
    ((sorted_pairwise c.disjoint.1 c.disjoint.2).imp .inl) Or.symm

/-! ## The Boolean check -/

/-- What the kernel checks about chunk `i` alone. -/
def rowCheck (l : Layout) (i : Nat) (w : Packed) : Bool :=
  bif Nat.blt i l.constantsRow then
    controlCheck w && (!(Nat.ble l.digitsRow i && Nat.blt i l.equalityRow) || (digitFields w).isSome)
  else wordsCheck w

/-- Bit 15 of each of the lowest `m` fields of 16 bits. -/
def topBits (m : Nat) : Nat := Nat.div (Nat.mul 32768 (Nat.sub (Nat.pow 65536 m) 1)) 65535

/-- `rowCheck` of all chunks. The entries of a page are below `2^15` if the page has no bit of one
mask, so a page without digit rows and constants takes the kernel a single step. -/
def rowsCheck (l : Layout) : Table → Nat → Bool
  | .page size bits, s =>
    bif Nat.ble (s + size) l.constantsRow &&
        (Nat.ble (s + size) l.digitsRow || Nat.ble l.equalityRow s) then
      Nat.beq (Nat.land bits (topBits (Nat.mul 16 size))) 0
    else allBelow (fun i => force (s + i) fun k => rowCheck l k (Table.entry bits i)) size
  | .node left low high, s => rowsCheck l low s && force (s + left) (rowsCheck l high)

/-- Both rows of every fold have a meaning. -/
def foldsCheck (p : FullProgram) (l : Layout) : Bool :=
  allBelow (fun j => (baseFoldFields (p.chunkAt (2 * j)) (p.chunkAt (2 * j + 1))).isSome)
      l.baseFolds &&
    allBelow (fun j => (foldFields (p.chunkAt (2 * (l.baseFolds + j)))
      (p.chunkAt (2 * (l.baseFolds + j) + 1))).isSome) l.extFolds

/-- `baseChains` of `n` folds from `j` on, in numerals. -/
def baseSpans (p : FullProgram) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n + 1, j =>
    let w := p.chunkAt (2 * j + 1)
    force (entry16 w.2.1 2) fun a => force (entry16 w.2.2.1 0) fun b =>
      force (entry16 w.2.1 3) fun c => force (entry16 w.2.2.1 1) fun d =>
        (a, b) :: (c, d) :: force (j + 1) (baseSpans p n)

/-- The chain of the folds in the rows `2 j` and `2 j + 1`, for `n` folds. -/
def extSpans (p : FullProgram) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n + 1, j =>
    let w := p.chunkAt (2 * j + 1)
    force (entry16 w.2.1 2) fun a => force (entry16 w.2.2.1 0) fun b =>
      (a, b) :: force (j + 1) (extSpans p n)

/-- Ranges in order, from `low` on and below `high`. -/
def ordered (high : Nat) : List (Nat × Nat) → Nat → Bool
  | [], _ => true
  | c :: cs, low => Nat.ble low c.1 && Nat.ble c.1 c.2 && Nat.blt c.2 high &&
      force (c.2 + 1) (ordered high cs)

/-- The chains of all folds are disjoint ranges of the chain permutations. -/
def chainsCheck (p : FullProgram) (l : Layout) : Bool :=
  force (1 + l.hash + l.transcript) (ordered l.permutations
    (ProductionSlice.merge (p.baseSpans l.baseFolds 0) (p.extSpans l.extFolds l.baseFolds)))

/-- The pinned cells are those of every machine. -/
def pinsCheck (p : FullProgram) : Bool :=
  decide (p.fixed = ProductionSlice.FIXED_CELLS) &&
    decide (p.publicCells = (List.range 9).map (Bus.PUBLIC_CELL + ·))

/-- All of `Canonical`. -/
def canonicalCheck (p : FullProgram) (l : Layout) : Bool :=
  p.pinsCheck && p.chunks.fits l.chunks && rowsCheck l p.chunks 0 && p.foldsCheck l &&
    p.chainsCheck l

private theorem base_spans (p : FullProgram) : ∀ n j,
    p.baseSpans n j = (List.range' j n).flatMap p.baseChains
  | 0, _ => rfl
  | n + 1, j => by
    rw [baseSpans]
    simp only [force_eq]
    rw [base_spans p n, List.range'_succ, List.flatMap_cons]
    rfl

private theorem ext_spans (p : FullProgram) : ∀ n j, p.extSpans n j =
    (List.range' j n).map fun j => foldChain (p.chunkAt (2 * j + 1)).chunk
  | 0, _ => rfl
  | n + 1, j => by
    rw [extSpans]
    simp only [force_eq]
    rw [ext_spans p n, List.range'_succ, List.map_cons]
    rfl

private theorem spans_eq (p : FullProgram) (l : Layout) : ProductionSlice.merge
    (p.baseSpans l.baseFolds 0) (p.extSpans l.extFolds l.baseFolds) = p.spans l := by
  rw [base_spans, ext_spans, spans, ← List.range_eq_range', List.range'_eq_map_range, List.map_map]
  rfl

private theorem ordered_sound {high : Nat} : ∀ {cs : List (Nat × Nat)} {low : Nat},
    ordered high cs low = true → (∀ c ∈ cs, low ≤ c.1 ∧ c.1 ≤ c.2 ∧ c.2 < high) ∧
      ∀ c ∈ cs.zip cs.tail, c.1.2 < c.2.1
  | [], _, _ => ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  | c :: cs, low, h => by
    simp only [ordered, force_eq, Bool.and_eq_true, blt_iff, Nat.ble_eq] at h
    obtain ⟨⟨⟨first, le⟩, top⟩, rest⟩ := h
    have ⟨all, next⟩ := ordered_sound rest
    refine ⟨fun x m => ?_, fun x m => ?_⟩
    · rcases List.mem_cons.1 m with rfl | m
      · exact ⟨first, le, top⟩
      · have ⟨after, rest⟩ := all x m
        exact ⟨Nat.le_trans first (Nat.le_trans le (Nat.le_of_succ_le after)), rest⟩
    · cases cs with
      | nil => exact absurd m List.not_mem_nil
      | cons d cs =>
        rcases List.mem_cons.1 m with rfl | m
        · exact (all d (.head _)).1
        · exact next x m

private theorem top_bits (m : Nat) : topBits (m + 1) = 65536 * topBits m + 32768 ∧
    topBits m * 65535 = 32768 * (65536 ^ m - 1) := by
  have pos (m : Nat) : 0 < 65536 ^ m := Nat.pow_pos (by decide)
  have exact' : ∀ m, topBits m * 65535 = 32768 * (65536 ^ m - 1) := by
    intro m
    induction m with
    | zero => decide +kernel
    | succ m ih =>
      show 32768 * (65536 ^ (m + 1) - 1) / 65535 * 65535 = _
      have := pos m
      rw [Nat.pow_succ]
      generalize topBits m = t at ih
      generalize 65536 ^ m = x at *
      rw [show 32768 * (x * 65536 - 1) = (32768 * x + t) * 65535 by omega,
        Nat.mul_div_cancel _ (by decide)]
  refine ⟨?_, exact' m⟩
  have a := exact' m
  have b := exact' (m + 1)
  have := pos m
  rw [Nat.pow_succ] at b
  generalize topBits m = t, topBits (m + 1) = t' at *
  generalize 65536 ^ m = x at *
  omega

private theorem top_bit : ∀ {m j : Nat}, j < m → (topBits m).testBit (16 * j + 15) = true
  | m + 1, j, h => by
    rw [(top_bits m).1, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    cases j with
    | zero => omega
    | succ j =>
      have ih := top_bit (Nat.lt_of_succ_lt_succ h)
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at ih
      rw [show 16 * (j + 1) + 15 = 16 + (16 * j + 15) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul,
        show (65536 * topBits m + 32768) / 2 ^ 16 = topBits m by omega]
      exact ih

/-- A word passes its check if bit 15 of each entry is zero. -/
private theorem word_clear {w : Nat} (lt : w < 2 ^ 64) (clear : ∀ j < 4, w.testBit (16 * j + 15) = false) :
    wordCheck w = true := by
  have top := clear 3 (by decide)
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at top
  have zero : Nat.land w 9223512776490647552 = 0 := Nat.eq_of_testBit_eq fun b => ?_
  · rw [wordCheck, zero, Bool.and_eq_true, blt_iff]
    exact ⟨by omega, rfl⟩
  show (w &&& 9223512776490647552).testBit b = _
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases low : b < 64
  · have mask : ∀ b < 64, Nat.testBit 9223512776490647552 b = true → b / 16 < 4 ∧ b = 16 * (b / 16) + 15 := by
      decide
    cases set : Nat.testBit 9223512776490647552 b
    · rw [Bool.and_false]
    · have ⟨small, e⟩ := mask b low set
      rw [e, clear _ small, Bool.false_and]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide)
      (Nat.le_of_not_lt low))), Bool.false_and]

private theorem page_clear {size bits : Nat} (h : Nat.beq (Nat.land bits (topBits (Nat.mul 16 size))) 0 = true)
    {i : Nat} (hi : i < size) : controlCheck (Table.entry bits i) = true := by
  have clear (j : Nat) (hj : j < 16 * size) : bits.testBit (16 * j + 15) = false := by
    have := congrArg (Nat.testBit · (16 * j + 15)) (show bits &&& topBits (16 * size) = 0 from
      Nat.eq_of_beq_eq_true h)
    simpa only [Nat.testBit_and, top_bit hj, Bool.and_true, Nat.zero_testBit] using this
  have field (k j : Nat) (hk : k < 4) (hj : j < 4) :
      (Table.cut bits i).testBit (64 * k + (16 * j + 15)) = false := by
    show (bits >>> (256 * i) % 2 ^ 256).testBit _ = false
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      show 256 * i + (64 * k + (16 * j + 15)) = 16 * (16 * i + 4 * k + j) + 15 by omega,
      clear _ (by omega), Bool.and_false]
  have word (k : Nat) (hk : k < 4) : wordCheck (Table.cut bits i >>> (64 * k) % 2 ^ 64) = true :=
    word_clear (Nat.mod_lt _ (by decide)) fun j hj => by
      rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, field k j hk hj, Bool.and_false]
  have top : Table.cut bits i >>> 192 < 2 ^ 64 := by
    have : Table.cut bits i < 2 ^ 256 := Nat.mod_lt _ (by decide)
    rw [Nat.shiftRight_eq_div_pow]
    omega
  have last := word 3 (by decide)
  rw [Nat.mod_eq_of_lt top] at last
  rw [Table.entry, force_eq, controlCheck, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨word 0 (by decide), word 1 (by decide), word 2 (by decide), last⟩

private theorem rows_check {l : Layout} : ∀ {t : Table} {s : Nat}, rowsCheck l t s = true →
    t.all (rowCheck l) s = true
  | .page size bits, s, h => by
    rw [rowsCheck] at h
    rw [Table.all]
    cases fast : (Nat.ble (s + size) l.constantsRow &&
      (Nat.ble (s + size) l.digitsRow || Nat.ble l.equalityRow s)) with
    | false => rwa [fast] at h
    | true =>
      rw [fast, Bool.cond_true] at h
      rw [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq, Nat.ble_eq] at fast
      refine allBelow_of fun i hi => ?_
      rw [force_eq, rowCheck, blt_iff.2 (by omega), Bool.cond_true, page_clear h hi, Bool.true_and]
      cases first : Nat.ble l.digitsRow (s + i) with
      | false => rfl
      | true =>
        have := Nat.le_of_ble_eq_true first
        have last : Nat.blt (s + i) l.equalityRow = false :=
          Bool.eq_false_iff.2 fun c => by have := blt_iff.1 c; omega
        rw [last]
        rfl
  | .node left low high, s, h => by
    rw [rowsCheck, force_eq, Bool.and_eq_true] at h
    exact Table.all_node (rows_check h.1) (rows_check h.2)

/-- The check, in the parts that a large program proves one by one. -/
theorem canonical_of_checks {p : FullProgram} {l : Layout} (pins : p.pinsCheck = true)
    (size : p.chunks.fits l.chunks = true) (rows : p.chunks.all (rowCheck l) 0 = true)
    (folds : p.foldsCheck l = true) (chains : p.chainsCheck l = true) : p.Canonical l := by
  have row (i : Nat) (hi : i < l.chunks) : rowCheck l i (p.chunkAt i) = true := by
    have := Table.all_get size rows i hi
    rwa [Nat.zero_add] at this
  have le : l.constantsRow ≤ l.chunks := Nat.le_add_right _ _
  have program (i : Nat) (hi : i < l.constantsRow) : controlCheck (p.chunkAt i) = true ∧
      (!(Nat.ble l.digitsRow i && Nat.blt i l.equalityRow) ||
        (digitFields (p.chunkAt i)).isSome) = true := by
    have := row i (Nat.lt_of_lt_of_le hi le)
    rw [rowCheck, blt_iff.2 hi, Bool.cond_true, Bool.and_eq_true] at this
    exact this
  have ⟨base, ext⟩ := Bool.and_eq_true _ _ ▸ folds
  rw [chainsCheck, force_eq, spans_eq] at chains
  have ⟨range, next⟩ := ordered_sound chains
  have ⟨fixed, publicCells⟩ := Bool.and_eq_true _ _ ▸ pins
  constructor
  · exact ⟨of_decide_eq_true fixed, of_decide_eq_true publicCells⟩
  · exact size
  · intro i hi
    by_cases low : i < l.constantsRow
    · exact (control_check_sound (program i low).1).1
    · have := row i hi
      rw [rowCheck, Bool.eq_false_iff.2 fun c => low (blt_iff.1 c), Bool.cond_false] at this
      exact words_check_sound this
  · exact fun i hi => (control_check_sound (program i hi).1).2
  · intro j hj
    obtain ⟨f, e⟩ := Option.isSome_iff_exists.1 (allBelow_sound base j hj)
    exact ⟨f, base_fold_fields_sound e⟩
  · intro j hj
    obtain ⟨f, e⟩ := Option.isSome_iff_exists.1 (allBelow_sound ext j hj)
    exact ⟨f, fold_fields_sound e⟩
  · intro i hi
    have top : l.digitsRow + i < l.equalityRow := Nat.add_lt_add_left hi _
    have := (program (l.digitsRow + i) (by
      unfold Layout.constantsRow Layout.gatesRow Layout.sboxesRow Layout.dotsRow
      omega)).2
    rw [blt_iff.2 top, Nat.ble_eq_true_of_le (Nat.le_add_right _ _), Bool.and_self, Bool.not_true,
      Bool.false_or] at this
    obtain ⟨d, e⟩ := Option.isSome_iff_exists.1 this
    exact ⟨d, digit_fields_sound e⟩
  · exact fun c m => ⟨(range c m).1, (range c m).2.2⟩
  · exact ⟨fun c m => (range c m).2.1, next⟩

theorem canonical_check_sound {p : FullProgram} {l : Layout} (h : p.canonicalCheck l = true) :
    p.Canonical l := by
  simp only [canonicalCheck, Bool.and_eq_true] at h
  exact canonical_of_checks h.1.1.1.1 h.1.1.1.2 (rows_check h.1.1.2) h.1.2 h.2

end FullProgram

end Rvm
