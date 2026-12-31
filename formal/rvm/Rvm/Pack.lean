import Rvm.Circuit

/-! Packed program chunks.

A program row has sixteen control entries. `pack` in `core/rvm/src/circuit.rs`
writes them as four field words of four 16-bit entries each, and the program
digest hashes these words. This module inverts the packing and reads the rows of
`Rvm.Circuit` from the words. It is constructive. -/
namespace Rvm

/-- Sixteen control entries of a program row, columns `48..64`. -/
abbrev Control := Fin 16 → Nat

/-- `CHUNK` words, the packed form of one row. -/
abbrev Chunk := Fin 4 → Fp

/-! ## Packing -/

/-- `word` of `pack`: `c₀ + 2^16 c₁ + 2^32 c₂ + 2^48 c₃`, by Horner's rule in the field. -/
def packWord (c₀ c₁ c₂ c₃ : Nat) : Fp :=
  ((((0 * Fp.ofNat (2 ^ 16) + Fp.ofNat c₃) * Fp.ofNat (2 ^ 16) + Fp.ofNat c₂) *
    Fp.ofNat (2 ^ 16)) + Fp.ofNat c₁) * Fp.ofNat (2 ^ 16) + Fp.ofNat c₀

/-- `pack`: `[word 12, word 0, word 4, word 8]`. -/
def packControl (c : Control) : Chunk
  | 0 => packWord (c 12) (c 13) (c 14) (c 15)
  | 1 => packWord (c 0) (c 1) (c 2) (c 3)
  | 2 => packWord (c 4) (c 5) (c 6) (c 7)
  | 3 => packWord (c 8) (c 9) (c 10) (c 11)

/-- Entry `i` of a packed word. -/
def limb16 (w : Fp) (i : Nat) : Nat := w.val / 2 ^ (16 * i) % 2 ^ 16

/-- The control entries of a chunk. -/
def unpackControl (w : Chunk) : Control := fun i =>
  limb16 (w ⟨(i.val / 4 + 1) % 4, Nat.mod_lt _ (by decide)⟩) (i.val % 4)

/-- `MAX_CELLS`: every address, permutation number and flag is below it. -/
def ValidControl (c : Control) : Prop := ∀ i : Fin 16, c i < 2 ^ 15

instance (c : Control) : Decidable (ValidControl c) :=
  Nat.decidableForallFin fun i => c i < 2 ^ 15

/-- The word is the image of this integer. -/
private theorem pack_word_eq (c₀ c₁ c₂ c₃ : Nat) :
    packWord c₀ c₁ c₂ c₃ = Fp.ofNat (c₀ + 2 ^ 16 * c₁ + 2 ^ 32 * c₂ + 2 ^ 48 * c₃) := by
  unfold packWord
  rw [← Fp.ofNat_zero]
  simp only [← Fp.ofNat_mul, ← Fp.ofNat_add]
  congr 1
  omega

/-- No packed word wraps around the modulus. The top entry needs 15 bits and the
others may use all 16. -/
theorem pack_word_lt_P {c₀ c₁ c₂ c₃ : Nat} (h₀ : c₀ < 2 ^ 16) (h₁ : c₁ < 2 ^ 16)
    (h₂ : c₂ < 2 ^ 16) (h₃ : c₃ < 2 ^ 15) :
    c₀ + 2 ^ 16 * c₁ + 2 ^ 32 * c₂ + 2 ^ 48 * c₃ < 2 ^ 63 ∧ 2 ^ 63 < P ∧
      (packWord c₀ c₁ c₂ c₃).val = c₀ + 2 ^ 16 * c₁ + 2 ^ 32 * c₂ + 2 ^ 48 * c₃ := by
  have := P_val
  have lt : c₀ + 2 ^ 16 * c₁ + 2 ^ 32 * c₂ + 2 ^ 48 * c₃ < 2 ^ 63 := by omega
  exact ⟨lt, by decide, by rw [pack_word_eq, Fp.val_ofNat_lt (by omega)]⟩

/-- One word determines its entries, whatever the other words of the row are. -/
theorem limbs_pack {c₀ c₁ c₂ c₃ : Nat} (h₀ : c₀ < 2 ^ 15) (h₁ : c₁ < 2 ^ 15)
    (h₂ : c₂ < 2 ^ 15) (h₃ : c₃ < 2 ^ 15) :
    limb16 (packWord c₀ c₁ c₂ c₃) 0 = c₀ ∧ limb16 (packWord c₀ c₁ c₂ c₃) 1 = c₁ ∧
      limb16 (packWord c₀ c₁ c₂ c₃) 2 = c₂ ∧ limb16 (packWord c₀ c₁ c₂ c₃) 3 = c₃ := by
  have value := (pack_word_lt_P (c₀ := c₀) (c₁ := c₁) (c₂ := c₂) (by omega) (by omega) (by omega)
    h₃).2.2
  unfold limb16
  rw [value]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- Unpacking recovers every valid control row. -/
theorem unpack_pack {c : Control} (h : ValidControl c) : unpackControl (packControl c) = c := by
  have word (k : Fin 4) (i : Fin 4) :
      limb16 (packControl c k) i = c ⟨4 * ((k.val + 3) % 4) + i.val, by omega⟩ := by
    have w := fun (a b d e : Fin 16) => limbs_pack (h a) (h b) (h d) (h e)
    match k, i with
    | 0, 0 => exact (w 12 13 14 15).1
    | 0, 1 => exact (w 12 13 14 15).2.1
    | 0, 2 => exact (w 12 13 14 15).2.2.1
    | 0, 3 => exact (w 12 13 14 15).2.2.2
    | 1, 0 => exact (w 0 1 2 3).1
    | 1, 1 => exact (w 0 1 2 3).2.1
    | 1, 2 => exact (w 0 1 2 3).2.2.1
    | 1, 3 => exact (w 0 1 2 3).2.2.2
    | 2, 0 => exact (w 4 5 6 7).1
    | 2, 1 => exact (w 4 5 6 7).2.1
    | 2, 2 => exact (w 4 5 6 7).2.2.1
    | 2, 3 => exact (w 4 5 6 7).2.2.2
    | 3, 0 => exact (w 8 9 10 11).1
    | 3, 1 => exact (w 8 9 10 11).2.1
    | 3, 2 => exact (w 8 9 10 11).2.2.1
    | 3, 3 => exact (w 8 9 10 11).2.2.2
  funext i
  refine (word ⟨(i.val / 4 + 1) % 4, Nat.mod_lt _ (by decide)⟩
    ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩).trans (congrArg c (Fin.ext ?_))
  show 4 * (((i.val / 4 + 1) % 4 + 3) % 4) + i.val % 4 = i.val
  omega

/-- Distinct valid control rows have distinct chunks. -/
theorem pack_injective {c d : Control} (hc : ValidControl c) (hd : ValidControl d)
    (h : packControl c = packControl d) : c = d := by
  rw [← unpack_pack hc, h, unpack_pack hd]

/-- Packing recovers every chunk, valid or not, so unpacking loses nothing. -/
theorem pack_unpack (w : Chunk) : packControl (unpackControl w) = w := by
  have word (x : Fp) : packWord (limb16 x 0) (limb16 x 1) (limb16 x 2) (limb16 x 3) = x := by
    rw [pack_word_eq]
    refine Eq.trans (congrArg Fp.ofNat ?_) (Fp.ofNat_val x)
    have := x.val_lt
    have := P_val
    unfold limb16
    omega
  funext i
  match i with
  | 0 => exact word (w 0)
  | 1 => exact word (w 1)
  | 2 => exact word (w 2)
  | 3 => exact word (w 3)

/-! ## Exported chunks -/

/-- Four words of a program, as canonical integers. -/
abbrev Packed := Nat × Nat × Nat × Nat

def Packed.chunk (p : Packed) : Chunk
  | 0 => Fp.ofNat p.1
  | 1 => Fp.ofNat p.2.1
  | 2 => Fp.ofNat p.2.2.1
  | 3 => Fp.ofNat p.2.2.2

def Packed.words (p : Packed) : List Nat := [p.1, p.2.1, p.2.2.1, p.2.2.2]

/-- One row of a program and its position in `Finished::chunks`. -/
structure RowChunk where
  index : Nat
  words : Packed
deriving DecidableEq

/-- The two rows of a fold, at `index` and `index + 1`. -/
structure FoldChunks where
  index : Nat
  first : Packed
  second : Packed

/-- The part of a production program that commits to the children: all constants
and every chunk with a row of `leaf` or `commit`. The chunks also have the lanes
of the child verifiers that share a row with them. `chains` is from the whole
program. -/
structure ProductionSlice where
  /-- Digest of the whole program. -/
  program : List Nat
  /-- Cells that every program fixes, with their three lanes. -/
  fixed : List (Nat × Nat × Nat × Nat)
  /-- Cells of the nine public words. -/
  publicCells : List Nat
  /-- Position of the first chunk of constants. -/
  constantRow : Nat
  /-- All constants of the program, from cell 16 on. -/
  constants : List Packed
  folds : List FoldChunks
  digits : List RowChunk
  dots : List RowChunk
  gates : List RowChunk
  /-- The second row of every fold of the program, which names its Merkle chains. Most of
  them belong to the verifiers of the children. -/
  chains : List RowChunk

/-- Cells of a production program by their meaning. -/
structure CommitCells where
  u : Nat
  u2 : Nat
  /-- `2^28` and `2^56`, the weights of `base_element`. -/
  limb28 : Nat
  limb56 : Nat
  foldGenerator : Nat
  minusOne : Nat
  aggregateId : Nat
  leafTag : Nat
  /-- The number of children. -/
  count : Nat
  /-- The four lanes of `AGGREGATE_VKEY_V1`. -/
  vkey : List Nat
  /-- The cell with the tag and the count, `u AGG_LEAF_V1 + u² K`. -/
  frame : Nat

/-- `count` cells from `source` in one program lie from `target` in another. -/
structure Move where
  source : Nat
  count : Nat
  target : Nat

/-! ## Rows of a chunk

These follow `Finished::controls`. The kind of a row is its position in the
layout and not part of the chunk. -/

/-- A gate row has four gates. An empty lane is `0 · 0 + 0 = 0`. -/
def decodeGateRow (w : Chunk) : List Gate :=
  let c := unpackControl w
  [⟨c 0, c 1, c 2, c 3⟩, ⟨c 4, c 5, c 6, c 7⟩, ⟨c 8, c 9, c 10, c 11⟩, ⟨c 12, c 13, c 14, c 15⟩]

/-- A dot row has two sums of three products. -/
def decodeDotRow (w : Chunk) : List Dot :=
  let c := unpackControl w
  [⟨c 0, c 1, c 2, c 3, c 4, c 5, c 6, c 7⟩, ⟨c 8, c 9, c 10, c 11, c 12, c 13, c 14, c 15⟩]

/-- A digit row has six width flags, then its input and output cell. No row has
this meaning if the flags are not `1, …, 1, 0, …, 0` or another entry is set. -/
def decodeDigitRow (w : Chunk) : Option DigitRow :=
  let c := unpackControl w
  let flags := c 0 + c 1 + c 2 + c 3 + c 4 + c 5
  if [c 0, c 1, c 2, c 3, c 4, c 5] = (List.range 6).map (fun i => if i < flags then 1 else 0) ∧
      [c 6, c 7, c 8, c 9, c 10, c 11, c 14, c 15] = List.replicate 8 0 then
    some ⟨c 12, c 13, Digits.MIN + flags⟩
  else none

/-- A seventh power row has four lanes. Only three of its words name cells. -/
def decodeSboxRow (w : Chunk) : List Sbox :=
  let c := unpackControl w
  [⟨c 0, c 4, c 8⟩, ⟨c 1, c 5, c 9⟩, ⟨c 2, c 6, c 10⟩, ⟨c 3, c 7, c 11⟩]

/-- An equality row names its cells in one word. -/
def decodeEqualityRow (w : Chunk) : EqualityRow :=
  let c := unpackControl w
  ⟨c 12, c 13, c 14, c 15⟩

/-- First and last permutation of the Merkle chain of a fold, from its second row. -/
def foldChain (second : Chunk) : Nat × Nat := (unpackControl second 2, unpackControl second 4)

/-- The two rows of an extension fold. Both name the leaf. The entries of a
second tree and of a batching coin, which only base folds have, must be zero. -/
def decodeFoldRow (first second : Chunk) : Option FoldRow :=
  let c := unpackControl first
  let d := unpackControl second
  let (start, stop) := foldChain second
  if [c 0, c 1, c 2, c 3, c 4, c 5, c 6, c 7, c 8, c 9, c 10, c 11, c 13, c 14, c 15] =
        List.replicate 15 0 ∧
      [d 1, d 3, d 5, d 7, d 8, d 9, d 10, d 11] = List.replicate 8 0 ∧
      d 6 = c 12 ∧ start ≤ stop then
    some ⟨c 12, d 0, d 12, d 13, d 14, d 15, stop + 1 - start⟩
  else none

/-- The two rows of a base fold. Both name the two leaves. -/
def decodeBaseFoldRow (first second : Chunk) : Option BaseFoldRow :=
  let c := unpackControl first
  let d := unpackControl second
  if d 6 = c 12 ∧ d 7 = c 13 ∧ d 2 ≤ d 4 ∧ d 3 ≤ d 5 then
    some ⟨c 12, c 13, c 14, d 0, d 1, d 12, d 13, d 14, d 15, d 4 + 1 - d 2, d 5 + 1 - d 3⟩
  else none

end Rvm
