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

/-! ## Checks on numerals

The kernel evaluates these. It divides numerals directly, and unfolds neither `Fp` nor `Fin`. -/

/-- Entry `i` of a word. The numerals are those that the kernel divides directly. -/
def entry16 (w i : Nat) : Nat :=
  Nat.mod (Nat.div (Nat.mod w 18446744069414584321) (Nat.pow 2 (Nat.mul 16 i))) 65536

theorem entry16_eq (w i : Nat) : entry16 w i = limb16 (Fp.ofNat w) i := rfl

/-- All entries of a word that is below `2^63` and has no bit of this mask are below `2^15`. -/
def wordCheck (w : Nat) : Bool :=
  Nat.blt w 9223372036854775808 && Nat.beq (Nat.land w 9223512776490647552) 0

private theorem blt_iff {m n : Nat} : Nat.blt m n = true ↔ m < n :=
  ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

private theorem word_check {w : Nat} (h : wordCheck w = true) : w < P ∧ ∀ i < 4, entry16 w i < 2 ^ 15 := by
  rw [wordCheck, Bool.and_eq_true, blt_iff] at h
  obtain ⟨small, mask⟩ := h
  have := P_val
  have lt : w < P := by omega
  refine ⟨lt, fun i hi => ?_⟩
  have zero : ∀ b, (w &&& 9223512776490647552).testBit b = false := fun b => by
    rw [show w &&& 9223512776490647552 = 0 from Nat.eq_of_beq_eq_true mask, Nat.zero_testBit]
  have bit (b : Nat) (set : (9223512776490647552 : Nat).testBit b = true) : w / 2 ^ b % 2 = 0 := by
    have := zero b
    rw [Nat.testBit_and, set, Bool.and_true, Nat.testBit_eq_decide_div_mod_eq,
      decide_eq_false_iff_not] at this
    omega
  have b₀ := bit 15 (by decide)
  have b₁ := bit 31 (by decide)
  have b₂ := bit 47 (by decide)
  have b₃ := bit 63 (by decide)
  show w % 18446744069414584321 / 2 ^ (16 * i) % 65536 < _
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq lt P_val)]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ => dsimp only [Nat.reduceMul, Nat.reducePow] at *; omega

/-- All entries of all four words are below `2^15`. -/
def controlCheck (w : Packed) : Bool :=
  wordCheck w.1 && (wordCheck w.2.1 && (wordCheck w.2.2.1 && wordCheck w.2.2.2))

/-- All four words are below the modulus. -/
def wordsCheck (w : Packed) : Bool :=
  Nat.blt w.1 18446744069414584321 && (Nat.blt w.2.1 18446744069414584321 &&
    (Nat.blt w.2.2.1 18446744069414584321 && Nat.blt w.2.2.2 18446744069414584321))

theorem control_check_sound {w : Packed} (h : controlCheck w = true) :
    (∀ x ∈ w.words, x < P) ∧ ValidControl (unpackControl w.chunk) := by
  simp only [controlCheck, Bool.and_eq_true] at h
  have ⟨h₀, h₁, h₂, h₃⟩ := h
  refine ⟨?_, fun i => ?_⟩
  · simp only [Packed.words, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    exact ⟨(word_check h₀).1, (word_check h₁).1, (word_check h₂).1, (word_check h₃).1⟩
  · have low : i.val % 4 < 4 := Nat.mod_lt _ (by decide)
    unfold unpackControl
    generalize e : (⟨(i.val / 4 + 1) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = k
    match k with
    | 0 => exact (word_check h₀).2 _ low
    | 1 => exact (word_check h₁).2 _ low
    | 2 => exact (word_check h₂).2 _ low
    | 3 => exact (word_check h₃).2 _ low

theorem words_check_sound {w : Packed} (h : wordsCheck w = true) : ∀ x ∈ w.words, x < P := by
  simp only [wordsCheck, Bool.and_eq_true, blt_iff] at h
  simp only [Packed.words, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  exact h

/-- The input, the output and the width of a digit row, if its flags are `1, …, 1, 0, …, 0`. -/
def digitFields (w : Packed) : Option DigitRow :=
  let row := fun flags => bif Nat.blt w.1 4294967296 && Nat.beq w.2.2.2 0 then
    some ⟨entry16 w.1 0, entry16 w.1 1, Digits.MIN + flags⟩ else none
  bif Nat.beq w.2.2.1 0 then
    bif Nat.beq w.2.1 0 then row 0 else
    bif Nat.beq w.2.1 1 then row 1 else
    bif Nat.beq w.2.1 65537 then row 2 else
    bif Nat.beq w.2.1 4295032833 then row 3 else
    bif Nat.beq w.2.1 281479271743489 then row 4 else none
  else bif Nat.beq w.2.1 281479271743489 then
    bif Nat.beq w.2.2.1 1 then row 5 else
    bif Nat.beq w.2.2.1 65537 then row 6 else none
  else none

/-- The words `b` and `c` have `flags` flags, and nothing else. -/
private def Flags (flags b c : Nat) : Prop :=
  [limb16 (Fp.ofNat b) 0, limb16 (Fp.ofNat b) 1, limb16 (Fp.ofNat b) 2,
      limb16 (Fp.ofNat b) 3, limb16 (Fp.ofNat c) 0, limb16 (Fp.ofNat c) 1] =
        (List.range 6).map (fun i => if i < flags then 1 else 0) ∧
    limb16 (Fp.ofNat c) 2 = 0 ∧ limb16 (Fp.ofNat c) 3 = 0 ∧
    limb16 (Fp.ofNat b) 0 + limb16 (Fp.ofNat b) 1 + limb16 (Fp.ofNat b) 2 +
      limb16 (Fp.ofNat b) 3 + limb16 (Fp.ofNat c) 0 + limb16 (Fp.ofNat c) 1 = flags

private instance (flags b c : Nat) : Decidable (Flags flags b c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

private theorem digit_fields_row {a flags b c : Nat} {d : DigitRow} (ha : a < 4294967296)
    (known : Flags flags b c)
    (e : some (DigitRow.mk (entry16 a 0) (entry16 a 1) (Digits.MIN + flags)) = some d) :
    decodeDigitRow (Packed.chunk (a, b, c, 0)) = some d := by
  obtain ⟨flagged, c₂, c₃, sum⟩ := known
  have := P_val
  have a₂ : limb16 (Fp.ofNat a) 2 = 0 := by
    show a % 18446744069414584321 / 2 ^ 32 % 65536 = 0
    omega
  have a₃ : limb16 (Fp.ofNat a) 3 = 0 := by
    show a % 18446744069414584321 / 2 ^ 48 % 65536 = 0
    omega
  rw [← e, decodeDigitRow]
  rw [show unpackControl (Packed.chunk (a, b, c, 0)) 0 = limb16 (Fp.ofNat b) 0 from rfl,
    show unpackControl (Packed.chunk (a, b, c, 0)) 1 = limb16 (Fp.ofNat b) 1 from rfl,
    show unpackControl (Packed.chunk (a, b, c, 0)) 2 = limb16 (Fp.ofNat b) 2 from rfl,
    show unpackControl (Packed.chunk (a, b, c, 0)) 3 = limb16 (Fp.ofNat b) 3 from rfl,
    show unpackControl (Packed.chunk (a, b, c, 0)) 4 = limb16 (Fp.ofNat c) 0 from rfl,
    show unpackControl (Packed.chunk (a, b, c, 0)) 5 = limb16 (Fp.ofNat c) 1 from rfl, sum, flagged,
    show unpackControl (Packed.chunk (a, b, c, 0)) 6 = limb16 (Fp.ofNat c) 2 from rfl, c₂,
    show unpackControl (Packed.chunk (a, b, c, 0)) 7 = limb16 (Fp.ofNat c) 3 from rfl, c₃,
    show unpackControl (Packed.chunk (a, b, c, 0)) 14 = limb16 (Fp.ofNat a) 2 from rfl, a₂,
    show unpackControl (Packed.chunk (a, b, c, 0)) 15 = limb16 (Fp.ofNat a) 3 from rfl, a₃]
  refine ite_eq_left ⟨rfl, ?_⟩
  show [0, 0, limb16 (Fp.ofNat 0) 0, limb16 (Fp.ofNat 0) 1, limb16 (Fp.ofNat 0) 2,
    limb16 (Fp.ofNat 0) 3, 0, 0] = List.replicate 8 0
  decide

theorem digit_fields_sound {w : Packed} {d : DigitRow} (h : digitFields w = some d) :
    decodeDigitRow w.chunk = some d := by
  obtain ⟨a, b, c, e⟩ := w
  have row {flags b c : Nat} (known : Flags flags b c)
      (k : (bif Nat.blt a 4294967296 && Nat.beq e 0 then
        some (DigitRow.mk (entry16 a 0) (entry16 a 1) (Digits.MIN + flags)) else none) = some d) :
      decodeDigitRow (Packed.chunk (a, b, c, e)) = some d := by
    cases t : Nat.blt a 4294967296 && Nat.beq e 0
    · rw [t] at k
      cases k
    · rw [t] at k
      have ⟨small, zero⟩ := Bool.and_eq_true _ _ ▸ t
      rw [Nat.eq_of_beq_eq_true zero]
      exact digit_fields_row (blt_iff.1 small) known k
  have pick {x n : Nat} {u v : Option DigitRow} {G : Prop} (yes : x = n → u = some d → G)
      (no : v = some d → G) (k : (bif Nat.beq x n then u else v) = some d) : G := by
    cases t : Nat.beq x n <;> rw [t] at k
    · exact no k
    · exact yes (Nat.eq_of_beq_eq_true t) k
  have stop {G : Prop} (k : none = some d) : G := by cases k
  revert h
  unfold digitFields
  refine pick (fun c₀ => ?_) (pick (fun b₀ => ?_) stop)
  · subst c₀
    refine pick ?_ (pick ?_ (pick ?_ (pick ?_ (pick ?_ stop)))) <;> intro b₀ <;> subst b₀ <;>
      exact row (by decide)
  · subst b₀
    refine pick ?_ (pick ?_ stop) <;> intro c₀ <;> subst c₀ <;> exact row (by decide)

end Rvm
