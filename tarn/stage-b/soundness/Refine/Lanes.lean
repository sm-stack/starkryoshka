import Refine.Exec
import Queries

/-!
# Lanes of the query sort (Phase B7b, Mathlib-free)

`sampleQueries` ranks a key against sixteen slots with one subtraction per
eight slots: the slots sit in 30-bit lanes (`pk8`), the key is repeated in
every lane with bit 29 set, and bit 29 of a lane of the difference survives
exactly when the slot is at most the key. `rank_eq` turns the word
expression of the source into `cntLe`, the number of slots at most the key.
-/

namespace Refine.Raw

open Tarn

theorem land_split {a b d e k : Nat} (hd : d < 2 ^ k) (he : e < 2 ^ k) :
    (a * 2 ^ k + d) &&& (b * 2 ^ k + e) = (a &&& b) * 2 ^ k + (d &&& e) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.mul_comm a, Nat.mul_comm b, Nat.mul_comm (a &&& b), Nat.testBit_and,
    Nat.testBit_two_pow_mul_add _ hd, Nat.testBit_two_pow_mul_add _ he,
    Nat.testBit_two_pow_mul_add _ (Nat.and_lt_two_pow d he)]
  by_cases h : i < k <;> simp [h, Nat.testBit_and]

theorem lor_split {a d k : Nat} (hd : d < 2 ^ k) : (a * 2 ^ k) ||| d = a * 2 ^ k + d := by
  rw [Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt hd]

/-- Bit 29 of a lane. -/
theorem land_bit29 {d : Nat} (h : d < 2 ^ 30) : d &&& 2 ^ 29 = d / 2 ^ 29 * 2 ^ 29 := by
  have hq : d / 2 ^ 29 = 0 ∨ d / 2 ^ 29 = 1 := by omega
  have := land_split (a := d / 2 ^ 29) (b := 1) (d := d % 2 ^ 29) (e := 0) (k := 29)
    (Nat.mod_lt _ (by decide)) (by decide)
  rw [show d / 2 ^ 29 * 2 ^ 29 + d % 2 ^ 29 = d by omega, show 1 * 2 ^ 29 + 0 = 2 ^ 29 by rfl,
    Nat.and_zero, Nat.add_zero] at this
  rw [this]
  rcases hq with hq | hq <;> rw [hq] <;> rfl

/-- Eight 30-bit lanes, `f 0` on top. -/
def pk8 (f : Nat → Nat) : Nat :=
  ((((((f 0 * 0x40000000 + f 1) * 0x40000000 + f 2) * 0x40000000 + f 3) * 0x40000000 + f 4) *
    0x40000000 + f 5) * 0x40000000 + f 6) * 0x40000000 + f 7

theorem land_pk8 {f g : Nat → Nat} (hf : ∀ i, i < 8 → f i < 2 ^ 30) (hg : ∀ i, i < 8 → g i < 2 ^ 30) :
    pk8 f &&& pk8 g = pk8 (fun i => f i &&& g i) := by
  unfold pk8
  have h30 : (0x40000000 : Nat) = 2 ^ 30 := rfl
  simp only [h30]
  rw [land_split (hf 7 (by decide)) (hg 7 (by decide)), land_split (hf 6 (by decide)) (hg 6 (by decide)),
    land_split (hf 5 (by decide)) (hg 5 (by decide)), land_split (hf 4 (by decide)) (hg 4 (by decide)),
    land_split (hf 3 (by decide)) (hg 3 (by decide)), land_split (hf 2 (by decide)) (hg 2 (by decide)),
    land_split (hf 1 (by decide)) (hg 1 (by decide))]

/-- The slots at most `K` among the first `n`. -/
def cntLe (a : Nat → Nat) (K : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => cntLe a K n + (if a n ≤ K then 1 else 0)

theorem cntLe_le (a : Nat → Nat) (K : Nat) : ∀ n, cntLe a K n ≤ n
  | 0 => Nat.le_refl _
  | n + 1 => by have := cntLe_le a K n; unfold cntLe; split <;> omega

theorem rank_tail (P S Q : Nat) (hP : P < 2 ^ 210) :
    (P + S * 2 ^ 210 + Q * 2 ^ 240) % 2 ^ 256 / 2 ^ 210 % 16 = S % 16 := by
  omega

theorem rank8 (c0 c1 c2 c3 c4 c5 c6 c7 : Nat) (_h0 : c0 ≤ 2) (_h1 : c1 ≤ 2) (_h2 : c2 ≤ 2) (_h3 : c3 ≤ 2)
    (_h4 : c4 ≤ 2) (_h5 : c5 ≤ 2) (_h6 : c6 ≤ 2) (_h7 : c7 ≤ 2) :
    ((((((((c0 * 0x40000000 + c1) * 0x40000000 + c2) * 0x40000000 + c3) * 0x40000000 + c4) *
      0x40000000 + c5) * 0x40000000 + c6) * 0x40000000 + c7)
      * 0x40000001000000040000001000000040000001000000040000001) % 2 ^ 256 / 2 ^ 210 % 16
      = (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) % 16 := by
  have hd : ((((((((c0 * 0x40000000 + c1) * 0x40000000 + c2) * 0x40000000 + c3) * 0x40000000 + c4) *
      0x40000000 + c5) * 0x40000000 + c6) * 0x40000000 + c7)
      * 0x40000001000000040000001000000040000001000000040000001) =
      (c1 * 1532495540865888858358347027150309183618739122183602176 + c2 * 1532495542293136551064306908208595153068234258566348800 + c3 * 1532495542293136552393534903993511025972041318846693376 + c4 * 1532495542293136552393534905231451065257421593745817600 + c5 * 1532495542293136552393534905231451066410343098352664576 + c6 * 1532495542293136552393534905231451066410343099426406400 + c7 * 1532495542293136552393534905231451066410343099426406401) + (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) * 2 ^ 210 + (c0 * 1532495542293136552393534905231451066410343099426406401 + c1 * 1427247694035187878081141882791603977242804225 + c2 * 1329227997022855913342108840860057601 + c3 * 1237940040438301780579713025 + c4 * 1152921505680588801 + c5 * 1073741825 + c6 * 1) * 2 ^ 240 := by omega
  rw [hd]
  exact rank_tail _ _ _ (by omega)

/-- One lane of the comparison: bit 29 of `K + 2^29 - a` is `a ≤ K`. -/
theorem lane_bit {K a : Nat} (hK : K < 2 ^ 29) (ha : a < 2 ^ 29) :
    (K + 2 ^ 29 - a) / 2 ^ 29 = if a ≤ K then 1 else 0 := by
  split <;> omega

theorem pk8_add (f g : Nat → Nat) : pk8 f + pk8 g = pk8 (fun i => f i + g i) := by
  simp only [pk8]; omega

theorem pk8_congr {f g : Nat → Nat} (h : ∀ i, i < 8 → f i = g i) : pk8 f = pk8 g := by
  simp only [pk8]
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide), h 6 (by decide), h 7 (by decide)]

theorem pk8_lt {f : Nat → Nat} (h : ∀ i, i < 8 → f i < 2 ^ 30) : pk8 f < 2 ^ 240 := by
  have := h 0 (by decide); have := h 1 (by decide); have := h 2 (by decide)
  have := h 3 (by decide); have := h 4 (by decide); have := h 5 (by decide)
  have := h 6 (by decide); have := h 7 (by decide)
  simp only [pk8]; omega

theorem wsub_add {x y : Nat} (h : y < 2 ^ 256) : wsub (x + y) x = y := by
  unfold wsub; omega

theorem sub_pk8 {K : Nat} {a : Nat → Nat} (hK : K < 2 ^ 29) (ha : ∀ i, i < 8 → a i < 2 ^ 29) :
    wsub (pk8 fun _ => K + 2 ^ 29) (pk8 a) = pk8 (fun i => K + 2 ^ 29 - a i) := by
  rw [pk8_congr (f := fun _ => K + 2 ^ 29) (g := fun i => a i + (K + 2 ^ 29 - a i))
    (fun i hi => by have := ha i hi; omega), ← pk8_add]
  exact wsub_add (Nat.lt_trans (pk8_lt fun i hi => by have := ha i hi; omega) (by decide))

theorem lanes_pk8 {K : Nat} (hK : K < 2 ^ 29) :
    wadd (wmul K StageB.lanes) StageB.highs = pk8 fun _ => K + 2 ^ 29 := by
  simp only [wadd, wmul, pk8, StageB.lanes, StageB.highs]; omega

/-- The 16 comparisons of one key. -/
def bits (a : Nat → Nat) (K i : Nat) : Nat := if a i ≤ K then 1 else 0

theorem half_eq {K : Nat} {a : Nat → Nat} (hK : K < 2 ^ 29) (ha : ∀ i, i < 8 → a i < 2 ^ 29) :
    wand (wsub (wadd (wmul K StageB.lanes) StageB.highs) (pk8 a)) StageB.highs =
      pk8 (fun i => bits a K i * 2 ^ 29) := by
  rw [lanes_pk8 hK, sub_pk8 hK ha]
  have hH : StageB.highs = pk8 fun _ => 2 ^ 29 := by simp only [pk8, StageB.highs]
  rw [hH]
  show pk8 _ &&& pk8 _ = _
  rw [land_pk8 (fun i hi => by have := ha i hi; omega) (fun _ _ => by decide)]
  simp only [pk8]
  rw [land_bit29 (by have := ha 0 (by decide); omega), land_bit29 (by have := ha 1 (by decide); omega),
    land_bit29 (by have := ha 2 (by decide); omega), land_bit29 (by have := ha 3 (by decide); omega),
    land_bit29 (by have := ha 4 (by decide); omega), land_bit29 (by have := ha 5 (by decide); omega),
    land_bit29 (by have := ha 6 (by decide); omega), land_bit29 (by have := ha 7 (by decide); omega)]
  unfold bits
  rw [lane_bit hK (ha 0 (by decide)), lane_bit hK (ha 1 (by decide)), lane_bit hK (ha 2 (by decide)),
    lane_bit hK (ha 3 (by decide)), lane_bit hK (ha 4 (by decide)), lane_bit hK (ha 5 (by decide)),
    lane_bit hK (ha 6 (by decide)), lane_bit hK (ha 7 (by decide))]

theorem bits_le (a : Nat → Nat) (K i : Nat) : bits a K i ≤ 1 := by unfold bits; split <;> omega

theorem cntLe16 (a : Nat → Nat) (K : Nat) : cntLe a K 16 =
    bits a K 0 + bits a K 1 + bits a K 2 + bits a K 3 + bits a K 4 + bits a K 5 + bits a K 6 + bits a K 7 +
    (bits a K 8 + bits a K 9 + bits a K 10 + bits a K 11 + bits a K 12 + bits a K 13 + bits a K 14 +
      bits a K 15) := by
  simp only [cntLe, bits]; omega

theorem hits_pk8 {f g : Nat → Nat} (hf : ∀ i, i < 8 → f i ≤ 1) (hg : ∀ i, i < 8 → g i ≤ 1) :
    wshr 29 (wadd (pk8 fun i => f i * 2 ^ 29) (pk8 fun i => g i * 2 ^ 29)) = pk8 (fun i => f i + g i) := by
  have := hf 0 (by decide); have := hf 1 (by decide); have := hf 2 (by decide)
  have := hf 3 (by decide); have := hf 4 (by decide); have := hf 5 (by decide)
  have := hf 6 (by decide); have := hf 7 (by decide)
  have := hg 0 (by decide); have := hg 1 (by decide); have := hg 2 (by decide)
  have := hg 3 (by decide); have := hg 4 (by decide); have := hg 5 (by decide)
  have := hg 6 (by decide); have := hg 7 (by decide)
  simp only [wshr, wadd, pk8, show (29 : Nat) < 256 from by decide, ite_true]
  omega

theorem rank_pk8 {c : Nat → Nat} (hc : ∀ i, i < 8 → c i ≤ 2)
    (h1 : 1 ≤ c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 + c 7)
    (h16 : c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 + c 7 ≤ 16) :
    wand (wsub (wshr 210 (wmul (pk8 c) StageB.lanes)) 1) 15 =
      c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6 + c 7 - 1 := by
  have hr := rank8 (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (hc 0 (by decide)) (hc 1 (by decide))
    (hc 2 (by decide)) (hc 3 (by decide)) (hc 4 (by decide)) (hc 5 (by decide)) (hc 6 (by decide))
    (hc 7 (by decide))
  have h15 : ∀ x : Nat, wand x 15 = x % 16 := fun x => Nat.and_two_pow_sub_one_eq_mod x 4
  rw [h15]
  simp only [wsub, wshr, wmul, show (210 : Nat) < 256 from by decide, ite_true]
  unfold pk8 at *
  generalize (((((((c 0 * 0x40000000 + c 1) * 0x40000000 + c 2) * 0x40000000 + c 3) * 0x40000000 + c 4) *
      0x40000000 + c 5) * 0x40000000 + c 6) * 0x40000000 + c 7) * StageB.lanes % 2 ^ 256 / 2 ^ 210 = r at *
  omega

theorem bits_shift (a : Nat → Nat) (K i : Nat) : bits (fun i => a (8 + i)) K i = bits a K (8 + i) := rfl

/-- **The rank of a key**, as the source computes it. -/
theorem rank_eq {K : Nat} {a : Nat → Nat} (hK : K < 2 ^ 29) (ha : ∀ i, i < 16 → a i < 2 ^ 29)
    (hS : 1 ≤ cntLe a K 16) :
    wand (wsub (wshr 210 (wmul (wshr 29 (wadd
      (wand (wsub (wadd (wmul K StageB.lanes) StageB.highs) (pk8 a)) StageB.highs)
      (wand (wsub (wadd (wmul K StageB.lanes) StageB.highs) (pk8 fun i => a (8 + i))) StageB.highs)))
      StageB.lanes)) 1) 15 = cntLe a K 16 - 1 := by
  rw [half_eq hK (fun i hi => ha i (by omega)), half_eq hK (fun i hi => ha (8 + i) (by omega)),
    hits_pk8 (fun i _ => bits_le _ _ _) (fun i _ => bits_le _ _ _)]
  have hS16 := cntLe_le a K 16
  rw [cntLe16] at hS hS16 ⊢
  simp only [bits_shift] at *
  have b0 := bits_le a K 0; have b1 := bits_le a K 1; have b2 := bits_le a K 2; have b3 := bits_le a K 3
  have b4 := bits_le a K 4; have b5 := bits_le a K 5; have b6 := bits_le a K 6; have b7 := bits_le a K 7
  have b8 := bits_le a K 8; have b9 := bits_le a K 9; have b10 := bits_le a K 10
  have b11 := bits_le a K 11; have b12 := bits_le a K 12; have b13 := bits_le a K 13
  have b14 := bits_le a K 14; have b15 := bits_le a K 15
  rw [rank_pk8 (fun i hi => by have := bits_le a K i; have := bits_le a K (8 + i); omega)
    (by simp only [Nat.reduceAdd, Nat.add_zero]; omega) (by simp only [Nat.reduceAdd, Nat.add_zero]; omega)]
  simp only [Nat.reduceAdd, Nat.add_zero]
  omega

end Refine.Raw
