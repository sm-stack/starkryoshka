import Std

namespace GkrKeccak.ZkLayout

def packed_len (batch : Nat) := batch * if batch ≥ 256 then 32 else 64
def half_share (log : Nat) : Bool := decide (log ≥ 15)
def packed (l : Nat) := packed_len (2^l)
def half (l : Nat) := half_share (packed l).log2
def size (l : Nat) := packed l / (if half l then 8 else 2)
def blocks (l : Nat) := if half l then 8 else 4

/-- Physical block to semantic label. Small layouts only use labels 0,4,5,6. -/
def block_index (halfMode : Bool) (q : Nat) : Nat :=
  (if halfMode then [0,4,5,1,6,2,3,7] else [0,4,5,6])[q]?.getD 8

theorem block_index_bijective :
    (∀ i j : Fin 4, block_index false i = block_index false j → i = j) ∧
    (∀ k : Fin 8, (∃ i : Fin 4, block_index false i = k.val) ↔
      k.val = 0 ∨ (4 ≤ k.val ∧ k.val < 7)) ∧
    (∀ i j : Fin 8, block_index true i = block_index true j → i = j) ∧
    (∀ k : Fin 8, ∃ i : Fin 8, block_index true i = k.val) := by decide

def active_masks (l : Nat) : Nat :=
  (((if l > 12 then 2640 else 2048) + 3 * 8 + 31) / 32) * 32

/-- binding.rs clips the rounded prefix before calling Ledger::batch. -/
def active (l : Nat) := min (size l) (active_masks l)

private theorem mask_geometry : ∀ i : Fin 11,
    let l := i.val + 6
    (l = 6 ∧ size l = 2048 ∧ active_masks l = 2080) ∨
    (l > 6 ∧ active_masks l ≤ size l) := by decide

theorem active_masks_within_limb_block (l : Nat) (lo : 6 ≤ l) (hi : l ≤ 16) :
    active l ≤ size l ∧
    (if l = 6 then size l = 2048 ∧ active_masks l = 2080 else active_masks l ≤ size l) ∧
    ∀ x y : Nat, x < active l → y < size l →
      2*x < 2*size l ∧ 2*y+1 < 2*size l ∧ 2*x ≠ 2*y+1 := by
  have geom := mask_geometry ⟨l-6,by omega⟩
  simp only [Nat.sub_add_cancel lo] at geom
  unfold active
  split <;> refine ⟨by omega, by omega, ?_⟩ <;> intros <;> omega

def committed_n (l i : Nat) :=
  max ((packed l).log2 + 4 - if half l then 1 else 0) (i+1)

def width (n : Nat) := 2^(n-7)
def stride (n i : Nat) := if 2^i = (2^n : Nat)/2 then 2 else 4

-- Each input is a flat word index before padding. prepare widens all 32
-- chunks before masked interleaves three random chunks per source chunk.
def oldWidth (l : Nat) := blocks l * (2 * size l) / 32
def masked (l n x : Nat) := (4 * (x / oldWidth l) + 1) * width n + x % oldWidth l
def embed (n i y : Nat) := (stride n i * (y / width n)) * width n + y % width n

private theorem sizes : ∀ a b : Fin 11,
    let l := a.val + 6
    let i := b.val + 16
    let n := committed_n l i
    0 < oldWidth l ∧ oldWidth l ≤ width n ∧ 32 * oldWidth l = blocks l * (2 * size l) ∧
    128 * width n = 2^n ∧ 32 * width n ≥ 2^14 ∧
    (if stride n i = 2 then i + 1 = n ∧ 2^i = 64 * width n
      else stride n i = 4 ∧ i + 2 ≤ n ∧ 2^i ≤ 32 * width n) := by
  decide +kernel

theorem geometry (l i : Nat) (lo : 6 ≤ l) (hi : l ≤ 16) (il : 16 ≤ i) (ih : i ≤ 26) :
    let n := committed_n l i
    0 < oldWidth l ∧ oldWidth l ≤ width n ∧ 32 * oldWidth l = blocks l * (2 * size l) ∧
    128 * width n = 2^n ∧ 32 * width n ≥ 2^14 ∧
    (if stride n i = 2 then i + 1 = n ∧ 2^i = 64 * width n
      else stride n i = 4 ∧ i + 2 ≤ n ∧ 2^i ≤ 32 * width n) := by
  have g := sizes ⟨l-6, by omega⟩ ⟨i-16,by omega⟩
  simpa only [Nat.sub_add_cancel lo, Nat.sub_add_cancel il] using g

private theorem position (g w r : Nat) (hr : r < w) :
    (g*w+r)/w = g := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]

theorem disjoint_quadrant_no_overlap (l i : Nat) (lo : 6 ≤ l) (hi : l ≤ 16)
    (il : 16 ≤ i) (ih : i ≤ 26) (x y : Nat)
    (hx : x < blocks l * (2 * size l)) (hy : y < 2^i) :
    let n := committed_n l i
    masked l n x < 2^n ∧ embed n i y < 2^n ∧
    masked l n x / width n % 4 = 1 ∧
    (embed n i y / width n % 4 = 0 ∨ (stride n i = 2 ∧ embed n i y / width n % 4 = 2)) ∧
    masked l n x ≠ embed n i y := by
  let n := committed_n l i
  obtain ⟨pos,wide,len,cap,_,steps⟩ := geometry l i lo hi il ih
  have hw : 0 < width n := Nat.two_pow_pos _
  have q := position (4 * (x / oldWidth l) + 1) (width n) _ (Nat.lt_of_lt_of_le (Nat.mod_lt x pos) wide)
  have r := position (stride n i * (y / width n)) (width n) _ (Nat.mod_lt y hw)
  change masked l n x / width n = _ at q
  change embed n i y / width n = _ at r
  rw [← len] at hx
  have gx := (Nat.div_lt_iff_lt_mul pos).mpr hx
  have bx : masked l n x < 128 * width n := (Nat.div_lt_iff_lt_mul hw).mp (by rw [q]; omega)
  have by' : embed n i y < 128 * width n ∧
      (embed n i y / width n % 4 = 0 ∨ (stride n i = 2 ∧ embed n i y / width n % 4 = 2)) := by
    rw [← Nat.div_lt_iff_lt_mul hw,r]
    split at steps
    · have gy : y / width n < 64 := (Nat.div_lt_iff_lt_mul hw).mpr (by rw [← steps.2]; exact hy)
      rename_i h
      change stride n i = 2 at h
      rw [h]; omega
    · have gy := (Nat.div_lt_iff_lt_mul hw).mpr (Nat.lt_of_lt_of_le hy steps.2.2)
      rw [steps.1]; omega
  rw [show 128 * width n = 2^n from cap] at bx by'
  refine ⟨bx, by'.1, by rw [q]; omega, by'.2, ?_⟩
  intro eq
  change masked l n x = embed n i y at eq
  rw [eq] at q
  omega

variable {K : Type} [OfNat K 0] [OfNat K 1] [Mul K] [Sub K]

/-- Zero-pad the high end, then splice min(n-i,2) zeroes at n-7.
Coordinates are indexed from the least significant bit. -/
def extend_point (p : Nat → K) (i n j : Nat) : K :=
  let k := min (n-i) 2
  let pad := fun r => if r < i then p r else 0
  if j < n-7 then pad j else if j < n-7+k then 0 else pad (j-k)

/-- Equality polynomial evaluated against the Boolean address x. -/
def eqWeight (p : Nat → K) (x : Nat) : Nat → K
  | 0 => 1
  | j+1 => eqWeight p x j * (if x.testBit j then p j else 1 - p j)

private theorem kill (left : ∀ y : K, 0 * y = 0) (right : ∀ y : K, y * 0 = 0)
    (p : Nat → K) (x j n : Nat) (hj : j < n) (zero : p j = 0) (bit : x.testBit j = true) :
    eqWeight p x n = 0 := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ hj)
  | succ n ih =>
    rw [eqWeight]
    by_cases e : n = j
    · simp [e, bit, zero, right]
    · rw [ih (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) (Ne.symm e)), left]

theorem extend_point_annihilates_witness_quadrants
    (left : ∀ y : K, 0 * y = 0) (right : ∀ y : K, y * 0 = 0)
    (l i : Nat) (il : 16 ≤ i) (p : Nat → K) (x : Nat)
    (hx : x / width (committed_n l i) % 4 = 1) :
    let n := committed_n l i
    extend_point p i n (n-7) = 0 ∧ eqWeight (extend_point p i n) x n = 0 := by
  let n := committed_n l i
  have hn : i+1 ≤ n := Nat.le_max_right _ _
  have zero : extend_point p i n (n-7) = 0 := by
    unfold extend_point
    have pos : 0 < min (n-i) 2 := Nat.lt_min.mpr ⟨Nat.sub_pos_of_lt hn, by decide⟩
    rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left (Nat.lt_add_of_pos_right pos)]
  have pos : 0 < n := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.zero_le 16) il) hn
  refine ⟨zero, kill left right _ _ _ _ (Nat.sub_lt pos (by decide)) zero ?_⟩
  rw [Nat.testBit_eq_decide_div_mod_eq]
  change decide (x / width n % 2 = 1) = true
  change x / width n % 4 = 1 at hx
  apply decide_eq_true
  rw [← Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4), hx]

end GkrKeccak.ZkLayout
