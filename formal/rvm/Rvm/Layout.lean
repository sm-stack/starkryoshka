import Rvm.Field

/-! The block layout of `core/rvm/src/layout.rs` and both forms of its
selectors: at a row, and in closed form at a verifier point.

`selectors_at_point_eq_mle` shows that every closed form is the multilinear
extension of its row values, at every point and not only on the hypercube. The
models follow the Rust loops: `belowMod` is the residue automaton `residues`,
`fromPoint` the comparison `Point::from` and `rowAtPoint` the product
`Point::at`. Sharing of equal subterms is not modelled. -/
namespace Rvm

open Lean.Grind (Semiring)

/-! ## Block sizes -/

/-- `Layout`: public block sizes of a machine. -/
structure Layout where
  rowLog : Nat
  hash : Nat
  transcript : Nat
  chain : Nat
  baseFolds : Nat
  extFolds : Nat
  digits : Nat
  equality : Nat
  dots : Nat
  sboxes : Nat
  gates : Nat
  constants : Nat
  memory : Nat
deriving DecidableEq

namespace Layout

def MIN_ROW_LOG : Nat := 8
def MAX_ROW_LOG : Nat := 18
def PORTS : Nat := 16
def MAX_CELLS : Nat := 2 ^ 15
def CHUNK : Nat := 4
def CHUNKS_PER_PERM : Nat := 3

def rows (l : Layout) : Nat := 2 ^ l.rowLog
def permutations (l : Layout) : Nat := 1 + l.hash + l.transcript + l.chain
/-- `(3 permutations).next_multiple_of(2)`. -/
def programStart (l : Layout) : Nat := (3 * l.permutations + 1) / 2 * 2
def extStart (l : Layout) : Nat := l.programStart + 2 * l.baseFolds
def digitsStart (l : Layout) : Nat := l.extStart + 2 * l.extFolds
def equalityStart (l : Layout) : Nat := l.digitsStart + l.digits
def dotsStart (l : Layout) : Nat := l.equalityStart + l.equality
def sboxesStart (l : Layout) : Nat := l.dotsStart + l.dots
def gatesStart (l : Layout) : Nat := l.sboxesStart + l.sboxes
def memoryStart (l : Layout) : Nat := l.gatesStart + l.gates
def usedRows (l : Layout) : Nat := l.memoryStart + l.memory
def programRows (l : Layout) : Nat := l.memoryStart - l.programStart
def tapeIn (l : Layout) : Nat := PORTS * (1 + l.constants)
def tapeOut (l : Layout) : Nat := l.tapeIn + 4 * l.transcript
def heap (l : Layout) : Nat := l.tapeOut + 4 * l.transcript

/-- `Layout::sizes`. -/
def sizes (l : Layout) : List Nat :=
  [l.rowLog, l.hash, l.transcript, l.chain, l.baseFolds, l.extFolds, l.digits, l.equality,
    l.dots, l.sboxes, l.gates, l.constants, l.memory]

/-- `Layout::is_valid`. -/
def Valid (l : Layout) : Prop :=
  (MIN_ROW_LOG ≤ l.rowLog ∧ l.rowLog ≤ MAX_ROW_LOG) ∧
  (l.hash ≤ l.rows ∧ l.transcript ≤ l.rows ∧ l.chain ≤ l.rows ∧ l.baseFolds ≤ l.rows ∧
    l.extFolds ≤ l.rows ∧ l.digits ≤ l.rows ∧ l.equality ≤ l.rows ∧ l.dots ≤ l.rows ∧
    l.sboxes ≤ l.rows ∧ l.gates ≤ l.rows ∧ l.constants ≤ l.rows ∧ l.memory ≤ l.rows) ∧
  0 < l.hash ∧ 0 < l.transcript ∧ l.usedRows ≤ l.rows ∧ l.constants < l.memory ∧
  l.heap ≤ PORTS * l.memory ∧ PORTS * l.memory ≤ MAX_CELLS ∧ l.permutations ≤ MAX_CELLS ∧
  CHUNKS_PER_PERM * l.hash = l.programRows + CHUNK * l.constants

instance (l : Layout) : Decidable l.Valid := by unfold Valid; infer_instance

theorem Valid.rows_le {l : Layout} (h : l.Valid) : l.rows ≤ 2 ^ 18 :=
  Nat.pow_le_pow_right (by decide) h.1.2

end Layout

/-! ## Selector indices -/

namespace Sel
def P : Nat := 0
def HASH : Nat := 3
def TRANSCRIPT : Nat := 4
def TO_CHAIN : Nat := 5
def CHAIN : Nat := 6
def HASH_FIRST : Nat := 7
def HASH_LAST : Nat := 8
def BASE : Nat := 9
def EXT : Nat := 11
def DIGITS : Nat := 13
def EQUALITY : Nat := 14
def DOT : Nat := 15
def SBOX : Nat := 16
def GATE : Nat := 17
def MEMORY : Nat := 18
def CONSTANT : Nat := 19
def FIXED : Nat := 20
def FIRST : Nat := 21
def LAST : Nat := 22
def INDEX : Nat := 23
def COUNT : Nat := 24
end Sel

/-- One if the condition holds, else zero. -/
def flag (p : Prop) [Decidable p] : Ef := if p then 1 else 0

theorem flag_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : flag p = flag q := by
  unfold flag
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left (h.1 hp)]
  · rw [ite_eq_right hp, ite_eq_right fun hq => hp (h.2 hq)]

theorem flag_true {p : Prop} [Decidable p] (h : p) : flag p = 1 := ite_eq_left h
theorem flag_false {p : Prop} [Decidable p] (h : ¬p) : flag p = 0 := ite_eq_right h

namespace Layout

/-- The block of a program or memory row, `blocks.iter().find(..)`. -/
def block (l : Layout) (row : Nat) : Option Nat :=
  if row < l.extStart then some (Sel.BASE + row % 2)
  else if row < l.digitsStart then some (Sel.EXT + row % 2)
  else if row < l.equalityStart then some Sel.DIGITS
  else if row < l.dotsStart then some Sel.EQUALITY
  else if row < l.sboxesStart then some Sel.DOT
  else if row < l.gatesStart then some Sel.SBOX
  else if row < l.memoryStart then some Sel.GATE
  else if row < l.usedRows then some Sel.MEMORY
  else none

/-- Whether `selectors_at_row` sets selector `i`, which is not the index. -/
def isSet (l : Layout) (row i : Nat) : Prop :=
  let p := row / 3
  let start := l.hash + l.transcript
  let third := row < 3 * l.permutations ∧ row % 3 = 2
  match i with
  | 0 | 1 | 2 => row < 3 * l.permutations ∧ row % 3 = i
  | 3 => third ∧ p < l.hash
  | 4 => third ∧ l.hash ≤ p ∧ p < start
  | 5 => third ∧ start ≤ p ∧ p < start + l.chain
  | 6 => third ∧ start < p
  | 7 => third ∧ p = 0
  | 8 => third ∧ p = l.hash
  | 19 => l.memoryStart + 1 ≤ row ∧ row ≤ l.memoryStart + l.constants
  | 20 => row = l.memoryStart
  | 21 => row = 0
  | 22 => row + 1 = l.rows
  | i => ¬row < 3 * l.permutations ∧ l.programStart ≤ row ∧ l.block row = some i

instance (l : Layout) (row i : Nat) : Decidable (l.isSet row i) := by
  unfold isSet
  split <;> infer_instance

/-- `selectors_at_row`. -/
def selectorsAtRow (l : Layout) (row i : Nat) : Ef :=
  if i = Sel.INDEX then (row : Ef) else flag (l.isSet row i)

end Layout

/-! ## Multilinear extensions -/

/-- The multilinear extension of `f` on `n` bits, low bit first, at `r`. -/
def mle (r : Nat → Ef) : Nat → (Nat → Ef) → Ef
  | 0, f => f 0
  | n + 1, f => (1 - r n) * mle r n f + r n * mle r n fun x => f (x + 2 ^ n)

/-- The Boolean point of a row. -/
def bits (row b : Nat) : Ef := if row / 2 ^ b % 2 = 1 then 1 else 0

/-- Factor of coordinate `b` in the indicator of `row`. -/
def factor (r : Nat → Ef) (row b : Nat) : Ef := if row / 2 ^ b % 2 = 1 then r b else 1 - r b

/-- `Point::at`: the indicator of one row. -/
def rowAtPoint (r : Nat → Ef) (row : Nat) : Nat → Ef
  | 0 => 1
  | 1 => factor r row 0
  | n + 2 => rowAtPoint r row (n + 1) * factor r row (n + 1)

/-- The loop of `Point::from`, over the bits below `n` from the trailing zeros
of `e`. -/
def fromLoop (r : Nat → Ef) (e : Nat) : Nat → Ef
  | 0 => 1
  | n + 1 =>
    if e % 2 ^ (n + 1) = 0 then 1
    else if e / 2 ^ n % 2 = 1 then r n * fromLoop r e n
    else (1 - r n) * fromLoop r e n + r n

/-- `Point::from`: the indicator of the rows from `e`. -/
def fromPoint (r : Nat → Ef) (n e : Nat) : Ef := if e / 2 ^ n ≠ 0 then 0 else fromLoop r e n

/-- `2 ^ b` modulo three, as the loop of `residues` maintains it. -/
def weight : Nat → Nat
  | 0 => 1
  | b + 1 => 2 * weight b % 3

/-- `all` of `residues` after `b` bits: every value with residue `i`. The
update stops after the highest bit of all ends. -/
def allMod (r : Nat → Ef) (ends : List Nat) : Nat → Nat → Ef
  | 0, i => if i = 0 then 1 else 0
  | b + 1, i =>
    if ends.any fun e => e / 2 ^ b / 2 ≠ 0 then
      (1 - r b) * allMod r ends b i + r b * allMod r ends b ((i + 3 - weight b) % 3)
    else allMod r ends b i

/-- `below` of `residues` after `b` bits: the values with residue `i` below the
low bits of `e`. -/
def belowMod (r : Nat → Ef) (ends : List Nat) (e : Nat) : Nat → Nat → Ef
  | 0, _ => 0
  | b + 1, i =>
    if e / 2 ^ b % 2 = 1 then
      (1 - r b) * allMod r ends b i + r b * belowMod r ends e b ((i + 3 - weight b) % 3)
    else if e % 2 ^ b ≠ 0 then (1 - r b) * belowMod r ends e b i
    else belowMod r ends e b i

/-- `fold(zero, |v, r| 2 v + r)` from the highest coordinate. -/
def horner (r : Nat → Ef) : Nat → Ef → Ef
  | 0, v => v
  | n + 1, v => horner r n (v * 2 + r n)

theorem mle_congr {r : Nat → Ef} : ∀ {n : Nat} {f g : Nat → Ef},
    (∀ x < 2 ^ n, f x = g x) → mle r n f = mle r n g
  | 0, f, g, h => h 0 (by decide)
  | n + 1, f, g, h => by
    rw [Nat.pow_succ] at h
    rw [mle, mle, mle_congr fun x hx => h x (by omega),
      mle_congr (f := fun x => f (x + 2 ^ n)) fun x hx => h (x + 2 ^ n) (by omega)]

private theorem mle_congr_point {r r' : Nat → Ef} : ∀ {n : Nat} {f : Nat → Ef},
    (∀ b < n, r b = r' b) → mle r n f = mle r' n f
  | 0, _, _ => rfl
  | n + 1, f, h => by
    rw [mle, mle, h n (by omega), mle_congr_point fun b hb => h b (by omega),
      mle_congr_point (f := fun x => f (x + 2 ^ n)) fun b hb => h b (by omega)]

theorem mle_const (r : Nat → Ef) (c : Ef) : ∀ n, mle r n (fun _ => c) = c
  | 0 => rfl
  | n + 1 => by rw [mle, mle_const r c n]; grobner

theorem mle_add (r : Nat → Ef) : ∀ n (f g : Nat → Ef),
    mle r n (fun x => f x + g x) = mle r n f + mle r n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    rw [mle, mle, mle, mle_add r n f g,
      mle_add r n (fun x => f (x + 2 ^ n)) fun x => g (x + 2 ^ n)]
    grobner

theorem mle_sub (r : Nat → Ef) : ∀ n (f g : Nat → Ef),
    mle r n (fun x => f x - g x) = mle r n f - mle r n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    rw [mle, mle, mle, mle_sub r n f g,
      mle_sub r n (fun x => f (x + 2 ^ n)) fun x => g (x + 2 ^ n)]
    grobner

/-- On the hypercube the extension takes the row values. -/
theorem mle_at_row : ∀ {n : Nat} (f : Nat → Ef) {row : Nat}, row < 2 ^ n →
    mle (bits row) n f = f row
  | 0, f, row, h => by
    have : row = 0 := Nat.lt_one_iff.1 h
    rw [this]
    rfl
  | n + 1, f, row, h => by
    rw [Nat.pow_succ] at h
    by_cases low : row < 2 ^ n
    · have zero : bits row n = 0 := by
        unfold bits
        rw [Nat.div_eq_of_lt low]
        decide
      rw [mle, zero, mle_at_row f low]
      grobner
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt low)
      have hk : k < 2 ^ n := by omega
      have one : bits (2 ^ n + k) n = 1 := by
        unfold bits
        rw [Nat.add_div_left _ (Nat.two_pow_pos n), Nat.div_eq_of_lt hk]
        decide
      have same : ∀ b < n, bits (2 ^ n + k) b = bits k b := by
        intro b hb
        obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hb
        unfold bits
        rw [show 2 ^ (b + c + 1) = 2 ^ b * (2 * 2 ^ c) by
            rw [Nat.pow_succ, Nat.pow_add]; ac_rfl,
          Nat.mul_add_div (Nat.two_pow_pos b), Nat.mul_add_mod]
      rw [mle, one, mle_congr_point same, mle_congr_point (f := fun x => f (x + 2 ^ n)) same,
        mle_at_row (fun x => f (x + 2 ^ n)) hk, Nat.add_comm k]
      grobner

/-- `sum_(x < k) f x`. -/
def sumTo (f : Nat → Ef) : Nat → Ef
  | 0 => 0
  | k + 1 => sumTo f k + f k

private theorem sumTo_add (f : Nat → Ef) (a : Nat) :
    ∀ b, sumTo f (a + b) = sumTo f a + sumTo (fun x => f (x + a)) b
  | 0 => (Semiring.add_zero _).symm
  | b + 1 => by
    show sumTo f (a + b) + f (a + b) = _
    rw [sumTo_add f a b, sumTo, Nat.add_comm b a]
    grobner

private theorem sumTo_congr {f g : Nat → Ef} : ∀ {k : Nat}, (∀ x < k, f x = g x) →
    sumTo f k = sumTo g k
  | 0, _ => rfl
  | k + 1, h => by
    rw [sumTo, sumTo, sumTo_congr fun x hx => h x (by omega), h k (by omega)]

private theorem sumTo_mul (c : Ef) (f : Nat → Ef) :
    ∀ k, sumTo (fun x => c * f x) k = c * sumTo f k
  | 0 => (Semiring.mul_zero c).symm
  | k + 1 => by rw [sumTo, sumTo, sumTo_mul c f k]; grobner

private theorem rowAtPoint_succ (r : Nat → Ef) (row : Nat) :
    ∀ n, rowAtPoint r row (n + 1) = rowAtPoint r row n * factor r row n
  | 0 => (Semiring.one_mul _).symm
  | _ + 1 => rfl

private theorem factor_low (r : Nat → Ef) {n b row : Nat} (hb : b < n) :
    factor r (row + 2 ^ n) b = factor r row b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hb
  unfold factor
  rw [show row + 2 ^ (b + c + 1) = 2 ^ b * (2 * 2 ^ c) + row by
      rw [Nat.pow_succ, Nat.pow_add]; ac_rfl,
    Nat.mul_add_div (Nat.two_pow_pos b), Nat.mul_add_mod]

private theorem rowAtPoint_low (r : Nat → Ef) {n row : Nat} :
    ∀ b ≤ n, rowAtPoint r (row + 2 ^ n) b = rowAtPoint r row b
  | 0, _ => rfl
  | b + 1, h => by
    rw [rowAtPoint_succ, rowAtPoint_succ, rowAtPoint_low r b (by omega), factor_low r (by omega)]

/-- The extension is the sum of the row values, each weighted by the indicator
of its row. -/
theorem mle_eq_sum (r : Nat → Ef) : ∀ n (f : Nat → Ef),
    mle r n f = sumTo (fun row => rowAtPoint r row n * f row) (2 ^ n)
  | 0, f => by
    show f 0 = 0 + 1 * f 0
    grobner
  | n + 1, f => by
    rw [mle, mle_eq_sum r n f, mle_eq_sum r n fun x => f (x + 2 ^ n), Nat.pow_succ, Nat.mul_two,
      sumTo_add, ← sumTo_mul, ← sumTo_mul]
    congr 1
    · refine sumTo_congr fun x hx => ?_
      rw [rowAtPoint_succ, factor, Nat.div_eq_of_lt hx, ite_eq_right (by decide)]
      grobner
    · refine sumTo_congr fun x hx => ?_
      rw [rowAtPoint_succ, rowAtPoint_low r n (Nat.le_refl n), factor,
        Nat.add_div_right _ (Nat.two_pow_pos n), Nat.div_eq_of_lt hx, ite_eq_left (by decide)]
      grobner

/-! ### Closed forms -/

private theorem mle_zero {r : Nat → Ef} {n : Nat} {f : Nat → Ef} (h : ∀ x < 2 ^ n, f x = 0) :
    mle r n f = 0 := (mle_congr h).trans (mle_const r 0 n)

/-- One coordinate of an extension, with both halves given. -/
private theorem mle_step {r : Nat → Ef} {n : Nat} {f : Nat → Ef} (g h : Nat → Ef)
    (low : ∀ x < 2 ^ n, f x = g x) (high : ∀ x < 2 ^ n, f (x + 2 ^ n) = h x) :
    mle r (n + 1) f = (1 - r n) * mle r n g + r n * mle r n h := by
  rw [mle, mle_congr low, mle_congr (f := fun x => f (x + 2 ^ n)) high]

private theorem rowAtPoint_mod (r : Nat → Ef) (row : Nat) :
    ∀ n, rowAtPoint r row n = mle r n fun x => flag (x = row % 2 ^ n)
  | 0 => (flag_true (Nat.mod_one row).symm).symm
  | n + 1 => by
    have lt : row % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
    rw [rowAtPoint_succ, rowAtPoint_mod r row n, Nat.mod_pow_succ, factor]
    rcases Nat.mod_two_eq_zero_or_one (row / 2 ^ n) with b | b <;> rw [b]
    · rw [ite_eq_right (by decide), mle_step (fun x => flag (x = row % 2 ^ n)) (fun _ => 0)
        (fun x _ => flag_congr (by omega)) (fun x _ => flag_false (by omega)), mle_const]
      grobner
    · rw [ite_eq_left rfl, mle_step (fun _ => 0) (fun x => flag (x = row % 2 ^ n))
        (fun x _ => flag_false (by omega)) (fun x _ => flag_congr (by omega)), mle_const]
      grobner

theorem row_at_point_eq_mle (r : Nat → Ef) {n row : Nat} (h : row < 2 ^ n) :
    rowAtPoint r row n = mle r n fun x => flag (x = row) := by
  rw [rowAtPoint_mod, Nat.mod_eq_of_lt h]

private theorem fromLoop_eq (r : Nat → Ef) (e : Nat) :
    ∀ n, fromLoop r e n = mle r n fun x => flag (e % 2 ^ n ≤ x)
  | 0 => (flag_true (by rw [Nat.pow_zero, Nat.mod_one]; exact Nat.le_refl 0)).symm
  | n + 1 => by
    have lt : e % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
    unfold fromLoop
    split
    · rename_i h
      rw [h]
      exact ((mle_congr fun x _ => flag_true (Nat.zero_le x)).trans (mle_const r 1 _)).symm
    · rw [fromLoop_eq r e n, Nat.mod_pow_succ]
      rcases Nat.mod_two_eq_zero_or_one (e / 2 ^ n) with b | b <;> rw [b]
      · rw [ite_eq_right (by decide), mle_step (fun x => flag (e % 2 ^ n ≤ x)) (fun _ => 1)
          (fun x _ => flag_congr (by omega)) (fun x _ => flag_true (by omega)), mle_const]
        grobner
      · rw [ite_eq_left rfl, mle_step (fun _ => 0) (fun x => flag (e % 2 ^ n ≤ x))
          (fun x _ => flag_false (by omega)) (fun x _ => flag_congr (by omega)), mle_const]
        grobner

theorem from_point_eq_mle (r : Nat → Ef) (n e : Nat) :
    fromPoint r n e = mle r n fun x => flag (e ≤ x) := by
  unfold fromPoint
  split
  · rename_i h
    have : 2 ^ n ≤ e := Nat.le_of_not_lt fun lt => h (Nat.div_eq_of_lt lt)
    exact (mle_zero fun x hx => flag_false (by omega)).symm
  · rename_i h
    have h : e / 2 ^ n = 0 := Decidable.not_not.1 h
    have := (Nat.div_eq_zero_iff.1 h).resolve_left (Nat.ne_of_gt (Nat.two_pow_pos n))
    rw [fromLoop_eq, Nat.mod_eq_of_lt this]

private theorem weight_eq : ∀ b, weight b = 2 ^ b % 3
  | 0 => rfl
  | b + 1 => by rw [weight, weight_eq b, Nat.pow_succ]; omega

/-- Residue of a value with bit `b` set. -/
private theorem residue_shift {x b i : Nat} (hi : i < 3) :
    (x + 2 ^ b) % 3 = i ↔ x % 3 = (i + 3 - weight b) % 3 := by
  rw [weight_eq]
  omega

private theorem allMod_eq (r : Nat → Ef) (ends : List Nat) : ∀ b,
    (b = 0 ∨ ∃ e ∈ ends, e / 2 ^ b ≠ 0) → ∀ i < 3,
      allMod r ends b i = mle r b fun x => flag (x % 3 = i)
  | 0, _, i, hi => by
    show (if i = 0 then (1 : Ef) else 0) = flag (0 % 3 = i)
    exact flag_congr (by omega)
  | b + 1, h, i, hi => by
    obtain ⟨e, mem, he⟩ := h.resolve_left (Nat.succ_ne_zero b)
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul] at he
    have on : (ends.any fun e => e / 2 ^ b / 2 ≠ 0) = true :=
      List.any_eq_true.2 ⟨e, mem, decide_eq_true he⟩
    have ih := allMod_eq r ends b (.inr ⟨e, mem, fun z => he (by rw [z])⟩)
    rw [allMod, ite_eq_left on, ih i hi, ih _ (Nat.mod_lt _ (by decide))]
    exact (mle_step _ _ (fun _ _ => rfl) fun x _ => flag_congr (residue_shift hi)).symm

private theorem belowMod_eq (r : Nat → Ef) {ends : List Nat} {e : Nat} (mem : e ∈ ends) :
    ∀ b, ∀ i < 3, belowMod r ends e b i = mle r b fun x => flag (x < e % 2 ^ b ∧ x % 3 = i)
  | 0, i, _ => (flag_false fun h => absurd h.1 (by rw [Nat.pow_zero, Nat.mod_one]; decide)).symm
  | b + 1, i, hi => by
    have lt : e % 2 ^ b < 2 ^ b := Nat.mod_lt _ (Nat.two_pow_pos b)
    have ih := belowMod_eq r mem b
    unfold belowMod
    rw [Nat.mod_pow_succ]
    rcases Nat.mod_two_eq_zero_or_one (e / 2 ^ b) with h | h <;> rw [h]
    · rw [ite_eq_right (by decide), mle_step (fun x => flag (x < e % 2 ^ b ∧ x % 3 = i))
        (fun _ => 0) (fun x _ => flag_congr (by omega)) (fun x _ => flag_false (by omega)),
        mle_const, ← ih i hi]
      split
      · grobner
      · rename_i zero
        have zero : e % 2 ^ b = 0 := Decidable.not_not.1 zero
        have : belowMod r ends e b i = 0 := by
          rw [ih i hi, zero]
          exact mle_zero fun x _ => flag_false (by omega)
        rw [this]
        grobner
    · rw [ite_eq_left rfl, ih _ (Nat.mod_lt _ (by decide)),
        allMod_eq r ends b (.inr ⟨e, mem, fun z => by rw [z] at h; exact absurd h (by decide)⟩) i hi]
      refine (mle_step _ _ (fun x _ => flag_congr (by omega)) fun x _ => flag_congr ?_).symm
      rw [residue_shift hi]
      exact and_congr_left fun _ => by omega

theorem below_mod_eq_mle (r : Nat → Ef) {ends : List Nat} {e n i : Nat} (mem : e ∈ ends)
    (he : e < 2 ^ n) (hi : i < 3) :
    belowMod r ends e n i = mle r n fun x => flag (x < e ∧ x % 3 = i) := by
  rw [belowMod_eq r mem n i hi, Nat.mod_eq_of_lt he]

private theorem horner_eq (r : Nat → Ef) :
    ∀ n v, horner r n v = v * ((2 ^ n : Nat) : Ef) + mle r n fun x => (x : Ef)
  | 0, v => by
    show v = v * 1 + 0
    grobner
  | n + 1, v => by
    have shift : (mle r n fun x => ((x + 2 ^ n : Nat) : Ef)) =
        (mle r n fun x => (x : Ef)) + ((2 ^ n : Nat) : Ef) := by
      rw [mle_congr fun x _ => Semiring.natCast_add x (2 ^ n), mle_add, mle_const]
    rw [horner, horner_eq r n, mle, shift, Nat.pow_succ, Semiring.natCast_mul]
    grobner

/-- A factor `r 0` selects the odd rows of a function of pairs of rows. -/
private theorem mle_odd (r : Nat → Ef) : ∀ n (f : Nat → Ef), (∀ k, f (2 * k) = f (2 * k + 1)) →
    mle r (n + 1) f * r 0 = mle r (n + 1) fun x => if x % 2 = 1 then f x else 0
  | 0, f, h => by
    have h : f 0 = f 1 := h 0
    show ((1 - r 0) * f 0 + r 0 * f (0 + 2 ^ 0)) * r 0 = (1 - r 0) * 0 + r 0 * f (0 + 2 ^ 0)
    show ((1 - r 0) * f 0 + r 0 * f 1) * r 0 = (1 - r 0) * 0 + r 0 * f 1
    grobner
  | n + 1, f, h => by
    have ih := mle_odd r n
    have shifted := ih (fun x => f (x + 2 ^ (n + 1))) fun k => by
      have := h (k + 2 ^ n)
      rw [Nat.mul_add] at this
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ n), this]
      congr 1
      omega
    rw [mle_step (r := r) (n := n + 1) (f := f) f (fun x => f (x + 2 ^ (n + 1)))
        (fun _ _ => rfl) (fun _ _ => rfl),
      mle_step (r := r) (n := n + 1) (f := fun x => if x % 2 = 1 then f x else 0)
        (fun x => if x % 2 = 1 then f x else 0)
        (fun x => if x % 2 = 1 then f (x + 2 ^ (n + 1)) else 0) (fun _ _ => rfl) fun x _ => by
          rw [Nat.pow_succ, Nat.add_mul_mod_self_right], ← shifted, ← ih f h]
    grobner

/-! ## Selectors at a verifier point -/

namespace Layout

/-- `selectors_at_point`. -/
def selectorsAtPoint (l : Layout) (r : Nat → Ef) (i : Nat) : Ef :=
  let n := l.rowLog
  let start := l.hash + l.transcript
  let ends := [3 * l.hash, 3 * start, 3 * (start + l.chain)]
  let below e := belowMod r ends e n 2
  let rows j := belowMod r [3 * l.permutations] (3 * l.permutations) n j
  let at' row := rowAtPoint r row n
  let from' := fromPoint r n
  let first := l.memoryStart
  match i with
  | 0 | 1 | 2 => rows i
  | 3 => below (3 * l.hash)
  | 4 => below (3 * start) - below (3 * l.hash)
  | 5 => below (3 * (start + l.chain)) - below (3 * start)
  | 6 => rows 2 - (below (3 * start) + at' (3 * start + 2))
  | 7 => at' 2
  | 8 => at' (3 * l.hash + 2)
  | 9 => (from' l.programStart - from' l.extStart) -
      (from' l.programStart - from' l.extStart) * r 0
  | 10 => (from' l.programStart - from' l.extStart) * r 0
  | 11 => (from' l.extStart - from' l.digitsStart) -
      (from' l.extStart - from' l.digitsStart) * r 0
  | 12 => (from' l.extStart - from' l.digitsStart) * r 0
  | 13 => from' l.digitsStart - from' l.equalityStart
  | 14 => from' l.equalityStart - from' l.dotsStart
  | 15 => from' l.dotsStart - from' l.sboxesStart
  | 16 => from' l.sboxesStart - from' l.gatesStart
  | 17 => from' l.gatesStart - from' l.memoryStart
  | 18 => from' l.memoryStart - from' l.usedRows
  | 19 =>
    if 0 < l.constants then
      from' l.memoryStart - (from' (first + 1 + l.constants) + at' first)
    else 0
  | 20 => at' first
  | 21 => at' 0
  | 22 => at' (l.rows - 1)
  | _ => horner r n 0

/-- The order of all block boundaries of a valid layout. -/
theorem Valid.order {l : Layout} (h : l.Valid) :
    3 * l.permutations ≤ l.programStart ∧ l.programStart ≤ l.extStart ∧
    l.extStart ≤ l.digitsStart ∧ l.digitsStart ≤ l.equalityStart ∧
    l.equalityStart ≤ l.dotsStart ∧ l.dotsStart ≤ l.sboxesStart ∧
    l.sboxesStart ≤ l.gatesStart ∧ l.gatesStart ≤ l.memoryStart ∧
    l.memoryStart + l.constants < l.usedRows ∧ l.usedRows ≤ l.rows ∧
    l.programStart % 2 = 0 ∧ l.extStart % 2 = 0 ∧ l.digitsStart % 2 = 0 ∧
    l.permutations = 1 + l.hash + l.transcript + l.chain := by
  obtain ⟨-, -, -, -, used, memory, -⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, used, ?_, ?_, ?_, rfl⟩ <;>
    simp only [usedRows, memoryStart, gatesStart, sboxesStart, dotsStart, equalityStart,
      digitsStart, extStart, programStart] <;> omega

private theorem mle_range {r : Nat → Ef} {n a b : Nat} (h : a ≤ b) :
    fromPoint r n a - fromPoint r n b = mle r n fun x => flag (a ≤ x ∧ x < b) := by
  rw [from_point_eq_mle, from_point_eq_mle, ← mle_sub]
  refine mle_congr fun x _ => ?_
  unfold flag
  split <;> split <;> split <;> first | omega | grobner

private theorem mle_range_odd {r : Nat → Ef} {n a b : Nat} (h : a ≤ b) (ha : a % 2 = 0)
    (hb : b % 2 = 0) : (fromPoint r (n + 1) a - fromPoint r (n + 1) b) * r 0 =
      mle r (n + 1) fun x => flag ((a ≤ x ∧ x < b) ∧ x % 2 = 1) := by
  rw [mle_range h, mle_odd r n _ fun k => flag_congr (by omega)]
  refine mle_congr fun x _ => ?_
  unfold flag
  split <;> split <;> first | rfl | omega | (split <;> first | rfl | omega)

private theorem flag_sub {p q : Prop} [Decidable p] [Decidable q] (h : q → p) :
    flag p - flag q = flag (p ∧ ¬q) := by
  unfold flag
  split <;> split <;> split <;> first | (exfalso; grind) | grobner

private theorem flag_add {p q : Prop} [Decidable p] [Decidable q] (h : ¬(p ∧ q)) :
    flag p + flag q = flag (p ∨ q) := by
  unfold flag
  split <;> split <;> split <;> first | (exfalso; grind) | grobner

/-- The block of a row, by the range of the row. -/
theorem block_cases (l : Layout) (row : Nat) :
    (row < l.extStart ∧ l.block row = some (9 + row % 2)) ∨
    (l.extStart ≤ row ∧ row < l.digitsStart ∧ l.block row = some (11 + row % 2)) ∨
    (l.digitsStart ≤ row ∧ row < l.equalityStart ∧ l.block row = some 13) ∨
    (l.equalityStart ≤ row ∧ row < l.dotsStart ∧ l.block row = some 14) ∨
    (l.dotsStart ≤ row ∧ row < l.sboxesStart ∧ l.block row = some 15) ∨
    (l.sboxesStart ≤ row ∧ row < l.gatesStart ∧ l.block row = some 16) ∨
    (l.gatesStart ≤ row ∧ row < l.memoryStart ∧ l.block row = some 17) ∨
    (l.memoryStart ≤ row ∧ row < l.usedRows ∧ l.block row = some 18) ∨
    (l.usedRows ≤ row ∧ l.block row = none) := by
  generalize e : l.block row = b
  unfold block at e
  by_cases h₀ : row < l.extStart
  · rw [ite_eq_left h₀] at e
    exact .inl ⟨h₀, e.symm⟩
  rw [ite_eq_right h₀] at e
  by_cases h₁ : row < l.digitsStart
  · rw [ite_eq_left h₁] at e
    exact .inr (.inl ⟨Nat.le_of_not_lt h₀, h₁, e.symm⟩)
  rw [ite_eq_right h₁] at e
  by_cases h₂ : row < l.equalityStart
  · rw [ite_eq_left h₂] at e
    exact .inr (.inr (.inl ⟨Nat.le_of_not_lt h₁, h₂, e.symm⟩))
  rw [ite_eq_right h₂] at e
  by_cases h₃ : row < l.dotsStart
  · rw [ite_eq_left h₃] at e
    exact .inr (.inr (.inr (.inl ⟨Nat.le_of_not_lt h₂, h₃, e.symm⟩)))
  rw [ite_eq_right h₃] at e
  by_cases h₄ : row < l.sboxesStart
  · rw [ite_eq_left h₄] at e
    exact .inr (.inr (.inr (.inr (.inl ⟨Nat.le_of_not_lt h₃, h₄, e.symm⟩))))
  rw [ite_eq_right h₄] at e
  by_cases h₅ : row < l.gatesStart
  · rw [ite_eq_left h₅] at e
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨Nat.le_of_not_lt h₄, h₅, e.symm⟩)))))
  rw [ite_eq_right h₅] at e
  by_cases h₆ : row < l.memoryStart
  · rw [ite_eq_left h₆] at e
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨Nat.le_of_not_lt h₅, h₆, e.symm⟩))))))
  rw [ite_eq_right h₆] at e
  by_cases h₇ : row < l.usedRows
  · rw [ite_eq_left h₇] at e
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨Nat.le_of_not_lt h₆, h₇, e.symm⟩)))))))
  rw [ite_eq_right h₇] at e
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨Nat.le_of_not_lt h₇, e.symm⟩)))))))

/-- The rows of each program block. -/
theorem block_iff {l : Layout} (h : l.Valid) (row : Nat) :
    (l.block row = some 9 ↔ row < l.extStart ∧ row % 2 = 0) ∧
    (l.block row = some 10 ↔ row < l.extStart ∧ row % 2 = 1) ∧
    (l.block row = some 11 ↔ (l.extStart ≤ row ∧ row < l.digitsStart) ∧ row % 2 = 0) ∧
    (l.block row = some 12 ↔ (l.extStart ≤ row ∧ row < l.digitsStart) ∧ row % 2 = 1) ∧
    (l.block row = some 13 ↔ l.digitsStart ≤ row ∧ row < l.equalityStart) ∧
    (l.block row = some 14 ↔ l.equalityStart ≤ row ∧ row < l.dotsStart) ∧
    (l.block row = some 15 ↔ l.dotsStart ≤ row ∧ row < l.sboxesStart) ∧
    (l.block row = some 16 ↔ l.sboxesStart ≤ row ∧ row < l.gatesStart) ∧
    (l.block row = some 17 ↔ l.gatesStart ≤ row ∧ row < l.memoryStart) ∧
    (l.block row = some 18 ↔ l.memoryStart ≤ row ∧ row < l.usedRows) := by
  have ⟨_, _, o₁, o₂, o₃, o₄, o₅, o₆, o₇, _⟩ := h.order
  rcases block_cases l row with ⟨c, e⟩ | ⟨b, c, e⟩ | ⟨b, c, e⟩ | ⟨b, c, e⟩ | ⟨b, c, e⟩ | ⟨b, c, e⟩ |
      ⟨b, c, e⟩ | ⟨b, c, e⟩ | ⟨b, e⟩ <;>
    rw [e] <;> clear e h <;> simp only [Option.some.injEq, reduceCtorEq, true_iff, false_iff] <;> omega

/-! The equivalences between the flags of a closed form and those of a selector are in lemmas of their
own, because `omega` is fast only if it has few facts. -/

private theorem rows_iff {c s a b x : Nat} (h : c ≤ s) (h' : s ≤ a) :
    (a ≤ x ∧ x < b) ↔ ¬x < c ∧ s ≤ x ∧ a ≤ x ∧ x < b := by omega

private theorem even_iff {c s a b x : Nat} (h : c ≤ s) (h' : s ≤ a) :
    ((a ≤ x ∧ x < b) ∧ ¬((a ≤ x ∧ x < b) ∧ x % 2 = 1)) ↔
      ¬x < c ∧ s ≤ x ∧ (a ≤ x ∧ x < b) ∧ x % 2 = 0 := by omega

private theorem odd_iff {c s a b x : Nat} (h : c ≤ s) (h' : s ≤ a) :
    ((a ≤ x ∧ x < b) ∧ x % 2 = 1) ↔ ¬x < c ∧ s ≤ x ∧ (a ≤ x ∧ x < b) ∧ x % 2 = 1 := by omega

private theorem first_even_iff {c s b x : Nat} (h : c ≤ s) :
    ((s ≤ x ∧ x < b) ∧ ¬((s ≤ x ∧ x < b) ∧ x % 2 = 1)) ↔ ¬x < c ∧ s ≤ x ∧ x < b ∧ x % 2 = 0 := by omega

private theorem first_odd_iff {c s b x : Nat} (h : c ≤ s) :
    ((s ≤ x ∧ x < b) ∧ x % 2 = 1) ↔ ¬x < c ∧ s ≤ x ∧ x < b ∧ x % 2 = 1 := by omega

/-- The third rows of the hash, the transcript, the start of a chain and the chains. -/
private theorem third_iff {h t c n x : Nat} (e : n = 1 + h + t + c) :
    (x < 3 * h ∧ x % 3 = 2 ↔ (x < 3 * n ∧ x % 3 = 2) ∧ x / 3 < h) ∧
    ((x < 3 * (h + t) ∧ x % 3 = 2) ∧ ¬(x < 3 * h ∧ x % 3 = 2) ↔
      (x < 3 * n ∧ x % 3 = 2) ∧ h ≤ x / 3 ∧ x / 3 < h + t) ∧
    ((x < 3 * (h + t + c) ∧ x % 3 = 2) ∧ ¬(x < 3 * (h + t) ∧ x % 3 = 2) ↔
      (x < 3 * n ∧ x % 3 = 2) ∧ h + t ≤ x / 3 ∧ x / 3 < h + t + c) ∧
    ((x < 3 * n ∧ x % 3 = 2) ∧ ¬((x < 3 * (h + t) ∧ x % 3 = 2) ∨ x = 3 * (h + t) + 2) ↔
      (x < 3 * n ∧ x % 3 = 2) ∧ h + t < x / 3) ∧
    (x = 2 ↔ (x < 3 * n ∧ x % 3 = 2) ∧ x / 3 = 0) ∧
    (x = 3 * h + 2 ↔ (x < 3 * n ∧ x % 3 = 2) ∧ x / 3 = h) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The closed forms of the program and memory blocks. -/
private theorem blocks_at_point {l : Layout} (h : l.Valid) (r : Nat → Ef) {i : Nat} (low : 9 ≤ i)
    (high : i < 19) : l.selectorsAtPoint r i = mle r l.rowLog fun row => l.selectorsAtRow row i := by
  have ⟨c, o₁, o₂, o₃, o₄, o₅, o₆, o₇, o₈, _, even₁, even₂, even₃, _⟩ := h.order
  have s₂ := Nat.le_trans o₁ o₂
  have s₃ := Nat.le_trans s₂ o₃
  have s₄ := Nat.le_trans s₃ o₄
  have s₅ := Nat.le_trans s₄ o₅
  have s₆ := Nat.le_trans s₅ o₆
  have s₇ := Nat.le_trans s₆ o₇
  have memory : l.memoryStart ≤ l.usedRows := Nat.le_add_right _ _
  have range (a b : Nat) (le : a ≤ b) := mle_range (r := r) (n := l.rowLog) le
  have odd (a b : Nat) (le : a ≤ b) (ha : a % 2 = 0) (hb : b % 2 = 0) :
      (fromPoint r l.rowLog a - fromPoint r l.rowLog b) * r 0 =
        mle r l.rowLog fun x => flag ((a ≤ x ∧ x < b) ∧ x % 2 = 1) := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 8) h.1.1))
    rw [hn]
    exact mle_range_odd le ha hb
  -- The selector of a block is the flag of its rows.
  have set {i : Nat} {p q : Nat → Prop} [∀ x, Decidable (p x)] [∀ x, Decidable (l.isSet x i)]
      (same : ∀ x, l.isSet x i ↔ ¬x < 3 * l.permutations ∧ l.programStart ≤ x ∧ l.block x = some i)
      (block : ∀ x, l.block x = some i ↔ q x)
      (rows : ∀ x, p x ↔ ¬x < 3 * l.permutations ∧ l.programStart ≤ x ∧ q x) :
      mle r l.rowLog (fun x => flag (p x)) = mle r l.rowLog fun x => flag (l.isSet x i) :=
    mle_congr fun x _ => flag_congr (by rw [same, block, rows])
  have blocks := block_iff h
  match i, low, high with
  | 9, _, _ =>
    refine (congr (congrArg HSub.hSub (range _ _ o₁)) (odd _ _ o₁ even₁ even₂)).trans ?_
    rw [← mle_sub]
    exact (mle_congr fun x _ => flag_sub And.left).trans
      (set (fun _ => .rfl) (fun x => (blocks x).1) fun _ => first_even_iff c)
  | 10, _, _ =>
    exact (odd _ _ o₁ even₁ even₂).trans
      (set (fun _ => .rfl) (fun x => (blocks x).2.1) fun _ => first_odd_iff c)
  | 11, _, _ =>
    refine (congr (congrArg HSub.hSub (range _ _ o₂)) (odd _ _ o₂ even₂ even₃)).trans ?_
    rw [← mle_sub]
    exact (mle_congr fun x _ => flag_sub And.left).trans
      (set (fun _ => .rfl) (fun x => (blocks x).2.2.1) fun _ => even_iff c o₁)
  | 12, _, _ =>
    exact (odd _ _ o₂ even₂ even₃).trans
      (set (fun _ => .rfl) (fun x => (blocks x).2.2.2.1) fun _ => odd_iff c o₁)
  | 13, _, _ =>
    exact (range _ _ o₃).trans
      (set (fun _ => .rfl) (fun x => (blocks x).2.2.2.2.1) fun _ => rows_iff c s₂)
  | 14, _, _ =>
    exact (range _ _ o₄).trans
      (set (fun _ => .rfl) (fun x => (blocks x).2.2.2.2.2.1) fun _ => rows_iff c s₃)
  | 15, _, _ =>
    exact (range _ _ o₅).trans
      (set (fun _ => .rfl) (fun x => (blocks x).2.2.2.2.2.2.1) fun _ => rows_iff c s₄)
  | 16, _, _ =>
    exact (range _ _ o₆).trans
      (set (fun _ => .rfl) (fun x => (blocks x).2.2.2.2.2.2.2.1) fun _ => rows_iff c s₅)
  | 17, _, _ =>
    exact (range _ _ o₇).trans
      (set (fun _ => .rfl) (fun x => (blocks x).2.2.2.2.2.2.2.2.1) fun _ => rows_iff c s₆)
  | 18, _, _ =>
    exact (range _ _ memory).trans
      (set (fun _ => .rfl) (fun x => (blocks x).2.2.2.2.2.2.2.2.2) fun _ => rows_iff c s₇)

  | _ + 19, _, high => exact absurd high (by omega)

/-- Every closed form is the multilinear extension of its selector. -/
theorem selectors_at_point_eq_mle {l : Layout} (h : l.Valid) (r : Nat → Ef) {i : Nat}
    (hi : i < Sel.COUNT) :
    l.selectorsAtPoint r i = mle r l.rowLog fun row => l.selectorsAtRow row i := by
  by_cases block : 9 ≤ i ∧ i < 19
  · exact blocks_at_point h r block.1 block.2
  have ⟨first, top⟩ : 3 * l.permutations < l.rows ∧ l.memoryStart + l.constants < l.rows := by
    have := h.order
    omega
  have perm : l.permutations = 1 + l.hash + l.transcript + l.chain := rfl
  have one (row : Nat) (lt : row < l.rows) := row_at_point_eq_mle r (n := l.rowLog) lt
  have residue (ends : List Nat) (e i : Nat) (mem : e ∈ ends) (lt : e < l.rows) (hi : i < 3) :=
    below_mod_eq_mle r (n := l.rowLog) mem lt hi
  have perms (i : Nat) (hi : i < 3) := residue [3 * l.permutations] _ i List.mem_cons_self first hi
  have third (e : Nat) (mem : e ∈ [3 * l.hash, 3 * (l.hash + l.transcript),
      3 * (l.hash + l.transcript + l.chain)]) (lt : e < l.rows) := residue _ e 2 mem lt (by decide)
  have e0 := third (3 * l.hash) List.mem_cons_self (by omega)
  have e1 := third (3 * (l.hash + l.transcript))
    (List.mem_cons_of_mem _ List.mem_cons_self) (by omega)
  have e2 := third (3 * (l.hash + l.transcript + l.chain))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by omega)
  have rows (x : Nat) := third_iff (x := x) perm
  match i, hi with
  | 0, _ => exact (perms 0 (by decide)).trans (mle_congr fun x _ => rfl)
  | 1, _ => exact (perms 1 (by decide)).trans (mle_congr fun x _ => rfl)
  | 2, _ => exact (perms 2 (by decide)).trans (mle_congr fun x _ => rfl)
  | 3, _ => exact e0.trans (mle_congr fun x _ => flag_congr (rows x).1)
  | 4, _ =>
    refine (congr (congrArg HSub.hSub e1) e0).trans ?_
    rw [← mle_sub]
    exact mle_congr fun x _ => (flag_sub fun c => ⟨by omega, c.2⟩).trans (flag_congr (rows x).2.1)
  | 5, _ =>
    refine (congr (congrArg HSub.hSub e2) e1).trans ?_
    rw [← mle_sub]
    exact mle_congr fun x _ => (flag_sub fun c => ⟨by omega, c.2⟩).trans (flag_congr (rows x).2.2.1)
  | 6, _ =>
    refine (congr (congrArg HSub.hSub (perms 2 (by decide)))
      (congr (congrArg HAdd.hAdd e1) (one (3 * (l.hash + l.transcript) + 2) (by omega)))).trans ?_
    rw [← mle_add, ← mle_sub]
    refine mle_congr fun x _ => ?_
    rw [flag_add (by omega), flag_sub (by omega)]
    exact flag_congr (rows x).2.2.2.1
  | 7, _ => exact (one 2 (by omega)).trans (mle_congr fun x _ => flag_congr (rows x).2.2.2.2.1)
  | 8, _ =>
    exact (one (3 * l.hash + 2) (by omega)).trans (mle_congr fun x _ => flag_congr (rows x).2.2.2.2.2)
  | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ =>
    exact absurd ⟨by decide, by decide⟩ block
  | 19, _ =>
    show (if 0 < l.constants then fromPoint r l.rowLog l.memoryStart -
      (fromPoint r l.rowLog (l.memoryStart + 1 + l.constants) +
        rowAtPoint r l.memoryStart l.rowLog) else 0) = _
    split
    · rw [from_point_eq_mle, from_point_eq_mle, one _ (by omega), ← mle_add, ← mle_sub]
      refine mle_congr fun x _ => ?_
      rw [flag_add (by omega), flag_sub (by omega)]
      refine flag_congr ?_
      show _ ↔ _ ∧ _
      omega
    · refine (mle_zero fun x _ => flag_false ?_).symm
      show ¬(_ ∧ _)
      omega
  | 20, _ => exact (one l.memoryStart (by omega)).trans (mle_congr fun x _ => rfl)
  | 21, _ => exact (one 0 (by omega)).trans (mle_congr fun x _ => rfl)
  | 22, _ =>
    refine (one (l.rows - 1) (by omega)).trans (mle_congr fun x _ => flag_congr ?_)
    show _ ↔ x + 1 = l.rows
    omega
  | 23, _ =>
    refine (horner_eq r l.rowLog 0).trans ?_
    rw [Semiring.zero_mul, Semiring.add_comm, Semiring.add_zero]
    exact mle_congr fun x _ => rfl
  | _ + 24, hi => exact absurd hi (by unfold Sel.COUNT; omega)

/-- On the hypercube the closed forms take the values of the row. -/
theorem selectors_at_point_eq_row {l : Layout} (h : l.Valid) {row i : Nat} (hr : row < l.rows)
    (hi : i < Sel.COUNT) : l.selectorsAtPoint (bits row) i = l.selectorsAtRow row i := by
  rw [selectors_at_point_eq_mle h _ hi]
  exact mle_at_row (fun row => l.selectorsAtRow row i) hr

end Layout

end Rvm
