import GkrKeccak.PairedOpening
import GkrKeccak.Simulator

/-!
The field of the protocol, as in `adapters/leanvm-verifier/src/field.rs`:
`K = GF(2)[x] / (x^64 + x^4 + x^3 + x + 1)` and `E = K[y] / (y^3 + y + 1)`. The construction has
five steps:

* `Poly2` holds the polynomials over `GF(2)` as natural numbers, with the ring laws, division with
  remainder and the extended Euclidean algorithm.
* `QuotField` is the quotient by an irreducible polynomial `p`. Euclid's algorithm gives the
  inverses. Multiplication by a nonzero element permutes the nonzero elements, so
  `u^(2^(deg p)) = u` for every `u`.
* `rabin_64` is Rabin's irreducibility test for degree 64. The kernel computes its two conditions
  for the modulus of `field.rs`, which gives the field `K64`.
* `Cubic` adjoins a root of `y^3 + y + 1` to a field without one. `cubic_no_root_in_K64` shows that
  `K64` has none, which gives the field `E192` with `2^192` elements.
* The theorems on the ring switch, the paired opening, the root events and the simulator are then
  stated for `K64` and `E192`, without hypotheses on the field.

The lists of all field elements are never computed. This module is constructive.
-/
namespace GkrKeccak.ProtocolField
open ZK ZK.BinarySpace ZK.Char2Field Piop RingSwitch

/-! ## Polynomials over `GF(2)` -/

/-- A polynomial over `GF(2)`. Bit `i` of the number is the coefficient of `x^i`. -/
structure Poly2 where
  bits : Nat
  deriving DecidableEq

namespace Poly2

private theorem ext {a b : Poly2} (h : a.bits = b.bits) : a = b := congrArg Poly2.mk h

/-- Carry-less product of `a` and the low `n` bits of `b`, by Horner's rule. -/
def clmul : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, a, b => (if b.testBit 0 then a else 0) ^^^ (clmul n a (b >>> 1)) <<< 1

instance : Zero Poly2 := ⟨⟨0⟩⟩
instance : One Poly2 := ⟨⟨1⟩⟩
instance : Add Poly2 := ⟨fun a b => ⟨a.bits ^^^ b.bits⟩⟩
instance : Mul Poly2 := ⟨fun a b => ⟨clmul (b.bits.log2 + 1) a.bits b.bits⟩⟩
instance : Dvd Poly2 := ⟨fun a b => ∃ c, b = a * c⟩

/-- The indeterminate `x`. -/
def X : Poly2 := ⟨2⟩

/-- The degree, with `deg 0 = 0`. -/
def deg (a : Poly2) : Nat := a.bits.log2

private theorem bits_add (a b : Poly2) : (a + b).bits = a.bits ^^^ b.bits := rfl
private theorem bits_mul (a b : Poly2) :
    (a * b).bits = clmul (b.bits.log2 + 1) a.bits b.bits := rfl

theorem zero_add (a : Poly2) : 0 + a = a := Poly2.ext (Nat.zero_xor _)
theorem add_comm (a b : Poly2) : a + b = b + a := Poly2.ext (Nat.xor_comm ..)
theorem add_assoc (a b c : Poly2) : (a + b) + c = a + (b + c) := Poly2.ext (Nat.xor_assoc ..)
theorem add_self (a : Poly2) : a + a = 0 := Poly2.ext (Nat.xor_self _)

/-- Addition makes the polynomials a space over `GF(2)`, with the lemmas of `Char2Field`. -/
instance : BinarySpace Poly2 where
  zero_add := zero_add
  add_comm := add_comm
  add_assoc := add_assoc
  add_self := add_self

/-! ### The product is bilinear, and multiplication by `x` is a shift -/

private theorem clmul_zero_left (n b : Nat) : clmul n 0 b = 0 := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => rw [clmul, ih, ite_self]; rfl

private theorem clmul_zero_right (n a : Nat) : clmul n a 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [clmul, Nat.zero_shiftRight, ih, Nat.zero_testBit, Nat.zero_shiftLeft, Nat.xor_zero]
    rfl

private theorem xor_four (a b c d : Nat) : (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  rw [Nat.xor_assoc, Nat.xor_assoc, ← Nat.xor_assoc b, Nat.xor_comm b c, Nat.xor_assoc c]

private theorem clmul_xor_right (n a b c : Nat) :
    clmul n a (b ^^^ c) = clmul n a b ^^^ clmul n a c := by
  induction n generalizing b c with
  | zero => exact (Nat.xor_self 0).symm
  | succ n ih =>
    rw [clmul, clmul, clmul, Nat.shiftRight_xor_distrib, ih, Nat.shiftLeft_xor_distrib, xor_four,
      Nat.testBit_xor]
    congr 1
    cases b.testBit 0 <;> cases c.testBit 0
    · exact (Nat.xor_self 0).symm
    · exact (Nat.zero_xor a).symm
    · exact (Nat.xor_zero a).symm
    · exact (Nat.xor_self a).symm

private theorem clmul_xor_left (n a a' b : Nat) :
    clmul n (a ^^^ a') b = clmul n a b ^^^ clmul n a' b := by
  induction n generalizing b with
  | zero => exact (Nat.xor_self 0).symm
  | succ n ih =>
    rw [clmul, clmul, clmul, ih, Nat.shiftLeft_xor_distrib, xor_four]
    congr 1
    cases b.testBit 0
    · exact (Nat.xor_self 0).symm
    · rfl

private theorem clmul_shift_left (n a b : Nat) : clmul n (a <<< 1) b = clmul n a b <<< 1 := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [clmul, clmul, ih, Nat.shiftLeft_xor_distrib]
    cases b.testBit 0
    · show 0 ^^^ _ = 0 <<< 1 ^^^ _; rw [Nat.zero_shiftLeft]
    · rfl

/-- More steps than bits of `b` change nothing. -/
private theorem clmul_fuel (n a b : Nat) (h : b < 2^n) : clmul n a b = clmul (b.log2 + 1) a b := by
  have step : ∀ m n b, b < 2^m → b < 2^n → clmul m a b = clmul n a b := by
    intro m
    induction m with
    | zero =>
      intro n b hb _
      have : b = 0 := Nat.lt_one_iff.mp hb
      subst this
      rw [clmul_zero_right, clmul_zero_right]
    | succ m ih =>
      intro n b hb hn
      cases n with
      | zero =>
        have : b = 0 := Nat.lt_one_iff.mp hn
        subst this
        rw [clmul_zero_right, clmul_zero_right]
      | succ n =>
        have half (k : Nat) (hk : b < 2^(k+1)) : b >>> 1 < 2^k := by
          rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
          rw [Nat.pow_succ] at hk
          omega
        rw [clmul, clmul, ih n _ (half m hb) (half n hn)]
  exact step _ _ _ h Nat.lt_log2_self

private theorem max_bound (b c : Nat) : ∃ n, b < 2^n ∧ c < 2^n :=
  ⟨b + c, Nat.lt_of_le_of_lt (Nat.le_add_right b c) Nat.lt_two_pow_self,
    Nat.lt_of_le_of_lt (Nat.le_add_left c b) Nat.lt_two_pow_self⟩

theorem mul_add (a b c : Poly2) : a * (b + c) = a * b + a * c := by
  apply Poly2.ext
  obtain ⟨n, hb, hc⟩ := max_bound b.bits c.bits
  rw [bits_add, bits_mul, bits_mul, bits_mul, bits_add, ← clmul_fuel n _ _ hb,
    ← clmul_fuel n _ _ hc, ← clmul_fuel n _ _ (Nat.xor_lt_two_pow hb hc), clmul_xor_right]

theorem add_mul (a b c : Poly2) : (a + b) * c = a * c + b * c :=
  Poly2.ext (clmul_xor_left ..)

theorem mul_zero (a : Poly2) : a * 0 = 0 := Poly2.ext (clmul_zero_right ..)
theorem zero_mul (a : Poly2) : 0 * a = 0 := Poly2.ext (clmul_zero_left ..)

theorem mul_one (a : Poly2) : a * 1 = a := by
  apply Poly2.ext
  show a.bits ^^^ 0 <<< 1 = a.bits
  rw [Nat.zero_shiftLeft, Nat.xor_zero]

/-- `x a`. -/
def shift (a : Poly2) : Poly2 := ⟨a.bits <<< 1⟩

private theorem shift_mul (a b : Poly2) : shift a * b = shift (a * b) :=
  Poly2.ext (clmul_shift_left ..)

private theorem mul_shift (a b : Poly2) : a * shift b = shift (a * b) := by
  apply Poly2.ext
  have small : b.bits <<< 1 < 2^(b.bits.log2 + 1 + 1) := by
    have : b.bits < 2^(b.bits.log2 + 1) := Nat.lt_log2_self
    rw [Nat.shiftLeft_eq, Nat.pow_succ 2 (_ + 1)]
    omega
  show clmul ((b.bits <<< 1).log2 + 1) a.bits (b.bits <<< 1) = clmul _ a.bits b.bits <<< 1
  rw [← clmul_fuel _ _ _ small, clmul]
  have even : (b.bits <<< 1).testBit 0 = false := by rw [Nat.testBit_shiftLeft]; rfl
  rw [even, Nat.shiftLeft_shiftRight]
  exact Nat.zero_xor _

/-- Every polynomial comes from 0 and 1 by sums and multiplication by `x`. -/
private theorem induct {motive : Poly2 → Prop} (zero : motive 0) (one : motive 1)
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (shift : ∀ a, motive a → motive (shift a)) (a : Poly2) : motive a := by
  obtain ⟨n⟩ := a
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases Nat.decEq n 0 with
    | isTrue h => subst h; exact zero
    | isFalse h =>
      have half := shift _ (ih (n / 2) (by omega))
      have split : (⟨n⟩ : Poly2) = Poly2.shift ⟨n / 2⟩ + ⟨n % 2⟩ := by
        apply Poly2.ext
        apply Nat.eq_of_testBit_eq
        intro i
        show n.testBit i = ((n / 2) <<< 1 ^^^ n % 2).testBit i
        rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
        cases i with
        | zero =>
          rw [Nat.testBit_zero, Nat.testBit_zero (n % 2), Nat.mod_mod]
          exact (Bool.false_xor _).symm
        | succ i =>
          rw [Nat.testBit_add_one, Nat.testBit_add_one (n % 2),
            Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), Nat.zero_testBit, Bool.xor_false,
            Nat.add_sub_cancel, decide_eq_true (Nat.le_add_left 1 i), Bool.true_and]
      rw [split]
      refine add _ _ half ?_
      rcases Nat.mod_two_eq_zero_or_one n with e | e <;> rw [e]
      · exact zero
      · exact one

private theorem shift_add (a b : Poly2) : shift (a + b) = shift a + shift b :=
  Poly2.ext Nat.shiftLeft_xor_distrib

theorem one_mul (a : Poly2) : 1 * a = a := by
  induction a using induct with
  | zero => exact mul_zero 1
  | one => exact mul_one 1
  | add a b ha hb => rw [mul_add, ha, hb]
  | shift a ha => rw [mul_shift, ha]

theorem mul_assoc (a b c : Poly2) : (a * b) * c = a * (b * c) := by
  induction c using induct with
  | zero => rw [mul_zero, mul_zero, mul_zero]
  | one => rw [mul_one, mul_one]
  | add c d hc hd => rw [mul_add, mul_add, mul_add, hc, hd]
  | shift c hc => rw [mul_shift, mul_shift, mul_shift, hc]

theorem mul_comm (a b : Poly2) : a * b = b * a := by
  induction b using induct with
  | zero => rw [mul_zero, zero_mul]
  | one => rw [mul_one, one_mul]
  | add b c hb hc => rw [mul_add, add_mul, hb, hc]
  | shift b hb => rw [mul_shift, shift_mul, hb]

/-! ### The degree -/

/-- Bit `k` is the leading bit of `a`. -/
private def Lead (a k : Nat) : Prop := a.testBit k = true ∧ a < 2^(k+1)

private theorem Lead.log2 {a k : Nat} (h : Lead a k) : a ≠ 0 ∧ a.log2 = k := by
  have ge := Nat.ge_two_pow_of_testBit h.1
  have ne : a ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos k) ge)
  exact ⟨ne, (Nat.log2_eq_iff ne).mpr ⟨ge, h.2⟩⟩

private theorem lead_log2 {a : Nat} (h : a ≠ 0) : Lead a a.log2 := by
  refine ⟨?_, Nat.lt_log2_self⟩
  have ge := Nat.log2_self_le h
  have lt : a < 2^(a.log2 + 1) := Nat.lt_log2_self
  rw [Nat.pow_succ] at lt
  rw [Nat.testBit_eq_decide_div_mod_eq,
    Nat.div_eq_of_lt_le (k := 1) (by rwa [Nat.one_mul]) (by rw [Nat.mul_comm]; exact lt)]
  rfl

private theorem clmul_lead (n : Nat) {a b m k : Nat} (ha : Lead a m) (hb : Lead b k)
    (hn : b < 2^n) : Lead (clmul n a b) (m + k) := by
  induction n generalizing b k with
  | zero => exact absurd (Nat.lt_one_iff.mp hn) hb.log2.1
  | succ n ih =>
    rw [clmul]
    cases k with
    | zero =>
      have one : b = 1 := by
        have := hb.2
        have := hb.log2.1
        omega
      subst one
      show Lead (a ^^^ clmul n a 0 <<< 1) m
      rwa [clmul_zero_right, Nat.zero_shiftLeft, Nat.xor_zero]
    | succ k =>
      have half : b >>> 1 = b / 2 := by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
      have rest : Lead (clmul n a (b >>> 1)) (m + k) := by
        refine ih ⟨?_, ?_⟩ ?_
        · rw [half, ← Nat.testBit_add_one]; exact hb.1
        · have := hb.2; rw [half]; rw [Nat.pow_succ] at this; omega
        · rw [half]; rw [Nat.pow_succ] at hn; omega
      have small : (if b.testBit 0 then a else 0) < 2^(m + (k + 1)) := by
        split
        · exact Nat.lt_of_lt_of_le ha.2 (Nat.pow_le_pow_right (by decide) (by omega))
        · exact Nat.two_pow_pos _
      constructor
      · rw [Nat.testBit_xor, Nat.testBit_lt_two_pow small, Nat.testBit_shiftLeft, Bool.false_xor,
          decide_eq_true (by omega), Bool.true_and]
        exact rest.1
      · refine Nat.xor_lt_two_pow (Nat.lt_of_lt_of_le small
          (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))) ?_
        have := rest.2
        rw [Nat.shiftLeft_eq, Nat.pow_succ 2 (m + (k + 1))]
        exact Nat.mul_lt_mul_of_pos_right this (by decide)

private theorem bits_ne_zero {a : Poly2} (h : a ≠ 0) : a.bits ≠ 0 := fun e => h (Poly2.ext e)

private theorem lead {a : Poly2} (h : a ≠ 0) : Lead a.bits (deg a) := lead_log2 (bits_ne_zero h)

private theorem mul_lead {a b : Poly2} (ha : a ≠ 0) (hb : b ≠ 0) :
    Lead (a * b).bits (deg a + deg b) :=
  clmul_lead _ (lead ha) (lead hb) Nat.lt_log2_self

/-- The degrees of nonzero factors add up. -/
theorem deg_mul {a b : Poly2} (ha : a ≠ 0) (hb : b ≠ 0) : deg (a * b) = deg a + deg b :=
  (mul_lead ha hb).log2.2

/-- There are no zero divisors. -/
theorem mul_ne_zero {a b : Poly2} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := fun e =>
  (mul_lead ha hb).log2.1 (congrArg bits e)

theorem mul_eq_zero_iff (a b : Poly2) : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact .inl ha
    · by_cases hb : b = 0
      · exact .inr hb
      · exact absurd h (mul_ne_zero ha hb)
  · rintro (rfl | rfl)
    · exact zero_mul b
    · exact mul_zero a

/-- A nonzero polynomial has degree below `n` exactly when its number is below `2^n`. -/
private theorem deg_lt_iff {a : Poly2} (h : a ≠ 0) (n : Nat) : deg a < n ↔ a.bits < 2^n :=
  Nat.log2_lt (bits_ne_zero h)

/-- The only nonzero polynomial of degree 0 is 1. -/
private theorem eq_one_of_deg {a : Poly2} (h : a ≠ 0) (d : deg a = 0) : a = 1 := by
  have lt := (deg_lt_iff h 1).mp (by omega)
  have ne := bits_ne_zero h
  exact Poly2.ext (show a.bits = 1 by omega)

/-! ### Division with remainder -/

/-- Long division of `a`, below `2^(i + d)`, by `p` of degree `d`: quotient and remainder. -/
def divAux (p d : Nat) : Nat → Nat → Nat × Nat
  | 0, a => (0, a)
  | i+1, a =>
    if a.testBit (i + d) then
      let r := divAux p d i (a ^^^ p <<< i)
      (r.1 ^^^ 1 <<< i, r.2)
    else divAux p d i a

/-- The quotient of `a` by `b`. -/
def polyDiv (a b : Poly2) : Poly2 := ⟨(divAux b.bits (deg b) (a.bits.log2 + 1) a.bits).1⟩

/-- The remainder of `a` modulo `b`. -/
def polyMod (a b : Poly2) : Poly2 := ⟨(divAux b.bits (deg b) (a.bits.log2 + 1) a.bits).2⟩

private theorem pow_mul (i : Nat) (p : Poly2) : (⟨1 <<< i⟩ : Poly2) * p = ⟨p.bits <<< i⟩ := by
  induction i with
  | zero => exact one_mul p
  | succ i ih =>
    have e : (⟨1 <<< (i+1)⟩ : Poly2) = shift ⟨1 <<< i⟩ := Poly2.ext (Nat.shiftLeft_add ..)
    rw [e, shift_mul, ih]
    exact Poly2.ext (Nat.shiftLeft_add ..).symm

private theorem divAux_eq (p : Poly2) (d i a : Nat) :
    (⟨a⟩ : Poly2) = ⟨(divAux p.bits d i a).1⟩ * p + ⟨(divAux p.bits d i a).2⟩ := by
  induction i generalizing a with
  | zero =>
    show (⟨a⟩ : Poly2) = 0 * p + ⟨a⟩
    rw [zero_mul, zero_add]
  | succ i ih =>
    rw [divAux]
    split
    · have h := ih (a ^^^ p.bits <<< i)
      show (⟨a⟩ : Poly2) = (⟨(divAux p.bits d i _).1⟩ + ⟨1 <<< i⟩) * p + ⟨(divAux p.bits d i _).2⟩
      rw [add_mul, pow_mul, add_assoc, add_comm ⟨p.bits <<< i⟩, ← add_assoc, ← h]
      exact (add_cancel (V := Poly2) ⟨a⟩ ⟨p.bits <<< i⟩).symm
    · exact ih a

private theorem clear_top {a k : Nat} (h : a < 2^(k+1)) (b : a.testBit k = false) : a < 2^k := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rcases Nat.eq_or_lt_of_le hi with e | lt
  · exact e ▸ b
  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) lt))

private theorem lead_shift {p d : Nat} (h : Lead p d) (i : Nat) : Lead (p <<< i) (i + d) := by
  constructor
  · rw [Nat.testBit_shiftLeft, decide_eq_true (Nat.le_add_right i d), Nat.add_sub_cancel_left]
    exact h.1
  · rw [Nat.shiftLeft_eq, Nat.add_assoc, Nat.pow_add, Nat.mul_comm]
    exact Nat.mul_lt_mul_of_pos_left h.2 (Nat.two_pow_pos i)

private theorem divAux_lt {p d : Nat} (h : Lead p d) (i a : Nat) (ha : a < 2^(i + d)) :
    (divAux p d i a).2 < 2^d := by
  induction i generalizing a with
  | zero => rwa [Nat.zero_add] at ha
  | succ i ih =>
    rw [Nat.add_right_comm] at ha
    have hp := lead_shift h i
    rw [divAux]
    split
    · next top =>
      exact ih _ (clear_top (Nat.xor_lt_two_pow ha hp.2) (by rw [Nat.testBit_xor, top, hp.1]; rfl))
    · next top => exact ih _ (clear_top ha (Bool.eq_false_iff.mpr top))

/-- `a = q b + r`. -/
private theorem div_add_mod (a b : Poly2) : polyDiv a b * b + polyMod a b = a :=
  (divAux_eq b ..).symm

/-- The remainder is below the divisor, as a number. -/
private theorem mod_lt (a : Poly2) {b : Poly2} (hb : b ≠ 0) : (polyMod a b).bits < 2^(deg b) :=
  divAux_lt (lead hb) _ _ (Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)))

/-- Euclidean division: `a = q b + r` with `r = 0` or `deg r < deg b`. -/
theorem euclidean_division (a : Poly2) {b : Poly2} (hb : b ≠ 0) :
    a = polyDiv a b * b + polyMod a b ∧ (polyMod a b = 0 ∨ deg (polyMod a b) < deg b) := by
  refine ⟨(div_add_mod a b).symm, ?_⟩
  by_cases h : polyMod a b = 0
  · exact .inl h
  · exact .inr ((deg_lt_iff h _).mpr (mod_lt a hb))

/-! ### Divisibility -/

private theorem dvd_refl (a : Poly2) : a ∣ a := ⟨1, (mul_one a).symm⟩
private theorem dvd_zero (a : Poly2) : a ∣ 0 := ⟨0, (mul_zero a).symm⟩

private theorem dvd_trans {a b c : Poly2} : a ∣ b → b ∣ c → a ∣ c := by
  rintro ⟨u, rfl⟩ ⟨v, rfl⟩
  exact ⟨u * v, mul_assoc a u v⟩

private theorem dvd_add {a b c : Poly2} : a ∣ b → a ∣ c → a ∣ b + c := by
  rintro ⟨u, rfl⟩ ⟨v, rfl⟩
  exact ⟨u + v, (mul_add a u v).symm⟩

private theorem dvd_mul_left {a b : Poly2} (c : Poly2) : a ∣ b → a ∣ c * b := by
  rintro ⟨u, rfl⟩
  exact ⟨c * u, by rw [← mul_assoc, mul_comm c a, mul_assoc]⟩

/-- A polynomial and its remainder differ by a multiple of the divisor. -/
private theorem dvd_add_mod (a b : Poly2) : b ∣ a + polyMod a b := by
  refine ⟨polyDiv a b, ?_⟩
  have h := div_add_mod a b
  generalize polyMod a b = r at h ⊢
  generalize polyDiv a b = q at h ⊢
  rw [← h, mul_comm b]
  exact add_cancel (V := Poly2) _ r

/-- A multiple of `p` that is below `p` is zero. -/
private theorem eq_zero_of_dvd {p a : Poly2} (hp : p ≠ 0) (small : a.bits < 2^(deg p)) (h : p ∣ a) :
    a = 0 := by
  obtain ⟨c, rfl⟩ := h
  by_cases hc : c = 0
  · rw [hc, mul_zero]
  · have := (deg_lt_iff (mul_ne_zero hp hc) _).mpr small
    rw [deg_mul hp hc] at this
    omega

/-- A divisor of a nonzero polynomial has at most its degree. -/
private theorem deg_le_of_dvd {a b : Poly2} (hb : b ≠ 0) (h : a ∣ b) : a ≠ 0 ∧ deg a ≤ deg b := by
  obtain ⟨c, rfl⟩ := h
  have ha : a ≠ 0 := fun e => hb (by rw [e, zero_mul])
  have hc : c ≠ 0 := fun e => hb (by rw [e, mul_zero])
  exact ⟨ha, by rw [deg_mul ha hc]; exact Nat.le_add_right ..⟩

/-! ### The extended Euclidean algorithm -/

/-- Euclid's algorithm with cofactors: `(s, t, g)` for `a` and `b`. -/
def extGcdAux : Nat → Poly2 → Poly2 → Poly2 × Poly2 × Poly2
  | 0, a, _ => (1, 0, a)
  | n+1, a, b =>
    if b = 0 then (1, 0, a)
    else
      let r := extGcdAux n b (polyMod a b)
      (r.2.1, r.1 + r.2.1 * polyDiv a b, r.2.2)

/-- `(s, t, g)` with `s a + t b = g` and `g` the greatest common divisor. -/
def polyExtGcd (a b : Poly2) : Poly2 × Poly2 × Poly2 := extGcdAux (b.bits.log2 + 1) a b

/-- The greatest common divisor. -/
def polyGcd (a b : Poly2) : Poly2 := (polyExtGcd a b).2.2

private theorem extGcd_bezout (n : Nat) (a b : Poly2) :
    (extGcdAux n a b).1 * a + (extGcdAux n a b).2.1 * b = (extGcdAux n a b).2.2 := by
  induction n generalizing a b with
  | zero => show 1 * a + 0 * b = a; rw [one_mul, zero_mul]; exact add_zero (V := Poly2) a
  | succ n ih =>
    rw [extGcdAux]
    split
    · show 1 * a + 0 * b = a; rw [one_mul, zero_mul]; exact add_zero (V := Poly2) a
    · have h := ih b (polyMod a b)
      revert h
      generalize extGcdAux n b (polyMod a b) = r
      intro h
      show r.2.1 * a + (r.1 + r.2.1 * polyDiv a b) * b = r.2.2
      have e := div_add_mod a b
      rw [← h]
      generalize polyMod a b = m at e ⊢
      generalize polyDiv a b = q at e ⊢
      subst e
      rw [mul_add, add_mul, ← mul_assoc]
      generalize r.2.1 * q * b = u
      calc u + r.2.1 * m + (r.1 * b + u) = r.1 * b + r.2.1 * m + u + u := by ac_rfl
        _ = _ := add_cancel (V := Poly2) _ u

private theorem extGcd_dvd (n : Nat) (a b : Poly2) (h : b.bits < 2^n) :
    (extGcdAux n a b).2.2 ∣ a ∧ (extGcdAux n a b).2.2 ∣ b := by
  induction n generalizing a b with
  | zero =>
    have : b = 0 := Poly2.ext (Nat.lt_one_iff.mp h)
    subst this
    exact ⟨dvd_refl a, dvd_zero a⟩
  | succ n ih =>
    rw [extGcdAux]
    split
    · next e => subst e; exact ⟨dvd_refl a, dvd_zero a⟩
    · next ne =>
      have small : (polyMod a b).bits < 2^n := Nat.lt_of_lt_of_le (mod_lt a ne)
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ ((deg_lt_iff ne _).mpr h)))
      obtain ⟨hb, hm⟩ := ih b (polyMod a b) small
      refine ⟨?_, hb⟩
      have := dvd_add (dvd_mul_left (polyDiv a b) hb) hm
      rwa [div_add_mod] at this

/-- Bézout: `s a + t b = g`, where `g` divides `a` and `b` and every common divisor divides `g`. -/
theorem polyExtGcd_spec (a b : Poly2) :
    (polyExtGcd a b).1 * a + (polyExtGcd a b).2.1 * b = polyGcd a b ∧
      polyGcd a b ∣ a ∧ polyGcd a b ∣ b ∧ ∀ d, d ∣ a → d ∣ b → d ∣ polyGcd a b := by
  have bezout := extGcd_bezout (b.bits.log2 + 1) a b
  have ⟨ha, hb⟩ := extGcd_dvd (b.bits.log2 + 1) a b Nat.lt_log2_self
  refine ⟨bezout, ha, hb, fun d da db => ?_⟩
  rw [← show _ = polyGcd a b from bezout]
  exact dvd_add (dvd_mul_left _ da) (dvd_mul_left _ db)

/-- A polynomial of positive degree with no factorization into two of positive degree. -/
def Irreducible (p : Poly2) : Prop := 1 ≤ deg p ∧ ∀ a b, p = a * b → deg a = 0 ∨ deg b = 0

end Poly2

/-! ## The quotient by an irreducible polynomial is a field -/

open Poly2 (X deg polyDiv polyMod polyExtGcd polyGcd Irreducible)

/-- `GF(2)[x] / p`: the remainders modulo an irreducible `p`, as polynomials below `2^(deg p)`. -/
structure QuotField {p : Poly2} (hp : Irreducible p) where
  rem : Poly2
  small : rem.bits < 2^(deg p)

private theorem Poly2.Irreducible.ne_zero {p : Poly2} (hp : Irreducible p) : p ≠ 0 := fun e => by
  have := hp.1
  rw [e] at this
  exact absurd this (by decide)

namespace QuotField
variable {p : Poly2} {hp : Irreducible p}

private theorem ext : ∀ {u v : QuotField hp}, u.rem = v.rem → u = v
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

instance : DecidableEq (QuotField hp) := fun u v =>
  decidable_of_iff (u.rem = v.rem) ⟨ext, congrArg rem⟩

/-- The class of a polynomial. -/
def cls (hp : Irreducible p) (a : Poly2) : QuotField hp := ⟨polyMod a p, Poly2.mod_lt a hp.ne_zero⟩

/-- Two polynomials have the same class exactly when `p` divides their sum. -/
theorem cls_eq_iff (a b : Poly2) : cls hp a = cls hp b ↔ p ∣ a + b := by
  have ha := Poly2.dvd_add_mod a p
  have hb := Poly2.dvd_add_mod b p
  constructor
  · intro h
    have e : polyMod a p = polyMod b p := congrArg rem h
    rw [e] at ha
    have := Poly2.dvd_add ha hb
    generalize polyMod b p = r at this
    rwa [show (a + r) + (b + r) = a + b + r + r by ac_rfl, ZK.add_cancel] at this
  · intro h
    apply QuotField.ext
    show polyMod a p = polyMod b p
    have all := Poly2.dvd_add (Poly2.dvd_add ha hb) h
    have la := Poly2.mod_lt a hp.ne_zero
    have lb := Poly2.mod_lt b hp.ne_zero
    generalize polyMod a p = r at all la ⊢
    generalize polyMod b p = s at all lb ⊢
    rw [show (a + r) + (b + s) + (a + b) = (r + s) + (a + b) + (a + b) by ac_rfl,
      ZK.add_cancel] at all
    have z : r + s = 0 := Poly2.eq_zero_of_dvd hp.ne_zero (Nat.xor_lt_two_pow la lb) all
    calc r = r + s + s := (ZK.add_cancel r s).symm
      _ = s := by rw [z, Poly2.zero_add]

/-- A remainder represents its own class. -/
theorem cls_rem (u : QuotField hp) : cls hp u.rem = u := by
  apply QuotField.ext
  show polyMod u.rem p = u.rem
  have h := Poly2.dvd_add_mod u.rem p
  have lt := Poly2.mod_lt u.rem hp.ne_zero
  generalize polyMod u.rem p = r at h lt ⊢
  have z : u.rem + r = 0 := Poly2.eq_zero_of_dvd hp.ne_zero (Nat.xor_lt_two_pow u.small lt) h
  calc r = u.rem + r + u.rem := by rw [Poly2.add_comm u.rem, ZK.add_cancel]
    _ = u.rem := by rw [z, Poly2.zero_add]

instance : Zero (QuotField hp) := ⟨⟨0, Nat.two_pow_pos _⟩⟩
instance : One (QuotField hp) := ⟨⟨1, Nat.one_lt_two_pow (Nat.ne_of_gt hp.1)⟩⟩
instance : Add (QuotField hp) := ⟨fun u v => ⟨u.rem + v.rem, Nat.xor_lt_two_pow u.small v.small⟩⟩
instance : Mul (QuotField hp) := ⟨fun u v => cls hp (u.rem * v.rem)⟩

/-- The inverse is the first cofactor of Euclid's algorithm. -/
instance : Inv (QuotField hp) := ⟨fun u => if u = 0 then 0 else cls hp (polyExtGcd u.rem p).1⟩

private theorem cls_zero : cls hp 0 = 0 := cls_rem 0
private theorem cls_one : cls hp 1 = 1 := cls_rem 1

/-- The class map respects sums. -/
theorem cls_add (a b : Poly2) : cls hp (a + b) = cls hp a + cls hp b := by
  rw [← cls_rem (cls hp a + cls hp b), cls_eq_iff]
  have := Poly2.dvd_add (Poly2.dvd_add_mod a p) (Poly2.dvd_add_mod b p)
  show p ∣ (a + b) + (polyMod a p + polyMod b p)
  rwa [show (a + b) + (polyMod a p + polyMod b p) = (a + polyMod a p) + (b + polyMod b p) by ac_rfl]

/-- The class map respects products. -/
theorem cls_mul (a b : Poly2) : cls hp (a * b) = cls hp a * cls hp b := by
  show _ = cls hp (polyMod a p * polyMod b p)
  rw [cls_eq_iff]
  have ha := Poly2.dvd_mul_left b (Poly2.dvd_add_mod a p)
  have hb := Poly2.dvd_mul_left (polyMod a p) (Poly2.dvd_add_mod b p)
  have := Poly2.dvd_add ha hb
  generalize polyMod a p = r at this ⊢
  generalize polyMod b p = s at this ⊢
  rwa [Poly2.mul_add, Poly2.mul_add, Poly2.mul_comm b a, Poly2.mul_comm b r,
    show (a * b + r * b) + (r * b + r * s) = (a * b + r * s) + r * b + r * b by ac_rfl,
    ZK.add_cancel] at this

/-- Every nonzero class has an inverse: its greatest common divisor with `p` is 1. -/
private theorem mul_inv (u : QuotField hp) (hu : u ≠ 0) : u * u⁻¹ = 1 := by
  have spec := Poly2.polyExtGcd_spec u.rem p
  have inv : u⁻¹ = cls hp (polyExtGcd u.rem p).1 := ite_eq_right hu
  rw [inv]
  revert spec
  generalize polyExtGcd u.rem p = r
  intro ⟨bezout, hgu, hgp, _⟩
  have nz : u.rem ≠ 0 := fun e => hu (QuotField.ext e)
  have g1 : polyGcd u.rem p = 1 := by
    obtain ⟨c, hc⟩ := hgp
    have ⟨gne, gle⟩ := Poly2.deg_le_of_dvd nz hgu
    rcases hp.2 _ c hc with d | d
    · exact Poly2.eq_one_of_deg gne d
    · have cne : c ≠ 0 := fun e => hp.ne_zero (by rw [hc, e, Poly2.mul_zero])
      rw [Poly2.eq_one_of_deg cne d, Poly2.mul_one] at hc
      have := (Poly2.deg_lt_iff nz _).mpr u.small
      rw [← hc] at gle
      omega
  rw [g1] at bezout
  have e : cls hp (u.rem * r.1) = cls hp 1 := by
    rw [cls_eq_iff, ← bezout, Poly2.mul_comm u.rem]
    refine ⟨r.2.1, ?_⟩
    rw [Poly2.mul_comm p, ← Poly2.add_assoc, Poly2.add_self, Poly2.zero_add]
  rw [cls_mul, cls_rem, cls_one] at e
  exact e

/-- The quotient by an irreducible polynomial is a field of characteristic two. -/
instance : Char2Field (QuotField hp) where
  neg u := u
  sub u v := u + v
  zero_add u := QuotField.ext (Poly2.zero_add _)
  add_comm u v := QuotField.ext (Poly2.add_comm _ _)
  add_assoc u v w := QuotField.ext (Poly2.add_assoc _ _ _)
  add_self u := QuotField.ext (Poly2.add_self _)
  zero_ne_one := fun e => Nat.zero_ne_one (congrArg (fun u => u.rem.bits) e)
  mul_comm u v := congrArg (cls hp) (Poly2.mul_comm _ _)
  mul_assoc u v w := by
    rw [← cls_rem u, ← cls_rem v, ← cls_rem w, ← cls_mul, ← cls_mul, ← cls_mul, ← cls_mul,
      Poly2.mul_assoc]
  one_mul u := by rw [← cls_one, ← cls_rem u, ← cls_mul, Poly2.one_mul]
  mul_add u v w := by
    rw [← cls_rem u, ← cls_rem v, ← cls_rem w, ← cls_add, ← cls_mul, ← cls_mul, ← cls_mul,
      ← cls_add, Poly2.mul_add]
  inv_zero := ite_eq_left rfl
  mul_inv_cancel := mul_inv
  add_neg u := QuotField.ext (Poly2.add_self _)
  sub_def _ _ := rfl

/-! ### Every element satisfies `u^(2^d) = u` -/

/-- The elements are the numbers below `2^(deg p)`. -/
def toFin (hp : Irreducible p) : Bijection (QuotField hp) (Fin (2^(deg p))) :=
  ⟨fun u => ⟨u.rem.bits, u.small⟩, fun i => ⟨⟨i.val⟩, i.isLt⟩, fun _ => rfl, fun _ => rfl⟩

end QuotField

/-- The numbers below `n`. The list is never computed. -/
def finSpace (n : Nat) : Space (Fin n) :=
  ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩

private theorem finSpace_map_length {A : Type} {n : Nat} (f : Bijection (Fin n) A) :
    (Space.map f (finSpace n)).points.length = n :=
  (List.length_map ..).trans List.length_finRange

section Fermat
variable {E : Type} [Char2Field E]

private theorem pow_add (a : E) (m n : Nat) : pow a (m + n) = pow a m * pow a n := by
  induction n with
  | zero => exact (mul_one _).symm
  | succ n ih => show pow a (m + n) * a = pow a m * (pow a n * a); rw [ih, mul_assoc]

/-- `k` squarings give the power `2^k`. -/
theorem frob_eq_pow (k : Nat) (a : E) : frob k a = pow a (2^k) := by
  induction k with
  | zero => exact (one_mul a).symm
  | succ k ih => show frob k a * frob k a = _; rw [ih, Nat.pow_succ, Nat.mul_two, pow_add]

/-- The product of a list. -/
private def lprod (xs : List E) : E := xs.foldr (· * ·) 1

private theorem lprod_perm {xs ys : List E} (h : xs.Perm ys) : lprod xs = lprod ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => show x * lprod _ = x * lprod _; rw [ih]
  | swap x y l => show y * (x * lprod l) = x * (y * lprod l); ac_rfl
  | trans _ _ h1 h2 => exact h1.trans h2

private theorem lprod_map_mul (u : E) (xs : List E) :
    lprod (xs.map (u * ·)) = pow u xs.length * lprod xs := by
  induction xs with
  | nil => exact (mul_one 1).symm
  | cons x xs ih =>
    show (u * x) * lprod (xs.map (u * ·)) = pow u xs.length * u * (x * lprod xs)
    rw [ih]; ac_rfl

private theorem mul_left_cancel {u a b : E} (hu : u ≠ 0) (h : u * a = u * b) : a = b := by
  have := congrArg (u⁻¹ * ·) h
  simpa only [← mul_assoc, mul_comm u⁻¹ u, mul_inv_cancel u hu, one_mul] using this

private theorem mul_ne_zero {a b : E} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := fun h =>
  hb (mul_left_cancel ha (h.trans (mul_zero a).symm))

private theorem lprod_ne_zero {xs : List E} (h : ∀ x ∈ xs, x ≠ 0) : lprod xs ≠ 0 := by
  induction xs with
  | nil => exact (zero_ne_one (F := E)).symm
  | cons x xs ih =>
    exact mul_ne_zero (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- Multiplication by a nonzero `u` permutes the nonzero elements. Their products agree, so
`u^n = 1` for the number `n` of nonzero elements. -/
private theorem pow_card (nz : List E) (nd : nz.Nodup) (all : ∀ x, x ∈ nz ↔ x ≠ 0) {u : E}
    (hu : u ≠ 0) : pow u nz.length = 1 := by
  have perm : (nz.map (u * ·)).Perm nz := by
    refine perm_unique (List.pairwise_map.mpr (nd.imp fun ne e => ne (mul_left_cancel hu e))) nd
      fun y => ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      exact (all _).mpr (mul_ne_zero hu ((all x).mp hx))
    · have back : u * (u⁻¹ * y) = y := by rw [← mul_assoc, mul_inv_cancel u hu, one_mul]
      refine List.mem_map.mpr ⟨u⁻¹ * y, (all _).mpr fun e => (all y).mp h ?_, back⟩
      rw [← back, e, mul_zero]
  have e := lprod_perm perm
  rw [lprod_map_mul] at e
  apply mul_left_cancel (lprod_ne_zero fun x hx => (all x).mp hx)
  rw [mul_comm, e, mul_one]

end Fermat

namespace QuotField
variable {p : Poly2} {hp : Irreducible p}

/-- Fermat's identity: `d = deg p` squarings return every element of `GF(2)[x] / p`. -/
theorem frob_deg (u : QuotField hp) : frob (deg p) u = u := by
  by_cases hu : u = 0
  · rw [hu, frob_zero]
  have size : 2^(deg p) - 1 + 1 = 2^(deg p) := Nat.sub_add_cancel (Nat.two_pow_pos _)
  let el (i : Fin (2^(deg p) - 1)) : QuotField hp :=
    ⟨⟨i.val + 1⟩, Nat.lt_of_lt_of_eq (Nat.succ_lt_succ i.isLt) size⟩
  have inj {i j} (h : el i = el j) : i = j :=
    Fin.ext (Nat.succ.inj (congrArg (fun u => u.rem.bits) h))
  have card := pow_card ((List.finRange (2^(deg p) - 1)).map el)
    (List.pairwise_map.mpr ((List.nodup_finRange _).imp fun ne e => ne (inj e)))
    (fun x => ⟨fun h e => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp h
        exact Nat.succ_ne_zero _ (congrArg (fun u => u.rem.bits) e),
      fun h => by
        have pos : x.rem.bits ≠ 0 := fun e => h (QuotField.ext (Poly2.ext e))
        have lt := x.small
        exact List.mem_map.mpr ⟨⟨x.rem.bits - 1, by omega⟩, List.mem_finRange _,
          QuotField.ext (Poly2.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero pos)))⟩⟩) hu
  rw [List.length_map, List.length_finRange] at card
  rw [frob_eq_pow, ← size]
  show pow u _ * u = u
  rw [card, one_mul]

end QuotField

/-! ## Rabin's test for degree 64 -/

section Gcd
variable {E : Type} [Char2Field E]

/-- If `m` squarings fix `a`, so do `m q`. -/
theorem frob_mul_index {m : Nat} {a : E} (h : frob m a = a) (q : Nat) : frob (m * q) a = a := by
  induction q with
  | zero => rfl
  | succ q ih => rw [Nat.mul_succ, frob_add_exp, h, ih]

/-- If `m` and `n` squarings fix `a`, so do `gcd m n`. -/
theorem frob_gcd {m n : Nat} {a : E} : frob m a = a → frob n a = a → frob (Nat.gcd m n) a = a := by
  induction m, n using Nat.gcd.induction with
  | H0 n => intro _ h; rwa [Nat.gcd_zero_left]
  | H1 m n _ ih =>
    intro hm hn
    rw [Nat.gcd_rec]
    refine ih ?_ hm
    rw [← Nat.mod_add_div n m, frob_add_exp, frob_mul_index hm] at hn
    exact hn

end Gcd

/-- `a^(2^k)` modulo `p`, by `k` squarings with a reduction after each. -/
def frobMod (p : Poly2) : Nat → Poly2 → Poly2
  | 0, a => a
  | k+1, a => let b := frobMod p k a; polyMod (b * b) p

/-- Modulo a divisor `q` of `p`, `frobMod p` is the Frobenius map. -/
private theorem cls_frobMod {p q : Poly2} (hq : Irreducible q) (h : q ∣ p) (k : Nat) (a : Poly2) :
    QuotField.cls hq (frobMod p k a) = frob k (QuotField.cls hq a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show QuotField.cls hq (polyMod (frobMod p k a * frobMod p k a) p) = sq (frob k _)
    rw [← ih, sq, ← QuotField.cls_mul, QuotField.cls_eq_iff, Poly2.add_comm]
    exact Poly2.dvd_trans h (Poly2.dvd_add_mod _ p)

/-- A polynomial of positive degree is not without an irreducible divisor. The double negation
avoids a search for a factorization. -/
private theorem irreducible_divisor (n : Nat) (a : Poly2) (hn : deg a ≤ n) (ha : 1 ≤ deg a) :
    ¬¬ ∃ q, Irreducible q ∧ q ∣ a := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    intro none
    apply none
    refine ⟨a, ⟨ha, fun b c e => ?_⟩, Poly2.dvd_refl a⟩
    by_cases hb : deg b = 0
    · exact .inl hb
    by_cases hc : deg c = 0
    · exact .inr hc
    have bne : b ≠ 0 := fun z => hb (by rw [z]; rfl)
    have cne : c ≠ 0 := fun z => hc (by rw [z]; rfl)
    have sum := Poly2.deg_mul bne cne
    rw [← e] at sum
    refine absurd (fun ⟨q, hq, d⟩ => none ⟨q, hq, Poly2.dvd_trans d ⟨c, e⟩⟩)
      (ih b (by omega) (by omega))

/-- Rabin's test for degree 64. If 64 squarings modulo `p` return `x`, and `x^(2^32) + x` has no
common divisor with `p`, then `p` is irreducible. -/
theorem rabin_64 (p : Poly2) (hd : deg p = 64) (fix : frobMod p 64 X = X)
    (coprime : polyGcd p (frobMod p 32 X + X) = 1) : Irreducible p := by
  -- An irreducible divisor of degree at most 32 contradicts the two conditions.
  have no_small : ∀ q, Irreducible q → q ∣ p → ¬ deg q ≤ 32 := by
    intro q hq hqp le
    have h64 : frob 64 (QuotField.cls hq X) = QuotField.cls hq X := by
      rw [← cls_frobMod hq hqp, fix]
    have hg := frob_gcd (QuotField.frob_deg (QuotField.cls hq X)) h64
    have divides : Nat.gcd (deg q) 64 ∣ 32 :=
      (show ∀ d : Fin 33, 1 ≤ d.val → Nat.gcd d.val 64 ∣ 32 by decide +kernel)
        ⟨deg q, Nat.lt_succ_of_le le⟩ hq.1
    obtain ⟨c, hc⟩ := divides
    have h32 : frob 32 (QuotField.cls hq X) = QuotField.cls hq X := by
      rw [hc]; exact frob_mul_index hg c
    rw [← cls_frobMod hq hqp, QuotField.cls_eq_iff] at h32
    have one := (Poly2.polyExtGcd_spec p (frobMod p 32 X + X)).2.2.2 q hqp h32
    rw [coprime] at one
    have := (Poly2.deg_le_of_dvd (by decide) one).2
    have := hq.1
    rw [show deg 1 = 0 from rfl] at *
    omega
  refine ⟨by omega, fun a b e => ?_⟩
  by_cases ha : deg a = 0
  · exact .inl ha
  by_cases hb : deg b = 0
  · exact .inr hb
  have ane : a ≠ 0 := fun z => ha (by rw [z]; rfl)
  have bne : b ≠ 0 := fun z => hb (by rw [z]; rfl)
  have sum := Poly2.deg_mul ane bne
  rw [← e, hd] at sum
  have small : ∀ c, c ≠ 0 → c ∣ p → deg c ≠ 0 → ¬ deg c ≤ 32 := by
    intro c cne hcp c0 le
    refine irreducible_divisor _ c (Nat.le_refl _) (Nat.pos_of_ne_zero c0) fun ⟨q, hq, hqc⟩ => ?_
    exact no_small q hq (Poly2.dvd_trans hqc hcp)
      (Nat.le_trans (Poly2.deg_le_of_dvd cne hqc).2 le)
  have := small a ane ⟨b, e⟩ ha
  have := small b bne ⟨a, by rw [e, Poly2.mul_comm]⟩ hb
  omega

/-- `x^64 + x^4 + x^3 + x + 1`, the modulus of `field.rs`. -/
def P64 : Poly2 := ⟨2^64 + 0x1B⟩

set_option maxRecDepth 100000 in
/-- The two conditions of Rabin's test, computed by the kernel. -/
private theorem rabin_check :
    frobMod P64 64 X = X ∧ polyGcd P64 (frobMod P64 32 X + X) = 1 := by decide +kernel

/-- The modulus of `field.rs` is irreducible over `GF(2)`. -/
theorem P64_irreducible : Irreducible P64 :=
  rabin_64 P64 (by decide +kernel) rabin_check.1 rabin_check.2

/-! ## `K = GF(2^64)` and `E = K[y] / (y^3 + y + 1)` -/

/-- The field `K` of `field.rs`, `GF(2)[x] / (x^64 + x^4 + x^3 + x + 1)`. -/
abbrev K64 : Type := QuotField P64_irreducible

private theorem deg_P64 : deg P64 = 64 := by decide +kernel

namespace K64

/-- The 64-bit word of `K(u64)`. -/
def word (a : K64) : Nat := a.rem.bits

private theorem word_lt (a : K64) : a.word < 2^64 := Nat.lt_of_lt_of_eq a.small (by rw [deg_P64])

/-- A word determines its element. -/
theorem word_injective (a b : K64) (h : a.word = b.word) : a = b := QuotField.ext (Poly2.ext h)

/-- The element of a word. -/
def ofWord (n : Nat) (h : n < 2^64) : K64 := ⟨⟨n⟩, Nat.lt_of_lt_of_eq h (by rw [deg_P64])⟩

/-- The class of `x`, the word 2. -/
def gen : K64 := ofWord 2 (by decide)

/-- Every element satisfies `a^(2^64) = a`. -/
theorem frob_64 (a : K64) : frob 64 a = a := by
  have h := QuotField.frob_deg a
  rwa [deg_P64] at h

/-- Words and elements correspond one to one. -/
def toFin : Bijection K64 (Fin (2^64)) :=
  ⟨fun a => ⟨a.word, a.word_lt⟩, fun i => ofWord i.val i.isLt, fun _ => rfl, fun _ => rfl⟩

/-- All `2^64` elements. The list is never computed. -/
def space : Space K64 := Space.map toFin.symm (finSpace (2^64))

theorem space_card : space.points.length = 2^64 := finSpace_map_length _

end K64

section Ring
variable {V : Type} [BinarySpace V]

private theorem add_left_comm (a b c : V) : a + (b + c) = b + (a + c) := by ac_rfl
private theorem add_self_left (a b : V) : a + (a + b) = b := by rw [← add_assoc, add_self, zero_add]

variable {K : Type} [Char2Field K]
private theorem mul_left_comm (a b c : K) : a * (b * c) = b * (a * c) := by ac_rfl
end Ring

/-- Expand both sides into sorted monomials and cancel equal pairs. This decides identities of
commutative rings of characteristic two. -/
local macro "char2_ring" : tactic => `(tactic| simp only [mul_add, add_mul, mul_assoc, mul_comm,
  ProtocolField.mul_left_comm, add_assoc, add_comm, ProtocolField.add_left_comm, add_self,
  ProtocolField.add_self_left, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul])

/-- `y^3 + y + 1` has no root in `K`, so it is irreducible there: a root has
`a^8 = a` and `a^(2^64) = a`, hence `a^2 = a` by `gcd 3 64 = 1`, and then `a^3 + a + 1 = 1`. -/
theorem cubic_no_root_in_K64 (a : K64) : a * a * a + a + 1 ≠ 0 := by
  intro h
  have cube : a * a * a = a + 1 := by
    rw [eq_iff_add_eq_zero, ← add_assoc]; exact h
  have h3 : frob 3 a = a := by
    have four : a * a * (a * a) = a * a + a := by
      rw [← mul_assoc, cube, add_mul, one_mul]
    show (a * a) * (a * a) * ((a * a) * (a * a)) = a
    rw [four]
    calc (a * a + a) * (a * a + a) = a * a * (a * a) + a * a := by char2_ring
      _ = a := by rw [four]; char2_ring
  have h1 : a * a = a := frob_gcd h3 (K64.frob_64 a)
  rw [h1, h1, add_self, zero_add] at h
  exact zero_ne_one h.symm

/-- `c0 + c1 y + c2 y^2` over `K`, the three limbs of `E` in `field.rs`. -/
structure Cubic (K : Type) where
  c0 : K
  c1 : K
  c2 : K
  deriving DecidableEq

/-- `y^3 + y + 1` has no root. -/
class NoCubicRoot (K : Type) [Char2Field K] : Prop where
  no_root : ∀ a : K, a * a * a + a + 1 ≠ 0

instance : NoCubicRoot K64 := ⟨cubic_no_root_in_K64⟩

namespace Cubic

private theorem ext {K : Type} : ∀ {a b : Cubic K}, a.c0 = b.c0 → a.c1 = b.c1 → a.c2 = b.c2 → a = b
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl, rfl => rfl

variable {K : Type} [Char2Field K]

instance : Zero (Cubic K) := ⟨⟨0, 0, 0⟩⟩
instance : One (Cubic K) := ⟨⟨1, 0, 0⟩⟩
instance : Add (Cubic K) := ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩⟩

/-- The product of two polynomials, with `y^3 = y + 1` and `y^4 = y^2 + y`. -/
instance : Mul (Cubic K) := ⟨fun a b =>
  let y3 := a.c1 * b.c2 + a.c2 * b.c1
  let y4 := a.c2 * b.c2
  ⟨a.c0 * b.c0 + y3, a.c0 * b.c1 + a.c1 * b.c0 + y3 + y4,
    a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 + y4⟩⟩

/-- The norm to `K`. -/
def norm (a : Cubic K) : K :=
  a.c0 * a.c0 * a.c0 + a.c1 * a.c1 * a.c1 + a.c2 * a.c2 * a.c2 + a.c0 * a.c1 * a.c2 +
    a.c0 * a.c1 * a.c1 + a.c0 * a.c2 * a.c2 + a.c1 * a.c2 * a.c2

/-- The product of the two conjugates of `a`. -/
def adj (a : Cubic K) : Cubic K :=
  ⟨a.c0 * a.c0 + a.c1 * a.c2 + a.c1 * a.c1 + a.c2 * a.c2, a.c0 * a.c1 + a.c2 * a.c2,
    a.c0 * a.c2 + a.c1 * a.c1 + a.c2 * a.c2⟩

/-- `adj(a) / norm(a)`, as `E::inv` computes it. -/
instance : Inv (Cubic K) := ⟨fun a => a.adj * ⟨a.norm⁻¹, 0, 0⟩⟩

private theorem mul_def (a b : Cubic K) : a * b =
    ⟨a.c0 * b.c0 + (a.c1 * b.c2 + a.c2 * b.c1),
      a.c0 * b.c1 + a.c1 * b.c0 + (a.c1 * b.c2 + a.c2 * b.c1) + a.c2 * b.c2,
      a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 + a.c2 * b.c2⟩ := rfl

private theorem add_def (a b : Cubic K) : a + b = ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩ := rfl
private theorem one_def : (1 : Cubic K) = ⟨1, 0, 0⟩ := rfl
private theorem zero_def : (0 : Cubic K) = ⟨0, 0, 0⟩ := rfl

private theorem mul_assoc' (a b c : Cubic K) : a * b * c = a * (b * c) := by
  simp only [mul_def, Cubic.mk.injEq, mul_add, add_mul]
  refine ⟨?_, ?_, ?_⟩ <;> ac_rfl

/-- `a · adj(a) = norm(a)`. -/
theorem mul_adj (a : Cubic K) : a * a.adj = ⟨a.norm, 0, 0⟩ := by
  simp only [mul_def, adj, norm, Cubic.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> char2_ring

/-- The binary form at `(x a + b, x c + d)`, by powers of `x`. -/
private theorem form_expand (x a b c d : K) :
    (x * a + b) * (x * a + b) * (x * a + b) + (x * a + b) * (x * c + d) * (x * c + d) +
        (x * c + d) * (x * c + d) * (x * c + d) =
      x * x * x * (a * a * a + a * c * c + c * c * c) +
        x * x * (a * a * b + c * c * d + b * c * c) + x * (a * b * b + c * d * d + a * d * d) +
        (b * b * b + b * d * d + d * d * d) := by
  char2_ring

/-- The resultant identity that reduces a zero norm to `binary_form`. Its left side is the norm of
the remainder of `y^3 + y + 1` modulo `a`. -/
private theorem norm_resultant (a : Cubic K) :
    a.adj.c1 * a.adj.c1 * a.adj.c1 + a.adj.c1 * a.adj.c2 * a.adj.c2 +
        a.adj.c2 * a.adj.c2 * a.adj.c2 =
      (a.c1 * a.c1 * a.c1 + a.c1 * a.c2 * a.c2 + a.c2 * a.c2 * a.c2) * a.norm := by
  obtain ⟨x, u, v⟩ := a
  show (x * u + v * v) * (x * u + v * v) * (x * u + v * v) +
      (x * u + v * v) * (x * v + u * u + v * v) * (x * v + u * u + v * v) +
      (x * v + u * u + v * v) * (x * v + u * u + v * v) * (x * v + u * u + v * v) = _
  rw [add_assoc (x * v), form_expand]
  have two : u * u * (v * v) + v * v * (u * u + v * v) + v * v * v * v = 0 := by char2_ring
  have one : u * (v * v) * (v * v) + v * (u * u + v * v) * (u * u + v * v) +
      u * (u * u + v * v) * (u * u + v * v) =
      (u * u * u + u * v * v + v * v * v) * (u * v + u * u + v * v) := by char2_ring
  have const : v * v * (v * v) * (v * v) + v * v * (u * u + v * v) * (u * u + v * v) +
      (u * u + v * v) * (u * u + v * v) * (u * u + v * v) =
      (u * u * u + u * v * v + v * v * v) * (u * u * u + u * v * v + v * v * v) := by char2_ring
  rw [two, one, const, mul_zero, add_zero]
  have n : norm ⟨x, u, v⟩ = x * x * x + x * (u * v + u * u + v * v) +
      (u * u * u + u * v * v + v * v * v) := by
    simp only [norm, mul_add]; ac_rfl
  rw [n]
  show _ = (u * u * u + u * v * v + v * v * v) * _
  generalize u * u * u + u * v * v + v * v * v = f
  simp only [mul_add]; ac_rfl

section Norm
variable [DecidableEq K] [NoCubicRoot K]

/-- `u^3 + u v^2 + v^3` is `v^3` times the cubic at `u / v`, so it vanishes only at zero. -/
private theorem binary_form {u v : K} (h : u * u * u + u * v * v + v * v * v = 0) :
    u = 0 ∧ v = 0 := by
  by_cases hv : v = 0
  · subst hv
    rw [mul_zero, mul_zero, add_zero, add_zero] at h
    by_cases hu : u = 0
    · exact ⟨hu, rfl⟩
    · exact absurd h (mul_ne_zero (mul_ne_zero hu hu) hu)
  · refine absurd ?_ (NoCubicRoot.no_root (u * v⁻¹))
    have inv := mul_inv_cancel v hv
    generalize v⁻¹ = w at inv ⊢
    have scaled := congrArg (· * (w * w * w)) h
    simp only [add_mul, zero_mul] at scaled
    have e1 : u * u * u * (w * w * w) = (u * w) * (u * w) * (u * w) := by ac_rfl
    have e2 : u * v * v * (w * w * w) = (u * w) * ((v * w) * (v * w)) := by ac_rfl
    have e3 : v * v * v * (w * w * w) = (v * w) * (v * w) * (v * w) := by ac_rfl
    rw [e1, e2, e3, inv, one_mul, one_mul, mul_one] at scaled
    exact scaled

/-- Only zero has norm zero. -/
theorem norm_eq_zero_iff (a : Cubic K) : a.norm = 0 ↔ a = 0 := by
  constructor
  · intro h
    have r := norm_resultant a
    rw [h, mul_zero] at r
    obtain ⟨r0, r1⟩ := binary_form r
    obtain ⟨c0, c1, c2⟩ := a
    simp only [adj] at r0 r1
    have e : c1 * c1 * c1 + c1 * c2 * c2 + c2 * c2 * c2 = 0 := by
      calc _ = c1 * (c0 * c2 + c1 * c1 + c2 * c2) + c2 * (c0 * c1 + c2 * c2) := by char2_ring
        _ = 0 := by rw [r0, r1, mul_zero, mul_zero, add_zero]
    obtain ⟨rfl, rfl⟩ := binary_form e
    simp only [norm, mul_zero, add_zero] at h
    by_cases h0 : c0 = 0
    · rw [h0]; rfl
    · exact absurd h (mul_ne_zero (mul_ne_zero h0 h0) h0)
  · rintro rfl
    show (0 : K) * 0 * 0 + 0 * 0 * 0 + 0 * 0 * 0 + 0 * 0 * 0 + 0 * 0 * 0 + 0 * 0 * 0 +
      0 * 0 * 0 = 0
    simp only [mul_zero, add_zero]

/-- `K[y] / (y^3 + y + 1)` is a field when the cubic has no root in `K`. -/
instance : Char2Field (Cubic K) where
  neg a := a
  sub a b := a + b
  zero_add a := Cubic.ext (zero_add _) (zero_add _) (zero_add _)
  add_comm a b := Cubic.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  add_assoc a b c := Cubic.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  add_self a := Cubic.ext (add_self _) (add_self _) (add_self _)
  zero_ne_one e := zero_ne_one (congrArg Cubic.c0 e)
  mul_comm a b := by
    simp only [mul_def, Cubic.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> char2_ring
  mul_assoc := mul_assoc'
  one_mul a := by
    simp only [mul_def, one_def, one_mul, zero_mul, add_zero]
  mul_add a b c := by
    simp only [mul_def, add_def, Cubic.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> char2_ring
  inv_zero := by
    show (0 : Cubic K).adj * _ = 0
    simp only [mul_def, adj, zero_def, zero_mul, mul_zero, add_zero]
  mul_inv_cancel a ha := by
    have n : a.norm ≠ 0 := fun e => ha ((norm_eq_zero_iff a).mp e)
    show a * (a.adj * ⟨a.norm⁻¹, 0, 0⟩) = 1
    rw [← mul_assoc', mul_adj]
    simp only [mul_def, one_def, mul_inv_cancel _ n, zero_mul, mul_zero, add_zero]
  add_neg a := Cubic.ext (add_self _) (add_self _) (add_self _)
  sub_def _ _ := rfl

/-- The limbs are the coordinates in the basis `1, y, y^2`. -/
instance : Ext3 K (Cubic K) where
  smul k a := ⟨k * a.c0, k * a.c1, k * a.c2⟩
  limbs a := fun | 0 => a.c0 | 1 => a.c1 | 2 => a.c2
  fromLimbs v := ⟨v 0, v 1, v 2⟩
  limbs_add _ _ := funext fun | 0 | 1 | 2 => rfl
  limbs_smul _ _ := funext fun | 0 | 1 | 2 => rfl
  limbs_from _ := funext fun | 0 | 1 | 2 => rfl
  from_limbs _ := rfl

end Norm
end Cubic

/-- The field `E` of `field.rs`, `K[y] / (y^3 + y + 1)` with `2^192` elements. -/
abbrev E192 : Type := Cubic K64

/-! ## Agreement with the arithmetic of `field.rs`

`GF64.mul` is the reference product of the Rust tests, schoolbook multiplication and then long
division. `GF64.spread` and `GF64.reduce` are the functions of the same name. They agree with `K64`
on every word, and the six-product formula of `extension_product` agrees with `E192`. The integer
multiplications that `clmul` uses for a carry-less product are not modeled. -/

section Rust

private theorem clmulAux_eq (n a b acc : Nat) :
    GF64.clmulAux n a b acc = acc ^^^ Poly2.clmul n a b := by
  induction n generalizing a b acc with
  | zero => exact (Nat.xor_zero acc).symm
  | succ n ih =>
    rw [GF64.clmulAux, ih, Poly2.clmul, Poly2.clmul_shift_left, ← Nat.xor_assoc, Nat.and_one_is_mod]
    congr 1
    rw [Nat.testBit_zero]
    by_cases h : b % 2 = 1
    · rw [ite_eq_left h, ite_eq_left (decide_eq_true h)]
    · rw [ite_eq_right h, ite_eq_right (fun e => h (of_decide_eq_true e)), Nat.xor_zero]

private theorem clmul_lt (m n a b : Nat) (ha : a < 2^m) : Poly2.clmul n a b < 2^(m + n) := by
  induction n generalizing b with
  | zero => exact Nat.two_pow_pos _
  | succ n ih =>
    rw [Poly2.clmul]
    refine Nat.xor_lt_two_pow ?_ ?_
    · split
      · exact Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
      · exact Nat.two_pow_pos _
    · rw [Nat.shiftLeft_eq, ← Nat.add_assoc, Nat.pow_succ]
      exact Nat.mul_lt_mul_of_pos_right (ih _) (by decide)

private theorem reduceAux_eq (i a : Nat) :
    GF64.reduceAux i a = (Poly2.divAux P64.bits 64 i a).2 := by
  induction i generalizing a with
  | zero => rfl
  | succ i ih =>
    rw [GF64.reduceAux, Poly2.divAux, ih, Nat.and_one_is_mod]
    by_cases h : (a >>> (i + 64)) % 2 = 1
    · have t : a.testBit (i + 64) = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]; exact decide_eq_true h
      rw [ite_eq_left h, ite_eq_left t]; rfl
    · have t : ¬ a.testBit (i + 64) = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
        exact fun e => h (of_decide_eq_true e)
      rw [ite_eq_right h, ite_eq_right t]

/-- The class of a word of any length. -/
private def val (n : Nat) : K64 := QuotField.cls P64_irreducible ⟨n⟩

private theorem val_word (a : K64) : val a.word = a := QuotField.cls_rem a
private theorem val_xor (a b : Nat) : val (a ^^^ b) = val a + val b := QuotField.cls_add ⟨a⟩ ⟨b⟩

private theorem val_small {n : Nat} (h : n < 2^64) : (val n).word = n :=
  congrArg K64.word (val_word (K64.ofWord n h))

private theorem reduceAux_word (c : Nat) (hc : c < 2^128) :
    GF64.reduceAux 64 c = (val c).word := by
  have lt : GF64.reduceAux 64 c < 2^64 := by
    rw [reduceAux_eq]
    have h := Poly2.lead P64_irreducible.ne_zero
    rw [deg_P64] at h
    exact Poly2.divAux_lt h 64 c hc
  have e := Poly2.divAux_eq P64 64 64 c
  rw [← reduceAux_eq] at e
  have same : val c = val (GF64.reduceAux 64 c) := by
    refine (QuotField.cls_eq_iff _ _).mpr ⟨⟨(Poly2.divAux P64.bits 64 64 c).1⟩, ?_⟩
    rw [Poly2.mul_comm]
    exact (congrArg (· + _) e).trans (ZK.add_cancel _ _)
  rw [same, val_small lt]

private theorem val_clmul (a b : K64) : val (GF64.clmul a.word b.word) = a * b := by
  show val (GF64.clmulAux 64 _ _ 0) = _
  rw [clmulAux_eq, Nat.zero_xor, Poly2.clmul_fuel 64 _ _ b.word_lt]
  rfl

private theorem clmul_word_lt (a b : K64) : GF64.clmul a.word b.word < 2^128 := by
  show GF64.clmulAux 64 _ _ 0 < _
  rw [clmulAux_eq, Nat.zero_xor]
  exact clmul_lt 64 64 _ _ a.word_lt

/-- The product of `K64` is the reference product of `field.rs` on all pairs of words. -/
theorem K64.mul_matches_rust (a b : K64) : (a * b).word = GF64.mul a.word b.word := by
  rw [GF64.mul, reduceAux_word _ (clmul_word_lt a b), val_clmul]

/-- Two maps that respect sums agree below `2^n` if they agree on the powers of two. -/
private theorem linear_ext {f g : Nat → Nat} (hf : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (hg : ∀ a b, g (a ^^^ b) = g a ^^^ g b) (n : Nat) (basis : ∀ i < n, f (2^i) = g (2^i))
    (a : Nat) (ha : a < 2^n) : f a = g a := by
  induction n generalizing a with
  | zero =>
    have z {h : Nat → Nat} (hh : ∀ a b, h (a ^^^ b) = h a ^^^ h b) : h 0 = 0 := by
      have := hh 0 0
      rwa [Nat.xor_self, Nat.xor_self] at this
    rw [Nat.lt_one_iff.mp ha, z hf, z hg]
  | succ n ih =>
    have rest := ih fun i hi => basis i (Nat.lt_succ_of_lt hi)
    cases top : a.testBit n
    · exact rest a (Poly2.clear_top ha top)
    · have pow : 2^n < 2^(n+1) := by
        rw [Nat.pow_succ]; have := Nat.two_pow_pos n; omega
      have low := rest (a ^^^ 2^n) (Poly2.clear_top (Nat.xor_lt_two_pow ha pow) (by
        rw [Nat.testBit_xor, top, Nat.testBit_two_pow_self]; rfl))
      have back : a = (a ^^^ 2^n) ^^^ 2^n := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      rw [back, hf, hg, low, basis n (Nat.lt_succ_self n)]

private theorem reduce_xor (a b : Nat) :
    GF64.reduce (a ^^^ b) = GF64.reduce a ^^^ GF64.reduce b := by
  simp only [GF64.reduce, Nat.shiftRight_xor_distrib, Nat.shiftLeft_xor_distrib,
    Nat.and_xor_distrib_right]
  ac_rfl

set_option maxRecDepth 100000 in
private theorem reduce_basis : ∀ i : Fin 128,
    GF64.reduce (2^i.val) = (polyMod ⟨2^i.val⟩ P64).bits := by decide +kernel

/-- `reduce` of `field.rs` is the remainder modulo `P64` for every 128-bit product. -/
theorem reduce_matches_rust (c : Nat) (hc : c < 2^128) :
    GF64.reduce c = (polyMod ⟨c⟩ P64).bits :=
  linear_ext (g := fun c => (polyMod ⟨c⟩ P64).bits) reduce_xor
    (fun a b => congrArg K64.word (val_xor a b)) 128
    (fun i hi => reduce_basis ⟨i, hi⟩) c hc

private theorem reduce_word (c : Nat) (hc : c < 2^128) : GF64.reduce c = (val c).word :=
  reduce_matches_rust c hc

/-- One line of `spread` with `xor` for `or`. -/
private def spreadStep (s m x : Nat) : Nat := (x ^^^ x <<< s) &&& m

private theorem spreadStep_xor (s m a b : Nat) :
    spreadStep s m (a ^^^ b) = spreadStep s m a ^^^ spreadStep s m b := by
  simp only [spreadStep, Nat.shiftLeft_xor_distrib, ← Nat.and_xor_distrib_right]
  congr 1
  ac_rfl

/-- The bits that one line of `spread` joins do not overlap under its mask. -/
private theorem or_eq_step {s m m' x : Nat} (hx : x &&& m' = x) (hm : m' &&& m' <<< s &&& m = 0) :
    (x ||| x <<< s) &&& m = spreadStep s m x := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h1 : x.testBit i = true → m'.testBit i = true := fun h => by
    rw [← hx, Nat.testBit_and, Bool.and_eq_true] at h; exact h.2
  have h2 : (x <<< s).testBit i = true → (m' <<< s).testBit i = true := fun h => by
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    have := h.2
    rw [← hx, Nat.testBit_and, Bool.and_eq_true] at this
    exact this.2
  have h3 := congrArg (Nat.testBit · i) hm
  simp only [Nat.testBit_and, Nat.zero_testBit] at h3
  rw [spreadStep, Nat.testBit_and, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
  cases e1 : x.testBit i <;> cases e2 : (x <<< s).testBit i <;> try rfl
  rw [h1 e1, h2 e2, Bool.and_self, Bool.true_and] at h3
  rw [h3, Bool.and_false, Bool.and_false]

private theorem step_mask (s m x : Nat) : spreadStep s m x &&& m = spreadStep s m x := by
  rw [spreadStep, Nat.and_assoc, Nat.and_self]

/-- `spread` with `xor` for `or`. -/
private def spreadXor (a : Nat) : Nat :=
  spreadStep 1 0x5555_5555_5555_5555_5555_5555_5555_5555 <|
  spreadStep 2 0x3333_3333_3333_3333_3333_3333_3333_3333 <|
  spreadStep 4 0x0F0F_0F0F_0F0F_0F0F_0F0F_0F0F_0F0F_0F0F <|
  spreadStep 8 0x00FF_00FF_00FF_00FF_00FF_00FF_00FF_00FF <|
  spreadStep 16 0x0000_FFFF_0000_FFFF_0000_FFFF_0000_FFFF <|
  spreadStep 32 0x0000_0000_FFFF_FFFF_0000_0000_FFFF_FFFF a

private theorem ones : ∀ i : Fin 64, (2^64 - 1).testBit i.val = true := by decide +kernel

private theorem spread_eq_xor (a : Nat) (ha : a < 2^64) : GF64.spread a = spreadXor a := by
  have h0 : a &&& (2^64 - 1) = a := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases h : i < 64
    · rw [ones ⟨i, h⟩, Bool.and_true]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h))), Bool.false_and]
  simp only [GF64.spread, spreadXor]
  rw [or_eq_step h0 (by decide), or_eq_step (step_mask ..) (by decide),
    or_eq_step (step_mask ..) (by decide), or_eq_step (step_mask ..) (by decide),
    or_eq_step (step_mask ..) (by decide), or_eq_step (step_mask ..) (by decide)]

private theorem square_xor (a b : Nat) :
    ((⟨a ^^^ b⟩ : Poly2) * ⟨a ^^^ b⟩).bits =
      ((⟨a⟩ : Poly2) * ⟨a⟩).bits ^^^ ((⟨b⟩ : Poly2) * ⟨b⟩).bits := by
  show (((⟨a⟩ : Poly2) + ⟨b⟩) * (⟨a⟩ + ⟨b⟩)).bits = ((⟨a⟩ : Poly2) * ⟨a⟩ + ⟨b⟩ * ⟨b⟩).bits
  rw [Poly2.add_mul, Poly2.mul_add, Poly2.mul_add, Poly2.mul_comm ⟨b⟩ ⟨a⟩]
  generalize (⟨a⟩ : Poly2) * ⟨b⟩ = c
  rw [show (⟨a⟩ * ⟨a⟩ + c + (c + ⟨b⟩ * ⟨b⟩) : Poly2) = ⟨a⟩ * ⟨a⟩ + ⟨b⟩ * ⟨b⟩ + c + c by ac_rfl,
    ZK.add_cancel]

set_option maxRecDepth 100000 in
private theorem square_basis : ∀ i : Fin 64,
    spreadXor (2^i.val) = ((⟨2^i.val⟩ : Poly2) * ⟨2^i.val⟩).bits := by decide +kernel

/-- `K::square` of `field.rs`, `reduce(spread(a))`, is the square of `K64` on every word. -/
theorem K64.square_matches_rust (a : K64) : (sq a).word = GF64.reduce (GF64.spread a.word) := by
  have e : GF64.spread a.word = (a.rem * a.rem).bits := by
    rw [spread_eq_xor _ a.word_lt]
    exact linear_ext (f := spreadXor) (g := fun n => ((⟨n⟩ : Poly2) * ⟨n⟩).bits)
      (fun x y => by simp only [spreadXor, spreadStep_xor]) square_xor 64
      (fun i hi => square_basis ⟨i, hi⟩) a.word a.word_lt
  have lt : (a.rem * a.rem).bits < 2^128 := by
    show Poly2.clmul (a.word.log2 + 1) a.word a.word < _
    rw [← Poly2.clmul_fuel 64 _ _ a.word_lt]
    exact clmul_lt 64 64 _ _ a.word_lt
  rw [e, reduce_matches_rust _ lt]
  rfl

end Rust

/-- `extension_product` of `field.rs`: six carry-less products, folded by `y^3 = y + 1` before
three reductions. -/
def extensionProduct (a0 a1 a2 b0 b1 b2 : Nat) : Nat × Nat × Nat :=
  let p0 := GF64.clmul a0 b0
  let p1 := GF64.clmul a1 b1
  let p2 := GF64.clmul a2 b2
  let e1 := GF64.clmul (a0 ^^^ a1) (b0 ^^^ b1) ^^^ p0 ^^^ p1
  let e2 := GF64.clmul (a0 ^^^ a2) (b0 ^^^ b2) ^^^ p0 ^^^ p2 ^^^ p1
  let e3 := GF64.clmul (a1 ^^^ a2) (b1 ^^^ b2) ^^^ p1 ^^^ p2
  (GF64.reduce (p0 ^^^ e3), GF64.reduce (e1 ^^^ e3 ^^^ p2), GF64.reduce (e2 ^^^ p2))

namespace E192

/-- The generator `E::GEN`, the class of `x`. -/
def gen : E192 := ⟨K64.gen, 0, 0⟩

/-- The class of `y`. -/
def y : E192 := ⟨0, 1, 0⟩

/-- `E` is the extension of `K` by a root of `y^3 + y + 1`, and a scalar acts as an element of the
subfield `K`. -/
theorem extension : y * y * y = y + 1 ∧
    ∀ (k : K64) (a : E192), Ext3.smul k a = (⟨k, 0, 0⟩ : E192) * a := by
  constructor
  · decide +kernel
  · intro k a
    show (⟨k * a.c0, k * a.c1, k * a.c2⟩ : E192) = _
    rw [Cubic.mul_def]
    simp only [zero_mul, add_zero]

/-- The elements `1, y, y^2` are a basis over `K`. -/
theorem basis (a : E192) : a = ⟨a.c0, 0, 0⟩ + ⟨a.c1, 0, 0⟩ * y + ⟨a.c2, 0, 0⟩ * (y * y) := by
  have y2 : y * y = ⟨0, 0, 1⟩ := by decide +kernel
  rw [y2]
  simp only [y, Cubic.mul_def, Cubic.add_def, mul_zero, mul_one, add_zero, zero_add]

/-- The product of `E192` is the six-product formula of `field.rs` on all limbs. -/
theorem mul_matches_rust (a b : E192) : ((a * b).c0.word, (a * b).c1.word, (a * b).c2.word) =
    extensionProduct a.c0.word a.c1.word a.c2.word b.c0.word b.c1.word b.c2.word := by
  have w (u v : K64) : u.word ^^^ v.word = (u + v).word := rfl
  have lt := clmul_word_lt
  simp only [extensionProduct, w]
  rw [reduce_word _ (by repeat first | exact lt _ _ | apply Nat.xor_lt_two_pow),
    reduce_word _ (by repeat first | exact lt _ _ | apply Nat.xor_lt_two_pow),
    reduce_word _ (by repeat first | exact lt _ _ | apply Nat.xor_lt_two_pow)]
  simp only [val_xor, val_clmul]
  rw [Cubic.mul_def]
  simp only [Prod.mk.injEq]
  refine ⟨congrArg K64.word ?_, congrArg K64.word ?_, congrArg K64.word ?_⟩ <;>
    generalize a.c0 = a0 <;> generalize a.c1 = a1 <;> generalize a.c2 = a2 <;>
    generalize b.c0 = b0 <;> generalize b.c1 = b1 <;> generalize b.c2 = b2 <;> char2_ring

/-- The reference vectors `K_VECTORS` and the first two of `E_VECTORS` in the tests of `field.rs`:
products of two elements. -/
theorem rust_vectors :
    (let k (n : Nat) (h : n < 2^64 := by decide) := K64.ofWord n h
    k 0x01090913877ed8ed * k 0x66ab35ac2768468f = k 0x50c4519dc383744a ∧
    k 0xa7715ae18f12a3b5 * k 0x05743059f43fa4f5 = k 0xeb64cd9cd9cda6df ∧
    k 0xbd3efb4705e79ddd * k 0x3aff618604de4ae0 = k 0xc3d7a95fa9cb59bb ∧
    (⟨k 0x950e87d7f5606615, k 0x2c61275c9e6b6cf8, k 0x1f00bca0042db923⟩ : E192) *
      ⟨k 0x6dbca290a9eab706, k 0x4c10a4fe30cffdda, k 0xf26fff4cc4fd394d⟩ =
      ⟨k 0x888a0fc35abaf5f6, k 0x68a84cbc132b0649, k 0x9fdeaf613003cabe⟩ ∧
    (⟨k 0x6814a2bc786a6d2d, k 0xa26b351e6c8042c5, k 0x54760e7fbc051c6c⟩ : E192) *
      ⟨k 0xd4c08880a5a4666d, k 0x29610ae0eed8f1e7, k 0xc34bd8e2fe5213e5⟩ =
      ⟨k 0x2ad322ebf2f9043b, k 0x8ac800aa67154c80, k 0x6d0f76651d3c4d0c⟩) := by
  decide +kernel

/-! ### The Frobenius map and the orbit of the generator -/

private theorem sq_limbs (a : E192) : sq a = ⟨sq a.c0, sq a.c2, sq a.c1 + sq a.c2⟩ := by
  obtain ⟨a0, a1, a2⟩ := a
  simp only [sq, Cubic.mul_def, Cubic.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> char2_ring

private theorem frob_three (q : Nat) (a : E192) :
    frob (3 * q) a = ⟨frob (3 * q) a.c0, frob (3 * q) a.c1, frob (3 * q) a.c2⟩ := by
  have one (b : E192) : frob 3 b = ⟨frob 3 b.c0, frob 3 b.c1, frob 3 b.c2⟩ := by
    show sq (sq (sq b)) = ⟨sq (sq (sq b.c0)), sq (sq (sq b.c1)), sq (sq (sq b.c2))⟩
    simp only [sq_limbs, sq_add, Cubic.mk.injEq, true_and]
    constructor <;> char2_ring
  induction q with
  | zero => rfl
  | succ q ih => rw [Nat.mul_succ, Nat.add_comm, frob_add_exp, ih, one]; simp only [frob_add_exp]

/-- `E::frobenius` of `field.rs`: 64 squarings fix `K` and send `y` to `y^2`. -/
theorem frob_64 (a : E192) : frob 64 a = ⟨a.c0, a.c2, a.c1 + a.c2⟩ := by
  have k (c : K64) : sq (frob (3 * 21) c) = c :=
    (frob_add_exp 1 (3 * 21) c).symm.trans (K64.frob_64 c)
  refine (frob_add_exp 1 (3 * 21) a).trans ?_
  show sq (frob (3 * 21) a) = _
  rw [frob_three, sq_limbs]
  show (⟨sq (frob (3 * 21) a.c0), sq (frob (3 * 21) a.c2),
    sq (frob (3 * 21) a.c1) + sq (frob (3 * 21) a.c2)⟩ : E192) = _
  rw [k, k, k]

/-- Every element satisfies `a^(2^192) = a`. -/
theorem frob_192 (a : E192) : frob 192 a = a := by
  have h (c : K64) : frob (3 * 64) c = c := by
    rw [Nat.mul_comm]; exact frob_mul_index (K64.frob_64 c) 3
  show frob (3 * 64) a = a
  rw [frob_three, h, h, h]

/-- `E::inv` of `field.rs`: with `m` the product of the two conjugates of `a`, the product `a m`
is a limb of `K`, and the inverse is `m` times the inverse of that limb. -/
theorem inv_matches_rust (a : E192) :
    let m := frob 64 a * frob 64 (frob 64 a)
    a⁻¹ = m * ⟨(a * m).c0⁻¹, 0, 0⟩ := by
  have e : frob 64 a * frob 64 (frob 64 a) = a.adj := by
    rw [frob_64, frob_64]
    obtain ⟨a0, a1, a2⟩ := a
    simp only [Cubic.mul_def, Cubic.adj, Cubic.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> char2_ring
  show a⁻¹ = (frob 64 a * frob 64 (frob 64 a)) *
    ⟨(a * (frob 64 a * frob 64 (frob 64 a))).c0⁻¹, 0, 0⟩
  rw [e, Cubic.mul_adj]
  rfl

/-- The generator returns after 64 squarings, and its 64 conjugates are distinct. These are the
hypotheses of the ring switch. -/
theorem gen_orbit_valid :
    frob 64 gen = gen ∧ ((List.range 64).map fun k => frob k gen).Nodup := by
  have hmul : ∀ a b, a < 2^64 → b < 2^64 →
      (⟨val (GF64.mul a b), 0, 0⟩ : E192) = ⟨val a, 0, 0⟩ * ⟨val b, 0, 0⟩ := by
    intro a b ha hb
    have m := K64.mul_matches_rust (val a) (val b)
    rw [val_small ha, val_small hb] at m
    rw [← m, val_word, Cubic.mul_def]
    simp only [mul_zero, zero_mul, add_zero]
  have hinj : ∀ a b, a < 2^64 → b < 2^64 →
      (⟨val a, 0, 0⟩ : E192) = ⟨val b, 0, 0⟩ → a = b := by
    intro a b ha hb e
    have v : val a = val b := congrArg Cubic.c0 e
    rw [← val_small ha, ← val_small hb, v]
  have h := transfer_orbit_hom (fun n => (⟨val n, 0, 0⟩ : E192)) hmul hinj
  have g : (⟨val 2, 0, 0⟩ : E192) = gen :=
    congrArg (fun c => (⟨c, 0, 0⟩ : E192)) (val_word K64.gen)
  simp only [g] at h
  exact h

/-! ### The `2^192` elements -/

/-- The elements are the numbers below `2^192`, with `c0` in the low 64 bits. This is the
little-endian number of `E::to_bytes`. -/
def toFin : Bijection E192 (Fin (2^192)) where
  toFun a := ⟨a.c0.word + 2^64 * a.c1.word + 2^128 * a.c2.word, by
    have := a.c0.word_lt
    have := a.c1.word_lt
    have := a.c2.word_lt
    omega⟩
  invFun i := ⟨K64.ofWord (i.val % 2^64) (Nat.mod_lt _ (by decide)),
    K64.ofWord (i.val / 2^64 % 2^64) (Nat.mod_lt _ (by decide)),
    K64.ofWord (i.val / 2^128) (by have := i.isLt; omega)⟩
  left_inv a := by
    have h0 := a.c0.word_lt
    have h1 := a.c1.word_lt
    have h2 := a.c2.word_lt
    refine Cubic.ext (K64.word_injective _ _ ?_) (K64.word_injective _ _ ?_)
      (K64.word_injective _ _ ?_)
    · show (a.c0.word + 2^64 * a.c1.word + 2^128 * a.c2.word) % 2^64 = a.c0.word
      omega
    · show (a.c0.word + 2^64 * a.c1.word + 2^128 * a.c2.word) / 2^64 % 2^64 = a.c1.word
      omega
    · show (a.c0.word + 2^64 * a.c1.word + 2^128 * a.c2.word) / 2^128 = a.c2.word
      omega
  right_inv i := by
    apply Fin.ext
    show i.val % 2^64 + 2^64 * (i.val / 2^64 % 2^64) + 2^128 * (i.val / 2^128) = i.val
    omega

/-- All elements of `E`, as a finite space. The list is never computed. -/
def space : Space E192 := Space.map toFin.symm (finSpace (2^192))

/-- `E` has `2^192` elements, the `extSize` of the error budgets. -/
theorem space_card : space.points.length = extSize := finSpace_map_length _

end E192

/-! ## The protocol theorems over `E` -/

/-- False slices pass the ring switch for at most `2 / 2^192` of the `2^3072` challenges, at the
generator of `field.rs`. -/
theorem ring_switch_sound_E192 {s s' : Fin 64 → E192} (hs : ∃ i, s i ≠ s' i) :
    (challenges E192.space).points.length = (2^192)^16 ∧
    (challenges E192.space).points.countP (fun fg => decide
      (ringTarget E192.gen s' fg.1 fg.2 = ringTarget E192.gen s fg.1 fg.2)) * 2^192 ≤
        2 * (challenges E192.space).points.length := by
  have card : E192.space.points.length = 2^192 := E192.space_card
  constructor
  · rw [challenges, Space.length_prod, Space.length_pi, card, ← Nat.pow_add]
  · have h := ring_switch_sound E192.space E192.gen_orbit_valid.1 E192.gen_orbit_valid.2 hs
    rwa [card] at h

/-- A false paired claim passes the batch for at most `2 · 2^192 - 1` of the `2^384` draws of
`gamma` and `eta`, and two root events of degree one over `E` cover these draws. -/
theorem paired_eval_sound_E192 {aP aQ bP bQ vA vB crossAB crossBA : E192}
    (h : aP ≠ vA ∨ bQ ≠ vB) :
    (Space.prod E192.space E192.space).points.length = 2^192 * 2^192 ∧
    (Space.prod E192.space E192.space).points.countP
      (PairedOpening.pairedBad aP aQ bP bQ vA vB crossAB crossBA) ≤ 2 * 2^192 - 1 ∧
    ∃ events : List (RootEvent (Space.prod E192.space E192.space) E192.space),
      events.map RootEvent.degree = [1, 1] ∧
      ∀ c, PairedOpening.pairedBad aP aQ bP bQ vA vB crossAB crossBA c = true →
        events.any (fun e => e.bad c) = true := by
  have card : E192.space.points.length = 2^192 := E192.space_card
  have count := PairedOpening.paired_eval_bad_count E192.space (aQ := aQ) (bP := bP)
    (crossAB := crossAB) (crossBA := crossBA) h
  obtain ⟨events, degree, cover, _⟩ := PairedOpening.paired_eval_root_events E192.space
    (aQ := aQ) (bP := bP) (crossAB := crossAB) (crossBA := crossBA) h
  rw [card] at count
  exact ⟨by rw [Space.length_prod, card], count, events, degree, cover⟩

/-- A false paired claim passes with probability at most `(single + 2^depth + 2) / 2^192`, if the
line exception `prox` and the single opening `opening` have the counts `2^depth` and `single`. -/
theorem paired_opening_error_E192 {R : Type} (rest : Space R)
    {aP aQ bP bQ vA vB crossAB crossBA : E192} (h : aP ≠ vA ∨ bQ ≠ vB) (depth single : Nat)
    (accept prox opening : (E192 × E192) × R → Bool)
    (reduction : ∀ ω, accept ω = true → prox ω = true ∨
      PairedOpening.pairedBad aP aQ bP bQ vA vB crossAB crossBA ω.1 = true ∨ opening ω = true)
    (line : (PairedOpening.coins E192.space rest).points.countP prox * 2^192 ≤
      2^depth * (PairedOpening.coins E192.space rest).points.length)
    (hopen : (PairedOpening.coins E192.space rest).points.countP opening * 2^192 ≤
      single * (PairedOpening.coins E192.space rest).points.length) :
    (PairedOpening.coins E192.space rest).points.countP accept * 2^192 ≤
      (single + (2^depth + 2)) * (PairedOpening.coins E192.space rest).points.length := by
  have card : E192.space.points.length = 2^192 := E192.space_card
  have bound := PairedOpening.paired_opening_error_bound E192.space rest h depth single accept prox
    opening reduction
  rw [card] at bound
  exact bound line hopen

/-- The 129-bit composition for root events over `E`. The number of field elements is no longer a
hypothesis. -/
theorem root_events_l1_bound_E192 {Ω : Type} {space : Space Ω} (p : Budget) (hp : p ∈ pinned)
    (events : List (RootEvent space E192.space)) (positive : 0 < space.points.length)
    (charge : (events.map RootEvent.degree).sum ≤ p.degree) (failure wrapper opening : Nat)
    (reduction : failure ≤ wrapper + space.points.countP
      (fun x => events.any (fun e => e.bad x)) + opening)
    (hw : wrapper * extSize ≤ p.wrapper * space.points.length)
    (ho : opening * extSize ≤ p.opening * space.points.length) :
    failure * 2^129 ≤ space.points.length :=
  root_events_l1_bound p hp events E192.space_card positive charge failure wrapper opening
    reduction hw ho

/-! ### The simulator over `K` and `E` -/

/-- Functions of a bit and an index. -/
private def boolSplit {w : Nat} {A : Type} :
    Bijection ((Fin w → A) × (Fin w → A)) (Bool × Fin w → A) where
  toFun f := fun r => if r.1 then f.2 r.2 else f.1 r.2
  invFun g := (fun r => g (false, r), fun r => g (true, r))
  left_inv _ := rfl
  right_inv g := funext fun ⟨b, r⟩ => by cases b <;> rfl

/-- All coins of the modeled view: the masks of `n` rounds over `E` and the pads over `K`. -/
def coinSpace (l i n : Nat) : Space (Coins K64 E192 l i n) :=
  let w := ZkLayout.width (ZkLayout.committed_n l i)
  let tape := Space.prod E192.space
    (Space.pi (Space.prod E192.space (Space.prod E192.space E192.space)) n)
  let column := Space.map boolSplit (Space.prod (Space.pi K64.space w) (Space.pi K64.space w))
  Space.prod tape (Space.prod (Space.pi column 32) (Space.pi (Space.pi K64.space w) 32))

/-- Perfect simulation over the fields of the protocol. The transcript of a valid witness and the
witness-free simulator give every event the same count over all coins. -/
theorem hvzk_counts_E192 {l i n : Nat} (g : Game K64 E192 l i n) (guard : g.opening.BatchGuard)
    (s : ClaimSolver g) (hr : g.ρ ≠ 0) (w : Witness K64 E192 l i n) (hw : Valid g w)
    (event : Stream E192 × Opening.View K64 E192 (ZkLayout.committed_n l i) g.opening.qs → Bool) :
    (coinSpace l i n).points.countP (event ∘ real g w) =
      (coinSpace l i n).points.countP (event ∘ idealSim g s) :=
  perfect_hvzk_counts g guard s hr w hw _ (coinSpace l i n).unique (coinSpace l i n).complete event

/-- The fields of the protocol satisfy every class and hypothesis that the theorems over `K` and
`E` assume: two fields, the three-limb basis, `2^192` elements, and a generator with a full
orbit. -/
theorem protocol_field_nonvacuous :
    ∃ (_ : Char2Field K64) (_ : Char2Field E192) (_ : Ext3 K64 E192) (field : Space E192),
      field.points.length = 2^192 ∧ frob 64 E192.gen = E192.gen ∧
        ((List.range 64).map fun k => frob k E192.gen).Nodup :=
  ⟨inferInstance, inferInstance, inferInstance, E192.space, E192.space_card, E192.gen_orbit_valid⟩

end GkrKeccak.ProtocolField
