import Rvm.Field

/-! The digit chip of `core/rvm/src/air.rs` and the range checks that
`core/rvm/src/circuit.rs` builds from it.

`equation` is the list `e[0..47]` of `Chips::digits` over arbitrary extension
values. A row reads its input cell from columns `0..3` and its output cell
from `3..6`. Only the first input lane enters an equation, so `index` and
`work` say nothing about the other two lanes. -/
namespace Rvm

open Lean.Grind (Semiring)

namespace Ef

theorem natCast_add (m n : Nat) : ((m + n : Nat) : Ef) = m + n := Semiring.natCast_add m n
theorem natCast_mul (m n : Nat) : ((m * n : Nat) : Ef) = m * n := Semiring.natCast_mul m n

theorem natCast_inj {m n : Nat} (hm : m < P) (hn : n < P) : (m : Ef) = n ↔ m = n :=
  ⟨fun h => Fp.ofNat_inj hm hn (ofBase_inj.1 h), fun h => h ▸ rfl⟩

/-- A base element is the numeral of its canonical value. -/
theorem ofBase_val (x : Fp) : ((x.val : Nat) : Ef) = ofBase x := by
  rw [natCast_def, Fp.ofNat_val]

theorem c0_natCast {n : Nat} (h : n < P) : (n : Ef).c0.val = n := Fp.val_ofNat_lt h

end Ef

namespace Digits

/-- `digits::DIGITS`, the first of 32 digit columns. -/
def DIGITS : Nat := 6
/-- `digits::INVERSE`. -/
def INVERSE : Nat := 38
/-- `digits::WIDTH`, the first of [`FLAGS`] width flags. -/
def WIDTH : Nat := 48
/-- `digits::MIN`, the digits that always belong to the output. -/
def MIN : Nat := 8
/-- `digits::FLAGS`. -/
def FLAGS : Nat := 6
/-- `ctl::POINTER`. -/
def POINTER : Nat := 60

/-- `sum_(i < n) 4^i m[start + i]`. -/
def weigh (m : Nat → Ef) (start : Nat) : Nat → Ef
  | 0 => 0
  | n + 1 => weigh m start n + ((4 ^ n : Nat) : Ef) * m (start + n)

/-- The output digits from [`MIN`] that their flags select, `n` of them. -/
def flagged (m : Nat → Ef) : Nat → Ef
  | 0 => 0
  | n + 1 => flagged m n + ((4 ^ (MIN + n) : Nat) : Ef) * m (WIDTH + n) * m (DIGITS + MIN + n)

/-- Columns that a digit row requires to be zero, with the high output lanes. -/
def unused : List Nat := [4, 5, WIDTH + FLAGS, WIDTH + FLAGS + 1, POINTER + 2, POINTER + 3]

/-- `e[i]` of `Chips::digits`. -/
def equation (m : Nat → Ef) (i : Nat) : Ef :=
  let index := weigh m DIGITS MIN
  let middle := weigh m (DIGITS + MIN) 8
  let high := weigh m (DIGITS + 16) 16
  if i < 32 then
    let d := m (DIGITS + i)
    let w := d * (d + -3)
    w * (w + 2)
  else if i = 32 then
    index + ((4 ^ MIN : Nat) : Ef) * middle + ((4 ^ 16 : Nat) : Ef) * high + -1 * m 0
  else if i = 33 then (high + -((2 ^ 32 - 1 : Nat) : Ef)) * m INVERSE + -1
  else if i = 34 then index + flagged m FLAGS + -1 * m 3
  else if i < 41 then m (WIDTH + (i - 35)) * (m (WIDTH + (i - 35)) + -1)
  else m (unused.getD (i - 41) 0)

/-- All 47 equations of a digit row hold. -/
def Satisfied (m : Nat → Ef) : Prop := ∀ i < 47, equation m i = 0

/-! ### Values of digit strings -/

/-- `sum_(i < n) d (start + i) 4^i` over the integers. -/
def value (d : Nat → Nat) (start : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => value d start n + 4 ^ n * d (start + n)

private theorem value_lt {d : Nat → Nat} {start : Nat} :
    ∀ n, (∀ i < n, d (start + i) < 4) → value d start n < 4 ^ n
  | 0, _ => Nat.zero_lt_one
  | n + 1, h => by
    have ih := value_lt n fun i hi => h i (by omega)
    have := Nat.mul_le_mul_left (4 ^ n) (Nat.le_of_lt_succ (h n (by omega)))
    show value d start n + 4 ^ n * d (start + n) < 4 ^ (n + 1)
    rw [Nat.pow_succ]
    omega

private theorem value_split (d : Nat → Nat) (start a : Nat) :
    ∀ b, value d start (a + b) = value d start a + 4 ^ a * value d (start + a) b
  | 0 => by simp [value]
  | b + 1 => by
    show value d start (a + b) + 4 ^ (a + b) * d (start + (a + b)) = _
    rw [value_split d start a b, value, Nat.mul_add, Nat.pow_add, Nat.mul_assoc,
      Nat.add_assoc start, Nat.add_assoc]

private theorem value_mod {d : Nat → Nat} (n w : Nat) (hw : w ≤ n) (h : ∀ i < n, d i < 4) :
    value d 0 n % 4 ^ w = value d 0 w := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hw
  rw [value_split, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (value_lt w fun i hi => by rw [Nat.zero_add]; exact h i (by omega))

/-- The digits of a number have that value. -/
private theorem value_digits (v start : Nat) :
    ∀ n, value (fun i => v / 4 ^ i % 4) start n = v / 4 ^ start % 4 ^ n
  | 0 => by simp [value, Nat.mod_one]
  | n + 1 => by
    show value _ start n + 4 ^ n * (v / 4 ^ (start + n) % 4) = _
    rw [value_digits v start n, Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.pow_succ,
      Nat.mod_mul]

private theorem weigh_eq {m : Nat → Ef} {d : Nat → Nat} {start : Nat} :
    ∀ n, (∀ i < n, m (DIGITS + (start + i)) = (d (start + i) : Nat)) →
      weigh m (DIGITS + start) n = (value d start n : Nat)
  | 0, _ => rfl
  | n + 1, h => by
    have ih := weigh_eq n fun i hi => h i (by omega)
    rw [weigh, value, ih, Nat.add_assoc, h n (by omega), Ef.natCast_add, Ef.natCast_mul]

/-- The flags of a row select `w` output digits. -/
def Selects (m : Nat → Ef) (w : Nat) : Prop :=
  ∀ i < FLAGS, m (WIDTH + i) = if MIN + i < w then 1 else 0

private theorem flagged_eq {m : Nat → Ef} {d : Nat → Nat} {w : Nat} (hw : MIN ≤ w)
    (hd : ∀ i < 32, m (DIGITS + i) = (d i : Nat)) (hs : Selects m w) :
    ∀ n ≤ FLAGS, ((value d 0 MIN : Nat) : Ef) + flagged m n = (value d 0 (min w (MIN + n)) : Nat)
  | 0, _ => by
    rw [flagged, Nat.add_zero, Nat.min_eq_right hw]
    exact Semiring.add_zero _
  | n + 1, h => by
    have ih := flagged_eq hw hd hs n (by omega)
    have hn : MIN + n < 32 := by unfold MIN FLAGS at *; omega
    rw [flagged, ← Semiring.add_assoc, ih, hs n (by omega), Nat.add_assoc DIGITS, hd _ hn]
    split
    · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega), ← Nat.add_assoc, value,
        Nat.zero_add, Ef.natCast_add, Ef.natCast_mul]
      grobner
    · rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
      grobner

/-- The base-four digits that a satisfied row holds. -/
def digit (m : Nat → Ef) (i : Nat) : Nat := (m (DIGITS + i)).c0.val

/-- The value of all 32 digits of a row. -/
def raw (m : Nat → Ef) : Nat := value (digit m) 0 32

private theorem digit_spec {m : Nat → Ef} (h : Satisfied m) {i : Nat} (hi : i < 32) :
    digit m i < 4 ∧ m (DIGITS + i) = (digit m i : Nat) := by
  have e := h i (by omega)
  simp only [equation, ite_eq_left hi] at e
  have roots := (Ef.quartic_roots_0123 (d := m (DIGITS + i))).1 (by grobner)
  unfold digit
  rcases roots with h | h | h | h <;> rw [h] <;> decide

private theorem raw_split (d : Nat → Nat) :
    value d 0 32 = value d 0 8 + 4 ^ 8 * value d 8 8 + 4 ^ 16 * value d 16 16 := by
  rw [show 32 = 16 + 16 by rfl, value_split d 0 16 16, show 16 = 8 + 8 by rfl,
    value_split d 0 8 8]

/-- What the 47 equations force. Each digit is a base element among
`0, 1, 2, 3`. The high half is not all ones, so the integer value of the digits
is below `P - 1` and is the canonical value of the input lane. For the flags of
a width `w`, the output is the base element of the low `w` digits. -/
theorem digits_sound {m : Nat → Ef} (h : Satisfied m) :
    (∀ i < 32, digit m i < 4 ∧ m (DIGITS + i) = (digit m i : Nat)) ∧
    value (digit m) 16 16 < 2 ^ 32 - 1 ∧
    raw m < P - 1 ∧
    m 0 = (raw m : Nat) ∧ (m 0).c0.val = raw m ∧
    (∀ w, MIN ≤ w → w ≤ MIN + FLAGS → Selects m w → m 3 = (raw m % 4 ^ w : Nat)) ∧
    m 4 = 0 ∧ m 5 = 0 := by
  have spec := fun i hi => digit_spec h (i := i) hi
  have low (start n : Nat) (hn : start + n ≤ 32) :
      weigh m (DIGITS + start) n = (value (digit m) start n : Nat) :=
    weigh_eq n fun i _ => (spec (start + i) (by omega)).2
  have bound (start n : Nat) (hn : start + n ≤ 32) : value (digit m) start n < 4 ^ n :=
    value_lt n fun i _ => (spec (start + i) (by omega)).1
  have b0 := bound 0 8 (by decide)
  have b1 := bound 8 8 (by decide)
  have b2 := bound 16 16 (by decide)
  have high : value (digit m) 16 16 < 2 ^ 32 - 1 := by
    have e := h 33 (by decide)
    simp only [equation, low 16 16 (by decide), show ¬33 < 32 by decide, ite_false,
      show ¬33 = 32 by decide, ite_true] at e
    have ne : value (digit m) 16 16 ≠ 2 ^ 32 - 1 := by
      intro eq
      rw [eq] at e
      exact Ef.zero_ne_one (by grobner)
    omega
  have split := raw_split (digit m)
  have hP := P_val
  have lt : raw m < P - 1 := by
    unfold raw
    omega
  have input : m 0 = (raw m : Nat) := by
    have e := h 32 (by decide)
    have w0 := low 0 8 (by decide)
    simp only [equation, low 16 16 (by decide), show ¬32 < 32 by decide, ite_false, ite_true] at e
    rw [show weigh m DIGITS MIN = _ from w0,
      show weigh m (DIGITS + MIN) 8 = _ from low 8 8 (by decide)] at e
    rw [raw, split, Ef.natCast_add, Ef.natCast_add, Ef.natCast_mul, Ef.natCast_mul]
    unfold MIN at e
    grobner
  refine ⟨spec, high, lt, input, ?_, ?_, h 41 (by decide), h 42 (by decide)⟩
  · rw [input, Ef.c0_natCast (by omega)]
  · intro w hw top sel
    have e := h 34 (by decide)
    have w0 := low 0 8 (by decide)
    simp only [equation, show ¬34 < 32 by decide, show ¬34 = 32 by decide,
      show ¬34 = 33 by decide, ite_false, ite_true] at e
    rw [show weigh m DIGITS MIN = _ from w0,
      show value (digit m) 0 8 = value (digit m) 0 MIN from rfl,
      flagged_eq hw (fun i hi => (spec i hi).2) sel FLAGS (Nat.le_refl _),
      Nat.min_eq_left top] at e
    rw [raw, value_mod 32 w (by unfold MIN FLAGS at top; omega) fun i hi => (spec i hi).1]
    grobner

/-! ### A digit row between two cells -/

/-- A row that reads `x` and writes `y`, with the program columns of a check
of `w` digits. -/
def Wired (m : Nat → Ef) (x y : Ef) (w : Nat) : Prop :=
  Satisfied m ∧ Selects m w ∧
  (m 0 = Ef.ofBase x.c0 ∧ m 1 = Ef.ofBase x.c1 ∧ m 2 = Ef.ofBase x.c2) ∧
  (m 3 = Ef.ofBase y.c0 ∧ m 4 = Ef.ofBase y.c1 ∧ m 5 = Ef.ofBase y.c2)

/-- `Circuit::digits` with this input, output and width. -/
def Check (x y : Ef) (w : Nat) : Prop := ∃ m, Wired m x y w

/-- The honest row for the first lane `v` of the input. -/
private def row (x y : Ef) (w : Nat) (j : Nat) : Ef :=
  let v := x.c0.val
  if j = 0 then Ef.ofBase x.c0 else if j = 1 then Ef.ofBase x.c1
  else if j = 2 then Ef.ofBase x.c2 else if j = 3 then Ef.ofBase y.c0
  else if j < 6 then 0
  else if j < 38 then ((v / 4 ^ (j - 6) % 4 : Nat) : Ef)
  else if j = 38 then (((v / 4 ^ 16 : Nat) : Ef) + -((2 ^ 32 - 1 : Nat) : Ef)).inv
  else if 48 ≤ j ∧ j < 54 then if MIN + (j - 48) < w then 1 else 0
  else 0

private theorem row_digit (x y : Ef) (w : Nat) {i : Nat} (hi : i < 32) :
    row x y w (DIGITS + i) = ((x.c0.val / 4 ^ i % 4 : Nat) : Ef) := by
  unfold row DIGITS
  simp only [show ¬6 + i = 0 by omega, show ¬6 + i = 1 by omega, show ¬6 + i = 2 by omega,
    show ¬6 + i = 3 by omega, show ¬6 + i < 6 by omega, show 6 + i < 38 by omega,
    show 6 + i - 6 = i by omega, ite_false, ite_true]

private theorem row_selects (x y : Ef) (w : Nat) : Selects (row x y w) w := by
  intro i hi
  unfold row WIDTH
  unfold FLAGS at hi
  simp only [show ¬48 + i = 0 by omega, show ¬48 + i = 1 by omega, show ¬48 + i = 2 by omega,
    show ¬48 + i = 3 by omega, show ¬48 + i < 6 by omega, show ¬48 + i < 38 by omega,
    show ¬48 + i = 38 by omega, show 48 ≤ 48 + i ∧ 48 + i < 54 by omega,
    show 48 + i - 48 = i by omega, ite_false, ite_true, and_self]

/-- A digit row exists between two cells exactly if the canonical first lane
of the input is not `P - 1` and the output is the base element of its low `w`
digits. -/
theorem check_iff {x y : Ef} {w : Nat} (hw : MIN ≤ w) (top : w ≤ MIN + FLAGS) :
    Check x y w ↔ x.c0.val < P - 1 ∧ y = (x.c0.val % 4 ^ w : Nat) := by
  constructor
  · rintro ⟨m, sat, sel, ⟨i0, -, -⟩, o0, o1, o2⟩
    obtain ⟨-, -, lt, -, val, out, z1, z2⟩ := digits_sound sat
    rw [i0] at val
    have val : x.c0.val = raw m := val
    have out := out w hw top sel
    rw [← val] at out lt
    refine ⟨lt, Ef.ext ?_ ?_ ?_⟩
    · exact Ef.ofBase_inj.1 (o0.symm.trans out)
    · exact Ef.ofBase_inj.1 (o1.symm.trans z1)
    · exact Ef.ofBase_inj.1 (o2.symm.trans z2)
  · rintro ⟨lt, rfl⟩
    have hv := x.c0.val_lt
    have hP := P_val
    generalize out : ((x.c0.val % 4 ^ w : Nat) : Ef) = y
    refine ⟨row x y w, ?_, row_selects x y w, ⟨rfl, rfl, rfl⟩, rfl, ?_, ?_⟩
    · have dig := fun i hi => row_digit x y w (i := i) hi
      have low (start n : Nat) (hn : start + n ≤ 32) : weigh (row x y w) (DIGITS + start) n =
          (x.c0.val / 4 ^ start % 4 ^ n : Nat) := by
        rw [weigh_eq (d := fun i => x.c0.val / 4 ^ i % 4) n fun i _ => dig (start + i) (by omega),
          value_digits]
      have w0 : weigh (row x y w) DIGITS MIN = (x.c0.val % 4 ^ 8 : Nat) := by
        have := low 0 8 (by decide)
        rwa [Nat.pow_zero, Nat.div_one] at this
      have w1 : weigh (row x y w) (DIGITS + MIN) 8 = _ := low 8 8 (by decide)
      have w2 := low 16 16 (by decide)
      have top16 : x.c0.val / 4 ^ 16 % 4 ^ 16 = x.c0.val / 4 ^ 16 :=
        Nat.mod_eq_of_lt (by omega)
      rw [top16] at w2
      intro i hi
      by_cases c : i < 32
      · simp only [equation, ite_eq_left c, dig i c]
        have : x.c0.val / 4 ^ i % 4 < 4 := Nat.mod_lt _ (by decide)
        generalize x.c0.val / 4 ^ i % 4 = d at this
        match d, this with
        | 0, _ | 1, _ | 2, _ | 3, _ => decide
        | _ + 4, h => exact absurd h (by omega)
      by_cases c2 : i = 32
      · subst c2
        have e : x.c0.val = x.c0.val % 4 ^ 8 + 4 ^ 8 * (x.c0.val / 4 ^ 8 % 4 ^ 8)
            + 4 ^ 16 * (x.c0.val / 4 ^ 16) := by omega
        have e := congrArg (Nat.cast (R := Ef)) e
        rw [Ef.natCast_add, Ef.natCast_add, Ef.natCast_mul, Ef.natCast_mul, Ef.ofBase_val] at e
        simp only [equation, c, ite_false, ite_true, w0, w1, w2]
        rw [show row x y w 0 = Ef.ofBase x.c0 from rfl, e]
        unfold MIN
        grobner
      by_cases c3 : i = 33
      · subst c3
        simp only [equation, c, c2, ite_false, ite_true, w2]
        rw [show row x y w INVERSE =
          (((x.c0.val / 4 ^ 16 : Nat) : Ef) + -((2 ^ 32 - 1 : Nat) : Ef)).inv from rfl,
          Ef.mul_inv_cancel]
        · decide
        · intro e
          have : ((x.c0.val / 4 ^ 16 : Nat) : Ef) = ((2 ^ 32 - 1 : Nat) : Ef) := by grobner
          have := (Ef.natCast_inj (by omega) (by decide)).1 this
          omega
      by_cases c4 : i = 34
      · subst c4
        simp only [equation, c, c2, c3, ite_false, ite_true, w0]
        have v0 : x.c0.val % 4 ^ 8 = value (fun i => x.c0.val / 4 ^ i % 4) 0 MIN := by
          have := value_digits x.c0.val 0 8
          rw [Nat.pow_zero, Nat.div_one] at this
          exact this.symm
        rw [v0, flagged_eq hw dig (row_selects x y w) FLAGS (Nat.le_refl _), Nat.min_eq_left top,
          value_digits, Nat.pow_zero, Nat.div_one, out,
          show row x y w 3 = Ef.ofBase y.c0 from rfl, ← out]
        show _ + -1 * ((x.c0.val % 4 ^ w : Nat) : Ef) = 0
        grobner
      by_cases c5 : i < 41
      · simp only [equation, c, c2, c3, c4, c5, ite_false, ite_true]
        rw [row_selects x y w (i - 35) (by unfold FLAGS; omega)]
        split <;> decide
      · obtain ⟨k, rfl⟩ : ∃ k, i = 41 + k := ⟨i - 41, by omega⟩
        have : k < 6 := by omega
        match k, this with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
        | _ + 6, h => exact absurd h (by omega)
    · rw [← out]; rfl
    · rw [← out]; rfl

/-! ### Range checks of the circuit builder -/

private theorem pow_lt {w : Nat} (top : w ≤ MIN + FLAGS) : 4 ^ w < P - 1 :=
  Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) top) (by decide)

/-- `Circuit::limb`: a cell that is its own output. -/
def Limb (x : Ef) (w : Nat) : Prop := Check x x w

theorem limb_iff {x : Ef} {w : Nat} (hw : MIN ≤ w) (top : w ≤ MIN + FLAGS) :
    Limb x w ↔ x.isBase ∧ x.c0.val < 4 ^ w := by
  have := pow_lt top
  rw [Limb, check_iff hw top]
  constructor
  · rintro ⟨_, e⟩
    have small : x.c0.val % 4 ^ w < 4 ^ w := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have v := congrArg (fun y : Ef => y.c0.val) e
    have v : x.c0.val = x.c0.val % 4 ^ w := v.trans (Ef.c0_natCast (by omega))
    exact ⟨e ▸ Ef.ofBase_isBase _, by omega⟩
  · rintro ⟨base, lt⟩
    refine ⟨by omega, ?_⟩
    rw [Nat.mod_eq_of_lt lt, Ef.ofBase_val]
    exact Ef.isBase_iff.1 base

/-- A cell that is its own output is a base element below `4 ^ w`. -/
theorem limb_sound {x : Ef} {w : Nat} (hw : MIN ≤ w) (top : w ≤ MIN + FLAGS) (h : Limb x w) :
    x.isBase ∧ x.c0.val < 4 ^ w := (limb_iff hw top).1 h

/-- `Circuit::short`. -/
def Short (x : Ef) : Prop := Limb x MIN

theorem short_iff {x : Ef} : Short x ↔ x.isBase ∧ x.c0.val < 2 ^ 16 :=
  limb_iff (Nat.le_refl _) (by decide)

/-- `short` forces a base element below `2^16`. -/
theorem short_sound {x : Ef} (h : Short x) : x.isBase ∧ x.c0.val < 2 ^ 16 := short_iff.1 h

/-- `Circuit::work`: the output is the zero cell. -/
def Work (x : Ef) (w : Nat) : Prop := Check x 0 w

theorem work_iff {x : Ef} {w : Nat} (hw : MIN ≤ w) (top : w ≤ MIN + FLAGS) :
    Work x w ↔ x.c0.val < P - 1 ∧ 4 ^ w ∣ x.c0.val := by
  have := pow_lt top
  have : x.c0.val % 4 ^ w < 4 ^ w := Nat.mod_lt _ (Nat.pow_pos (by decide))
  rw [Work, check_iff hw top, Nat.dvd_iff_mod_eq_zero]
  exact and_congr_right fun _ =>
    ⟨fun e => ((Ef.natCast_inj (by decide) (by omega)).1 (show ((0 : Nat) : Ef) = _ from e)).symm,
      fun e => by rw [e]; rfl⟩

/-- Work of `w` digits: the canonical first lane is below `P - 1` and its low
`2 w` bits are zero. -/
theorem work_sound {x : Ef} {w : Nat} (hw : MIN ≤ w) (top : w ≤ MIN + FLAGS) (h : Work x w) :
    x.c0.val < P - 1 ∧ 4 ^ w ∣ x.c0.val ∧ x.c0.val % 2 ^ (2 * w) = 0 := by
  obtain ⟨lt, dvd⟩ := (work_iff hw top).1 h
  refine ⟨lt, dvd, ?_⟩
  rw [Nat.pow_mul]
  exact Nat.mod_eq_zero_of_dvd dvd

/-- `Circuit::base_element`: limbs of 14, 14 and 8 digits. -/
def BaseElement (x : Ef) : Prop := ∃ a b c, Limb a 14 ∧ Limb b 14 ∧ Limb c MIN ∧
  x = a + ((2 ^ 28 : Nat) : Ef) * b + ((2 ^ 56 : Nat) : Ef) * c

/-- The three limbs of a canonical value. -/
def limbs (v : Nat) : Nat × Nat × Nat := (v % 2 ^ 28, v / 2 ^ 28 % 2 ^ 28, v / 2 ^ 56)

theorem limbs_spec {v : Nat} (h : v < P) :
    Limb ((limbs v).1 : Nat) 14 ∧ Limb ((limbs v).2.1 : Nat) 14 ∧ Limb ((limbs v).2.2 : Nat) MIN ∧
    (v : Ef) = ((limbs v).1 : Nat) + ((2 ^ 28 : Nat) : Ef) * ((limbs v).2.1 : Nat)
      + ((2 ^ 56 : Nat) : Ef) * ((limbs v).2.2 : Nat) := by
  have limb {n w : Nat} (hw : MIN ≤ w) (top : w ≤ MIN + FLAGS) (lt : n < 4 ^ w) :
      Limb (n : Ef) w := by
    have := pow_lt top
    refine (limb_iff hw top).2 ⟨Ef.ofBase_isBase _, ?_⟩
    rw [Ef.c0_natCast (by omega)]
    exact lt
  refine ⟨limb (by decide) (by decide) ?_, limb (by decide) (by decide) ?_,
    limb (by decide) (by decide) ?_, ?_⟩
  · exact Nat.mod_lt _ (by decide)
  · exact Nat.mod_lt _ (by decide)
  · show v / 2 ^ 56 < 4 ^ 8
    have := P_val
    omega
  · have e : v = v % 2 ^ 28 + 2 ^ 28 * (v / 2 ^ 28 % 2 ^ 28) + 2 ^ 56 * (v / 2 ^ 56) := by omega
    have e := congrArg (Nat.cast (R := Ef)) e
    rwa [Ef.natCast_add, Ef.natCast_add, Ef.natCast_mul, Ef.natCast_mul] at e

/-- Only base elements have the decomposition. -/
theorem base_element_sound {x : Ef} (h : BaseElement x) : x.isBase := by
  obtain ⟨a, b, c, ha, hb, hc, rfl⟩ := h
  have ha := (limb_sound (by decide) (by decide) ha).1
  have hb := (limb_sound (by decide) (by decide) hb).1
  have hc := (limb_sound (by decide) (by decide) hc).1
  rw [Ef.isBase_iff.1 ha, Ef.isBase_iff.1 hb, Ef.isBase_iff.1 hc]
  simp only [Ef.natCast_def, ← Ef.ofBase_mul, ← Ef.ofBase_add]
  exact Ef.ofBase_isBase _

/-- Every base element has it, including `P - 1`. -/
theorem base_element_complete {x : Ef} (h : x.isBase) : BaseElement x := by
  obtain ⟨ha, hb, hc, e⟩ := limbs_spec x.c0.val_lt
  rw [Ef.ofBase_val, ← Ef.isBase_iff.1 h] at e
  exact ⟨_, _, _, ha, hb, hc, e⟩

theorem base_element_iff {x : Ef} : BaseElement x ↔ x.isBase :=
  ⟨base_element_sound, base_element_complete⟩

/-- `-1`, which a single digit row refuses, has a decomposition. -/
theorem base_element_minus_one : BaseElement (-1) ∧ ∀ y w, MIN ≤ w → w ≤ MIN + FLAGS →
    ¬Check (-1) y w :=
  ⟨base_element_complete (by decide), fun y w hw top h =>
    absurd ((check_iff hw top).1 h).1 (by decide)⟩

/-! ### Narrow indices -/

/-- `Fp::HALF`. -/
def HALF : Fp := Fp.ofNat (P / 2 + 1)

/-- `Circuit::index` for fewer than [`MIN`] digits: truncate, shift the wanted
digits to the top of the window, truncate again and undo the shift. -/
def Narrow (x out : Ef) (w : Nat) : Prop := ∃ low shifted truncated,
  Check x low MIN ∧ shifted = low * ((2 ^ (2 * (MIN - w)) : Nat) : Ef) ∧
  Check shifted truncated MIN ∧ out = truncated * Ef.ofBase (HALF ^ (2 * (MIN - w)))

private theorem half_pow (n : Nat) : ((2 ^ n : Nat) : Ef) * Ef.ofBase (HALF ^ n) = 1 := by
  have h : ∀ n, Fp.ofNat (2 ^ n) * HALF ^ n = 1 := by
    intro n
    induction n with
    | zero => rw [Semiring.pow_zero]; decide
    | succ n ih =>
      have two : Fp.ofNat 2 * HALF = 1 := by decide
      rw [Nat.pow_succ, Fp.ofNat_mul, Semiring.pow_succ]
      grobner
  rw [Ef.natCast_def, ← Ef.ofBase_mul, h, Ef.ofBase_one]

/-- The shifted window stays below the modulus, and the result is exactly the
low `2 w` bits. -/
theorem index_narrow_iff {x out : Ef} {w : Nat} (hw : w < MIN) :
    Narrow x out w ↔ x.c0.val < P - 1 ∧ out = (x.c0.val % 4 ^ w : Nat) := by
  have top : MIN ≤ MIN + FLAGS := by decide
  have le := Nat.le_refl MIN
  have pow : 2 ^ (2 * (MIN - w)) = 4 ^ (MIN - w) := Nat.pow_mul ..
  have split : 4 ^ MIN = 4 ^ w * 4 ^ (MIN - w) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hw)]
  have small : x.c0.val % 4 ^ MIN < 4 ^ MIN := Nat.mod_lt _ (by decide)
  have scale : 4 ^ (MIN - w) ≤ 4 ^ MIN := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  have fits : x.c0.val % 4 ^ MIN * 4 ^ (MIN - w) < P - 1 := by
    refine Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt small) scale) (by decide)
  have cut : x.c0.val % 4 ^ MIN * 4 ^ (MIN - w) % 4 ^ MIN =
      x.c0.val % 4 ^ w * 4 ^ (MIN - w) := by
    rw [split, Nat.mul_mod_mul_right, Nat.mod_mul_right_mod]
  have undo (n : Nat) : ((n * 4 ^ (MIN - w) : Nat) : Ef) *
      Ef.ofBase (HALF ^ (2 * (MIN - w))) = n := by
    rw [Ef.natCast_mul, ← pow, Semiring.mul_assoc, half_pow, Semiring.mul_one]
  constructor
  · rintro ⟨low, shifted, truncated, h1, rfl, h2, rfl⟩
    obtain ⟨lt, rfl⟩ := (check_iff le top).1 h1
    rw [← Ef.natCast_mul, pow, check_iff le top, Ef.c0_natCast (by omega), cut] at h2
    exact ⟨lt, by rw [h2.2, undo]⟩
  · rintro ⟨lt, rfl⟩
    refine ⟨_, _, _, (check_iff le top).2 ⟨lt, rfl⟩, rfl,
      (check_iff le top).2 ⟨?_, rfl⟩, ?_⟩
    · rw [← Ef.natCast_mul, pow, Ef.c0_natCast (by omega)]
      exact fits
    · rw [← Ef.natCast_mul, pow, Ef.c0_natCast (by omega), cut, undo]

/-- A narrow index is exact, for example the 14 bits of width seven. -/
theorem index_narrow_sound {x out : Ef} {w : Nat} (hw : w < MIN) (h : Narrow x out w) :
    x.c0.val < P - 1 ∧ out = (x.c0.val % 2 ^ (2 * w) : Nat) := by
  rw [Nat.pow_mul]
  exact (index_narrow_iff hw).1 h

end Digits

end Rvm
