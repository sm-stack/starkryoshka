import Rvm.Chain

/-! The base elements among the elements of the cubic field, by two powers.

`Circuit::base_power` of `core/rvm/src/circuit.rs` squares a cell 64 times and compares the
results of the squarings 32 and 64. As `P = 2^64 - 2^32 + 1`, they are equal exactly if
`x^P = x`. Every base element satisfies this, and no other element does, because this
polynomial has at most `P` roots (`frobenius_isBase`). No proof evaluates such a power or
lists the roots.

`BaseCheck` has the two ways in which a program constrains a cell to the base field. -/
namespace Rvm

open Lean.Grind (Semiring)

/-- `x^(2^n)`, by squaring. -/
def pow2 (x : Ef) : Nat → Ef
  | 0 => x
  | n + 1 => pow2 x n * pow2 x n

theorem pow2_eq (x : Ef) : ∀ n, pow2 x n = x ^ 2 ^ n
  | 0 => (Semiring.pow_one x).symm
  | n + 1 => by rw [pow2, pow2_eq x n, ← Semiring.pow_add, Nat.pow_succ, Nat.mul_two]

private theorem pow_eq_zero {x : Ef} : ∀ {n : Nat}, x ^ n = 0 → x = 0
  | 0, h => absurd (h.symm.trans (Semiring.pow_zero x)) Ef.zero_ne_one
  | n + 1, h => (Ef.mul_eq_zero ((Semiring.pow_succ x n).symm.trans h)).elim pow_eq_zero id

/-- The equation `x^n = x` has at most `n` solutions. -/
private theorem few_fixed {n : Nat} (two : 1 + 1 ≤ n) {points : List Ef} (nodup : points.Nodup)
    (many : n + 1 ≤ points.length) (fixed : ∀ x ∈ points, x ^ n = x) : False := by
  have zero := batch_roots (n := n + 1)
    (e := fun i => piece 1 1 (fun _ => -1) i + piece n 1 (fun _ => 1) i) nodup many
    (fun x hx => by
      rw [batch_add, batch_piece x (start := 1) (n := 1) _ (by omega),
        batch_piece x (start := n) (n := 1) _ (Nat.le_refl _), fixed x hx, Semiring.pow_one]
      show x * (-1 + x * 0) + x * (1 + x * 0) = 0
      grobner) n (Nat.lt_succ_self n)
  have top := piece_at (start := n) (n := 1) (i := 0) (fun _ => (1 : Ef)) (by decide)
  rw [Nat.add_zero] at top
  simp only [piece_off (start := 1) (n := 1) (fun _ => (-1 : Ef)) (.inr two), top,
    Ef.zero_add] at zero
  exact Ef.zero_ne_one zero.symm

/-- If all base elements satisfy `x^p = x`, then no other element does. This holds for
`p ≤ P`, with a variable for the exponent, so that no step can unfold it. -/
private theorem fixed_iff {p : Nat} (two : 1 + 1 ≤ p) (top : p ≤ P)
    (base : ∀ y : Fp, y ^ p = y) (x : Ef) : x ^ p = x ↔ x.isBase := by
  have fixed (y : Fp) : Ef.ofBase y ^ p = Ef.ofBase y := by rw [← Ef.ofBase_pow, base]
  refine ⟨fun h => ?_, fun h => by rw [Ef.isBase_iff.1 h, fixed]⟩
  by_cases isBase : x.isBase
  · exact isBase
  refine (few_fixed two (points := x :: naturals p) (List.nodup_cons.2
    ⟨fun mem => ?_, naturals_nodup top⟩) ?_ fun y hy => ?_).elim
  · obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
    exact isBase (Ef.ofBase_isBase _)
  · rw [List.length_cons, naturals_length]
    exact Nat.le_refl _
  · rcases List.mem_cons.1 hy with rfl | hy
    · exact h
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy
      exact fixed _

private theorem powers_iff {p m n : Nat} (sum : m + 1 = p + n) (pos : 0 < n) (some : 0 < p)
    (x : Ef) : x ^ m = x ^ n ↔ x ^ p = x := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt some
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt pos
  simp only [Nat.zero_add] at *
  obtain rfl : m = p + 1 + n := by omega
  constructor
  · intro h
    by_cases zero : x = 0
    · rw [zero, Semiring.pow_succ, Semiring.mul_zero]
    · rw [Semiring.pow_add, Semiring.pow_succ, Semiring.pow_succ] at h
      have product : (x ^ p - 1) * (x ^ n * x) = 0 := by
        generalize x ^ p = a, x ^ n = b at *
        grobner
      have one := (Ef.mul_eq_zero product).resolve_right fun e =>
        zero (pow_eq_zero ((Semiring.pow_succ x n).trans e))
      rw [Semiring.pow_succ, Ef.sub_eq_zero one, Semiring.one_mul]
  · intro h
    rw [Semiring.pow_add, h, Semiring.pow_succ, Lean.Grind.CommSemiring.mul_comm]

/-- `Circuit::base_power` accepts the base elements and nothing else. -/
theorem frobenius_isBase (x : Ef) : pow2 x 64 = pow2 x 32 ↔ x.isBase := by
  rw [pow2_eq, pow2_eq]
  exact (powers_iff (p := P) (m := 2 ^ 64) (n := 2 ^ 32) (by decide) (by decide) (by decide) x).trans
    (fixed_iff (by decide) (Nat.le_refl P) Fp.pow_card x)

/-- How a program constrains a cell to the base field. -/
inductive BaseCheck where
  /-- `Circuit::base_element`, three digit rows. -/
  | digits
  /-- `Circuit::base_power`, 64 squarings. -/
  | powers

/-- The rows of this check. -/
def BaseCheck.Holds : BaseCheck → Ef → Prop
  | .digits, x => Digits.BaseElement x
  | .powers, x => pow2 x 64 = pow2 x 32

theorem BaseCheck.holds_iff : ∀ (check : BaseCheck) {x : Ef}, check.Holds x ↔ x.isBase
  | .digits, _ => Digits.base_element_iff
  | .powers, x => frobenius_isBase x

end Rvm
