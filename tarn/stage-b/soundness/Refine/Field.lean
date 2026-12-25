import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.FieldTheory.Finite.Basic
import Refine.Prime

/-!
# The Stage B field `F_p[u] / (u^3 - u - 1)`

* `poly_irreducible`: `X^3 - X - 1` is irreducible over `F_p`, `p` the
  Goldilocks prime. A cubic is irreducible iff it has no root. A root `r`
  satisfies `r = r^p` (Fermat) and, reducing `X^p` modulo the cubic, `r^p =
  h(r)` for a quadratic `h` that the kernel computes by binary powering of
  residues (`pow3`). An explicit Bézout identity `S q + T f + E p = 1` over `ℤ`,
  with `q = h - X` and `f = X^3 - X - 1`, then gives `1 = 0` in `F_p`. The
  coefficients of `S`, `T`, `E` were found offline; `linear_combination` checks
  the identity.
* `F := AdjoinRoot (X^3 - X - 1)`, a field with `card_F : |F| = p^3 = extSize`.

Everything is kernel-checked; there is no `native_decide`.
-/

namespace Refine

open Polynomial StageB.Params

/-- The base field `F_p`. -/
abbrev Fp := ZMod goldilocks

/-! ### Residues modulo `X^3 - X - 1` -/

/-- Product of `a0 + a1 X + a2 X^2` and `b0 + b1 X + b2 X^2` modulo
`X^3 - X - 1` and `p`, coefficients as naturals. -/
def mul3 (x y : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let t := x.2.1 * y.2.2 + x.2.2 * y.2.1
  ((x.1 * y.1 + t) % goldilocks,
    (x.1 * y.2.1 + x.2.1 * y.1 + t + x.2.2 * y.2.2) % goldilocks,
    (x.1 * y.2.2 + x.2.1 * y.2.1 + x.2.2 * y.1 + x.2.2 * y.2.2) % goldilocks)

/-- `x ^ e` modulo `X^3 - X - 1` and `p`, with `f` bits of fuel. -/
def pow3 : ℕ → ℕ × ℕ × ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, _, _ => (1, 0, 0)
  | f + 1, x, e =>
    let r := pow3 f (mul3 x x) (e / 2)
    if e % 2 = 0 then r else mul3 r x

/-- A residue evaluated at `r`. -/
def ev3 (r : Fp) (x : ℕ × ℕ × ℕ) : Fp := (x.1 : Fp) + (x.2.1 : Fp) * r + (x.2.2 : Fp) * r ^ 2

theorem ev3_mul {r : Fp} (hr : r ^ 3 = r + 1) (x y : ℕ × ℕ × ℕ) :
    ev3 r (mul3 x y) = ev3 r x * ev3 r y := by
  unfold ev3 mul3
  simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
  linear_combination (-((x.2.1 : Fp) * y.2.2 + (x.2.2 : Fp) * y.2.1) - (x.2.2 : Fp) * y.2.2 * r) * hr

theorem ev3_pow {r : Fp} (hr : r ^ 3 = r + 1) :
    ∀ (f : ℕ) (x : ℕ × ℕ × ℕ) (e : ℕ), e < 2 ^ f → ev3 r (pow3 f x e) = ev3 r x ^ e
  | 0, x, e, h => by
    have : e = 0 := by simpa using h
    subst this; simp [pow3, ev3]
  | f + 1, x, e, h => by
    have h2 : e / 2 < 2 ^ f := by rw [pow_succ] at h; omega
    simp only [pow3]
    split_ifs with he
    · rw [ev3_pow hr f _ _ h2, ev3_mul hr, ← pow_two, ← pow_mul]
      congr 1; omega
    · rw [ev3_mul hr, ev3_pow hr f _ _ h2, ev3_mul hr, ← pow_two, ← pow_mul, ← pow_succ]
      congr 1; omega

/-- `X^p` modulo `X^3 - X - 1`, computed by the kernel. -/
theorem frobenius_residue : pow3 64 (0, 1, 0) goldilocks =
    (10615703402128488253, 10050274602728160328, 11746561000929144102) := by
  decide +kernel

/-- `X^3 - X - 1` has no root in `F_p`. -/
theorem no_root (r : Fp) : r ^ 3 - r - 1 ≠ 0 := by
  intro hf
  have hr : r ^ 3 = r + 1 := by linear_combination hf
  have hp := ev3_pow hr 64 (0, 1, 0) goldilocks (by decide +kernel)
  rw [frobenius_residue, ZMod.pow_card] at hp
  have h1 : ev3 r (0, 1, 0) = r := by simp [ev3]
  rw [h1] at hp
  have hq : (10615703402128488253 : Fp) + 10050274602728160328 * r +
      11746561000929144102 * r ^ 2 - r = 0 := by
    have := hp.symm
    simp only [ev3, Nat.cast_ofNat] at this
    linear_combination -this
  have hP : (18446744069414584321 : Fp) = 0 := by
    have h : ((18446744069414584321 : ℕ) : Fp) = 0 := ZMod.natCast_self goldilocks
    rwa [Nat.cast_ofNat] at h
  have h10 : (1 : Fp) = 0 := by
    linear_combination
      (991315191999139912 + 15238614666038134874 * r + 11086490780951302402 * r ^ 2) * hq +
      (2549906194796835896 + 12909963218832731643 * r) * hf +
      (-570480514972574959 - 9309588879490733367 * r - 15313689135103035685 * r ^ 2 -
        15743894552913474338 * r ^ 3 - 7059681630245326407 * r ^ 4) * hP
  exact one_ne_zero h10

/-! ### The cubic and the field -/

/-- The defining polynomial `X^3 - X - 1`. -/
noncomputable def poly : Fp[X] := X ^ 3 - X - 1

theorem poly_natDegree : poly.natDegree = 3 := by
  unfold poly; compute_degree!

theorem poly_monic : poly.Monic := by
  unfold poly; monicity!

theorem poly_ne_zero : poly ≠ 0 := poly_monic.ne_zero

theorem poly_irreducible : Irreducible poly := by
  rw [poly_monic.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [poly_natDegree]; omega)
    (by rw [poly_natDegree])]
  refine Multiset.eq_zero_of_forall_notMem fun r hr => ?_
  have h := (mem_roots poly_ne_zero).1 hr
  simp only [IsRoot.def, poly, eval_sub, eval_pow, eval_X, eval_one] at h
  exact no_root r h

instance fact_poly_irreducible : Fact (Irreducible poly) := ⟨poly_irreducible⟩

/-- **The Stage B extension field** `F_p[u] / (u^3 - u - 1)`. -/
abbrev F := AdjoinRoot poly

/-- The generator `u`. -/
noncomputable def u : F := AdjoinRoot.root poly

theorem u_cube : u ^ 3 = u + 1 := by
  have h : (X ^ 3 - X - 1 : Fp[X]).eval₂ (AdjoinRoot.of poly) (AdjoinRoot.root poly) = 0 :=
    AdjoinRoot.eval₂_root poly
  simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_one] at h
  unfold u; linear_combination h

/-- The power basis `1, u, u^2` of `F` over `F_p`. -/
noncomputable def basis3 : PowerBasis Fp F := AdjoinRoot.powerBasis poly_ne_zero

noncomputable instance : Fintype F := Module.fintypeOfFintype basis3.basis

noncomputable instance : DecidableEq F := Classical.decEq F

theorem basis3_dim : basis3.dim = 3 := by
  rw [basis3, AdjoinRoot.powerBasis_dim, poly_natDegree]

/-- **`|F| = p^3`**. The rewrites are made in a hypothesis: closing the goal
by `rfl`, as `rw` tries, would evaluate the degree of a Mathlib polynomial. -/
theorem card_F : Fintype.card F = extSize := by
  have h := Module.card_fintype basis3.basis
  have e : Fintype.card Fp = goldilocks := ZMod.card goldilocks
  rw [e, Fintype.card_fin, basis3_dim] at h
  exact h

end Refine
