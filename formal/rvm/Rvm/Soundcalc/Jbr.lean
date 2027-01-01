import Rvm.Soundness

/-! The Johnson bound regime of `soundcalc_wrapper/whir_jbr.py`, and the cost of work.

`ExplicitBounds` evaluates the bound of BCHKS25 (Theorem 4.2) in exact fractions. WHIR needs
mutual correlated agreement, and the theorem is used as a bound for it, inside the Johnson bound.
The only irrational number in them is `1 / √ρ` for a rate `ρ = 2^(-b)`. This file has the same
formulas for any number `r` in its place, and proves four things about them for all
parameters:

- `invRoot b` is an upper bound of `√(2^b)`, and the least one among the fractions over `2^96`.
- Every error grows with `r`. So `invRoot` gives at least the error of every rational number up to
  the root. The root itself is rational only for an even `b`.
- It is at least the formula of the paper, which has `γ / √ρ` in place of a difference.
- In the strict regime, `(1 - ρ) / 2 < γ`, the proximity radius `γ` is positive and below the
  Johnson radius `1 - √ρ`.

That these formulas bound the error of a protocol is an assumption here. It is the theorem of the
paper, in the form of mutual correlated agreement, for the smooth multiplicative domains of every
WHIR layer over `Ef`. For the openings in `Rvm.Soundcalc.BinaryWhir` it is also assumed for additive
domains in characteristic two. The formulas make sense for any `m > 0`, and nothing here depends on
a smallest `m`. Every schedule in use has `m ≥ 3`. This module is constructive. -/
namespace Rvm.Soundcalc

open Soundness

/-! ## The inverse root of the rate -/

/-- The least `s` in `(lo, lo + 2^k]` with `n ≤ s^2`, one bit in each step, if `lo` is below
it and `lo + 2^k` is large enough. -/
def ceilSqrtFrom (n : Nat) : Nat → Nat → Nat
  | 0, lo => lo + 1
  | k + 1, lo =>
    if n ≤ (lo + 2 ^ k) ^ 2 then ceilSqrtFrom n k lo else ceilSqrtFrom n k (lo + 2 ^ k)

theorem ceilSqrtFrom_spec {n : Nat} : ∀ k lo, lo ^ 2 < n → n ≤ (lo + 2 ^ k) ^ 2 →
    n ≤ ceilSqrtFrom n k lo ^ 2 ∧ (ceilSqrtFrom n k lo - 1) ^ 2 < n
  | 0, _, low, high => ⟨high, low⟩
  | k + 1, lo, low, high => by
    unfold ceilSqrtFrom
    split
    · next h => exact ceilSqrtFrom_spec k lo low h
    · next h =>
      refine ceilSqrtFrom_spec k _ (Nat.not_le.1 h) ?_
      rwa [Nat.add_assoc, ← Nat.two_mul, ← Nat.pow_succ']

/-- The least number whose square is at least `2^(b + 192)`. -/
def gridRoot (b : Nat) : Nat := ceilSqrtFrom (2 ^ (b + 192)) (b / 2 + 97) 0

/-- `ExplicitBounds._inverse_root`, an upper bound of `√(2^b)`: exact for an even `b`, and
rounded up to a multiple of `2^(-96)` for an odd one. -/
def invRoot (b : Nat) : Q :=
  if b % 2 = 0 then ⟨2 ^ (b / 2), 1, Nat.one_pos⟩
  else ⟨gridRoot b, 2 ^ 96, Nat.two_pow_pos 96⟩

private theorem invRoot_even {b : Nat} (h : b % 2 = 0) : invRoot b ^ 2 ≈ ((2 ^ b : Nat) : Q) := by
  rw [invRoot, ite_eq_left h]
  show (2 ^ (b / 2)) ^ 2 * 1 = 2 ^ b * 1 ^ 2
  rw [← Nat.pow_mul, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h), Nat.one_pow]

private theorem gridRoot_spec (b : Nat) :
    2 ^ (b + 192) ≤ gridRoot b ^ 2 ∧ (gridRoot b - 1) ^ 2 < 2 ^ (b + 192) := by
  refine ceilSqrtFrom_spec _ _ (Nat.two_pow_pos _) ?_
  rw [Nat.zero_add, ← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-! Comparisons with `s / d` for a variable `d`, so that nothing computes `2^96`. -/

private theorem le_sq_iff {n s d : Nat} (pos : 0 < d) :
    ((n : Nat) : Q) ≤ (⟨s, d, pos⟩ : Q) ^ 2 ↔ n * d ^ 2 ≤ s ^ 2 := by
  show n * d ^ 2 ≤ s ^ 2 * 1 ↔ _
  rw [Nat.mul_one]

private theorem sub_sq_lt {n s d : Nat} (pos : 0 < d) (h : (s - 1) ^ 2 < n * d ^ 2) :
    ((⟨s, d, pos⟩ : Q) - ⟨1, d, pos⟩) ^ 2 < ((n : Nat) : Q) := by
  show (s * d - 1 * d) ^ 2 * 1 < n * (d * d) ^ 2
  rw [← Nat.sub_mul, Nat.mul_pow, Nat.mul_one, Nat.mul_pow, ← Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos pos)

private theorem over_le_iff {s t d : Nat} (pos : 0 < d) :
    (⟨s, d, pos⟩ : Q) ≤ ⟨t, d, pos⟩ ↔ s ≤ t := Nat.mul_le_mul_right_iff pos

private theorem le_of_pred_sq_lt {s t : Nat} (h : (s - 1) ^ 2 < t ^ 2) : s ≤ t :=
  Nat.le_of_pred_lt ((Nat.pow_lt_pow_iff_left (by decide)).1 h)

private theorem grid (b : Nat) : 2 ^ b * (2 ^ 96) ^ 2 = 2 ^ (b + 192) := by
  rw [← Nat.pow_mul, ← Nat.pow_add]

/-- `invRoot b` is at least `1 / √ρ` for the rate `ρ = 2^(-b)`. -/
theorem invRoot_sq_ge (b : Nat) : ((2 ^ b : Nat) : Q) ≤ invRoot b ^ 2 := by
  by_cases h : b % 2 = 0
  · exact (Q.eqv_iff_le_le.1 (invRoot_even h)).2
  · rw [invRoot, ite_eq_right h, le_sq_iff, grid]
    exact (gridRoot_spec b).1

/-- It is exact for an even `b`. For an odd one, `2^(-96)` less would be too small. -/
theorem invRoot_tight (b : Nat) :
    (b % 2 = 0 → invRoot b ^ 2 ≈ ((2 ^ b : Nat) : Q)) ∧
    (b % 2 = 1 → (invRoot b - Q.pow2 96) ^ 2 < ((2 ^ b : Nat) : Q)) := by
  refine ⟨invRoot_even, fun h => ?_⟩
  rw [invRoot, ite_eq_right (by omega)]
  refine sub_sq_lt _ ?_
  rw [grid]
  exact (gridRoot_spec b).2

/-- `invRoot b` is the least upper bound of `√(2^b)` among the fractions over `2^96`. So it is
the number that `_inverse_root` computes with an integer square root. -/
theorem invRoot_least {b k : Nat}
    (h : ((2 ^ b : Nat) : Q) ≤ (⟨k, 2 ^ 96, Nat.two_pow_pos 96⟩ : Q) ^ 2) :
    invRoot b ≤ ⟨k, 2 ^ 96, Nat.two_pow_pos 96⟩ := by
  by_cases even : b % 2 = 0
  · exact Q.le_of_sq_le (Q.le_trans (Q.eqv_iff_le_le.1 (invRoot_even even)).1 h)
  · rw [le_sq_iff, grid] at h
    rw [invRoot, ite_eq_right even, over_le_iff]
    exact le_of_pred_sq_lt (Nat.lt_of_lt_of_le (gridRoot_spec b).2 h)

/-- Every number up to the exact root is at most `invRoot b`. -/
theorem le_invRoot {b : Nat} {r : Q} (h : r ^ 2 ≤ ((2 ^ b : Nat) : Q)) : r ≤ invRoot b :=
  Q.le_of_sq_le (Q.le_trans h (invRoot_sq_ge b))

/-! ## `ExplicitBounds`

The multiplicity `m` is `explicit_m`, the rate is `2^(-b)`, the dimension is `n`, the field has
`F` elements, and `r` stands for `1 / √ρ`. -/

/-- `ρ`. -/
def rho (b : Nat) : Q := Q.pow2 b
/-- `1 + 1 / (2 m)`. -/
def factor (m : Nat) : Q := Q.over (2 * m + 1) (2 * m)
/-- `m + 1/2`. -/
def aParam (m : Nat) : Q := ⟨2 * m + 1, 2, by decide⟩

/-- `1 - γ`, the probability that one query misses. -/
def miss (m b : Nat) (r : Q) : Q := factor m * rho b * r

/-- `γ`, `get_proximity_parameter`. -/
def gamma (m b : Nat) (r : Q) : Q := 1 - miss m b r

/-- `get_max_list_size`. -/
def listSize (m : Nat) (r : Q) : Q := aParam m * r

/-- `get_error_linear`. The difference is `γ / √ρ`, which is not negative if `factor m ≤ r`.
`StrictJbr.factor_lt` proves this for every admitted rate. -/
def errorLinear (m b n F : Nat) (r : Q) : Q :=
  let line := 2 * aParam m ^ 5 * r * Q.over 1 3 * ((2 ^ b : Nat) : Q) + aParam m * (r - factor m)
  (line * (n : Q) * ((2 ^ b : Nat) : Q) + aParam m * r) * Q.over 1 F

/-- `get_error_powers`, for a batch of `k` functions with the powers of one challenge. -/
def errorPowers (m b n F k : Nat) (r : Q) : Q := errorLinear m b n F r * ((k - 1 : Nat) : Q)

/-! ### Outward rounding

All four functions grow with `r`. -/

section
variable {m b n F k : Nat} {r₁ r₂ : Q}

theorem miss_mono (h : r₁ ≤ r₂) : miss m b r₁ ≤ miss m b r₂ := Q.mul_le_mul_left h _

theorem listSize_mono (h : r₁ ≤ r₂) : listSize m r₁ ≤ listSize m r₂ := Q.mul_le_mul_left h _

theorem errorLinear_mono (h : r₁ ≤ r₂) : errorLinear m b n F r₁ ≤ errorLinear m b n F r₂ :=
  Q.mul_le_mul_right (Q.add_le_add
    (Q.mul_le_mul_right (Q.mul_le_mul_right (Q.add_le_add
      (Q.mul_le_mul_right (Q.mul_le_mul_right (Q.mul_le_mul_left h _) _) _)
      (Q.mul_le_mul_left (Q.sub_le_sub_right h _) _)) _) _)
    (Q.mul_le_mul_left h _)) _

theorem errorPowers_mono (h : r₁ ≤ r₂) : errorPowers m b n F k r₁ ≤ errorPowers m b n F k r₂ :=
  Q.mul_le_mul_right (errorLinear_mono h) _

end

/-! ### The strict regime -/

/-- `(1 - ρ) / 2 < γ`, the condition of `profiles.analyze`, without a subtraction. -/
def StrictJbr (m b : Nat) (r : Q) : Prop := 2 * miss m b r < 1 + rho b

instance (m b : Nat) (r : Q) : Decidable (StrictJbr m b r) :=
  inferInstanceAs (Decidable (2 * miss m b r < 1 + rho b))

theorem factor_num {m : Nat} (pos : 0 < m) : (factor m).den < (factor m).num := by
  show max (2 * m) 1 < 2 * m + 1
  omega

/-- It is the condition on `γ`. Where `gamma` is cut off at zero, both sides are false. -/
theorem strictJbr_iff {m b : Nat} {r : Q} :
    StrictJbr m b r ↔ (1 - rho b) * ⟨1, 2, by decide⟩ < gamma m b r := by
  show 2 * (miss m b r).num * (1 * 2 ^ b) < (1 * 2 ^ b + 1 * 1) * (1 * (miss m b r).den) ↔
    (1 * 2 ^ b - 1 * 1) * 1 * (1 * (miss m b r).den) <
      (1 * (miss m b r).den - (miss m b r).num * 1) * (1 * 2 ^ b * 2)
  generalize (miss m b r).num = x, (miss m b r).den = y
  have pos := Nat.two_pow_pos b
  generalize 2 ^ b = B at pos ⊢
  simp only [Nat.one_mul, Nat.mul_one]
  rw [Nat.add_mul, Nat.sub_mul, Nat.sub_mul, Nat.one_mul, Nat.mul_assoc, ← Nat.mul_assoc y,
    ← Nat.mul_assoc x, Nat.mul_comm y B]
  have less : y ≤ B * y := Nat.le_mul_of_pos_left y pos
  constructor <;> intro h <;> omega

/-- The radius is positive: `1 - γ < 1`. -/
theorem StrictJbr.miss_lt_one {m b : Nat} {r : Q} (h : StrictJbr m b r) : miss m b r < 1 := by
  refine Q.not_le.1 fun one => Q.not_le.2 h ?_
  have two : 1 + rho b ≤ 2 * 1 := by
    show (1 * 2 ^ b + 1 * 1) * (1 * 1) ≤ 2 * 1 * (1 * 2 ^ b)
    have := Nat.two_pow_pos b
    omega
  exact Q.le_trans two (Q.mul_le_mul_left one 2)

/-- `1 - γ < 1`, in the numbers of the fractions. -/
private theorem miss_nat {m b : Nat} {r : Q} (h : miss m b r < 1) :
    (factor m).num * r.num < (factor m).den * 2 ^ b * r.den := by
  have h : (factor m).num * 1 * r.num * 1 < 1 * ((factor m).den * 2 ^ b * r.den) := h
  simpa only [Nat.mul_one, Nat.one_mul] using h

/-- So `γ / √ρ` in `errorLinear` is a true difference. -/
theorem StrictJbr.factor_lt {m b : Nat} {r : Q} (h : StrictJbr m b r)
    (root : ((2 ^ b : Nat) : Q) ≤ r ^ 2) : factor m < r := by
  have small := miss_nat h.miss_lt_one
  have root : 2 ^ b * r.den ^ 2 ≤ r.num ^ 2 * 1 := root
  rw [Nat.mul_one] at root
  show (factor m).num * r.den < r.num * (factor m).den
  -- Multiply by `2^b * r.den`, and use the root once. Core's cancellation of a factor in `<`
  -- uses `Classical.choice`.
  refine Nat.not_le.1 fun le => Nat.not_le.2 ?_ (Nat.mul_le_mul_right (2 ^ b * r.den) le)
  calc (factor m).num * r.den * (2 ^ b * r.den)
      = (factor m).num * (2 ^ b * r.den ^ 2) := by
        simp only [Nat.pow_two, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    _ ≤ (factor m).num * r.num ^ 2 := Nat.mul_le_mul_left _ root
    _ = (factor m).num * r.num * r.num := by rw [Nat.pow_two, Nat.mul_assoc]
    _ < (factor m).den * 2 ^ b * r.den * r.num := by
        refine Nat.mul_lt_mul_of_pos_right small (Nat.pos_of_ne_zero fun zero => ?_)
        rw [zero] at root
        exact absurd root (Nat.not_le.2 (Nat.mul_pos (Nat.two_pow_pos b) (Nat.pow_pos r.den_pos)))
    _ = r.num * (factor m).den * (2 ^ b * r.den) := by
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- `γ < 1 - √ρ`, in squares: the radius stays below the Johnson radius. -/
theorem rho_lt_miss_sq {m b : Nat} {r : Q} (pos : 0 < m)
    (root : ((2 ^ b : Nat) : Q) ≤ r ^ 2) : rho b < miss m b r ^ 2 := by
  have root : 2 ^ b * r.den ^ 2 ≤ r.num ^ 2 * 1 := root
  rw [Nat.mul_one] at root
  have large : 0 < r.num ^ 2 :=
    Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.two_pow_pos b) (Nat.pow_pos r.den_pos)) root
  show 1 * ((factor m).den * 2 ^ b * r.den) ^ 2 < ((factor m).num * 1 * r.num) ^ 2 * 2 ^ b
  calc 1 * ((factor m).den * 2 ^ b * r.den) ^ 2
      = (factor m).den ^ 2 * 2 ^ b * (2 ^ b * r.den ^ 2) := by
        simp only [Nat.one_mul, Nat.pow_two, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    _ ≤ (factor m).den ^ 2 * 2 ^ b * r.num ^ 2 := Nat.mul_le_mul_left _ root
    _ < (factor m).num ^ 2 * 2 ^ b * r.num ^ 2 :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right
          (Nat.pow_lt_pow_left (factor_num pos) (by decide)) (Nat.two_pow_pos b)) large
    _ = ((factor m).num * 1 * r.num) ^ 2 * 2 ^ b := by
        simp only [Nat.one_mul, Nat.pow_two, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-! ### The formula of the paper

`get_error_linear` of `JohnsonBoundRegime` has `γ` in it, which falls when `r` grows.
`ExplicitBounds` replaces `γ / √ρ` by `1 / √ρ - factor m`. -/

/-- `JohnsonBoundRegime.get_error_linear`, with `r` for `1 / √ρ`. -/
def errorLinearGamma (m b n F : Nat) (r : Q) : Q :=
  let numerator := (2 * aParam m ^ 5 + 3 * aParam m * (gamma m b r * rho b)) *
    ((n : Q) * ((2 ^ b : Nat) : Q))
  (numerator * (Q.over 1 3 * ((2 ^ b : Nat) : Q) * r) + aParam m * r) * Q.over 1 F

/-- The paper's formula with any value `t` for `γ * r`. -/
private def errorLinearWith (m b n F : Nat) (r t : Q) : Q :=
  ((2 * aParam m ^ 5 * r * Q.over 1 3 * ((2 ^ b : Nat) : Q) + aParam m * t) * (n : Q) *
    ((2 ^ b : Nat) : Q) + aParam m * r) * Q.over 1 F

private theorem errorLinearWith_mono {m b n F : Nat} {r t₁ t₂ : Q} (h : t₁ ≤ t₂) :
    errorLinearWith m b n F r t₁ ≤ errorLinearWith m b n F r t₂ :=
  Q.mul_le_mul_right (Q.add_le_add_right (Q.mul_le_mul_right (Q.mul_le_mul_right
    (Q.add_le_add (Q.le_refl _) (Q.mul_le_mul_left h _)) _) _) _) _

private theorem expand (x a g r n B : Q) (pos : 0 < B.num) :
    (2 * x + 3 * a * (g * ⟨B.den, B.num, pos⟩)) * (n * B) * (Q.over 1 3 * B * r) ≈
      (2 * x * r * Q.over 1 3 * B + a * (g * r)) * n * B := by
  show (2 * x.num * (1 * a.den * (g.den * B.num)) + 3 * a.num * (g.num * B.den) * (1 * x.den)) *
      (n.num * B.num) * (1 * B.num * r.num) *
      (1 * x.den * r.den * 3 * B.den * (a.den * (g.den * r.den)) * n.den * B.den) =
    (2 * x.num * r.num * 1 * B.num * (a.den * (g.den * r.den)) +
        a.num * (g.num * r.num) * (1 * x.den * r.den * 3 * B.den)) * n.num * B.num *
      (1 * x.den * (1 * a.den * (g.den * B.num)) * (n.den * B.den) * (3 * B.den * r.den))
  simp only [Nat.one_mul, Nat.mul_one, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm,
    Nat.mul_left_comm]

private theorem errorLinearGamma_eqv (m b n F : Nat) (r : Q) :
    errorLinearGamma m b n F r ≈ errorLinearWith m b n F r (gamma m b r * r) :=
  Q.mul_congr (Q.add_congr (expand _ _ _ _ _ ((2 ^ b : Nat) : Q) (Nat.two_pow_pos b))
    (Q.eqv_refl _)) (Q.eqv_refl _)

private theorem gamma_mul (m b : Nat) (r : Q) : gamma m b r * r ≈ r - miss m b r * r :=
  Q.eqv_trans (Q.sub_mul ..) <| Q.sub_congr (b := r) (by
    show 1 * r.num * r.den = r.num * (1 * r.den)
    rw [Nat.one_mul, Nat.one_mul]) (Q.eqv_refl _)

/-- For an upper bound `r` of `1 / √ρ`, `ExplicitBounds` is at least the formula of the paper. -/
theorem errorLinearGamma_le {m b n F : Nat} {r : Q} (root : ((2 ^ b : Nat) : Q) ≤ r ^ 2) :
    errorLinearGamma m b n F r ≤ errorLinear m b n F r := by
  have root : 2 ^ b * r.den ^ 2 ≤ r.num ^ 2 * 1 := root
  refine (Q.eqv_le_iff (errorLinearGamma_eqv ..)).2 (errorLinearWith_mono ?_)
  refine (Q.eqv_le_iff (gamma_mul ..)).2 (Q.sub_le_sub_left ?_ r)
  show (factor m).num * ((factor m).den * 2 ^ b * r.den * r.den) ≤
    (factor m).num * 1 * r.num * r.num * (factor m).den
  have := Nat.mul_le_mul_left ((factor m).num * (factor m).den) root
  simpa only [Nat.pow_two, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using this

/-- Both are equal for the exact root. -/
theorem errorLinearGamma_exact {m b n F : Nat} {r : Q} (root : r ^ 2 ≈ ((2 ^ b : Nat) : Q)) :
    errorLinearGamma m b n F r ≈ errorLinear m b n F r := by
  have exact : r.num ^ 2 * 1 = 2 ^ b * r.den ^ 2 := root
  refine Q.eqv_iff_le_le.2 ⟨errorLinearGamma_le (Q.eqv_iff_le_le.1 root).2, ?_⟩
  refine (Q.le_eqv_iff (errorLinearGamma_eqv ..)).2 (errorLinearWith_mono ?_)
  refine (Q.le_eqv_iff (gamma_mul ..)).2 (Q.sub_le_sub_left (Q.eqv_iff_le_le.1 ?_).1 r)
  show (factor m).num * 1 * r.num * r.num * (factor m).den =
    (factor m).num * ((factor m).den * 2 ^ b * r.den * r.den)
  have := congrArg ((factor m).num * (factor m).den * ·) exact
  simpa only [Nat.pow_two, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using this

/-! ## The cost of work

A nonce passes `w` bits of work if `2^w` divides the canonical value of a base element
(`meets_work` in `core/transcript`). The modulus is not a power of two, so the share of such
elements is a little above `2^(-w)`. -/

theorem two_pow_dvd {w : Nat} (h : w ≤ 32) : 2 ^ w ∣ P - 1 :=
  Nat.dvd_trans (Nat.pow_dvd_pow 2 h) ⟨2 ^ 32 - 1, by decide⟩

/-- The quotient grows by one at each multiple. Core's lemmas for this use `Classical.choice`. -/
private theorem succ_div {d : Nat} (pos : 0 < d) (n : Nat) :
    (n + 1) / d = n / d + if (n + 1) % d = 0 then 1 else 0 := by
  have split := Nat.div_add_mod (n + 1) d
  have rest := Nat.mod_lt (n + 1) pos
  rw [Nat.mul_comm] at split
  by_cases h : (n + 1) % d = 0
  · rw [ite_eq_left h]
    rw [h] at split
    cases q : (n + 1) / d with
    | zero => rw [q, Nat.zero_mul] at split; exact absurd split.symm (Nat.succ_ne_zero n)
    | succ k =>
      rw [q] at split
      have next : (k + 1) * d = k * d + d := Nat.succ_mul k d
      rw [Nat.div_eq_of_lt_le (k := k) (by omega) (by omega)]
  · rw [ite_eq_right h, Nat.add_zero]
    have next : ((n + 1) / d + 1) * d = (n + 1) / d * d + d := Nat.succ_mul ..
    exact (Nat.div_eq_of_lt_le (by omega) (by omega)).symm

private theorem countP_multiples {d : Nat} (pos : 0 < d) (n : Nat) :
    (List.range (n + 1)).countP (fun x => x % d = 0) = n / d + 1 := by
  induction n with
  | zero =>
    rw [Nat.zero_div, List.range_succ, List.countP_append, List.countP_singleton]
    rw [ite_eq_left (decide_eq_true (Nat.zero_mod d))]
    rfl
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih, List.countP_singleton, succ_div pos]
    by_cases h : (n + 1) % d = 0
    · rw [ite_eq_left (decide_eq_true h), ite_eq_left h]
    · rw [ite_eq_right (by simpa only [decide_eq_true_eq] using h), ite_eq_right h]

/-- How many base elements pass `w` bits of work. -/
def grindingCount (w : Nat) : Nat := (P - 1) / 2 ^ w + 1

/-- Their share, the probability that a random one passes. -/
def grindingProb (w : Nat) : Q := ⟨grindingCount w, P, by decide⟩

theorem grinding_count (w : Nat) :
    (List.range P).countP (fun x => x % 2 ^ w = 0) = grindingCount w :=
  countP_multiples (Nat.two_pow_pos w) (P - 1)

/-- It is `2^(-w) * inflation w`, where `inflation w` is `1 + (2^w - 1) / P`. -/
theorem grinding_prob_eq {w : Nat} (h : w ≤ 32) : grindingProb w ≈ Q.pow2 w * inflation w := by
  show ((P - 1) / 2 ^ w + 1) * (2 ^ w * (1 * P)) = 1 * (1 * P + (2 ^ w - 1) * 1) * P
  rw [Nat.one_mul, Nat.one_mul, Nat.mul_one, ← Nat.mul_assoc, Nat.add_mul,
    Nat.div_mul_cancel (two_pow_dvd h), Nat.one_mul]
  congr 1
  have := Nat.two_pow_pos w
  have : 0 < P := by decide
  omega

end Rvm.Soundcalc
