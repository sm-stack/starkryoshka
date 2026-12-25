import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Refine.Field
import Bounds
import Final

/-!
# The packed Goldilocks³ arithmetic of the Tarn verifier refines `F`

The verifier (`../src`) holds an element of `F = F_p[u]/(u^3 - u - 1)` in one
EVM word, a *register*: limb 0 (the constant coefficient) from bit 160, limb 1
(of `u`) from bit 80 and limb 2 (of `u^2`) in the low 80 bits. Limbs are kept
below `2^80` but need not be reduced. `toF a` is the element a register holds,
`lift3 x y z = x + y u + z u^2`.

Every lemma here is about the definitions of `src/` as compiled, unchanged, by
the `StageBSrc` library. Exactness (no word wraps) comes from the kernel-checked
lemmas of `src/Bounds.lean`; this file adds the algebra in `F`.

* Products: `toF_times` (`mul`), `toF_sum2` (`dot2`), `toF_square`,
  `toF_times1` (`scale`), `toF_squareN` (`squareN`, via `squareN_eq`).
* Reduction and wire forms: `toF_pack`, `toF_join`, `toF_wide`, `canon_eq_one`,
  `thin_eq` with `toF_unthin_thin`, `toF_ofBase`, `toF_one`.
* Additions without reduction: `toF_wadd`, `toF_sub`, `toF_wsub`, `toF_less`,
  `toF_mulU`, `toF_triple`, `toF_foldY`.
* Canonicity flags: `clean_carry`, `clean_or`.
* Base field: `toFp_mulmod`.
* Lane kernels: `horner_step`, one Horner step of `Final.at3`.

Each lemma states the limb bounds it needs; the loops of `src/` that keep them
are the subject of B7b.
-/

namespace Refine

open StageB.Bounds StageB.Params

/-! ### Elements of registers -/

/-- `x + y u + z u^2`. -/
noncomputable def lift3 (x y z : ℕ) : F := (x : F) + (y : F) * u + (z : F) * u ^ 2

/-- The element of `F` a register holds. -/
noncomputable def toF (a : ℕ) : F := lift3 (l0 a) (l1 a) (l2 a)

theorem p_eq : StageB.p = goldilocks := rfl

theorem natCast_p : ((goldilocks : ℕ) : F) = 0 := by
  rw [← map_natCast (algebraMap Fp F), ZMod.natCast_self, map_zero]

theorem cast_mod (n : ℕ) : ((n % 0xffffffff00000001 : ℕ) : F) = n := by
  conv_rhs => rw [← Nat.mod_add_div n goldilocks]
  rw [Nat.cast_add, Nat.cast_mul, natCast_p, zero_mul, add_zero]
  rfl

theorem lift3_mod (x y z : ℕ) :
    lift3 (x % 0xffffffff00000001) (y % 0xffffffff00000001) (z % 0xffffffff00000001) =
      lift3 x y z := by
  simp only [lift3, cast_mod]

/-- A multiple of `p` vanishes in `F`. -/
theorem cast_mul_p (k : ℕ) : ((k * 0xffffffff00000001 : ℕ) : F) = 0 := by
  rw [Nat.cast_mul, show ((0xffffffff00000001 : ℕ) : F) = ((goldilocks : ℕ) : F) from rfl,
    natCast_p, mul_zero]

/-- `x + k p - y = x - y` in `F`. -/
theorem cast_add_sub {x y K : ℕ} (hK : (K : F) = 0) (hy : y ≤ K) :
    ((x + K - y : ℕ) : F) = (x : F) - y := by
  rw [Nat.cast_sub (by omega), Nat.cast_add, hK, add_zero]

/-! ### Limbs -/

theorem wand_mask (x k : ℕ) : Tarn.wand x (2 ^ k - 1) = x % 2 ^ k :=
  Nat.and_two_pow_sub_one_eq_mod x k

theorem wand_low (x : ℕ) : Tarn.wand x StageB.low = x % 0x100000000000000000000 :=
  wand_mask x 80

theorem wand_lane (x : ℕ) : Tarn.wand x StageB.lane = x % 0x10000000000000000 :=
  wand_mask x 64

theorem wshr_eq (k a : ℕ) (hk : k < 256) : Tarn.wshr k a = a / 2 ^ k := by
  unfold Tarn.wshr; simp only [hk, ↓reduceIte]

theorem wshl_eq (k a : ℕ) (hk : k < 256) : Tarn.wshl k a = a * 2 ^ k % 2 ^ 256 := by
  unfold Tarn.wshl; simp only [hk, ↓reduceIte]

theorem wmod_p (x : ℕ) : Tarn.wmod x StageB.p = x % 0xffffffff00000001 := by
  unfold Tarn.wmod; simp only [show StageB.p ≠ 0 by decide, ↓reduceIte]

theorem wadd_lit {a b : ℕ}
    (h : a + b < 0x10000000000000000000000000000000000000000000000000000000000000000) :
    Tarn.wadd a b = a + b := by
  unfold Tarn.wadd; exact Nat.mod_eq_of_lt h

theorem wmul_lit {a b : ℕ}
    (h : a * b < 0x10000000000000000000000000000000000000000000000000000000000000000) :
    Tarn.wmul a b = a * b := by
  unfold Tarn.wmul; exact Nat.mod_eq_of_lt h

theorem l0_eq (a : ℕ) : l0 a = a / 0x10000000000000000000000000000000000000000 := by
  unfold l0; rw [wshr_eq _ _ (by decide)]; rfl

theorem l1_eq (a : ℕ) : l1 a = a / 0x100000000000000000000 % 0x100000000000000000000 := by
  unfold l1; rw [wshr_eq _ _ (by decide), wand_low]; rfl

theorem l2_eq (a : ℕ) : l2 a = a % 0x100000000000000000000 := by
  unfold l2; rw [wand_low]

/-- The limbs of a register built from limbs below `2^80`. -/
theorem l_reg {x y z : ℕ} (hy : y < 0x100000000000000000000) (hz : z < 0x100000000000000000000) :
    l0 (reg x y z) = x ∧ l1 (reg x y z) = y ∧ l2 (reg x y z) = z := by
  rw [l0_eq, l1_eq, l2_eq]; unfold reg; omega

theorem wide_reg {x y z : ℕ} (hx : x < 0x100000000000000000000) (hy : y < 0x100000000000000000000)
    (hz : z < 0x100000000000000000000) : Wide (reg x y z) := by
  unfold Wide reg; omega

/-- Every number is the `reg` of its limbs. -/
theorem reg_limbs (a : ℕ) : reg (l0 a) (l1 a) (l2 a) = a := by
  rw [l0_eq, l1_eq, l2_eq]; unfold reg; omega

theorem toF_reg {x y z : ℕ} (hy : y < 0x100000000000000000000) (hz : z < 0x100000000000000000000) :
    toF (reg x y z) = lift3 x y z := by
  obtain ⟨h0, h1, h2⟩ := l_reg hy hz
  rw [toF, h0, h1, h2]

/-! ### Reduction -/

/-- `pack` reduces its three limbs. -/
theorem pack_reg (x y z : ℕ) : StageB.pack x y z =
    reg (x % 0xffffffff00000001) (y % 0xffffffff00000001) (z % 0xffffffff00000001) :=
  pack_canonical x y z

theorem pack_limbs (x y z : ℕ) :
    l0 (StageB.pack x y z) = x % 0xffffffff00000001 ∧
      l1 (StageB.pack x y z) = y % 0xffffffff00000001 ∧
      l2 (StageB.pack x y z) = z % 0xffffffff00000001 := by
  rw [pack_reg]; exact l_reg (by omega) (by omega)

theorem pack_wide (x y z : ℕ) : Wide (StageB.pack x y z) := by
  rw [pack_reg]; exact wide_reg (by omega) (by omega) (by omega)

/-- **`pack` is `x + y u + z u^2`**, for any limbs. -/
theorem toF_pack (x y z : ℕ) : toF (StageB.pack x y z) = lift3 x y z := by
  rw [pack_reg, toF_reg (by omega) (by omega), lift3_mod]

/-! ### Products -/

/-- **`times` multiplies in `F`.** -/
theorem toF_times {a b : ℕ} (ha : Wide a) (hb : Wide b) :
    toF (StageB.times a b) = toF a * toF b := by
  rw [times_exact ha hb, toF_pack]
  simp only [toF, lift3, e0, e1, e2, Nat.cast_add, Nat.cast_mul]
  linear_combination (-((l1 a : F) * l2 b + (l2 a : F) * l1 b) - (l2 a : F) * l2 b * u) * u_cube

theorem toF_mul {a b : ℕ} (ha : Wide a) (hb : Wide b) : toF (StageB.mul a b) = toF a * toF b :=
  toF_times ha hb

theorem toF_final_mul {a b : ℕ} (ha : Wide a) (hb : Wide b) :
    toF (StageB.Final.mul a b) = toF a * toF b :=
  toF_times ha hb

/-- **`sum2` is `a b + c d`** with one reduction. -/
theorem toF_sum2 {a b c d : ℕ} (ha : Wide a) (hb : Wide b) (hc : Wide c) (hd : Wide d) :
    toF (StageB.sum2 a b c d) = toF a * toF b + toF c * toF d := by
  rw [sum2_exact ha hb hc hd, toF_pack]
  simp only [toF, lift3, e0, e1, e2, Nat.cast_add, Nat.cast_mul]
  linear_combination (-((l1 a : F) * l2 b + (l2 a : F) * l1 b) - (l2 a : F) * l2 b * u
    - ((l1 c : F) * l2 d + (l2 c : F) * l1 d) - (l2 c : F) * l2 d * u) * u_cube

theorem prod_lt {x y X Y : ℕ} (hx : x < X) (hy : y < Y) : x * y < X * Y :=
  Nat.mul_lt_mul'' hx hy

/-- `square` never wraps on registers: it is `times a a`, term by term. -/
theorem square_exact {a : ℕ} (ha : Wide a) :
    StageB.square a = StageB.pack (e0 a a) (e1 a a) (e2 a a) := by
  have a0 := l0_lt ha; have a1 := l1_lt a; have a2 := l2_lt a
  have e : StageB.square a = StageB.pack
      (Tarn.wadd (Tarn.wmul (Tarn.wmul 2 (l1 a)) (l2 a)) (Tarn.wmul (l0 a) (l0 a)))
      (Tarn.wadd (Tarn.wadd (Tarn.wmul (Tarn.wmul 2 (l1 a)) (l2 a)) (Tarn.wmul (l2 a) (l2 a)))
        (Tarn.wmul (l0 a) (Tarn.wmul 2 (l1 a))))
      (Tarn.wadd (Tarn.wadd (Tarn.wmul (l2 a) (l2 a)) (Tarn.wmul (Tarn.wmul 2 (l0 a)) (l2 a)))
        (Tarn.wmul (l1 a) (l1 a))) := rfl
  have d1 : Tarn.wmul 2 (l1 a) = 2 * l1 a := wmul_lit (by omega)
  have d0 : Tarn.wmul 2 (l0 a) = 2 * l0 a := wmul_lit (by omega)
  have q00 : l0 a * l0 a < 0x10000000000000000000000000000000000000000 := lt_of_lt_of_le (prod_lt a0 a0) (by norm_num)
  have q11 : l1 a * l1 a < 0x10000000000000000000000000000000000000000 := lt_of_lt_of_le (prod_lt a1 a1) (by norm_num)
  have q22 : l2 a * l2 a < 0x10000000000000000000000000000000000000000 := lt_of_lt_of_le (prod_lt a2 a2) (by norm_num)
  have q12 : 2 * l1 a * l2 a < 0x20000000000000000000000000000000000000000 :=
    lt_of_lt_of_le (prod_lt (show 2 * l1 a < 0x200000000000000000000 by omega) a2) (by norm_num)
  have q01 : l0 a * (2 * l1 a) < 0x20000000000000000000000000000000000000000 :=
    lt_of_lt_of_le (prod_lt a0 (show 2 * l1 a < 0x200000000000000000000 by omega)) (by norm_num)
  have q02 : 2 * l0 a * l2 a < 0x20000000000000000000000000000000000000000 :=
    lt_of_lt_of_le (prod_lt (show 2 * l0 a < 0x200000000000000000000 by omega) a2) (by norm_num)
  rw [e, d1, d0]
  simp (disch := omega) only [wmul_lit, wadd_lit]
  unfold e0 e1 e2
  congr 1 <;> ring

/-- **`square` squares in `F`.** -/
theorem toF_square {a : ℕ} (ha : Wide a) : toF (StageB.square a) = toF a ^ 2 := by
  rw [square_exact ha, ← times_exact ha ha, toF_times ha ha, pow_two]

/-- **`times1` multiplies by a base element** below `2^80`. -/
theorem toF_times1 {a x : ℕ} (ha : Wide a) (hx : x < 0x100000000000000000000) :
    toF (StageB.times1 a x) = toF a * x := by
  rw [times1_exact ha hx, toF_pack]
  simp only [toF, lift3, Nat.cast_mul]
  ring

/-! ### Additions without reduction -/

theorem wadd_reg {a0 a1 a2 b0 b1 b2 : ℕ} (h0 : a0 + b0 < 0x100000000000000000000) (h1 : a1 + b1 < 0x100000000000000000000)
    (h2 : a2 + b2 < 0x100000000000000000000) :
    Tarn.wadd (reg a0 a1 a2) (reg b0 b1 b2) = reg (a0 + b0) (a1 + b1) (a2 + b2) := by
  unfold Tarn.wadd reg; omega

/-- **Word addition of registers adds in `F`** while no lane overflows. -/
theorem toF_wadd {a b : ℕ} (h0 : l0 a + l0 b < 0x100000000000000000000) (h1 : l1 a + l1 b < 0x100000000000000000000)
    (h2 : l2 a + l2 b < 0x100000000000000000000) :
    Tarn.wadd a b = reg (l0 a + l0 b) (l1 a + l1 b) (l2 a + l2 b) ∧
      toF (Tarn.wadd a b) = toF a + toF b := by
  have e : Tarn.wadd a b = reg (l0 a + l0 b) (l1 a + l1 b) (l2 a + l2 b) := by
    rw [← wadd_reg h0 h1 h2, reg_limbs a, reg_limbs b]
  refine ⟨e, ?_⟩
  rw [e, toF_reg h1 h2]
  simp only [toF, lift3, Nat.cast_add]; ring

theorem wmul_reg {k x0 x1 x2 : ℕ} (h0 : k * x0 < 0x100000000000000000000) (h1 : k * x1 < 0x100000000000000000000) (h2 : k * x2 < 0x100000000000000000000) :
    Tarn.wmul k (reg x0 x1 x2) = reg (k * x0) (k * x1) (k * x2) := by
  have e : k * reg x0 x1 x2 = reg (k * x0) (k * x1) (k * x2) := by unfold reg; ring
  unfold Tarn.wmul; rw [e]; unfold reg; omega

/-- **A small multiple** `k a`, as in `2*a+c`. -/
theorem toF_wmul {k a : ℕ} (h0 : k * l0 a < 0x100000000000000000000) (h1 : k * l1 a < 0x100000000000000000000) (h2 : k * l2 a < 0x100000000000000000000) :
    Tarn.wmul k a = reg (k * l0 a) (k * l1 a) (k * l2 a) ∧ toF (Tarn.wmul k a) = k * toF a := by
  have e : Tarn.wmul k a = reg (k * l0 a) (k * l1 a) (k * l2 a) := by
    rw [← wmul_reg h0 h1 h2, reg_limbs a]
  refine ⟨e, ?_⟩
  rw [e, toF_reg h1 h2]
  simp only [toF, lift3, Nat.cast_mul]; ring

theorem cast_K8 : ((0xffffffff0000000100 : ℕ) : F) = 0 := cast_mul_p 0x100
theorem cast_K14 : ((0x3fffffffc00000004000 : ℕ) : F) = 0 := cast_mul_p 0x4000
theorem cast_K0 : ((0xffffffff00000001 : ℕ) : F) = 0 := natCast_p

/-- **`sub` subtracts in `F`**: it adds `2^8 p` to each limb of `a` and takes
`b` limb by limb, for limbs of `b` up to `2^8 p`. -/
theorem toF_sub {a b : ℕ} (h0 : l0 a < 0xff0000000000000000ff) (h1 : l1 a < 0xff0000000000000000ff)
    (h2 : l2 a < 0xff0000000000000000ff) (g0 : l0 b ≤ 0xffffffff0000000100)
    (g1 : l1 b ≤ 0xffffffff0000000100) (g2 : l2 b ≤ 0xffffffff0000000100) :
    StageB.sub a b = reg (l0 a + 0xffffffff0000000100 - l0 b) (l1 a + 0xffffffff0000000100 - l1 b)
        (l2 a + 0xffffffff0000000100 - l2 b) ∧
      toF (StageB.sub a b) = toF a - toF b := by
  have e := sub_exact h0 h1 h2 g0 g1 g2
  rw [reg_limbs a, reg_limbs b] at e
  refine ⟨e, ?_⟩
  rw [e, toF_reg (by omega) (by omega)]
  simp only [toF, lift3, cast_add_sub cast_K8 g0, cast_add_sub cast_K8 g1, cast_add_sub cast_K8 g2]
  ring

/-- **`wsub`**: as `sub` with `2^14 p`. -/
theorem toF_wsub {a b : ℕ} (h0 : l0 a < 0xc0000000000000000000) (h1 : l1 a < 0xc0000000000000000000)
    (h2 : l2 a < 0xc0000000000000000000) (g0 : l0 b ≤ 0x3fffffffc00000004000)
    (g1 : l1 b ≤ 0x3fffffffc00000004000) (g2 : l2 b ≤ 0x3fffffffc00000004000) :
    StageB.wsub a b = reg (l0 a + 0x3fffffffc00000004000 - l0 b) (l1 a + 0x3fffffffc00000004000 - l1 b)
        (l2 a + 0x3fffffffc00000004000 - l2 b) ∧
      toF (StageB.wsub a b) = toF a - toF b := by
  have e := wsub_exact h0 h1 h2 g0 g1 g2
  rw [reg_limbs a, reg_limbs b] at e
  refine ⟨e, ?_⟩
  rw [e, toF_reg (by omega) (by omega)]
  simp only [toF, lift3, cast_add_sub cast_K14 g0, cast_add_sub cast_K14 g1, cast_add_sub cast_K14 g2]
  ring

/-- **`less`**: as `sub` with `p`, for a canonical subtrahend. -/
theorem toF_less {a b : ℕ} (h0 : l0 a < 0xff0000000000000000ff) (h1 : l1 a < 0xff0000000000000000ff)
    (h2 : l2 a < 0xff0000000000000000ff) (g0 : l0 b ≤ 0xffffffff00000001) (g1 : l1 b ≤ 0xffffffff00000001) (g2 : l2 b ≤ 0xffffffff00000001) :
    StageB.less a b = reg (l0 a + 0xffffffff00000001 - l0 b) (l1 a + 0xffffffff00000001 - l1 b) (l2 a + 0xffffffff00000001 - l2 b) ∧
      toF (StageB.less a b) = toF a - toF b := by
  have e := less_exact h0 h1 h2 g0 g1 g2
  rw [reg_limbs a, reg_limbs b] at e
  refine ⟨e, ?_⟩
  rw [e, toF_reg (by omega) (by omega)]
  simp only [toF, lift3, cast_add_sub cast_K0 g0, cast_add_sub cast_K0 g1, cast_add_sub cast_K0 g2]
  ring

theorem one_reg : StageB.one = reg 1 0 0 := by unfold reg; norm_num

theorem toF_one : toF StageB.one = 1 := by
  rw [one_reg, toF_reg (by norm_num) (by norm_num)]; simp [lift3]

/-- **`less one r` is `1 - r`** for a canonical `r`, as the folds use it. -/
theorem toF_less_one {r : ℕ} (g0 : l0 r ≤ 0xffffffff00000001) (g1 : l1 r ≤ 0xffffffff00000001) (g2 : l2 r ≤ 0xffffffff00000001) :
    toF (StageB.less StageB.one r) = 1 - toF r := by
  obtain ⟨h0, h1, h2⟩ := l_reg (x := 1) (y := 0) (z := 0) (by norm_num) (by norm_num)
  rw [(toF_less (a := StageB.one) (by rw [one_reg, h0]; norm_num) (by rw [one_reg, h1]; norm_num)
    (by rw [one_reg, h2]; norm_num) g0 g1 g2).2, toF_one]

theorem mulU_reg {x0 x1 x2 : ℕ} (h1 : x1 < 0x100000000000000000000) (h2 : x2 < 0x100000000000000000000) (h : x0 + x2 < 0x100000000000000000000) :
    StageB.mulU (reg x0 x1 x2) = reg x2 (x0 + x2) x1 := by
  have e : StageB.mulU (reg x0 x1 x2) = Tarn.wadd (Tarn.wshr 80 (reg x0 x1 x2))
      (Tarn.wmul (Tarn.wand (reg x0 x1 x2) StageB.low)
        1461501637330902918203686041642102634285107249152) := rfl
  have d1 : reg x0 x1 x2 / 2 ^ 80 = x0 * 0x100000000000000000000 + x1 := by unfold reg; omega
  have d2 : reg x0 x1 x2 % 0x100000000000000000000 = x2 := by unfold reg; omega
  rw [e, wshr_eq _ _ (by decide), wand_low, d1, d2, wmul_lit (by omega), wadd_lit (by omega)]
  unfold reg; omega

/-- **`mulU` multiplies by `u`**, without a reduction. -/
theorem toF_mulU {a : ℕ} (h : l0 a + l2 a < 0x100000000000000000000) :
    StageB.mulU a = reg (l2 a) (l0 a + l2 a) (l1 a) ∧ toF (StageB.mulU a) = u * toF a := by
  have e : StageB.mulU a = reg (l2 a) (l0 a + l2 a) (l1 a) := by
    rw [← mulU_reg (l1_lt a) (l2_lt a) h, reg_limbs a]
  refine ⟨e, ?_⟩
  rw [e, toF_reg h (l1_lt a)]
  simp only [toF, lift3, Nat.cast_add]
  linear_combination (-(l2 a : F)) * u_cube

/-- **`triple a b c` is `a + b u + c u^2`** for limbs below `2^64`, as the AIR
uses it on opened values. -/
theorem toF_triple {a b c : ℕ} (ha0 : l0 a < 0x10000000000000000) (ha1 : l1 a < 0x10000000000000000) (ha2 : l2 a < 0x10000000000000000)
    (hb0 : l0 b < 0x10000000000000000) (hb1 : l1 b < 0x10000000000000000) (hb2 : l2 b < 0x10000000000000000)
    (hc0 : l0 c < 0x10000000000000000) (hc1 : l1 c < 0x10000000000000000) (hc2 : l2 c < 0x10000000000000000) :
    toF (StageB.triple a b c) = toF a + u * toF b + u ^ 2 * toF c := by
  have e : StageB.triple a b c = Tarn.wadd a (StageB.mulU (Tarn.wadd b (StageB.mulU c))) := rfl
  rw [e, ← reg_limbs a, ← reg_limbs b, ← reg_limbs c]
  rw [mulU_reg (by omega) (by omega) (by omega), wadd_reg (by omega) (by omega) (by omega),
    mulU_reg (by omega) (by omega) (by omega), wadd_reg (by omega) (by omega) (by omega),
    toF_reg (by omega) (by omega), toF_reg (by omega) (by omega), toF_reg (by omega) (by omega),
    toF_reg (by omega) (by omega)]
  simp only [lift3, Nat.cast_add]
  linear_combination (-((l2 b : F) + l1 c) - (l2 c : F) * u) * u_cube

/-! ### Wire forms -/

theorem or_add {hi lo : ℕ} (k : ℕ) (h : lo < 2 ^ k) : Tarn.wor (hi * 2 ^ k) lo = hi * 2 ^ k + lo := by
  unfold Tarn.wor
  show hi * 2 ^ k ||| lo = _
  rw [Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt h]

/-- Three limbs in lanes of 80 bits, as `join`, `wide` and the sumcheck build them. -/
theorem or3 {A B C : ℕ} (hA : A < 0x1000000000000000000000000) (hB : B < 0x100000000000000000000) (hC : C < 0x100000000000000000000) :
    Tarn.wor (Tarn.wor (Tarn.wshl 160 A) (Tarn.wshl 80 B)) C = reg A B C := by
  rw [wshl_eq _ _ (by decide), wshl_eq _ _ (by decide), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), or_add 160 (by omega),
    show A * 2 ^ 160 + B * 2 ^ 80 = (A * 2 ^ 80 + B) * 2 ^ 80 by ring, or_add 80 (by omega)]
  unfold reg; omega

/-- Three limbs in lanes of 64 bits, as `thin` writes them. -/
theorem or3_64 {A B C : ℕ} (hA : A < 0x10000000000000000) (hB : B < 0x10000000000000000) (hC : C < 0x10000000000000000) :
    Tarn.wor (Tarn.wor (Tarn.wshl 128 A) (Tarn.wshl 64 B)) C =
      A * 0x100000000000000000000000000000000 + B * 0x10000000000000000 + C := by
  rw [wshl_eq _ _ (by decide), wshl_eq _ _ (by decide), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), or_add 128 (by omega),
    show A * 2 ^ 128 + B * 2 ^ 64 = (A * 2 ^ 64 + B) * 2 ^ 64 by ring, or_add 64 (by omega)]
  omega

/-- **`join`** of limbs below `2^80`. -/
theorem toF_join {a b c : ℕ} (ha : a < 0x100000000000000000000) (hb : b < 0x100000000000000000000) (hc : c < 0x100000000000000000000) :
    toF (StageB.join a b c) = lift3 a b c := by
  rw [show StageB.join a b c = Tarn.wor (Tarn.wor (Tarn.wshl 160 a) (Tarn.wshl 80 b)) c from rfl,
    or3 (by omega) hb hc, toF_reg hb hc]

/-- The three 64-bit limbs in the first 24 bytes of a word. -/
def w0 (x : ℕ) : ℕ := x / 0x1000000000000000000000000000000000000000000000000
def w1 (x : ℕ) : ℕ := x / 0x100000000000000000000000000000000 % 0x10000000000000000
def w2 (x : ℕ) : ℕ := x / 0x10000000000000000 % 0x10000000000000000

/-- The element the first 24 bytes of a word encode. -/
noncomputable def ofWire (x : ℕ) : F := lift3 (w0 x) (w1 x) (w2 x)

/-- **`wide` reads the wire form into a register.** -/
theorem wide_eq {x : ℕ}
    (hx : x < 0x10000000000000000000000000000000000000000000000000000000000000000) :
    StageB.wide x = reg (w0 x) (w1 x) (w2 x) := by
  have e : StageB.wide x = Tarn.wor (Tarn.wor (Tarn.wshl 160 (Tarn.wshr 192 x))
      (Tarn.wshl 80 (Tarn.wand (Tarn.wshr 128 x) StageB.lane))) (Tarn.wand (Tarn.wshr 64 x) StageB.lane) := rfl
  rw [e, wshr_eq _ _ (by decide), wshr_eq _ _ (by decide), wshr_eq _ _ (by decide), wand_lane,
    wand_lane, or3 (by omega) (by omega) (by omega)]
  unfold w0 w1 w2; norm_num

theorem wide_limbs {x : ℕ}
    (hx : x < 0x10000000000000000000000000000000000000000000000000000000000000000) :
    l0 (StageB.wide x) = w0 x ∧ l1 (StageB.wide x) = w1 x ∧ l2 (StageB.wide x) = w2 x := by
  rw [wide_eq hx]; exact l_reg (by unfold w1; omega) (by unfold w2; omega)

theorem toF_wide {x : ℕ}
    (hx : x < 0x10000000000000000000000000000000000000000000000000000000000000000) :
    toF (StageB.wide x) = ofWire x := by
  rw [wide_eq hx, toF_reg (by unfold w1; omega) (by unfold w2; omega)]; rfl

/-- **`canon` is 1 exactly when the three wire limbs are canonical.** -/
theorem canon_eq_one (x : ℕ) : StageB.canon x = 1 ↔ w0 x < 0xffffffff00000001 ∧ w1 x < 0xffffffff00000001 ∧ w2 x < 0xffffffff00000001 := by
  have e : StageB.canon x = Tarn.wand (Tarn.wand (Tarn.wlt (Tarn.wshr 192 x) StageB.p)
      (Tarn.wlt (Tarn.wand (Tarn.wshr 128 x) StageB.lane) StageB.p))
      (Tarn.wlt (Tarn.wand (Tarn.wshr 64 x) StageB.lane) StageB.p) := rfl
  rw [e, wshr_eq _ _ (by decide), wshr_eq _ _ (by decide), wshr_eq _ _ (by decide), wand_lane,
    wand_lane]
  unfold w0 w1 w2 Tarn.wlt
  norm_num only
  by_cases h1 : x / 6277101735386680763835789423207666416102355444464034512896 < 0xffffffff00000001 <;>
    by_cases h2 : x / 340282366920938463463374607431768211456 % 0x10000000000000000 < 0xffffffff00000001 <;>
    by_cases h3 : x / 0x10000000000000000 % 0x10000000000000000 < 0xffffffff00000001 <;>
    simp only [h1, h2, h3, ↓reduceIte] <;> decide

/-- `thin` writes the reduced limbs of a register in lanes of 64 bits. -/
theorem thin_eq (a : ℕ) : StageB.thin a =
    l0 a % 0xffffffff00000001 * 0x100000000000000000000000000000000 + l1 a % 0xffffffff00000001 * 0x10000000000000000 + l2 a % 0xffffffff00000001 := by
  have e : StageB.thin a = Tarn.wor (Tarn.wor (Tarn.wshl 128 (Tarn.wmod (l0 a) StageB.p))
      (Tarn.wshl 64 (Tarn.wmod (l1 a) StageB.p))) (Tarn.wmod (l2 a) StageB.p) := rfl
  rw [e, wmod_p, wmod_p, wmod_p, or3_64 (by omega) (by omega) (by omega)]

/-- The register the sumcheck rebuilds from a thin word `w`. -/
def unthin (w : ℕ) : ℕ :=
  Tarn.wor (Tarn.wor (Tarn.wshl 160 (Tarn.wshr 128 w)) (Tarn.wshl 80 (Tarn.wand (Tarn.wshr 64 w) StageB.lane)))
    (Tarn.wand w StageB.lane)

theorem unthin_thin (a : ℕ) : unthin (StageB.thin a) = reg (l0 a % 0xffffffff00000001) (l1 a % 0xffffffff00000001) (l2 a % 0xffffffff00000001) := by
  unfold unthin
  rw [thin_eq, wshr_eq _ _ (by decide), wshr_eq _ _ (by decide), wand_lane, wand_lane]
  have q0 : l0 a % 0xffffffff00000001 < 0xffffffff00000001 := Nat.mod_lt _ (by decide)
  have q1 : l1 a % 0xffffffff00000001 < 0xffffffff00000001 := Nat.mod_lt _ (by decide)
  have q2 : l2 a % 0xffffffff00000001 < 0xffffffff00000001 := Nat.mod_lt _ (by decide)
  generalize l0 a % 0xffffffff00000001 = A at *
  generalize l1 a % 0xffffffff00000001 = B at *
  generalize l2 a % 0xffffffff00000001 = C at *
  have d0 : (A * 0x100000000000000000000000000000000 + B * 0x10000000000000000 + C) / 2 ^ 128 = A := by omega
  have d1 : (A * 0x100000000000000000000000000000000 + B * 0x10000000000000000 + C) / 2 ^ 64 % 0x10000000000000000 = B := by omega
  have d2 : (A * 0x100000000000000000000000000000000 + B * 0x10000000000000000 + C) % 0x10000000000000000 = C := by omega
  rw [d0, d1, d2, or3 (by omega) (by omega) (by omega)]

/-- **Thin and back** is the identity in `F`, with canonical limbs. -/
theorem toF_unthin_thin (a : ℕ) : toF (unthin (StageB.thin a)) = toF a := by
  rw [unthin_thin, toF_reg (by omega) (by omega), lift3_mod]; rfl

/-- **`ofBase x` is the base element `x`.** -/
theorem toF_ofBase {x : ℕ} (hx : x < 0x100000000000000000000) : toF (StageB.ofBase x) = x := by
  have e : StageB.ofBase x = reg x 0 0 := by
    unfold StageB.ofBase; rw [wshl_eq _ _ (by decide)]; unfold reg; omega
  rw [e, toF_reg (by norm_num) (by norm_num)]; simp [lift3]

/-! ### Canonicity flags -/

theorem clean_eq_one (x : ℕ) : StageB.clean x = 1 ↔
    Tarn.wand x 26959946667150639794667037387764829204260285958277291873538825781248 = 0 := by
  unfold StageB.clean Tarn.wiszero; split_ifs with h <;> simp [h]

/-- **`clean` of an or is the and of `clean`s**: the carries of many registers
are or-ed and tested once. -/
theorem clean_or (x y : ℕ) : StageB.clean (Tarn.wor x y) = 1 ↔ StageB.clean x = 1 ∧ StageB.clean y = 1 := by
  simp only [clean_eq_one]
  unfold Tarn.wand Tarn.wor
  show (x ||| y) &&& _ = 0 ↔ x &&& _ = 0 ∧ y &&& _ = 0
  rw [Nat.and_or_distrib_right, Nat.or_eq_zero_iff]

theorem mask_eq : (26959946667150639794667037387764829204260285958277291873538825781248 : ℕ) =
    2 ^ 224 ||| 2 ^ 144 ||| 2 ^ 64 := by decide +kernel

theorem wand_mask_eq_zero (x : ℕ) :
    Tarn.wand x 26959946667150639794667037387764829204260285958277291873538825781248 = 0 ↔
      x.testBit 64 = false ∧ x.testBit 144 = false ∧ x.testBit 224 = false := by
  unfold Tarn.wand
  show x &&& _ = 0 ↔ _
  rw [mask_eq]
  constructor
  · intro h
    have t : ∀ i, (x &&& (2 ^ 224 ||| 2 ^ 144 ||| 2 ^ 64)).testBit i = false := by
      intro i; rw [h, Nat.zero_testBit]
    have t64 := t 64; have t144 := t 144; have t224 := t 224
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow] at t64 t144 t224
    simp_all
  · rintro ⟨h64, h144, h224⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases e1 : i = 64
    · subst e1; simp [h64]
    by_cases e2 : i = 144
    · subst e2; simp [h144]
    by_cases e3 : i = 224
    · subst e3; simp [h224]
    simp [Ne.symm e1, Ne.symm e2, Ne.symm e3]

/-- **`clean (carry v)` is 1 exactly when the limbs of `v` are canonical.** -/
theorem clean_carry {a b c : ℕ} (ha : a < 0x10000000000000000) (hb : b < 0x10000000000000000) (hc : c < 0x10000000000000000) :
    StageB.clean (StageB.carry (reg a b c)) = 1 ↔ a < 0xffffffff00000001 ∧ b < 0xffffffff00000001 ∧ c < 0xffffffff00000001 := by
  rw [clean_eq_one, wand_mask_eq_zero]
  obtain ⟨t64, t144, t224⟩ := carry_exact ha hb hc
  rw [t64, t144, t224]
  simp only [p_eq]
  unfold goldilocks
  simp only [decide_eq_false_iff_not, not_le]
  tauto

/-! ### Folds -/

/-- **`foldY` folds a split answer**: `r1 (y - b f) + r f`. -/
theorem toF_foldY {y b f r r1 : ℕ} (hy0 : l0 y < 0xff0000000000000000ff)
    (hy1 : l1 y < 0xff0000000000000000ff) (hy2 : l2 y < 0xff0000000000000000ff) (hb : Wide b)
    (hf : Wide f) (hr : Wide r) (hr1 : Wide r1) :
    toF (StageB.foldY y b f r r1) = toF r1 * (toF y - toF b * toF f) + toF r * toF f := by
  obtain ⟨m0, m1, m2⟩ := pack_limbs (e0 b f) (e1 b f) (e2 b f)
  have hm : StageB.mul b f = StageB.pack (e0 b f) (e1 b f) (e2 b f) := times_exact hb hf
  obtain ⟨es, ts⟩ := toF_sub (a := y) (b := StageB.mul b f) hy0 hy1 hy2
    (by rw [hm, m0]; omega) (by rw [hm, m1]; omega) (by rw [hm, m2]; omega)
  have ws : Wide (StageB.sub y (StageB.mul b f)) := by
    rw [es]; exact wide_reg (by omega) (by omega) (by omega)
  rw [show StageB.foldY y b f r r1 = StageB.sum2 r1 (StageB.sub y (StageB.mul b f)) r f from rfl,
    toF_sum2 hr1 ws hr hf, ts, toF_mul hb hf]

/-! ### Powers and the base field -/

theorem loopExc_yield {σ ε : Type} (g : σ → σ) :
    ∀ k s, Tarn.loopExc (ε := ε) (fun _ s => .ok (.yield (g s))) k s = .ok (g^[k] s)
  | 0, _ => rfl
  | k + 1, s => by
    simp only [Tarn.loopExc]
    rw [loopExc_yield g k, Function.iterate_succ_apply]

/-- **`squareN x n` squares `n` times**, on every call. -/
theorem squareN_eq (x n : ℕ) (cd : Tarn.Call) :
    StageB.squareN x n cd = .ok ((fun y => StageB.times y y)^[n] x) := by
  unfold StageB.squareN Tarn.Surface.StdDo.run
  simp only [bind, pure, forIn, Tarn.Core.seq, Tarn.Core.ret, Tarn.Core.forLoop,
    Tarn.Surface.StdDo.finish, Tarn.MonadTarn.turns, Tarn.Surface.StdDo.run, Except.bind,
    Except.pure, id]
  rw [show (fun (_ : ℕ) (s : ℕ) => (Except.ok (ForInStep.yield (StageB.mul s s)) :
      Except (List ℕ) (ForInStep ℕ))) = fun _ s => .ok (.yield ((fun y => StageB.times y y) s)) from rfl,
    loopExc_yield]
  simp [Std.Legacy.Range.size]

theorem toF_iter_sq : ∀ (n : ℕ) {x : ℕ}, Wide x →
    Wide ((fun y => StageB.times y y)^[n] x) ∧
      toF ((fun y => StageB.times y y)^[n] x) = toF x ^ 2 ^ n
  | 0, x, hx => by simp [hx]
  | n + 1, x, hx => by
    rw [Function.iterate_succ_apply]
    have w : Wide (StageB.times x x) := by rw [times_exact hx hx]; exact pack_wide _ _ _
    obtain ⟨h1, h2⟩ := toF_iter_sq n w
    refine ⟨h1, ?_⟩
    rw [h2, toF_times hx hx, ← pow_two, ← pow_mul, pow_succ, mul_comm]

/-- **`squareN x n` returns `x^(2^n)`** for a register `x`. -/
theorem toF_squareN {x : ℕ} (hx : Wide x) (n : ℕ) (cd : Tarn.Call) :
    ∃ y, StageB.squareN x n cd = .ok y ∧ Wide y ∧ toF y = toF x ^ 2 ^ n :=
  ⟨_, squareN_eq x n cd, toF_iter_sq n hx⟩

/-- **`mulmod x y p` multiplies in `F_p`** (`Final.fields`, `Final.evaluate`). -/
theorem toFp_wmulmod (x y : ℕ) : ((Tarn.wmulmod x y StageB.p : ℕ) : Fp) = (x : Fp) * y := by
  unfold Tarn.wmulmod
  simp only [show StageB.p ≠ 0 by decide, ↓reduceIte]
  show (((x * y) % goldilocks : ℕ) : Fp) = _
  rw [ZMod.natCast_mod, Nat.cast_mul]

/-! ### Lane kernels: one Horner step of `Final.at3` -/

theorem recut (m x : ℕ) :
    m * (x % 0x10000000000000) + 0x10000000000000 * (m * (x / 0x10000000000000)) = m * x := by
  rw [← Nat.mul_assoc, Nat.mul_comm 0x10000000000000 m, Nat.mul_assoc, ← Nat.mul_add, Nat.mod_add_div]

theorem lane_first {m x h : ℕ} (hx : x < 0x10000000000000000) (hh : h < 0x10000000000000) (hm : m ≤ 0x200000000000000000) :
    Tarn.wmul m (word x h) = word (m * x) (m * h) ∧ Fits (m * x) (m * h) m := by
  obtain ⟨e, f⟩ := lane_step (lo := 0) (hi := 0) (t := 0) (m := m) ⟨by omega, by omega⟩ hx hh
    (by omega)
  simp only [Nat.zero_add] at e f
  refine ⟨?_, f⟩
  rw [← e]; unfold word Tarn.wadd Tarn.wmul; omega

theorem wmul_one {w : ℕ}
    (hw : w < 0x10000000000000000000000000000000000000000000000000000000000000000) :
    Tarn.wmul 1 w = w := by
  unfold Tarn.wmul; rw [Nat.one_mul]; exact Nat.mod_eq_of_lt hw

/-- **One Horner step of `Final.at3`**: from canonical limbs `a` of the
accumulator, the coefficient `c` in its two lane words, and the six lane words
of a canonical register `z` (`fixA` … `fixF`: `z`, `u z`, `u^2 z`), the three
reduced limbs are `a z + c` in `F`. -/
theorem horner_step {a0 a1 a2 c0 c1 c2 z : ℕ} (ha0 : a0 < 0xffffffff00000001) (ha1 : a1 < 0xffffffff00000001) (ha2 : a2 < 0xffffffff00000001)
    (hc0 : c0 < 0x10000000000000000) (hc1 : c1 < 0x10000000000000000) (hc2 : c2 < 0x10000000000000000) (hz0 : l0 z < 0xffffffff00000001) (hz1 : l1 z < 0xffffffff00000001)
    (hz2 : l2 z < 0xffffffff00000001) :
    let U := Tarn.wadd (Tarn.wadd (Tarn.wadd (Tarn.wmul a0 (StageB.fixA z)) (Tarn.wmul a1 (StageB.fixC z)))
      (Tarn.wmul a2 (StageB.fixE z))) (StageB.lane0 c0 c1)
    let V := Tarn.wadd (Tarn.wadd (Tarn.wadd (Tarn.wmul a0 (StageB.fixB z)) (Tarn.wmul a1 (StageB.fixD z)))
      (Tarn.wmul a2 (StageB.fixF z))) (StageB.lane2 c2 c1)
    lift3 (Tarn.wmod (StageB.limb0 U) StageB.p) (Tarn.wmod (StageB.limb1 U V) StageB.p)
        (Tarn.wmod (StageB.limb2 V) StageB.p) = lift3 a0 a1 a2 * toF z + lift3 c0 c1 c2 := by
  intro U V
  have s02 : Tarn.wadd (l0 z) (l2 z) = l0 z + l2 z := wadd_lit (by omega)
  have s12 : Tarn.wadd (l1 z) (l2 z) = l1 z + l2 z := wadd_lit (by omega)
  have r1 : (l0 z + l2 z) % 0xffffffff00000001 < 0xffffffff00000001 := Nat.mod_lt _ (by decide)
  have r2 : (l1 z + l2 z) % 0xffffffff00000001 < 0xffffffff00000001 := Nat.mod_lt _ (by decide)
  have fA : StageB.fixA z = word (l0 z) (l1 z % 0x10000000000000) := lane0_exact (x0 := l0 z) (x1 := l1 z) (by omega)
  have fB : StageB.fixB z = word (l2 z) (l1 z / 0x10000000000000) :=
    lane2_exact (x2 := l2 z) (x1 := l1 z) (by omega) (by omega)
  have fC : StageB.fixC z = word (l2 z) ((l0 z + l2 z) % 0xffffffff00000001 % 0x10000000000000) := by
    show StageB.lane0 (l2 z) (Tarn.wmod (Tarn.wadd (l0 z) (l2 z)) StageB.p) = _
    rw [s02, wmod_p]; exact lane0_exact (by omega)
  have fD : StageB.fixD z = word (l1 z) ((l0 z + l2 z) % 0xffffffff00000001 / 0x10000000000000) := by
    show StageB.lane2 (l1 z) (Tarn.wmod (Tarn.wadd (l0 z) (l2 z)) StageB.p) = _
    rw [s02, wmod_p]; exact lane2_exact (by omega) (by omega)
  have fE : StageB.fixE z = word (l1 z) ((l1 z + l2 z) % 0xffffffff00000001 % 0x10000000000000) := by
    show StageB.lane0 (l1 z) (Tarn.wmod (Tarn.wadd (l1 z) (l2 z)) StageB.p) = _
    rw [s12, wmod_p]; exact lane0_exact (by omega)
  have fF : StageB.fixF z = word ((l0 z + l2 z) % 0xffffffff00000001) ((l1 z + l2 z) % 0xffffffff00000001 / 0x10000000000000) := by
    show StageB.lane2 (Tarn.wmod (Tarn.wadd (l0 z) (l2 z)) StageB.p)
      (Tarn.wmod (Tarn.wadd (l1 z) (l2 z)) StageB.p) = _
    rw [s02, s12, wmod_p, wmod_p]; exact lane2_exact (by omega) (by omega)
  have cU : StageB.lane0 c0 c1 = word c0 (c1 % 0x10000000000000) := lane0_exact hc0
  have cV : StageB.lane2 c2 c1 = word c2 (c1 / 0x10000000000000) := lane2_exact hc2 hc1
  -- Round of U.
  obtain ⟨u1, fu1⟩ := lane_first (m := a0) (x := l0 z) (h := l1 z % 0x10000000000000) (by omega) (by omega)
    (by omega)
  obtain ⟨u2, fu2⟩ := lane_step fu1 (m := a1) (x := l2 z) (h := (l0 z + l2 z) % 0xffffffff00000001 % 0x10000000000000) (by omega)
    (by omega) (by omega)
  obtain ⟨u3, fu3⟩ := lane_step fu2 (m := a2) (x := l1 z) (h := (l1 z + l2 z) % 0xffffffff00000001 % 0x10000000000000) (by omega)
    (by omega) (by omega)
  obtain ⟨u4, fu4⟩ := lane_step fu3 (m := 1) (x := c0) (h := c1 % 0x10000000000000) (by omega) (by omega)
    (by omega)
  have hU : U = word (a0 * l0 z + a1 * l2 z + a2 * l1 z + 1 * c0)
      (a0 * (l1 z % 0x10000000000000) + a1 * ((l0 z + l2 z) % 0xffffffff00000001 % 0x10000000000000) + a2 * ((l1 z + l2 z) % 0xffffffff00000001 % 0x10000000000000) +
        1 * (c1 % 0x10000000000000)) := by
    show Tarn.wadd (Tarn.wadd (Tarn.wadd (Tarn.wmul a0 (StageB.fixA z)) (Tarn.wmul a1 (StageB.fixC z)))
      (Tarn.wmul a2 (StageB.fixE z))) (StageB.lane0 c0 c1) = _
    rw [fA, fC, fE, cU, u1, u2, u3, ← wmul_one (w := word c0 (c1 % 0x10000000000000)) (by unfold word; omega), u4]
  -- Round of V.
  obtain ⟨v1, fv1⟩ := lane_first (m := a0) (x := l2 z) (h := l1 z / 0x10000000000000) (by omega) (by omega)
    (by omega)
  obtain ⟨v2, fv2⟩ := lane_step fv1 (m := a1) (x := l1 z) (h := (l0 z + l2 z) % 0xffffffff00000001 / 0x10000000000000) (by omega)
    (by omega) (by omega)
  obtain ⟨v3, fv3⟩ := lane_step fv2 (m := a2) (x := (l0 z + l2 z) % 0xffffffff00000001)
    (h := (l1 z + l2 z) % 0xffffffff00000001 / 0x10000000000000) (by omega) (by omega) (by omega)
  obtain ⟨v4, fv4⟩ := lane_step fv3 (m := 1) (x := c2) (h := c1 / 0x10000000000000) (by omega) (by omega)
    (by omega)
  have hV : V = word (a0 * l2 z + a1 * l1 z + a2 * ((l0 z + l2 z) % 0xffffffff00000001) + 1 * c2)
      (a0 * (l1 z / 0x10000000000000) + a1 * ((l0 z + l2 z) % 0xffffffff00000001 / 0x10000000000000) + a2 * ((l1 z + l2 z) % 0xffffffff00000001 / 0x10000000000000) +
        1 * (c1 / 0x10000000000000)) := by
    show Tarn.wadd (Tarn.wadd (Tarn.wadd (Tarn.wmul a0 (StageB.fixB z)) (Tarn.wmul a1 (StageB.fixD z)))
      (Tarn.wmul a2 (StageB.fixF z))) (StageB.lane2 c2 c1) = _
    rw [fB, fD, fF, cV, v1, v2, v3, ← wmul_one (w := word c2 (c1 / 0x10000000000000)) (by unfold word; omega), v4]
  obtain ⟨L0, L1, L2⟩ := lane_limbs fu4 fv4 (by omega)
  rw [hU, hV, wmod_p, wmod_p, wmod_p, lift3_mod, L0, L1, L2]
  have k1 := recut a0 (l1 z); have k2 := recut a1 ((l0 z + l2 z) % 0xffffffff00000001)
  have k3 := recut a2 ((l1 z + l2 z) % 0xffffffff00000001); have k4 := recut 1 c1
  rw [show a0 * (l1 z % 0x10000000000000) + a1 * ((l0 z + l2 z) % 0xffffffff00000001 % 0x10000000000000) + a2 * ((l1 z + l2 z) % 0xffffffff00000001 % 0x10000000000000) +
      1 * (c1 % 0x10000000000000) + 0x10000000000000 * (a0 * (l1 z / 0x10000000000000) + a1 * ((l0 z + l2 z) % 0xffffffff00000001 / 0x10000000000000) +
        a2 * ((l1 z + l2 z) % 0xffffffff00000001 / 0x10000000000000) + 1 * (c1 / 0x10000000000000)) =
      a0 * l1 z + a1 * ((l0 z + l2 z) % 0xffffffff00000001) + a2 * ((l1 z + l2 z) % 0xffffffff00000001) + 1 * c1 by omega]
  simp only [toF, lift3, Nat.cast_add, Nat.cast_mul, Nat.cast_one, cast_mod]
  linear_combination (-((a1 : F) * l2 z + (a2 : F) * l1 z) - (a2 : F) * l2 z * u) * u_cube

end Refine
