import Queries
open Tarn

/-!
# Overflow bounds of the unreduced Goldilocks^3 arithmetic

The core computes on wrapping EVM words and reduces once per sum of
products. These theorems show that the word operations equal the exact
natural number operations under the stated bounds.

* A register holds three limbs in lanes of 80 bits. `times_exact`,
  `sum2_exact` and `times1_exact` cover the products, `sub_exact`,
  `wsub_exact` and `less_exact` the differences without a borrow between
  lanes, and `pack_canonical` the reduction.
* A lane word is `lo + hi 2^134`. `lane_step` adds one product to it and
  `lane_limbs` reads the three limbs of a pair, while the multipliers that
  went in sum to at most 2^69. This covers `fixed_exact` (three limbs below
  10 p), the final polynomial (eight powers below p) and the round-zero
  rows (32 values below p).
* `carry_exact` is the canonicity test, `lift_up` and `lift_down` the signed
  words of the transform in `columns0` and `row32`, `fold1_exact` one fold of
  round one and `rank_lanes` the sort of the query indices.
-/

namespace StageB.Bounds

/-- The three limbs of a register. -/
def l0 (a : Nat) := wshr 160 a
def l1 (a : Nat) := wand (wshr 80 a) StageB.low
def l2 (a : Nat) := wand a StageB.low

/-- A register: its first limb is below 2^80 as the other two are. -/
abbrev Wide (a : Nat) : Prop :=
  a < 0x1000000000000000000000000000000000000000000000000000000000000

private theorem p_lit : StageB.p = 0xffffffff00000001 := rfl

/-- A mask of low bits is a remainder. By induction, because the library's
    lemma rests on `Classical.choice`. -/
private theorem and_mask (k : Nat) : ∀ x : Nat, x &&& (2 ^ k - 1) = x % 2 ^ k := by
  induction k with
  | zero => intro x; rw [Nat.pow_zero, Nat.sub_self, Nat.and_zero, Nat.mod_one]
  | succ k ih =>
    intro x
    have pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
    have half : (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 := by rw [Nat.pow_succ]; omega
    have odd : (2 ^ (k + 1) - 1) % 2 = 1 := by rw [Nat.pow_succ]; omega
    have d : (x &&& (2 ^ (k + 1) - 1)) / 2 = x / 2 % 2 ^ k := by rw [Nat.and_div_two, half, ih]
    have m : (x &&& (2 ^ (k + 1) - 1)) % 2 = x % 2 := by
      have h := Nat.and_mod_two_pow (a := x) (b := 2 ^ (k + 1) - 1) (n := 1)
      rw [Nat.pow_one, odd] at h; rw [h, Nat.and_one_is_mod, Nat.mod_mod]
    have r : x % 2 ^ (k + 1) = 2 * (x / 2 % 2 ^ k) + x % 2 := by
      have q := Nat.div_add_mod (x / 2) (2 ^ k)
      have l := Nat.mod_lt (x / 2) pos
      have e : x = 2 ^ k * 2 * (x / 2 / 2 ^ k) + (2 * (x / 2 % 2 ^ k) + x % 2) := by
        rw [Nat.mul_right_comm]; omega
      rw [Nat.pow_succ]
      exact (congrArg (· % (2 ^ k * 2)) e).trans
        ((Nat.mul_add_mod ..).trans (Nat.mod_eq_of_lt (by omega)))
    omega

private theorem and_low (x : Nat) : wand x 0xffffffffffffffffffff = x % 0x100000000000000000000 :=
  and_mask 80 x

private theorem and_lane (x : Nat) :
    wand x 0x3fffffffffffffffffffffffffffffffff = x % 0x4000000000000000000000000000000000 :=
  and_mask 134 x

theorem l0_lt {a : Nat} (h : Wide a) : l0 a < 0x100000000000000000000 := by
  unfold l0 wshr; simp only [show (160 : Nat) < 256 from by decide, ite_true]; omega

theorem l1_lt (a : Nat) : l1 a < 0x100000000000000000000 := by
  unfold l1; rw [show StageB.low = 0xffffffffffffffffffff from rfl, and_low]; omega

theorem l2_lt (a : Nat) : l2 a < 0x100000000000000000000 := by
  unfold l2; rw [show StageB.low = 0xffffffffffffffffffff from rfl, and_low]; omega

private theorem wadd_lit {a b : Nat}
    (h : a + b < 0x10000000000000000000000000000000000000000000000000000000000000000) :
    wadd a b = a + b := by
  unfold wadd; exact Nat.mod_eq_of_lt h

private theorem wmul_lit {a b : Nat}
    (h : a * b < 0x10000000000000000000000000000000000000000000000000000000000000000) :
    wmul a b = a * b := by
  unfold wmul; exact Nat.mod_eq_of_lt h

private theorem prod_le {x y m n : Nat} (hx : x < m) (hy : y < n) : x * y ≤ (m - 1) * (n - 1) :=
  Nat.mul_le_mul (by omega) (by omega)

private theorem p80 {x y : Nat} (hx : x < 0x100000000000000000000) (hy : y < 0x100000000000000000000) :
    x * y ≤ 0xfffffffffffffffffffe00000000000000000001 :=
  prod_le hx hy

private theorem w80 {x y : Nat} (hx : x < 0x100000000000000000000) (hy : y < 0x100000000000000000000) :
    wmul x y = x * y :=
  wmul_lit (Nat.lt_of_le_of_lt (p80 hx hy) (by decide))

/-- The exact limbs of a product, with u^3 = u + 1 and u^4 = u^2 + u. -/
def e0 (a b : Nat) := l1 a * l2 b + l2 a * l1 b + l0 a * l0 b
def e1 (a b : Nat) := l1 a * l2 b + l2 a * l1 b + l2 a * l2 b + l1 a * l0 b + l0 a * l1 b
def e2 (a b : Nat) := l2 a * l2 b + l2 a * l0 b + l1 a * l1 b + l0 a * l2 b

/-- `times` never wraps on registers. -/
theorem times_exact {a b : Nat} (ha : Wide a) (hb : Wide b) :
    StageB.times a b = StageB.pack (e0 a b) (e1 a b) (e2 a b) := by
  have a0 := l0_lt ha; have a1 := l1_lt a; have a2 := l2_lt a
  have b0 := l0_lt hb; have b1 := l1_lt b; have b2 := l2_lt b
  have q00 := p80 a0 b0; have q01 := p80 a0 b1; have q02 := p80 a0 b2
  have q10 := p80 a1 b0; have q11 := p80 a1 b1; have q12 := p80 a1 b2
  have q20 := p80 a2 b0; have q21 := p80 a2 b1; have q22 := p80 a2 b2
  have e : StageB.times a b = StageB.pack
      (wadd (wadd (wmul (l1 a) (l2 b)) (wmul (l2 a) (l1 b))) (wmul (l0 a) (l0 b)))
      (wadd (wadd (wadd (wadd (wmul (l1 a) (l2 b)) (wmul (l2 a) (l1 b))) (wmul (l2 a) (l2 b)))
        (wmul (l1 a) (l0 b))) (wmul (l0 a) (l1 b)))
      (wadd (wadd (wadd (wmul (l2 a) (l2 b)) (wmul (l2 a) (l0 b))) (wmul (l1 a) (l1 b)))
        (wmul (l0 a) (l2 b))) := rfl
  rw [e]
  simp (disch := omega) only [w80, wadd_lit]
  rfl

/-- `sum2` never wraps: two products share one reduction. -/
theorem sum2_exact {a b c d : Nat} (ha : Wide a) (hb : Wide b) (hc : Wide c) (hd : Wide d) :
    StageB.sum2 a b c d = StageB.pack
      (e0 a b + (l1 c * l2 d + l2 c * l1 d) + l0 c * l0 d)
      (e1 a b + (l1 c * l2 d + l2 c * l1 d) + l2 c * l2 d + l1 c * l0 d + l0 c * l1 d)
      (e2 a b + l2 c * l2 d + l2 c * l0 d + l1 c * l1 d + l0 c * l2 d) := by
  have a0 := l0_lt ha; have a1 := l1_lt a; have a2 := l2_lt a
  have b0 := l0_lt hb; have b1 := l1_lt b; have b2 := l2_lt b
  have c0 := l0_lt hc; have c1 := l1_lt c; have c2 := l2_lt c
  have d0 := l0_lt hd; have d1 := l1_lt d; have d2 := l2_lt d
  have q00 := p80 a0 b0; have q01 := p80 a0 b1; have q02 := p80 a0 b2
  have q10 := p80 a1 b0; have q11 := p80 a1 b1; have q12 := p80 a1 b2
  have q20 := p80 a2 b0; have q21 := p80 a2 b1; have q22 := p80 a2 b2
  have r00 := p80 c0 d0; have r01 := p80 c0 d1; have r02 := p80 c0 d2
  have r10 := p80 c1 d0; have r11 := p80 c1 d1; have r12 := p80 c1 d2
  have r20 := p80 c2 d0; have r21 := p80 c2 d1; have r22 := p80 c2 d2
  have e : StageB.sum2 a b c d = StageB.pack
      (wadd (wadd (wadd (wadd (wmul (l1 a) (l2 b)) (wmul (l2 a) (l1 b))) (wmul (l0 a) (l0 b)))
        (wadd (wmul (l1 c) (l2 d)) (wmul (l2 c) (l1 d)))) (wmul (l0 c) (l0 d)))
      (wadd (wadd (wadd (wadd (wadd (wadd (wadd (wadd (wmul (l1 a) (l2 b)) (wmul (l2 a) (l1 b)))
        (wmul (l2 a) (l2 b))) (wmul (l1 a) (l0 b))) (wmul (l0 a) (l1 b)))
        (wadd (wmul (l1 c) (l2 d)) (wmul (l2 c) (l1 d)))) (wmul (l2 c) (l2 d)))
        (wmul (l1 c) (l0 d))) (wmul (l0 c) (l1 d)))
      (wadd (wadd (wadd (wadd (wadd (wadd (wadd (wmul (l2 a) (l2 b)) (wmul (l2 a) (l0 b)))
        (wmul (l1 a) (l1 b))) (wmul (l0 a) (l2 b))) (wmul (l2 c) (l2 d))) (wmul (l2 c) (l0 d)))
        (wmul (l1 c) (l1 d))) (wmul (l0 c) (l2 d))) := rfl
  rw [e]
  simp (disch := omega) only [w80, wadd_lit]
  rfl

/-- `times1` never wraps for a multiplier below 2^80. -/
theorem times1_exact {a x : Nat} (ha : Wide a) (hx : x < 0x100000000000000000000) :
    StageB.times1 a x = StageB.pack (l0 a * x) (l1 a * x) (l2 a * x) := by
  have e : StageB.times1 a x = StageB.pack (wmul (l0 a) x) (wmul (l1 a) x) (wmul (l2 a) x) := rfl
  rw [e, w80 (l0_lt ha) hx, w80 (l1_lt a) hx, w80 (l2_lt a) hx]

/-- A register from its limbs. -/
def reg (a b c : Nat) : Nat :=
  a * 0x10000000000000000000000000000000000000000 + b * 0x100000000000000000000 + c

private theorem or_add {hi lo : Nat} (k : Nat) (h : lo < 2 ^ k) : wor (hi * 2 ^ k) lo = hi * 2 ^ k + lo := by
  unfold wor
  show hi * 2 ^ k ||| lo = _
  rw [Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt h]

private theorem mod_p_lt (x : Nat) : wmod x StageB.p = x % 0xffffffff00000001 := by
  unfold wmod; rw [p_lit]; simp only [show (0xffffffff00000001 : Nat) ≠ 0 from by decide, ite_false]

/-- `pack` returns the register of the three canonical limbs. -/
theorem pack_canonical (x y z : Nat) :
    StageB.pack x y z =
      reg (x % 0xffffffff00000001) (y % 0xffffffff00000001) (z % 0xffffffff00000001) := by
  have e : StageB.pack x y z = wor (wshl 80 (wor (wshl 80 (wmod x StageB.p)) (wmod y StageB.p)))
      (wmod z StageB.p) := rfl
  rw [e, mod_p_lt, mod_p_lt, mod_p_lt]
  have hx : x % 0xffffffff00000001 < 0xffffffff00000001 := Nat.mod_lt _ (by decide)
  have hy : y % 0xffffffff00000001 < 0xffffffff00000001 := Nat.mod_lt _ (by decide)
  have hz : z % 0xffffffff00000001 < 0xffffffff00000001 := Nat.mod_lt _ (by decide)
  generalize x % 0xffffffff00000001 = x at *
  generalize y % 0xffffffff00000001 = y at *
  generalize z % 0xffffffff00000001 = z at *
  have s : ∀ v, v < 0x100000000000000000000000000000000000000000000 → wshl 80 v = v * 2 ^ 80 := by
    intro v hv
    unfold wshl; simp only [show (80 : Nat) < 256 from by decide, ite_true]
    exact Nat.mod_eq_of_lt (by omega)
  rw [s x (by omega), or_add 80 (by omega), s _ (by omega), or_add 80 (by omega)]
  unfold reg; omega

/-- `sub` adds 2^8 p to every limb and never borrows between lanes. -/
theorem sub_exact {a0 a1 a2 b0 b1 b2 : Nat}
    (h0 : a0 < 0xff0000000000000000ff) (h1 : a1 < 0xff0000000000000000ff) (h2 : a2 < 0xff0000000000000000ff)
    (g0 : b0 ≤ 0xffffffff0000000100) (g1 : b1 ≤ 0xffffffff0000000100) (g2 : b2 ≤ 0xffffffff0000000100) :
    StageB.sub (reg a0 a1 a2) (reg b0 b1 b2) =
      reg (a0 + 0xffffffff0000000100 - b0) (a1 + 0xffffffff0000000100 - b1) (a2 + 0xffffffff0000000100 - b2) := by
  have e : StageB.sub (reg a0 a1 a2) (reg b0 b1 b2) = Tarn.wsub (wadd (reg a0 a1 a2)
      0xffffffff000000010000ffffffff000000010000ffffffff0000000100) (reg b0 b1 b2) := rfl
  rw [e]; unfold reg Tarn.wsub wadd; omega

/-- `wsub` adds 2^14 p to every limb. -/
theorem wsub_exact {a0 a1 a2 b0 b1 b2 : Nat}
    (h0 : a0 < 0xc0000000000000000000) (h1 : a1 < 0xc0000000000000000000) (h2 : a2 < 0xc0000000000000000000)
    (g0 : b0 ≤ 0x3fffffffc00000004000) (g1 : b1 ≤ 0x3fffffffc00000004000) (g2 : b2 ≤ 0x3fffffffc00000004000) :
    StageB.wsub (reg a0 a1 a2) (reg b0 b1 b2) =
      reg (a0 + 0x3fffffffc00000004000 - b0) (a1 + 0x3fffffffc00000004000 - b1) (a2 + 0x3fffffffc00000004000 - b2) := by
  have e : StageB.wsub (reg a0 a1 a2) (reg b0 b1 b2) = Tarn.wsub (wadd (reg a0 a1 a2)
      0x3fffffffc000000040003fffffffc000000040003fffffffc00000004000) (reg b0 b1 b2) := rfl
  rw [e]; unfold reg Tarn.wsub wadd; omega

/-- `less` adds p to every limb, for a canonical subtrahend. -/
theorem less_exact {a0 a1 a2 b0 b1 b2 : Nat}
    (h0 : a0 < 0xff0000000000000000ff) (h1 : a1 < 0xff0000000000000000ff) (h2 : a2 < 0xff0000000000000000ff)
    (g0 : b0 ≤ 0xffffffff00000001) (g1 : b1 ≤ 0xffffffff00000001) (g2 : b2 ≤ 0xffffffff00000001) :
    StageB.less (reg a0 a1 a2) (reg b0 b1 b2) =
      reg (a0 + 0xffffffff00000001 - b0) (a1 + 0xffffffff00000001 - b1) (a2 + 0xffffffff00000001 - b2) := by
  have e : StageB.less (reg a0 a1 a2) (reg b0 b1 b2) = Tarn.wsub (wadd (reg a0 a1 a2)
      0xffffffff000000010000ffffffff000000010000ffffffff00000001) (reg b0 b1 b2) := rfl
  rw [e]; unfold reg Tarn.wsub wadd; omega

/-! ### Lane words -/

/-- A lane word: `lo` below 2^134 and `hi` below 2^122. -/
def word (lo hi : Nat) : Nat := lo + hi * 0x4000000000000000000000000000000000

private theorem lane_shift {x h : Nat} (hx : x < 0x10000000000000000) (hh : h < 0x10000000000000) :
    wor x (wshl 134 h) = word x h := by
  have e : wshl 134 h = h * 2 ^ 134 := by
    unfold wshl; simp only [show (134 : Nat) < 256 from by decide, ite_true]
    exact Nat.mod_eq_of_lt (by omega)
  rw [e]
  have c : wor x (h * 2 ^ 134) = wor (h * 2 ^ 134) x := Nat.or_comm _ _
  rw [c, or_add 134 (by omega)]; unfold word; omega

/-- The two lane words of the limbs x0, x1, x2: limb 1 is cut at bit 52. -/
theorem lane0_exact {x0 x1 : Nat} (h0 : x0 < 0x10000000000000000) :
    StageB.lane0 x0 x1 = word x0 (x1 % 0x10000000000000) := by
  have e : StageB.lane0 x0 x1 = wor x0 (wshl 134 (wand x1 0xfffffffffffff)) := rfl
  have c : wand x1 0xfffffffffffff = x1 % 0x10000000000000 := and_mask 52 x1
  rw [e, c]; exact lane_shift h0 (Nat.mod_lt _ (by decide))

theorem lane2_exact {x2 x1 : Nat} (h2 : x2 < 0x10000000000000000) (h1 : x1 < 0x10000000000000000) :
    StageB.lane2 x2 x1 = word x2 (x1 / 0x10000000000000) := by
  have e : StageB.lane2 x2 x1 = wor x2 (wshl 134 (wshr 52 x1)) := rfl
  have c : wshr 52 x1 = x1 / 0x10000000000000 := by
    unfold wshr; simp only [show (52 : Nat) < 256 from by decide, ite_true]
  rw [e, c]; exact lane_shift h2 (by omega)

/-- A lane word that took multipliers of sum `t`. -/
def Fits (lo hi t : Nat) : Prop := lo ≤ t * 0x10000000000000000 ∧ hi ≤ t * 0x10000000000000

/-- One more product. While the multipliers sum to at most 2^69 the word
    operations are exact and the lanes stay apart. -/
theorem lane_step {lo hi t m x h : Nat} (f : Fits lo hi t) (hx : x < 0x10000000000000000)
    (hh : h < 0x10000000000000) (hm : t + m ≤ 0x200000000000000000) :
    wadd (word lo hi) (wmul m (word x h)) = word (lo + m * x) (hi + m * h) ∧
      Fits (lo + m * x) (hi + m * h) (t + m) := by
  obtain ⟨f0, f1⟩ := f
  have q0 : m * x ≤ m * 0x10000000000000000 := Nat.mul_le_mul_left m (by omega)
  have q1 : m * h ≤ m * 0x10000000000000 := Nat.mul_le_mul_left m (by omega)
  have e : m * word x h = m * x + (m * h) * 0x4000000000000000000000000000000000 := by
    unfold word; rw [Nat.mul_add, Nat.mul_assoc]
  have w : wmul m (word x h) = m * x + (m * h) * 0x4000000000000000000000000000000000 := by
    rw [← e]; apply wmul_lit; rw [e]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [w, wadd_lit (by unfold word; omega)]; unfold word; omega
  · omega
  · omega

/-- The limbs of a pair of lane words are read exactly. -/
theorem lane_limbs {lo hi lo' hi' t : Nat} (f : Fits lo hi t) (g : Fits lo' hi' t)
    (ht : t ≤ 0x200000000000000000) :
    StageB.limb0 (word lo hi) = lo ∧
      StageB.limb1 (word lo hi) (word lo' hi') = hi + 0x10000000000000 * hi' ∧
      StageB.limb2 (word lo' hi') = lo' := by
  obtain ⟨f0, f1⟩ := f; obtain ⟨g0, g1⟩ := g
  have a : StageB.limb0 (word lo hi) = wand (word lo hi) 0x3fffffffffffffffffffffffffffffffff := rfl
  have b : StageB.limb1 (word lo hi) (word lo' hi') =
      wadd (wshr 134 (word lo hi)) (wshl 52 (wshr 134 (word lo' hi'))) := rfl
  have c : StageB.limb2 (word lo' hi') = wand (word lo' hi') 0x3fffffffffffffffffffffffffffffffff := rfl
  have s : ∀ x y, x < 0x4000000000000000000000000000000000 → wshr 134 (word x y) = y := by
    intro x y hx
    unfold wshr word; simp only [show (134 : Nat) < 256 from by decide, ite_true]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [a, and_lane]; unfold word; omega
  · rw [b, s lo hi (by omega), s lo' hi' (by omega)]
    have e : wshl 52 hi' = hi' * 0x10000000000000 := by
      unfold wshl; simp only [show (52 : Nat) < 256 from by decide, ite_true]
      exact Nat.mod_eq_of_lt (by omega)
    rw [e, wadd_lit (by omega)]; omega
  · rw [c, and_lane]; unfold word; omega

private theorem recut (m x : Nat) :
    m * (x % 0x10000000000000) + 0x10000000000000 * (m * (x / 0x10000000000000)) = m * x := by
  rw [← Nat.mul_assoc, Nat.mul_comm 0x10000000000000 m, Nat.mul_assoc, ← Nat.mul_add, Nat.mod_add_div]

/-- The product of a register with limbs up to 10 p by three fixed rows of
    canonical limbs, as `double`, `inner`, `openingSum` and `oodValue`
    compute it: the three limbs are the exact sums of products. -/
theorem fixed_exact {a b c x0 x1 x2 y0 y1 y2 z0 z1 z2 : Nat}
    (ha : a ≤ 0x9fffffff60000000a) (hb : b ≤ 0x9fffffff60000000a) (hc : c ≤ 0x9fffffff60000000a)
    (hx0 : x0 < 0x10000000000000000) (hx1 : x1 < 0x10000000000000000) (hx2 : x2 < 0x10000000000000000)
    (hy0 : y0 < 0x10000000000000000) (hy1 : y1 < 0x10000000000000000) (hy2 : y2 < 0x10000000000000000)
    (hz0 : z0 < 0x10000000000000000) (hz1 : z1 < 0x10000000000000000) (hz2 : z2 < 0x10000000000000000) :
    let u := wadd (wadd (wmul a (StageB.lane0 x0 x1)) (wmul b (StageB.lane0 y0 y1))) (wmul c (StageB.lane0 z0 z1))
    let v := wadd (wadd (wmul a (StageB.lane2 x2 x1)) (wmul b (StageB.lane2 y2 y1))) (wmul c (StageB.lane2 z2 z1))
    StageB.limb0 u = a * x0 + b * y0 + c * z0 ∧ StageB.limb1 u v = a * x1 + b * y1 + c * z1 ∧
      StageB.limb2 v = a * x2 + b * y2 + c * z2 := by
  intro u v
  have first : ∀ x h, x < 0x10000000000000000 → h < 0x10000000000000 →
      wmul a (word x h) = word (a * x) (a * h) ∧ Fits (a * x) (a * h) a := by
    intro x h hx hh
    obtain ⟨e, f⟩ := lane_step (lo := 0) (hi := 0) (t := 0) (m := a) ⟨by omega, by omega⟩ hx hh (by omega)
    simp only [Nat.zero_add] at e f
    refine ⟨?_, f⟩
    rw [← e]; unfold word wadd wmul; omega
  have run : ∀ x y z h i j, x < 0x10000000000000000 → y < 0x10000000000000000 → z < 0x10000000000000000 →
      h < 0x10000000000000 → i < 0x10000000000000 → j < 0x10000000000000 →
      wadd (wadd (wmul a (word x h)) (wmul b (word y i))) (wmul c (word z j)) =
          word (a * x + b * y + c * z) (a * h + b * i + c * j) ∧
        Fits (a * x + b * y + c * z) (a * h + b * i + c * j) (a + b + c) := by
    intro x y z h i j hx hy hz hh hi hj
    obtain ⟨e, f⟩ := first x h hx hh
    obtain ⟨e', f'⟩ := lane_step f hy hi (m := b) (by omega)
    obtain ⟨e'', f''⟩ := lane_step f' hz hj (m := c) (by omega)
    exact ⟨by rw [e, e', e''], f''⟩
  obtain ⟨eu, fu⟩ := run x0 y0 z0 (x1 % 0x10000000000000) (y1 % 0x10000000000000) (z1 % 0x10000000000000)
    hx0 hy0 hz0 (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  obtain ⟨ev, fv⟩ := run x2 y2 z2 (x1 / 0x10000000000000) (y1 / 0x10000000000000) (z1 / 0x10000000000000)
    hx2 hy2 hz2 (by omega) (by omega) (by omega)
  obtain ⟨r0, r1, r2⟩ := lane_limbs fu fv (by omega)
  have hu : u = word (a * x0 + b * y0 + c * z0)
      (a * (x1 % 0x10000000000000) + b * (y1 % 0x10000000000000) + c * (z1 % 0x10000000000000)) := by
    show wadd (wadd (wmul a (StageB.lane0 x0 x1)) (wmul b (StageB.lane0 y0 y1))) (wmul c (StageB.lane0 z0 z1)) = _
    rw [lane0_exact hx0, lane0_exact hy0, lane0_exact hz0]; exact eu
  have hv : v = word (a * x2 + b * y2 + c * z2)
      (a * (x1 / 0x10000000000000) + b * (y1 / 0x10000000000000) + c * (z1 / 0x10000000000000)) := by
    show wadd (wadd (wmul a (StageB.lane2 x2 x1)) (wmul b (StageB.lane2 y2 y1))) (wmul c (StageB.lane2 z2 z1)) = _
    rw [lane2_exact hx2 hx1, lane2_exact hy2 hy1, lane2_exact hz2 hz1]; exact ev
  rw [hu, hv]
  refine ⟨r0, ?_, r2⟩
  rw [r1]
  have k1 := recut a x1; have k2 := recut b y1; have k3 := recut c z1
  omega

/-- The other two kernels: eight powers and one reduced value for the final
    polynomial, 32 reduced values for a round-zero row. Their multipliers
    stay within the budget of `lane_step`. -/
theorem budgets : 9 * StageB.p ≤ 2 ^ 69 ∧ 32 * StageB.p ≤ 2 ^ 69 ∧ 30 * StageB.p ≤ 2 ^ 69 := by decide

/-! ### Canonicity, the transform, the folds and the sort -/

private theorem bit (n i : Nat) : n.testBit i = decide (n / 2 ^ i % 2 = 1) :=
  Nat.testBit_eq_decide_div_mod_eq

/-- Adding 2^64 - p to three limbs below 2^64 sets bit 64 of a lane exactly
    when the limb is not canonical. `clean` tests these three bits. -/
theorem carry_exact {a b c : Nat} (ha : a < 0x10000000000000000) (hb : b < 0x10000000000000000)
    (hc : c < 0x10000000000000000) :
    (StageB.carry (reg a b c)).testBit 64 = decide (StageB.p ≤ c) ∧
      (StageB.carry (reg a b c)).testBit 144 = decide (StageB.p ≤ b) ∧
      (StageB.carry (reg a b c)).testBit 224 = decide (StageB.p ≤ a) := by
  have e : StageB.carry (reg a b c) = wadd (reg a b c)
      0xffffffff000000000000ffffffff000000000000ffffffff := rfl
  have s : StageB.carry (reg a b c) = (a + 0xffffffff) * 0x10000000000000000000000000000000000000000 +
      (b + 0xffffffff) * 0x100000000000000000000 + (c + 0xffffffff) := by
    rw [e, wadd_lit (by unfold reg; omega)]; unfold reg; omega
  rw [s, p_lit, bit, bit, bit]
  refine ⟨decide_eq_decide.mpr ?_, decide_eq_decide.mpr ?_, decide_eq_decide.mpr ?_⟩ <;> exact ⟨fun _ => by omega, fun _ => by omega⟩

/-- A signed word `w` of value `t`, at most 2^147 p in size, is lifted to
    the exact nonnegative number t + 2^147 p. -/
theorem lift_up {w : Nat} {t : Int}
    (h : (w : Int) % 0x10000000000000000000000000000000000000000000000000000000000000000 =
      t % 0x10000000000000000000000000000000000000000000000000000000000000000)
    (lo : -(0x7fffffff800000008000000000000000000000000000000000000 : Int) ≤ t)
    (hi : t ≤ 0x7fffffff800000008000000000000000000000000000000000000) :
    (wadd w StageB.above : Int) = t + 0x7fffffff800000008000000000000000000000000000000000000 := by
  have e : StageB.above = 0x7fffffff800000008000000000000000000000000000000000000 := by decide
  rw [e]; unfold wadd; omega

/-- The same for a twiddle with a minus sign. -/
theorem lift_down {w : Nat} {t : Int}
    (h : (w : Int) % 0x10000000000000000000000000000000000000000000000000000000000000000 =
      t % 0x10000000000000000000000000000000000000000000000000000000000000000)
    (hw : w < 0x10000000000000000000000000000000000000000000000000000000000000000)
    (lo : -(0x7fffffff800000008000000000000000000000000000000000000 : Int) ≤ t)
    (hi : t ≤ 0x7fffffff800000008000000000000000000000000000000000000) :
    (Tarn.wsub StageB.above w : Int) = 0x7fffffff800000008000000000000000000000000000000000000 - t := by
  have e : StageB.above = 0x7fffffff800000008000000000000000000000000000000000000 := by decide
  rw [e]; unfold Tarn.wsub; omega

/-- The transform's words stay within that size: a first-level word is below
    2^113 and takes a shift of at most 90, a last-level word below 2^189. -/
theorem lift_sizes : 2 ^ 113 * 2 ^ 90 ≤ StageB.above ∧ 2 ^ 189 ≤ StageB.above ∧
    StageB.above % StageB.p = 0 ∧ 2 * StageB.above < 2 ^ 256 := by decide

/-- The limbs of e = (c-1) a - (c+1) b of a round-one fold, for canonical c
    and limbs below 2^64, are exact, and their products by a coin limb leave
    room for the five terms of `fold1`. -/
theorem fold1_exact {c u v r : Nat} (hc : c < StageB.p) (hu : u < 0x10000000000000000)
    (hv : v < 0x10000000000000000) (hr : r < 0x10000000000000000) :
    let e := wadd (wmul (Tarn.wsub (wadd c StageB.p) 1) u) (wmul (Tarn.wsub (Tarn.wsub StageB.p 1) c) v)
    e = (c + 0xffffffff00000000) * u + (0xffffffff00000000 - c) * v ∧
      wmul r e = r * e ∧ 5 * (r * e) + 0x20000000000000000 < 2 ^ 256 := by
  intro e
  rw [p_lit] at hc
  have up : Tarn.wsub (wadd c StageB.p) 1 = c + 0xffffffff00000000 := by
    rw [p_lit]; unfold Tarn.wsub wadd; omega
  have down : Tarn.wsub (Tarn.wsub StageB.p 1) c = 0xffffffff00000000 - c := by
    rw [p_lit]; unfold Tarn.wsub; omega
  have q1 := prod_le (show c + 0xffffffff00000000 < 0x20000000000000000 from by omega) hu
  have q2 := prod_le (show 0xffffffff00000000 - c < 0x10000000000000000 from by omega) hv
  have he : e = (c + 0xffffffff00000000) * u + (0xffffffff00000000 - c) * v := by
    show wadd (wmul (Tarn.wsub (wadd c StageB.p) 1) u) (wmul (Tarn.wsub (Tarn.wsub StageB.p 1) c) v) = _
    rw [up, down, wmul_lit (by omega), wmul_lit (by omega), wadd_lit (by omega)]
  have q3 := prod_le hr (show e < 0x400000000000000000000000000000000 from by rw [he]; omega)
  exact ⟨he, wmul_lit (by omega), by omega⟩

/-- The comparison lanes of `sampleQueries`: with keys below 2^29 a lane holds
    k + 2^29 - w without a borrow, and its bit 29 says w ≤ k. -/
theorem rank_lanes {k w x : Nat} (hk : k < 0x20000000) (hw : w < 0x20000000) (hx : x < 0x20000000) :
    (k * 0x40000001 + 0x800000020000000) - (w * 0x40000000 + x) =
        (k + 0x20000000 - w) * 0x40000000 + (k + 0x20000000 - x) ∧
      ((k + 0x20000000 - w) / 0x20000000 % 2 = 1 ↔ w ≤ k) := by
  exact ⟨by omega, fun _ => by omega, fun _ => by omega⟩

end StageB.Bounds
