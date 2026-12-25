import Refine.Lane
import Refine.Leaves
import Refine.Packed

/-!
# The folded leaves in `F` (Phase B7b glue)

* `toF_row1Val`: the folded round-one leaf is `∑_k eq_k · b_k` in `F`, with
  `eq_k` the weight register and `b_k` the leaf element read from its 24
  wire bytes. No bound is needed: `pack` reduces and the product is exact
  in `F`.
* `toF_rowVal`: the folded round-zero leaf is `∑_q a_q · e_q`, with `a_q`
  the 64-bit base element `q` of the leaf and `e_q` the weight whose limbs
  the lane words hold.
-/

namespace Refine

open Tarn Tarn.Surface Refine.Exec StageB.Bounds Finset Refine.Raw

theorem cast_fsum (f : ℕ → ℕ) : ∀ n, ((fsum f n : ℕ) : F) = ∑ k ∈ range n, (f k : F)
  | 0 => by simp [fsum]
  | n + 1 => by rw [fsum, Nat.cast_add, cast_fsum f n, sum_range_succ]

theorem cast_rsum (f g : ℕ → ℕ) : ∀ n, ((rsum f g n : ℕ) : F) = ∑ k ∈ range n, (f k : F) * g k
  | 0 => by simp [rsum]
  | n + 1 => by rw [rsum, Nat.cast_add, Nat.cast_mul, cast_rsum f g n, sum_range_succ]

theorem lift3_d (a b : ℕ) : lift3 (dx a b) (dy a b) (dz a b) = toF a * lift3 (bl0 b) (bl1 b) (bl2 b) := by
  unfold toF lift3 dx dy dz
  simp only [Nat.cast_add, Nat.cast_mul]
  unfold l0 l1 l2
  linear_combination (-((al1 a : F) * bl2 b + (al2 a : F) * bl1 b) - (al2 a : F) * bl2 b * u) * u_cube

/-- **The folded round-one leaf in `F`.** -/
theorem toF_row1Val (s : Array ℕ) (cd : Call) (pos : ℕ) :
    toF (row1Val s cd pos) = ∑ k ∈ range 32, toF s[274 + k]! *
      lift3 (bl0 (leaf1 cd pos k)) (bl1 (leaf1 cd pos k)) (bl2 (leaf1 cd pos k)) := by
  unfold row1Val
  rw [toF_pack]
  unfold lift3
  rw [cast_fsum, cast_fsum, cast_fsum, sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  have := lift3_d s[274 + k]! (leaf1 cd pos k)
  unfold lift3 at this
  rw [← this]

theorem rsum_congr' {f g g' : ℕ → ℕ} : ∀ n, (∀ q, q < n → g q = g' q) → rsum f g n = rsum f g' n
  | 0, _ => rfl
  | n + 1, h => by
    rw [rsum_succ, rsum_succ, rsum_congr' n (fun q hq => h q (by omega)), h n (by omega)]

theorem rsum_word (f x y : ℕ → ℕ) : ∀ n,
    rsum f (fun q => word (x q) (y q)) n = rsum f x n + rsum f y n * 2 ^ 134
  | 0 => by simp [rsum]
  | n + 1 => by rw [rsum_succ, rsum_succ, rsum_succ, rsum_word f x y n]; unfold word; ring

theorem rsum_recut (f x : ℕ → ℕ) : ∀ n,
    rsum f (fun q => x q % 0x10000000000000) n + rsum f (fun q => x q / 0x10000000000000) n * 0x10000000000000 = rsum f x n
  | 0 => by simp [rsum]
  | n + 1 => by
    rw [rsum_succ, rsum_succ, rsum_succ, ← rsum_recut f x n]
    have := recut52 (f n) (x n)
    norm_num at this ⊢; linarith

theorem rsum_lt {f g : ℕ → ℕ} (hf : ∀ q, q < 32 → f q < 2 ^ 64) (hg : ∀ q, q < 32 → g q < 2 ^ 64) :
    rsum f g 32 < 2 ^ 134 := by
  have := rsum_le (f := f) (g := g) (B := 2 ^ 128) 32 (fun q hq => by
    have := Nat.mul_le_mul (Nat.le_of_lt (hf q hq)) (Nat.le_of_lt (hg q hq))
    rw [← Nat.pow_add] at this; exact this)
  omega

theorem limb8_lt (cd : Call) (pos q : ℕ) : limb8 cd pos q < 2 ^ 64 := lw_lt _ _ (Call.word_lt _ _)

/-- **The folded round-zero leaf in `F`.** The weight lanes hold the limbs of
    `e q`, the leaf base elements are the 64-bit limbs `limb8`. -/
theorem toF_rowVal (s : Array ℕ) (cd : Call) (pos : ℕ) (e : ℕ → ℕ)
    (he : ∀ q, q < 32 → l0 (e q) < 2 ^ 64 ∧ l1 (e q) < 2 ^ 64 ∧ l2 (e q) < 2 ^ 64)
    (h0 : ∀ q, q < 32 → s[306 + q]! = StageB.lane0 (l0 (e q)) (l1 (e q)))
    (h2 : ∀ q, q < 32 → s[338 + q]! = StageB.lane2 (l2 (e q)) (l1 (e q))) :
    toF (rowVal s cd pos) = ∑ q ∈ range 32, (limb8 cd pos q : F) * toF (e q) := by
  have hf := limb8_lt cd pos
  set A0 := rsum (limb8 cd pos) (fun q => l0 (e q)) 32
  set A1 := rsum (limb8 cd pos) (fun q => l1 (e q) % 0x10000000000000) 32
  set B1 := rsum (limb8 cd pos) (fun q => l1 (e q) / 0x10000000000000) 32
  set A2 := rsum (limb8 cd pos) (fun q => l2 (e q)) 32
  have hU : rowU s cd pos = A0 + A1 * 2 ^ 134 := by
    unfold rowU
    rw [rsum_congr' (g' := fun q => word (l0 (e q)) (l1 (e q) % 0x10000000000000)) 32
      (fun q hq => by rw [h0 q hq, lane0_exact (he q hq).1]), rsum_word]
  have hV : rowV s cd pos = A2 + B1 * 2 ^ 134 := by
    unfold rowV
    rw [rsum_congr' (g' := fun q => word (l2 (e q)) (l1 (e q) / 0x10000000000000)) 32
      (fun q hq => by rw [h2 q hq, lane2_exact (he q hq).2.2 (he q hq).2.1]), rsum_word]
  have bA0 : A0 < 2 ^ 134 := rsum_lt (fun q _ => hf q) (fun q hq => (he q hq).1)
  have bA2 : A2 < 2 ^ 134 := rsum_lt (fun q _ => hf q) (fun q hq => (he q hq).2.2)
  have bA1 : A1 < 2 ^ 134 := rsum_lt (fun q _ => hf q) (fun q hq => Nat.lt_of_le_of_lt (Nat.mod_le _ _) (he q hq).2.1)
  have bB1 : B1 < 2 ^ 134 := rsum_lt (fun q _ => hf q) (fun q hq => Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (he q hq).2.1)
  have L0 : StageB.limb0 (rowU s cd pos) = A0 := by
    rw [hU]; show Tarn.wand _ (2 ^ 134 - 1) = _
    rw [wand_mask, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt bA0]
  have L2 : StageB.limb2 (rowV s cd pos) = A2 := by
    rw [hV]; show Tarn.wand _ (2 ^ 134 - 1) = _
    rw [wand_mask, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt bA2]
  have L1 : StageB.limb1 (rowU s cd pos) (rowV s cd pos) = rsum (limb8 cd pos) (fun q => l1 (e q)) 32 := by
    rw [hU, hV, ← rsum_recut]
    show Tarn.wadd (Tarn.wshr 134 _) (Tarn.wshl 52 (Tarn.wshr 134 _)) = _
    rw [wshr_eq _ _ (by decide), wshr_eq _ _ (by decide), wshl_eq _ _ (by decide),
      Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_div_right _ _ (by positivity),
      Nat.div_eq_of_lt bA0, Nat.div_eq_of_lt bA2, Nat.zero_add, Nat.zero_add,
      Nat.mod_eq_of_lt (by omega)]
    unfold Tarn.wadd; exact Nat.mod_eq_of_lt (by omega)
  unfold rowVal
  rw [L0, L1, L2]
  unfold Tarn.wmod
  simp only [show StageB.p ≠ 0 by decide, ↓reduceIte]
  rw [toF_join (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))
      (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))
      (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))]
  rw [show StageB.p = 0xffffffff00000001 from rfl, lift3_mod]
  unfold lift3
  rw [cast_rsum, cast_rsum, cast_rsum, sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  unfold toF lift3; ring

end Refine

#print axioms Refine.toF_row1Val
#print axioms Refine.toF_rowVal
