import Refine.Lim
import Refine.Open
import Refine.Weights

/-!
# Field glue for the raw layer (Phase B7b glue)

The Mathlib-free raw specs (`RefineRaw.lean`) state their results on
packed words. Here two of them are read in `F`:

* `toF_slotOf`: the slot power the opening stage multiplies is `δ^1768`.
* `lim_eqE`, `eqF_prod`, `weights_eq`: the `eq` table `weights` builds by
  five doublings is, entry by entry, the multilinear `eq` table
  `∏_t (if bit t of i then ρ_t else 1 - ρ_t)` of its five coins, and its
  limbs stay below `2^64 + 5·(2^72 - 2^40 + 2^8)`, so every `sub` of the
  doubling is exact.
-/

namespace Refine

open StageB.Bounds Finset

theorem lim_mulW {a b : ℕ} (ha : Wide a) (hb : Wide b) :
    Wide (StageB.mul a b) ∧ toF (StageB.mul a b) = toF a * toF b :=
  ⟨(lim_mul ha hb).1.wide (by norm_num), (lim_mul ha hb).2⟩

theorem toF_sqN {x : ℕ} (hx : Wide x) : ∀ n, Wide (Raw.sqN x n) ∧ toF (Raw.sqN x n) = toF x ^ (2 ^ n)
  | 0 => ⟨hx, by simp [Raw.sqN]⟩
  | n + 1 => by
    obtain ⟨w, e⟩ := toF_sqN hx n
    obtain ⟨w', e'⟩ := lim_mulW w w
    refine ⟨w', ?_⟩
    show toF (StageB.mul _ _) = _
    rw [e', e, ← pow_add, pow_succ, mul_two]

/-- **The slot power is `δ^1768`.** -/
theorem toF_slotOf {d : ℕ} (hd : Wide d) : toF (Raw.slotOf d) = toF d ^ 1768 := by
  unfold Raw.slotOf
  obtain ⟨w8, e8⟩ := toF_sqN hd 3
  obtain ⟨w32, e32⟩ := toF_sqN w8 2
  obtain ⟨w64, e64⟩ := lim_mulW w32 w32
  obtain ⟨w128, e128⟩ := lim_mulW w64 w64
  obtain ⟨w512, e512⟩ := toF_sqN w128 2
  obtain ⟨w1024, e1024⟩ := lim_mulW w512 w512
  obtain ⟨a1, ea1⟩ := lim_mulW w1024 w512
  obtain ⟨a2, ea2⟩ := lim_mulW w128 w64
  obtain ⟨a3, ea3⟩ := lim_mulW w32 w8
  obtain ⟨a4, ea4⟩ := lim_mulW a1 a2
  obtain ⟨-, ea5⟩ := lim_mulW a4 a3
  dsimp only
  rw [ea5, ea4, ea1, ea2, ea3, e1024, e512, e128, e64, e32, e8]
  ring

variable {F' : Type} [CommRing F']

/-- The `eq` table over a ring, doubled as the verifier doubles it. -/
def eqF (ρ : ℕ → F') : ℕ → ℕ → F'
  | 0, _ => 1
  | b + 1, i => if i < 2 ^ b then eqF ρ b i * (1 - ρ b) else eqF ρ b (i - 2 ^ b) * ρ b

/-- **The doubled table is the multilinear `eq` table.** -/
theorem eqF_prod (ρ : ℕ → F') : ∀ b i, i < 2 ^ b →
    eqF ρ b i = ∏ t ∈ range b, if i.testBit t then ρ t else 1 - ρ t
  | 0, _, _ => by simp [eqF]
  | b + 1, i, hi => by
    rw [prod_range_succ]
    by_cases h : i < 2 ^ b
    · simp only [eqF, h, ↓reduceIte]
      rw [eqF_prod ρ b i h, Nat.testBit_lt_two_pow h]
      simp
    · have hi' : i = 2 ^ b + (i - 2 ^ b) := by omega
      have hlt : i - 2 ^ b < 2 ^ b := by rw [pow_succ] at hi; omega
      simp only [eqF, h, ↓reduceIte]
      rw [eqF_prod ρ b _ hlt]
      congr 1
      · refine prod_congr rfl fun t ht => ?_
        rw [hi', Nat.testBit_two_pow_add_gt (mem_range.1 ht), Nat.add_sub_cancel_left]
      · rw [hi', Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (by omega)]
        simp

/-- The limb growth of one `sub` with an exact `times` subtrahend. -/
theorem lim_sub' {A a b : ℕ} (ha : Lim A a) (hA : A ≤ 0xff0000000000000000ff)
    (hb : Lim 0xffffffff00000001 b) :
    Lim (A + 0xffffffff0000000100) (StageB.sub a b) ∧ toF (StageB.sub a b) = toF a - toF b := by
  obtain ⟨a0, a1, a2⟩ := ha
  obtain ⟨b0, b1, b2⟩ := hb
  obtain ⟨e, t⟩ := toF_sub (a := a) (b := b) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨e ▸ lim_reg (by omega) (by omega) (by omega) (by omega), t⟩

/-- **`eqE` is `eqF` of its coins**, with its limb bound. -/
theorem lim_eqE {r : ℕ → ℕ} (hr : ∀ t < 5, Wide (r t)) : ∀ b, b ≤ 5 → ∀ i,
    Lim (0x10000000000000000 + b * 0xffffffff0000000100) (Raw.eqE r b i) ∧
      toF (Raw.eqE r b i) = eqF (fun t => toF (r t)) b i
  | 0, _, i => by
    refine ⟨?_, by simp only [Raw.eqE, eqF, toF_one]⟩
    show Lim _ StageB.one
    rw [one_reg]; exact lim_reg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  | b + 1, hb, i => by
    have hA : 0x10000000000000000 + b * 0xffffffff0000000100 ≤ 0xff0000000000000000ff := by omega
    by_cases h : i < 2 ^ b
    · obtain ⟨l, e⟩ := lim_eqE hr b (by omega) i
      obtain ⟨lt, et⟩ := lim_times (l.wide (by omega)) (hr b (by omega))
      obtain ⟨ls, es⟩ := lim_sub' l hA lt
      simp only [Raw.eqE, eqF, h, ↓reduceIte]
      refine ⟨ls.mono (by omega), ?_⟩
      rw [es, et, e]; ring
    · obtain ⟨l, e⟩ := lim_eqE hr b (by omega) (i - 2 ^ b)
      obtain ⟨lt, et⟩ := lim_times (l.wide (by omega)) (hr b (by omega))
      simp only [Raw.eqE, eqF, h, ↓reduceIte]
      exact ⟨lt.mono (by omega), by rw [et, e]⟩

/-- **The `eq` table of `weights` over `F`.** With wide coins, every one of
the 32 stored entries is the multilinear `eq` table of the five coins. -/
theorem weights_eq {s s' : Array ℕ} {first : ℕ} {cd : Tarn.Call}
    (e : StageB.weights s first cd = .ok s') (hc : ∀ t < 5, Wide (Raw.wcoin s first t)) :
    ∀ i, i < 32 → toF s'[274 + i]! =
      ∏ t ∈ range 5, if i.testBit t then toF (Raw.wcoin s first t) else 1 - toF (Raw.wcoin s first t) := by
  obtain ⟨-, -, -, h, -⟩ := Raw.weights_spec e
  intro i hi
  obtain ⟨l, el⟩ := lim_eqE hc 5 le_rfl i
  rw [h i hi, ← eqF_prod _ 5 i (by omega), ← el]
  split
  · obtain ⟨-, e1⟩ := lim_times1 (l.wide (by norm_num)) (x := 1) (by norm_num)
    unfold Raw.eqR; rw [e1]; simp
  · rfl

end Refine

#print axioms Refine.toF_slotOf
#print axioms Refine.eqF_prod
#print axioms Refine.lim_eqE
#print axioms Refine.weights_eq
