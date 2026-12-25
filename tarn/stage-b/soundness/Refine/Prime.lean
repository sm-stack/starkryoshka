import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime
import Params

/-!
# The Goldilocks prime

`goldilocks_prime`: `p = 2^64 - 2^32 + 1` is prime, by Lucas' test with the
witness `7`. Since `p - 1 = 2^32 · 3 · 5 · 17 · 257 · 65537`, it suffices that
`7^(p-1) = 1` and `7^((p-1)/q) ≠ 1` modulo `p` for these six primes `q`.

The powers are computed by `powMod`, binary powering by structural recursion
on a fuel of 64 bits, and checked by the kernel (`decide +kernel`, GMP
arithmetic on literals). `powMod_eq` proves it equal to `b ^ e % m`. There is
no `native_decide`.
-/

namespace Refine

open StageB.Params

/-- `b ^ e % m` by binary powering with `f` bits of fuel. -/
def powMod (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | f + 1, b, e =>
    let r := powMod m f (b * b % m) (e / 2)
    if e % 2 = 0 then r else r * b % m

theorem powMod_eq (m : ℕ) : ∀ (f b e : ℕ), e < 2 ^ f → powMod m f b e = b ^ e % m
  | 0, b, e, h => by
    have : e = 0 := by simpa using h
    subst this; simp [powMod]
  | f + 1, b, e, h => by
    have h2 : e / 2 < 2 ^ f := by rw [pow_succ] at h; omega
    have ih := powMod_eq m f (b * b % m) (e / 2) h2
    simp only [powMod, ih]
    rw [← Nat.pow_mod, ← pow_two, ← pow_mul]
    split_ifs with he
    · congr 2; omega
    · rw [Nat.mod_mul_mod, ← pow_succ]
      congr 2; omega

/-- A power in `ZMod m` as a `powMod`. -/
theorem zmod_pow (m b e f : ℕ) (h : e < 2 ^ f) :
    ((b : ZMod m)) ^ e = ((powMod m f b e : ℕ) : ZMod m) := by
  rw [powMod_eq m f b e h, ZMod.natCast_mod, Nat.cast_pow]

theorem goldilocks_sub_one :
    goldilocks - 1 = 2 ^ 32 * (3 * (5 * (17 * (257 * 65537)))) := by
  decide +kernel

/-- **`p = 2^64 - 2^32 + 1` is prime** (Lucas, witness 7). -/
theorem goldilocks_prime : Nat.Prime goldilocks := by
  refine lucas_primality goldilocks ((7 : ℕ) : ZMod goldilocks) ?_ ?_
  · rw [zmod_pow _ _ _ 64 (by decide +kernel)]
    have : powMod goldilocks 64 7 (goldilocks - 1) = 1 := by decide +kernel
    rw [this, Nat.cast_one]
  · intro q hq hdvd
    have key : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 17 ∨ q = 257 ∨ q = 65537 := by
      rw [goldilocks_sub_one] at hdvd
      have e : ∀ r : ℕ, r.Prime → q ∣ r → q = r := fun r hr h =>
        (Nat.prime_dvd_prime_iff_eq hq hr).1 h
      rcases (Nat.Prime.dvd_mul hq).1 hdvd with h | h
      · exact Or.inl (e 2 Nat.prime_two (hq.dvd_of_dvd_pow h))
      rcases (Nat.Prime.dvd_mul hq).1 h with h | h
      · exact Or.inr (Or.inl (e 3 Nat.prime_three h))
      rcases (Nat.Prime.dvd_mul hq).1 h with h | h
      · exact Or.inr (Or.inr (Or.inl (e 5 Nat.prime_five h)))
      rcases (Nat.Prime.dvd_mul hq).1 h with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl (e 17 (by norm_num) h))))
      rcases (Nat.Prime.dvd_mul hq).1 h with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (e 257 (by norm_num) h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (e 65537 (by norm_num) h)))))
    rw [zmod_pow _ _ _ 64 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide +kernel)),
      Ne, ← Nat.cast_one (R := ZMod goldilocks), ZMod.natCast_eq_natCast_iff']
    rcases key with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

instance fact_goldilocks_prime : Fact (Nat.Prime goldilocks) := ⟨goldilocks_prime⟩

end Refine
