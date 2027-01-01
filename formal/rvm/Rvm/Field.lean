/-! The Goldilocks field and its cubic extension, as in `core/field/src`.

`Fp` is `Fin P`, so every operation returns the canonical residue. The
certificate `7 ^ (P - 1) = 1` with `7 ^ ((P - 1) / q) ≠ 1` for every prime
`q ∣ P - 1` shows that the powers of seven are all the nonzero residues. That
one fact gives the primality of `P`, Fermat's theorem and the inverse
`x ^ (P - 2)`. The cubic `u³ - u - 1` is irreducible because `u ^ P - u` has an
explicit inverse. Certificates are evaluated by the kernel. -/
namespace Rvm

open Lean.Grind (CommRing Semiring)

/-- `2^64 - 2^32 + 1`. -/
abbrev P : Nat := 0xffffffff00000001

theorem P_eq : P = 2 ^ 64 - 2 ^ 32 + 1 := by decide

/-- The numeral, for linear arithmetic. -/
theorem P_val : P = 18446744069414584321 := rfl

/-! ## Primes -/

/-- At least two, with no proper divisor. -/
def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

private theorem exists_prime_dvd : ∀ n, 2 ≤ n → ∃ q, IsPrime q ∧ q ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro h
    by_cases c : ∃ d, d < n ∧ 2 ≤ d ∧ d ∣ n
    · obtain ⟨d, lt, two, dvd⟩ := c
      obtain ⟨q, hq, hd⟩ := ih d lt two
      exact ⟨q, hq, Nat.dvd_trans hd dvd⟩
    · refine ⟨n, ⟨h, fun d dvd => ?_⟩, Nat.dvd_refl n⟩
      have le := Nat.le_of_dvd (by omega) dvd
      have pos := Nat.pos_of_dvd_of_pos dvd (by omega)
      by_cases e : d = n
      · exact .inr e
      · by_cases one : d = 1
        · exact .inl one
        · exact absurd ⟨d, by omega, by omega, dvd⟩ c

private theorem IsPrime.dvd_mul {q a b : Nat} (hq : IsPrime q) (h : q ∣ a * b) :
    q ∣ a ∨ q ∣ b := by
  rcases hq.2 (Nat.gcd q a) (Nat.gcd_dvd_left q a) with g | g
  · exact .inr (Nat.Coprime.dvd_of_dvd_mul_left g h)
  · exact .inl (g ▸ Nat.gcd_dvd_right q a)

private theorem IsPrime.dvd_pow {q a : Nat} (hq : IsPrime q) :
    ∀ n, q ∣ a ^ n → q ∣ a
  | 0, h => by
    have := Nat.le_of_dvd (by decide) (Nat.pow_zero a ▸ h)
    have := hq.1
    omega
  | n + 1, h => (hq.dvd_mul (Nat.pow_succ a n ▸ h)).elim (hq.dvd_pow n) id

private theorem prime_small {q r : Nat} (hq : IsPrime q) (hr : 0 < r)
    (h : ∀ d < r + 1, d ∣ r → d = 1 ∨ d = r) (dvd : q ∣ r) : q = r := by
  have := hq.1
  rcases h q (Nat.lt_succ_of_le (Nat.le_of_dvd hr dvd)) dvd with e | e <;> omega

private theorem prime_fermat {q : Nat} (hq : IsPrime q) (dvd : q ∣ 65537) : q = 65537 := by
  have table : ∀ d < 257, 65537 % d = 0 → d = 1 := by decide +kernel
  obtain ⟨e, he⟩ := dvd
  have two := hq.1
  by_cases small : q < 257
  · have := table q small (by rw [he]; exact Nat.mul_mod_right q e)
    omega
  · by_cases other : e < 257
    · have := table e other (by rw [he]; exact Nat.mul_mod_left q e)
      subst this
      omega
    · have := Nat.mul_le_mul (Nat.le_of_not_lt small) (Nat.le_of_not_lt other)
      omega

/-- The primes that divide `P - 1`. -/
def factors : List Nat := [2, 3, 5, 17, 257, 65537]

private theorem mem_factors {q : Nat} (hq : IsPrime q) (dvd : q ∣ P - 1) : q ∈ factors := by
  have split : P - 1 = 2 ^ 32 * (3 * (5 * (17 * (257 * 65537)))) := by decide
  rw [split] at dvd
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false]
  rcases hq.dvd_mul dvd with h | h
  · exact .inl (prime_small hq (by decide) (by decide) (hq.dvd_pow 32 h))
  rcases hq.dvd_mul h with h | h
  · exact .inr (.inl (prime_small hq (by decide) (by decide) h))
  rcases hq.dvd_mul h with h | h
  · exact .inr (.inr (.inl (prime_small hq (by decide) (by decide) h)))
  rcases hq.dvd_mul h with h | h
  · exact .inr (.inr (.inr (.inl (prime_small hq (by decide) (by decide) h))))
  rcases hq.dvd_mul h with h | h
  · exact .inr (.inr (.inr (.inr (.inl (prime_small hq (by decide) (by decide +kernel) h)))))
  · exact .inr (.inr (.inr (.inr (.inr (prime_fermat hq h)))))

/-! ## The prime field -/

/-- Canonical residues modulo `P`. -/
def Fp : Type := Fin P

namespace Fp

instance : NeZero P := ⟨by decide⟩

/-! The operations of `Fin P`, written out: the kernel unfolds these instances much faster. -/

instance : Add Fp := ⟨fun x y => ⟨Nat.mod (Nat.add x.1 y.1) P, Nat.mod_lt _ (by decide)⟩⟩
instance : Mul Fp := ⟨fun x y => ⟨Nat.mod (Nat.mul x.1 y.1) P, Nat.mod_lt _ (by decide)⟩⟩
instance : Sub Fp := ⟨fun x y => ⟨Nat.mod (Nat.add (Nat.sub P y.1) x.1) P, Nat.mod_lt _ (by decide)⟩⟩
instance : Neg Fp := ⟨fun x => ⟨Nat.mod (Nat.sub P x.1) P, Nat.mod_lt _ (by decide)⟩⟩

instance : CommRing Fp :=
  { (inferInstanceAs (CommRing (Fin P)) : CommRing Fp) with
    add := Add.add, mul := Mul.mul, sub := Sub.sub, neg := Neg.neg }
instance : Lean.Grind.IsCharP Fp 18446744069414584321 :=
  inferInstanceAs (Lean.Grind.IsCharP (Fin P) P)
instance : DecidableEq Fp := inferInstanceAs (DecidableEq (Fin P))
instance : Inhabited Fp := ⟨0⟩

/-- `Fp::from_u64`, on any natural number. -/
def ofNat (n : Nat) : Fp := Fin.ofNat P n

/-- `Fp::as_u64`. -/
def val (x : Fp) : Nat := Fin.val x

theorem val_lt (x : Fp) : x.val < P := Fin.isLt x
theorem ext {x y : Fp} (h : x.val = y.val) : x = y := Fin.eq_of_val_eq h
theorem val_ofNat (n : Nat) : (ofNat n).val = n % P := rfl
theorem val_ofNat_lt {n : Nat} (h : n < P) : (ofNat n).val = n := Nat.mod_eq_of_lt h
theorem ofNat_val (x : Fp) : ofNat x.val = x := ext (Nat.mod_eq_of_lt x.val_lt)
theorem val_zero : (0 : Fp).val = 0 := rfl
theorem val_one : (1 : Fp).val = 1 := rfl
theorem val_add (x y : Fp) : (x + y).val = (x.val + y.val) % P := rfl
theorem val_mul (x y : Fp) : (x * y).val = x.val * y.val % P := rfl
theorem val_neg (x : Fp) : (-x).val = (P - x.val) % P := rfl
theorem val_sub (x y : Fp) : (x - y).val = (P - y.val + x.val) % P := rfl

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := ext (Nat.add_mod ..)
theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n := ext (Nat.mul_mod ..)
theorem ofNat_zero : ofNat 0 = 0 := rfl
theorem ofNat_one : ofNat 1 = 1 := rfl
theorem ofNat_lit (n : Nat) : ofNat n = OfNat.ofNat n := rfl

theorem ofNat_inj {m n : Nat} (hm : m < P) (hn : n < P) (h : ofNat m = ofNat n) : m = n := by
  have := congrArg val h
  rwa [val_ofNat_lt hm, val_ofNat_lt hn] at this

theorem ofNat_eq_zero {n : Nat} (h : n < P) : ofNat n = 0 ↔ n = 0 :=
  ⟨fun e => ofNat_inj h (by decide) e, fun e => e ▸ rfl⟩

theorem zero_ne_one : (0 : Fp) ≠ 1 := by decide

private theorem pow_mul (x : Fp) (m : Nat) : ∀ n, x ^ (m * n) = (x ^ m) ^ n
  | 0 => by rw [Nat.mul_zero, Semiring.pow_zero, Semiring.pow_zero]
  | n + 1 => by rw [Nat.mul_succ, Semiring.pow_add, pow_mul x m n, Semiring.pow_succ]

/-- `x ^ e` by squaring over at most `k` bits of `e`, as `Fp::pow`. -/
def powFast : Nat → Fp → Nat → Fp
  | 0, _, _ => 1
  | k + 1, x, e =>
    if e % 2 = 1 then powFast k (x * x) (e / 2) * x else powFast k (x * x) (e / 2)

theorem powFast_eq : ∀ k (x : Fp) e, e < 2 ^ k → powFast k x e = x ^ e
  | 0, x, e, h => by
    have : e = 0 := by simpa using h
    rw [this, Semiring.pow_zero]
    rfl
  | k + 1, x, e, h => by
    have ih := powFast_eq k (x * x) (e / 2) (by rw [Nat.pow_succ] at h; omega)
    have sq : (x * x) ^ (e / 2) = x ^ (2 * (e / 2)) := by
      rw [pow_mul, Semiring.pow_two]
    unfold powFast
    split
    · rw [ih, sq, ← Semiring.pow_succ, show 2 * (e / 2) + 1 = e by omega]
    · rw [ih, sq, show 2 * (e / 2) = e by omega]

/-- `Fp::inv`, with zero for the missing inverse of zero. -/
def inv (x : Fp) : Fp := powFast 64 x (P - 2)

theorem inv_eq_pow (x : Fp) : x.inv = x ^ (P - 2) := powFast_eq 64 x _ (by decide)

/-! ### The powers of seven -/

private theorem root_order : (7 : Fp) ^ (P - 1) = 1 := by
  rw [← powFast_eq 64 _ _ (by decide)]
  decide +kernel

private theorem root_primitive : ∀ q ∈ factors, (7 : Fp) ^ ((P - 1) / q) ≠ 1 := by
  have table : ∀ q ∈ factors, powFast 64 7 ((P - 1) / q) ≠ 1 := by decide +kernel
  intro q hq
  rw [← powFast_eq 64 _ _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide))]
  exact table q hq

private theorem pow_gcd (x : Fp) (m n : Nat) (hm : x ^ m = 1) (hn : x ^ n = 1) :
    x ^ Nat.gcd m n = 1 := by
  induction m, n using Nat.gcd.induction with
  | H0 n => rwa [Nat.gcd_zero_left]
  | H1 m n _ ih =>
    rw [Nat.gcd_rec]
    refine ih ?_ hm
    have e := Nat.div_add_mod n m
    rw [← e, Semiring.pow_add, pow_mul, hm, Semiring.one_pow, Semiring.one_mul] at hn
    exact hn

private theorem root_ne_one {m : Nat} (pos : 0 < m) (lt : m < P - 1) : (7 : Fp) ^ m ≠ 1 := by
  intro h
  have g := pow_gcd 7 m (P - 1) h root_order
  have le := Nat.gcd_le_left (P - 1) pos
  obtain ⟨c, hc⟩ := Nat.gcd_dvd_right m (P - 1)
  have two : 2 ≤ c := by
    match c with
    | 0 => rw [Nat.mul_zero] at hc; exact absurd hc (by decide)
    | 1 => rw [Nat.mul_one] at hc; omega
    | c + 2 => omega
  obtain ⟨q, hq, e, he⟩ := exists_prime_dvd c two
  have mem := mem_factors hq ⟨Nat.gcd m (P - 1) * e, by
    rw [Nat.mul_left_comm, ← he]
    exact hc⟩
  refine root_primitive q mem ?_
  have : (P - 1) / q = Nat.gcd m (P - 1) * e := by
    refine Nat.div_eq_of_eq_mul_right (Nat.lt_of_lt_of_le (by decide) hq.1) ?_
    rw [Nat.mul_left_comm, ← he]
    exact hc
  rw [this, pow_mul, g, Semiring.one_pow]

/-- An injection of an initial segment into itself is onto. -/
private theorem onto_of_injective : ∀ n (f : Nat → Nat), (∀ i < n, f i < n) →
    (∀ i < n, ∀ j < n, f i = f j → i = j) → ∀ y < n, ∃ i < n, f i = y
  | 0, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, f, lt, inj, y, hy => by
    let g i := if f i = n then f n else f i
    have hg : ∀ i < n, g i < n := by
      intro i hi
      have := lt i (by omega)
      have := lt n (by omega)
      have ne := inj i (by omega) n (by omega)
      show (if f i = n then f n else f i) < n
      split <;> omega
    have hi : ∀ i < n, ∀ j < n, g i = g j → i = j := by
      intro i hi j hj e
      have a := inj i (by omega) n (by omega)
      have b := inj j (by omega) n (by omega)
      have c := inj i (by omega) j (by omega)
      change (if f i = n then f n else f i) = (if f j = n then f n else f j) at e
      split at e <;> split at e <;> omega
    by_cases last : f n = y
    · exact ⟨n, by omega, last⟩
    by_cases top : y = n
    · have := lt n (by omega)
      obtain ⟨i, hi', e⟩ := onto_of_injective n g hg hi (f n) (by omega)
      have := inj i (by omega) n (by omega)
      change (if f i = n then f n else f i) = f n at e
      split at e
      · exact ⟨i, by omega, by omega⟩
      · omega
    · obtain ⟨i, hi', e⟩ := onto_of_injective n g hg hi y (by omega)
      change (if f i = n then f n else f i) = y at e
      split at e
      · omega
      · exact ⟨i, by omega, e⟩

private theorem root_pow_ne_zero {i : Nat} (h : i < P - 1) : (7 : Fp) ^ i ≠ 0 := by
  intro e
  have := root_order
  rw [show P - 1 = i + (P - 1 - i) by omega, Semiring.pow_add, e, Semiring.zero_mul] at this
  exact zero_ne_one this

private theorem root_pow_injective {i j : Nat} (hi : i < P - 1) (hj : j < P - 1) (lt : i < j) :
    (7 : Fp) ^ i ≠ 7 ^ j := by
  intro e
  have h := congrArg ((7 : Fp) ^ (P - 1 - i) * ·) e
  simp only [← Semiring.pow_add] at h
  rw [show P - 1 - i + i = P - 1 by omega, root_order,
    show P - 1 - i + j = P - 1 + (j - i) by omega, Semiring.pow_add, root_order,
    Semiring.one_mul] at h
  exact root_ne_one (by omega) (by omega) h.symm

/-- Every nonzero residue is a power of seven. -/
theorem primitive_root (x : Fp) (h : x ≠ 0) : ∃ i, i < P - 1 ∧ (7 : Fp) ^ i = x := by
  have pos {y : Fp} (hy : y ≠ 0) : y.val ≠ 0 := fun e => hy (ext e)
  have onto := onto_of_injective (P - 1) (fun i => ((7 : Fp) ^ i).val - 1)
    (fun i hi => by
      have := pos (root_pow_ne_zero hi)
      have := ((7 : Fp) ^ i).val_lt
      show ((7 : Fp) ^ i).val - 1 < P - 1
      omega)
    (fun i hi j hj e => by
      have a := pos (root_pow_ne_zero hi)
      have b := pos (root_pow_ne_zero hj)
      have e : (7 : Fp) ^ i = 7 ^ j := ext (by
        change ((7 : Fp) ^ i).val - 1 = ((7 : Fp) ^ j).val - 1 at e
        omega)
      rcases Nat.lt_trichotomy i j with lt | eq | lt
      · exact absurd e (root_pow_injective hi hj lt)
      · exact eq
      · exact absurd e.symm (root_pow_injective hj hi lt))
  have := pos h
  have := x.val_lt
  obtain ⟨i, hi, e⟩ := onto (x.val - 1) (by omega)
  have := pos (root_pow_ne_zero hi)
  exact ⟨i, hi, ext (by
    change ((7 : Fp) ^ i).val - 1 = x.val - 1 at e
    omega)⟩

/-- Fermat's theorem. -/
theorem pow_order (x : Fp) (h : x ≠ 0) : x ^ (P - 1) = 1 := by
  obtain ⟨i, _, rfl⟩ := primitive_root x h
  rw [← pow_mul, Nat.mul_comm, pow_mul, root_order, Semiring.one_pow]

theorem pow_card (x : Fp) : x ^ P = x := by
  rw [show P = P - 1 + 1 by decide, Semiring.pow_succ]
  by_cases h : x = 0
  · rw [h, Semiring.mul_zero]
  · rw [pow_order x h, Semiring.one_mul]

theorem mul_inv_cancel {x : Fp} (h : x ≠ 0) : x * x.inv = 1 := by
  rw [inv_eq_pow, Lean.Grind.CommSemiring.mul_comm, ← Semiring.pow_succ]
  exact pow_order x h

theorem inv_mul_cancel {x : Fp} (h : x ≠ 0) : x.inv * x = 1 := by
  rw [Lean.Grind.CommSemiring.mul_comm, mul_inv_cancel h]

theorem inv_zero : (0 : Fp).inv = 0 := by decide +kernel

theorem mul_eq_zero_iff {x y : Fp} : x * y = 0 ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro h
    by_cases hx : x = 0
    · exact .inl hx
    · have := congrArg (x.inv * ·) h
      simp only [← Semiring.mul_assoc, inv_mul_cancel hx, Semiring.one_mul,
        Semiring.mul_zero] at this
      exact .inr this
  · rintro (h | h)
    · rw [h, Semiring.zero_mul]
    · rw [h, Semiring.mul_zero]

end Fp

/-- The modulus is prime. -/
theorem P_prime : IsPrime P := by
  refine ⟨by decide, fun d ⟨e, h⟩ => ?_⟩
  have zero : Fp.ofNat d * Fp.ofNat e = 0 := by
    rw [← Fp.ofNat_mul, ← h]
    decide
  have pd : d ≤ P := Nat.le_of_dvd (by decide) ⟨e, h⟩
  have pe : e ≤ P := Nat.le_of_dvd (by decide) ⟨d, by rw [Nat.mul_comm]; exact h⟩
  by_cases top : d = P
  · exact .inr top
  by_cases one : e = P
  · refine .inl ?_
    rw [one] at h
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < P) (by omega)
  rcases Fp.mul_eq_zero_iff.1 zero with z | z
  · have := (Fp.ofNat_eq_zero (by omega)).1 z
    rw [this, Nat.zero_mul] at h
    exact absurd h (by decide)
  · have := (Fp.ofNat_eq_zero (by omega)).1 z
    rw [this, Nat.mul_zero] at h
    exact absurd h (by decide)

/-- The field structure that a total inverse adds to a commutative ring. -/
@[reducible] def fieldOf {F : Type} [CommRing F] [DecidableEq F] (inv : F → F)
    (zero_ne_one : (0 : F) ≠ 1) (inv_zero : inv 0 = 0)
    (cancel : ∀ {x : F}, x ≠ 0 → x * inv x = 1) : Lean.Grind.Field F :=
  have unique {x y : F} (h : x * y = 1) : inv x = y := by
    have nz : x ≠ 0 := fun e => zero_ne_one (by rw [← h, e, Semiring.zero_mul])
    calc
      inv x = x * y * inv x := by rw [h, Semiring.one_mul]
      _ = x * inv x * y := by
        rw [Semiring.mul_assoc, Lean.Grind.CommSemiring.mul_comm y, Semiring.mul_assoc]
      _ = y := by rw [cancel nz, Semiring.one_mul]
  have twice (x : F) : inv (inv x) = x := by
    by_cases h : x = 0
    · rw [h, inv_zero, inv_zero]
    · exact unique (by rw [Lean.Grind.CommSemiring.mul_comm, cancel h])
  have one : inv 1 = 1 := unique (Semiring.mul_one 1)
  { inv
    div := fun x y => x * inv y
    zpow := ⟨fun x n => match n with
      | .ofNat n => x ^ n
      | .negSucc n => inv (x ^ (n + 1))⟩
    div_eq_mul_inv := fun _ _ => rfl
    zero_ne_one
    inv_zero
    mul_inv_cancel := cancel
    zpow_zero := fun x => Semiring.pow_zero x
    zpow_succ := fun x n => Semiring.pow_succ x n
    zpow_neg := fun x n => match n with
      | .ofNat 0 => ((Semiring.pow_zero x).trans one.symm).trans
          (congrArg inv (Semiring.pow_zero x).symm)
      | .ofNat (_ + 1) => rfl
      | .negSucc n => (twice (x ^ (n + 1))).symm }

instance : Lean.Grind.Field Fp :=
  fieldOf Fp.inv Fp.zero_ne_one Fp.inv_zero Fp.mul_inv_cancel

theorem Fp.inv_def (x : Fp) : x⁻¹ = x.inv := rfl

/-! ## The cubic extension -/

/-- `c0 + c1 u + c2 u²` modulo `u³ - u - 1`. -/
@[ext] structure Ef where
  c0 : Fp
  c1 : Fp
  c2 : Fp
deriving DecidableEq

namespace Ef

/-- `Ef::from_base`. -/
def ofBase (x : Fp) : Ef := ⟨x, 0, 0⟩

/-- The element lies in the base field. -/
def isBase (x : Ef) : Prop := x.c1 = 0 ∧ x.c2 = 0

instance (x : Ef) : Decidable x.isBase := inferInstanceAs (Decidable (_ ∧ _))

/-- The adjoined root `u`. -/
def U : Ef := ⟨0, 1, 0⟩
/-- Its square. -/
def U2 : Ef := ⟨0, 0, 1⟩

/-- `Mul for Ef`, with `u³ = u + 1` and `u⁴ = u² + u`. -/
def mul (x y : Ef) : Ef :=
  let cubic := x.c1 * y.c2 + x.c2 * y.c1
  let quartic := x.c2 * y.c2
  ⟨x.c0 * y.c0 + cubic, x.c0 * y.c1 + x.c1 * y.c0 + cubic + quartic,
    x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 + quartic⟩

instance : Add Ef := ⟨fun x y => ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩⟩
instance : Sub Ef := ⟨fun x y => ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2⟩⟩
instance : Neg Ef := ⟨fun x => ⟨-x.c0, -x.c1, -x.c2⟩⟩
instance : Mul Ef := ⟨mul⟩
instance (n : Nat) : OfNat Ef n := ⟨ofBase (OfNat.ofNat n)⟩
instance : NatCast Ef := ⟨fun n => ofBase (Fp.ofNat n)⟩
instance : IntCast Ef := ⟨fun n => match n with
  | .ofNat n => ofBase (Fp.ofNat n)
  | .negSucc n => -ofBase (Fp.ofNat (n + 1))⟩
instance : HPow Ef Nat Ef := ⟨fun x n => Nat.rec 1 (fun _ y => y * x) n⟩
instance : Inhabited Ef := ⟨0⟩

theorem add_def (x y : Ef) : x + y = ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩ := rfl
theorem sub_def (x y : Ef) : x - y = ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2⟩ := rfl
theorem neg_def (x : Ef) : -x = ⟨-x.c0, -x.c1, -x.c2⟩ := rfl
theorem mul_def (x y : Ef) : x * y =
    ⟨x.c0 * y.c0 + (x.c1 * y.c2 + x.c2 * y.c1),
      x.c0 * y.c1 + x.c1 * y.c0 + (x.c1 * y.c2 + x.c2 * y.c1) + x.c2 * y.c2,
      x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 + x.c2 * y.c2⟩ := rfl
theorem zero_def : (0 : Ef) = ⟨0, 0, 0⟩ := rfl
theorem one_def : (1 : Ef) = ⟨1, 0, 0⟩ := rfl
theorem natCast_def (n : Nat) : (n : Ef) = ofBase (Fp.ofNat n) := rfl
theorem ofNat_def (n : Nat) : (OfNat.ofNat n : Ef) = ofBase (OfNat.ofNat n) := rfl

private theorem neg_neg (x : Ef) : - -x = x := by
  ext <;> simp only [neg_def] <;> grobner

private theorem intCast_neg (n : Int) : ((-n : Int) : Ef) = -(n : Ef) := by
  match n with
  | .ofNat 0 =>
    show ofBase (Fp.ofNat 0) = -ofBase (Fp.ofNat 0)
    decide
  | .ofNat (_ + 1) => rfl
  | .negSucc _ => exact (neg_neg _).symm

private theorem neg_mul (x y : Ef) : -x * y = -(x * y) := by
  ext <;> simp only [neg_def, mul_def] <;> grobner

instance : CommRing Ef where
  nsmul := ⟨fun n x => (n : Ef) * x⟩
  zsmul := ⟨fun n x => (n : Ef) * x⟩
  add_zero x := by ext <;> simp only [add_def, zero_def] <;> grobner
  add_comm x y := by ext <;> simp only [add_def] <;> grobner
  add_assoc x y z := by ext <;> simp only [add_def] <;> grobner
  mul_assoc x y z := by ext <;> simp only [mul_def] <;> grobner
  mul_comm x y := by ext <;> simp only [mul_def] <;> grobner
  mul_one x := by ext <;> simp only [mul_def, one_def] <;> grobner
  one_mul x := by ext <;> simp only [mul_def, one_def] <;> grobner
  left_distrib x y z := by ext <;> simp only [mul_def, add_def] <;> grobner
  right_distrib x y z := by ext <;> simp only [mul_def, add_def] <;> grobner
  zero_mul x := by ext <;> simp only [mul_def, zero_def] <;> grobner
  mul_zero x := by ext <;> simp only [mul_def, zero_def] <;> grobner
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by
    ext
    · exact Semiring.ofNat_succ n
    · exact (Semiring.add_zero 0).symm
    · exact (Semiring.add_zero 0).symm
  ofNat_eq_natCast _ := rfl
  neg_add_cancel x := by ext <;> simp only [add_def, neg_def, zero_def] <;> grobner
  sub_eq_add_neg x y := by ext <;> simp only [add_def, neg_def, sub_def] <;> grobner
  neg_zsmul n x := by
    show ((-n : Int) : Ef) * x = -((n : Ef) * x)
    rw [intCast_neg, neg_mul]
  zsmul_natCast_eq_nsmul _ _ := rfl
  intCast_ofNat _ := rfl
  intCast_neg := intCast_neg

theorem ofBase_inj {x y : Fp} : ofBase x = ofBase y ↔ x = y :=
  ⟨fun h => (Ef.mk.inj h).1, fun h => h ▸ rfl⟩

theorem ofBase_isBase (x : Fp) : (ofBase x).isBase := ⟨rfl, rfl⟩

theorem isBase_iff {x : Ef} : x.isBase ↔ x = ofBase x.c0 :=
  ⟨fun h => Ef.ext rfl h.1 h.2, fun h => h ▸ ofBase_isBase _⟩

instance : Lean.Grind.IsCharP Ef 18446744069414584321 where
  ofNat_ext_iff {_ _} := ofBase_inj.trans (Lean.Grind.IsCharP.ofNat_ext_iff (α := Fp) _)

theorem ofBase_zero : ofBase 0 = 0 := rfl
theorem ofBase_one : ofBase 1 = 1 := rfl
theorem ofBase_ofNat (n : Nat) : ofBase (OfNat.ofNat n) = OfNat.ofNat n := rfl
theorem ofBase_add (x y : Fp) : ofBase (x + y) = ofBase x + ofBase y := by
  ext <;> simp only [ofBase, add_def, Semiring.add_zero]
theorem ofBase_sub (x y : Fp) : ofBase (x - y) = ofBase x - ofBase y := by
  ext <;> simp only [ofBase, sub_def] <;> grobner
theorem ofBase_neg (x : Fp) : ofBase (-x) = -ofBase x := by
  ext <;> simp only [ofBase, neg_def] <;> grobner
theorem ofBase_mul (x y : Fp) : ofBase (x * y) = ofBase x * ofBase y := by
  ext <;> simp only [ofBase, mul_def, Semiring.mul_zero, Semiring.zero_mul, Semiring.add_zero]

theorem zero_ne_one : (0 : Ef) ≠ 1 := by decide

/-- The defining relation. -/
theorem U_cubed : U * U * U = U + 1 := by decide
theorem U_mul_U : U * U = U2 := by decide

/-! ### Irreducibility of `u³ - u - 1` -/

/-- `x ^ e` by squaring over at most `k` bits of `e`. -/
private def powFast : Nat → Ef → Nat → Ef
  | 0, _, _ => 1
  | k + 1, x, e =>
    if e % 2 = 1 then powFast k (x * x) (e / 2) * x else powFast k (x * x) (e / 2)

/-- Evaluation at a base element. It is multiplicative at a root of the cubic. -/
private def eval (r : Fp) (x : Ef) : Fp := x.c0 + x.c1 * r + x.c2 * (r * r)

private theorem eval_mul {r : Fp} (h : r * r * r = r + 1) (x y : Ef) :
    eval r (x * y) = eval r x * eval r y := by
  simp only [eval, mul_def]
  grobner

private theorem eval_powFast {r : Fp} (h : r * r * r = r + 1) :
    ∀ k (x : Ef) e, eval r (powFast k x e) = Fp.powFast k (eval r x) e
  | 0, x, e => by
    show (1 : Fp) + 0 * r + 0 * (r * r) = 1
    grobner
  | k + 1, x, e => by
    unfold powFast Fp.powFast
    split <;> simp only [eval_mul h, eval_powFast h k]

/-- `u ^ P`, evaluated by the kernel. -/
private theorem frobenius : powFast 64 U P = ⟨Fp.ofNat 10615703402128488253,
    Fp.ofNat 10050274602728160328, Fp.ofNat 11746561000929144102⟩ := by
  decide +kernel

/-- The inverse of `u ^ P - u`. -/
private theorem frobenius_moves : (powFast 64 U P - U) * ⟨Fp.ofNat 991315191999139912,
    Fp.ofNat 15238614666038134874, Fp.ofNat 11086490780951302402⟩ = 1 := by
  rw [frobenius]
  decide +kernel

/-- `u³ - u - 1` has no root in the base field, and so no factor. A root would
be fixed by Fermat's theorem, but `u ^ P - u` is a unit. -/
theorem no_root (r : Fp) : r * r * r ≠ r + 1 := by
  intro h
  have e := congrArg (eval r) frobenius_moves
  rw [eval_mul h] at e
  have root : eval r U = r := by
    show (0 : Fp) + 1 * r + 0 * (r * r) = r
    grobner
  have fixed : eval r (powFast 64 U P) = r := by
    rw [eval_powFast h, root, Fp.powFast_eq 64 r P (by decide), Fp.pow_card]
  have sub : eval r (powFast 64 U P - U) = 0 := by
    have : eval r (powFast 64 U P - U) = eval r (powFast 64 U P) - eval r U := by
      simp only [eval, sub_def]
      grobner
    rw [this, fixed, root]
    grobner
  rw [sub, Semiring.zero_mul] at e
  exact Fp.zero_ne_one (e.trans (by
    show (1 : Fp) + 0 * r + 0 * (r * r) = 1
    grobner))

/-- No quadratic factor either, in the coefficients of a multiple of `x`. -/
private theorem no_factor {a b c : Fp} (h1 : a * b = c * c) (h2 : b * b = c * (a + c)) :
    c = 0 := by
  by_cases h : c = 0
  · exact h
  · have hi := Fp.mul_inv_cancel h
    refine absurd ?_ (no_root (b * c.inv))
    grobner

/-! ### The field structure -/

/-- The adjugate of multiplication by `x`, as in `Ef::inv`. -/
def adjugate (x : Ef) : Ef :=
  let d := x.c0 + x.c2
  ⟨d * d - x.c1 * (x.c1 + x.c2), x.c2 * (x.c1 + x.c2) - x.c1 * d, x.c1 * x.c1 - x.c2 * d⟩

/-- The norm, as in `Ef::inv`. -/
def norm (x : Ef) : Fp :=
  x.c0 * x.adjugate.c0 + x.c2 * x.adjugate.c1 + x.c1 * x.adjugate.c2

/-- The norm written out. -/
theorem norm_eq (a b c : Fp) : norm ⟨a, b, c⟩ =
    a * a * a + b * b * b + c * c * c + 2 * a * a * c + a * c * c
      - a * b * b - b * c * c - 3 * a * b * c := by
  simp only [norm, adjugate]
  grobner

theorem mul_adjugate (x : Ef) : x * x.adjugate = ofBase x.norm := by
  ext <;> simp only [mul_def, norm, adjugate, ofBase] <;> grobner

private theorem linear_mul_ne_zero {a b : Fp} {y : Ef} (h : (⟨a, b, 0⟩ : Ef) * y = 0)
    (hx : ¬(a = 0 ∧ b = 0)) : y = 0 := by
  have ⟨e0, e1, e2⟩ := Ef.mk.inj h
  simp only at e0 e1 e2
  by_cases hb : b = 0
  · have ha : a ≠ 0 := fun e => hx ⟨e, hb⟩
    have hi := Fp.mul_inv_cancel ha
    subst hb
    ext <;> simp only [zero_def] <;> grobner
  · have hi := Fp.mul_inv_cancel hb
    have root := no_root (-(a * b.inv))
    have key : y.c2 * (-(a * b.inv) * -(a * b.inv) * -(a * b.inv) - (-(a * b.inv) + 1)) = 0 := by
      grobner
    have h2 : y.c2 = 0 := (Fp.mul_eq_zero_iff.1 key).resolve_right fun e => root (by grobner)
    have h1 : y.c1 = 0 := by grobner
    have h0 : y.c0 = 0 := by grobner
    exact Ef.ext h0 h1 h2

/-- The extension has no zero divisors. -/
theorem mul_eq_zero {x y : Ef} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  by_cases hc : x.c2 = 0
  · by_cases hx : x.c0 = 0 ∧ x.c1 = 0
    · exact .inl (Ef.ext hx.1 hx.2 hc)
    · refine .inr (linear_mul_ne_zero (a := x.c0) (b := x.c1) ?_ hx)
      rw [← h]
      exact congrArg (· * y) (Ef.ext rfl rfl hc.symm)
  · -- A combination of `x` and `u x` has degree at most one.
    refine .inr (linear_mul_ne_zero (a := x.c2 * x.c2 - x.c0 * x.c1)
      (b := x.c2 * (x.c0 + x.c2) - x.c1 * x.c1) ?_ fun ⟨h1, h2⟩ => hc ?_)
    · have ⟨e0, e1, e2⟩ := Ef.mk.inj h
      ext <;> simp only [mul_def, zero_def] at * <;> grobner
    · exact no_factor (a := x.c0) (b := x.c1) (by grobner) (by grobner)

theorem mul_eq_zero_iff {x y : Ef} : x * y = 0 ↔ x = 0 ∨ y = 0 :=
  ⟨mul_eq_zero, fun h => h.elim (fun e => e ▸ Semiring.zero_mul y) fun e => e ▸ Semiring.mul_zero x⟩

theorem norm_eq_zero {x : Ef} (h : x.norm = 0) : x = 0 := by
  have z := mul_adjugate x
  rw [h] at z
  refine (mul_eq_zero z).elim id fun adj => ?_
  have ⟨e0, e1, e2⟩ := Ef.mk.inj adj
  have h2 : x.c2 = 0 := no_factor (a := x.c0) (b := x.c1) (by grobner) (by grobner)
  have h1 : x.c1 = 0 := by
    have : x.c1 * x.c1 = 0 := by grobner
    exact (Fp.mul_eq_zero_iff.1 this).elim id id
  have h0 : x.c0 = 0 := by
    have : x.c0 * x.c0 = 0 := by grobner
    exact (Fp.mul_eq_zero_iff.1 this).elim id id
  exact Ef.ext h0 h1 h2

/-- `Ef::inv`, with zero for the missing inverse of zero. -/
def inv (x : Ef) : Ef := x.adjugate * ofBase x.norm.inv

theorem mul_inv_cancel {x : Ef} (h : x ≠ 0) : x * x.inv = 1 := by
  have : x.norm ≠ 0 := fun e => h (norm_eq_zero e)
  rw [inv, ← Semiring.mul_assoc, mul_adjugate, ← ofBase_mul, Fp.mul_inv_cancel this, ofBase_one]

theorem inv_mul_cancel {x : Ef} (h : x ≠ 0) : x.inv * x = 1 := by
  rw [Lean.Grind.CommSemiring.mul_comm, mul_inv_cancel h]

theorem inv_zero : (0 : Ef).inv = 0 := by decide +kernel

instance : Lean.Grind.Field Ef := fieldOf inv zero_ne_one inv_zero mul_inv_cancel

theorem inv_def (x : Ef) : x⁻¹ = x.inv := rfl

/-- An element is a unit exactly if it is not zero. -/
theorem exists_inverse_iff {x : Ef} : (∃ y, x * y = 1) ↔ x ≠ 0 :=
  ⟨fun ⟨y, h⟩ e => zero_ne_one (by rw [← h, e, Semiring.zero_mul]),
    fun h => ⟨x.inv, mul_inv_cancel h⟩⟩

/-! ### Packed cells and digits -/

theorem pack_eq (a b c : Fp) : ofBase a + U * ofBase b + U2 * ofBase c = ⟨a, b, c⟩ := by
  ext <;> simp only [add_def, mul_def, ofBase, U, U2] <;> grobner

/-- A packed cell determines its three base lanes. -/
theorem ef_basis_injective {a b c a' b' c' : Fp} :
    ofBase a + U * ofBase b + U2 * ofBase c = ofBase a' + U * ofBase b' + U2 * ofBase c' ↔
      a = a' ∧ b = b' ∧ c = c' := by
  rw [pack_eq, pack_eq]
  exact ⟨fun h => Ef.mk.inj h, fun ⟨h0, h1, h2⟩ => by rw [h0, h1, h2]⟩

/-- The digit constraint has exactly the four base digits as its roots. -/
theorem quartic_roots_0123 {d : Ef} : d * (d - 3) * (d * (d - 3) + 2) = 0 ↔
    d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by
  constructor
  · intro h
    have split : d * (d - 3) * ((d - 1) * (d - 2)) = 0 := by rw [← h]; grobner
    rcases mul_eq_zero split with h | h <;> rcases mul_eq_zero h with h | h
    · exact .inl h
    · exact .inr (.inr (.inr (by grobner)))
    · exact .inr (.inl (by grobner))
    · exact .inr (.inr (.inl (by grobner)))
  · rintro (h | h | h | h) <;> subst h <;> decide

end Ef

end Rvm
