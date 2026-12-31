/-! Exact nonnegative rationals, for error probabilities.

A value is a fraction that need not be in lowest terms. Two fractions of one
rational are related by `≈` and need not be equal. Order and equivalence are
comparisons of products of numerals, which the kernel evaluates directly. This
module is constructive. -/
namespace Rvm

/-- `num / den`. -/
structure Q where
  num : Nat
  den : Nat
  den_pos : 0 < den

namespace Q

instance (n : Nat) : OfNat Q n := ⟨⟨n, 1, Nat.one_pos⟩⟩
instance : NatCast Q := ⟨fun n => ⟨n, 1, Nat.one_pos⟩⟩
instance : Add Q :=
  ⟨fun a b => ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩⟩
instance : Mul Q :=
  ⟨fun a b => ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩⟩
instance : Pow Q Nat := ⟨fun a k => ⟨a.num ^ k, a.den ^ k, Nat.pow_pos a.den_pos⟩⟩
instance : LE Q := ⟨fun a b => a.num * b.den ≤ b.num * a.den⟩
instance : LT Q := ⟨fun a b => a.num * b.den < b.num * a.den⟩
/-- Equality of rationals. -/
def eqv (a b : Q) : Prop := a.num * b.den = b.num * a.den
instance : HasEquiv Q := ⟨eqv⟩

instance (a b : Q) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))
instance (a b : Q) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a.num * b.den < b.num * a.den))
instance (a b : Q) : Decidable (a ≈ b) :=
  inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))

/-- `2^(-k)`. -/
def pow2 (k : Nat) : Q := ⟨1, 2 ^ k, Nat.two_pow_pos k⟩

def sum : List Q → Q
  | [] => 0
  | a :: l => a + sum l

/-! ## Order -/

theorem le_iff {a b : Q} : a ≤ b ↔ a.num * b.den ≤ b.num * a.den := Iff.rfl
theorem lt_iff {a b : Q} : a < b ↔ a.num * b.den < b.num * a.den := Iff.rfl
theorem eqv_iff {a b : Q} : a ≈ b ↔ a.num * b.den = b.num * a.den := Iff.rfl

theorem le_refl (a : Q) : a ≤ a := Nat.le_refl _

private theorem swap (a b c : Nat) : a * b * c = a * c * b := Nat.mul_right_comm a b c

theorem le_trans {a b c : Q} (h : a ≤ b) (h' : b ≤ c) : a ≤ c := by
  refine Nat.le_of_mul_le_mul_right (c := b.den) ?_ b.den_pos
  calc a.num * c.den * b.den = a.num * b.den * c.den := swap ..
    _ ≤ b.num * a.den * c.den := Nat.mul_le_mul_right _ h
    _ = b.num * c.den * a.den := swap ..
    _ ≤ c.num * b.den * a.den := Nat.mul_le_mul_right _ h'
    _ = c.num * a.den * b.den := swap ..

theorem not_le {a b : Q} : ¬a ≤ b ↔ b < a := Nat.not_le
theorem le_total (a b : Q) : a ≤ b ∨ b ≤ a := Nat.le_total _ _

theorem lt_of_lt_of_le {a b c : Q} (h : a < b) (h' : b ≤ c) : a < c :=
  not_le.1 fun hc => not_le.2 h (le_trans h' hc)

/-- The order is antisymmetric up to `≈`. -/
theorem eqv_iff_le_le {a b : Q} : a ≈ b ↔ a ≤ b ∧ b ≤ a := Nat.eq_iff_le_and_ge

theorem eqv_refl (a : Q) : a ≈ a := Eq.refl (a.num * a.den)
theorem eqv_symm {a b : Q} (h : a ≈ b) : b ≈ a := Eq.symm (eqv_iff.1 h)
theorem eqv_trans {a b c : Q} (h : a ≈ b) (h' : b ≈ c) : a ≈ c :=
  eqv_iff_le_le.2 ⟨le_trans (eqv_iff_le_le.1 h).1 (eqv_iff_le_le.1 h').1,
    le_trans (eqv_iff_le_le.1 h').2 (eqv_iff_le_le.1 h).2⟩

/-- Equal rationals have the same upper bounds. -/
theorem eqv_le_iff {a b c : Q} (h : a ≈ b) : a ≤ c ↔ b ≤ c :=
  ⟨le_trans (eqv_iff_le_le.1 h).2, le_trans (eqv_iff_le_le.1 h).1⟩
/-- Equal rationals have the same lower bounds. -/
theorem le_eqv_iff {a b c : Q} (h : a ≈ b) : c ≤ a ↔ c ≤ b :=
  ⟨fun hc => le_trans hc (eqv_iff_le_le.1 h).1, fun hc => le_trans hc (eqv_iff_le_le.1 h).2⟩
theorem lt_eqv_iff {a b c : Q} (h : a ≈ b) : c < a ↔ c < b := by
  rw [← not_le, ← not_le, eqv_le_iff h]

/-! ## Arithmetic -/

theorem zero_le (a : Q) : 0 ≤ a := by
  show 0 * a.den ≤ _
  rw [Nat.zero_mul]
  exact Nat.zero_le _

theorem add_comm (a b : Q) : a + b ≈ b + a := by
  show (a.num * b.den + b.num * a.den) * (b.den * a.den) =
    (b.num * a.den + a.num * b.den) * (a.den * b.den)
  rw [Nat.add_comm, Nat.mul_comm b.den]

theorem add_assoc (a b c : Q) : a + b + c ≈ a + (b + c) := by
  show ((a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den)) *
      (a.den * (b.den * c.den)) =
    (a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den) *
      (a.den * b.den * c.den)
  simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc]

theorem zero_add (a : Q) : 0 + a ≈ a := by
  show (0 * a.den + a.num * 1) * a.den = a.num * (1 * a.den)
  rw [Nat.zero_mul, Nat.zero_add, Nat.mul_one, Nat.one_mul]

theorem add_le_add_right {a b : Q} (h : a ≤ b) (c : Q) : a + c ≤ b + c := by
  show (a.num * c.den + c.num * a.den) * (b.den * c.den) ≤
    (b.num * c.den + c.num * b.den) * (a.den * c.den)
  have := Nat.mul_le_mul_right (c.den * c.den) (le_iff.1 h)
  have := Nat.add_le_add_right this (c.num * a.den * (b.den * c.den))
  simpa only [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using this

theorem add_le_add {a b c d : Q} (h : a ≤ b) (h' : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h c) <| (eqv_le_iff (add_comm b c)).2 <|
    (le_eqv_iff (add_comm b d)).2 (add_le_add_right h' b)

theorem add_congr {a b c d : Q} (h : a ≈ b) (h' : c ≈ d) : a + c ≈ b + d :=
  eqv_iff_le_le.2 ⟨add_le_add (eqv_iff_le_le.1 h).1 (eqv_iff_le_le.1 h').1,
    add_le_add (eqv_iff_le_le.1 h).2 (eqv_iff_le_le.1 h').2⟩

theorem mul_comm (a b : Q) : a * b ≈ b * a := by
  show a.num * b.num * (b.den * a.den) = b.num * a.num * (a.den * b.den)
  rw [Nat.mul_comm a.num, Nat.mul_comm b.den]

theorem mul_le_mul_right {a b : Q} (h : a ≤ b) (c : Q) : a * c ≤ b * c := by
  show a.num * c.num * (b.den * c.den) ≤ b.num * c.num * (a.den * c.den)
  have := Nat.mul_le_mul_right (c.num * c.den) (le_iff.1 h)
  simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using this

theorem mul_le_mul_left {a b : Q} (h : a ≤ b) (c : Q) : c * a ≤ c * b :=
  (eqv_le_iff (mul_comm c a)).2 <| (le_eqv_iff (mul_comm c b)).2 (mul_le_mul_right h c)

theorem mul_congr_left {a b : Q} (h : a ≈ b) (c : Q) : c * a ≈ c * b :=
  eqv_iff_le_le.2 ⟨mul_le_mul_left (eqv_iff_le_le.1 h).1 c,
    mul_le_mul_left (eqv_iff_le_le.1 h).2 c⟩

theorem pow_le_pow {a b : Q} (h : a ≤ b) (k : Nat) : a ^ k ≤ b ^ k := by
  show a.num ^ k * b.den ^ k ≤ b.num ^ k * a.den ^ k
  rw [← Nat.mul_pow, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left h k

/-! ## Sums -/

theorem sum_append (l l' : List Q) : sum (l ++ l') ≈ sum l + sum l' := by
  induction l with
  | nil => exact eqv_symm (zero_add _)
  | cons a l ih => exact eqv_trans (add_congr (eqv_refl a) ih) (eqv_symm (add_assoc ..))

theorem sum_perm {l l' : List Q} (h : l.Perm l') : sum l ≈ sum l' := by
  induction h with
  | nil => exact eqv_refl _
  | cons a _ ih => exact add_congr (eqv_refl a) ih
  | swap a b l =>
    exact eqv_trans (eqv_symm (add_assoc ..)) <|
      eqv_trans (add_congr (add_comm b a) (eqv_refl _)) (add_assoc ..)
  | trans _ _ ih ih' => exact eqv_trans ih ih'

theorem sum_flatMap {α : Type} (f : α → List Q) (l : List α) :
    sum (l.flatMap f) ≈ sum (l.map fun a => sum (f a)) := by
  induction l with
  | nil => exact eqv_refl _
  | cons a l ih => exact eqv_trans (sum_append (f a) _) (add_congr (eqv_refl _) ih)

private theorem succ_mul (n : Nat) (a : Q) : ((n + 1 : Nat) : Q) * a ≈ a + (n : Q) * a := by
  show (n + 1) * a.num * (a.den * (1 * a.den)) =
    (a.num * (1 * a.den) + n * a.num * a.den) * (1 * a.den)
  simp only [Nat.mul_one, Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.add_comm]

/-- Values up to `m` have a sum up to `m` times their number. -/
theorem sum_le_mul {l : List Q} {m : Q} (h : ∀ c ∈ l, c ≤ m) : sum l ≤ (l.length : Q) * m := by
  induction l with
  | nil => exact zero_le _
  | cons a l ih =>
    exact (le_eqv_iff (succ_mul l.length m)).2 <|
      add_le_add (h a List.mem_cons_self) (ih fun c hc => h c (List.mem_cons_of_mem _ hc))

/-- Values from `m` on have a sum of at least `m` times their number. -/
theorem mul_le_sum {l : List Q} {m : Q} (h : ∀ c ∈ l, m ≤ c) : (l.length : Q) * m ≤ sum l := by
  induction l with
  | nil =>
    show 0 * m.num * 1 ≤ 0 * (1 * m.den)
    rw [Nat.zero_mul, Nat.zero_mul]
    exact Nat.zero_le _
  | cons a l ih =>
    exact (eqv_le_iff (succ_mul l.length m)).2 <|
      add_le_add (h a List.mem_cons_self) (ih fun c hc => h c (List.mem_cons_of_mem _ hc))

/-- A nonempty list has an element that is extreme for `R`, which is `≤` or `≥` below. -/
private theorem exists_extreme {R : Q → Q → Prop} (refl : ∀ a, R a a)
    (trans : ∀ {a b c}, R a b → R b c → R a c) (total : ∀ a b, R a b ∨ R b a) :
    ∀ l : List Q, 0 < l.length → ∃ m ∈ l, ∀ c ∈ l, R c m
  | [a], _ => ⟨a, List.mem_cons_self, fun _ hc => List.mem_singleton.1 hc ▸ refl a⟩
  | a :: b :: l, _ => by
    obtain ⟨m, hm, max⟩ := exists_extreme refl trans total (b :: l) (Nat.succ_pos _)
    rcases total a m with h | h
    · refine ⟨m, List.mem_cons_of_mem _ hm, fun c hc => ?_⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · exact h
      · exact max c hc
    · refine ⟨a, List.mem_cons_self, fun c hc => ?_⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · exact refl _
      · exact trans (max c hc) h

/-! ## Union bounds over `K` children -/

/-- If `K` equal children fit for every cost in `S`, then any `K` children with
costs in `S` fit, in any combination and order. The bound is linear in the
costs, so the largest of them decides. -/
theorem batch_le {K : Nat} (pos : 0 < K) {tail limit : Q} {S : Q → Prop}
    (equal : ∀ c, S c → 2 * (tail + (K : Q) * c) ≤ limit)
    {costs : List Q} (length : costs.length = K) (mem : ∀ c ∈ costs, S c) :
    2 * (tail + sum costs) ≤ limit := by
  obtain ⟨m, hm, max⟩ := exists_extreme le_refl le_trans le_total costs (length ▸ pos)
  refine le_trans (mul_le_mul_left (add_le_add (le_refl tail) ?_) 2) (equal m (mem m hm))
  exact length ▸ sum_le_mul max

/-- If `K` equal children exceed the limit for every cost in `S`, then so do any
`K` children with costs in `S`. -/
theorem lt_batch {K : Nat} (pos : 0 < K) {tail limit : Q} {S : Q → Prop}
    (equal : ∀ c, S c → limit < 2 * (tail + (K : Q) * c))
    {costs : List Q} (length : costs.length = K) (mem : ∀ c ∈ costs, S c) :
    limit < 2 * (tail + sum costs) := by
  obtain ⟨m, hm, min⟩ := exists_extreme (R := fun a b => b ≤ a) le_refl (fun h h' => le_trans h' h)
    (fun a b => le_total b a) costs (length ▸ pos)
  refine lt_of_lt_of_le (equal m (mem m hm)) (mul_le_mul_left (add_le_add (le_refl tail) ?_) 2)
  exact length ▸ mul_le_sum min

/-! ## Bits -/

/-- `-log₂ a` is `whole + micro / 10^6`, rounded to six decimals. It is at least
`whole + (micro - 1/2) / 10^6` and less than `whole + (micro + 1/2) / 10^6`. The
upper bound `2 * 2^(-2 micro)` is `2^(1 - 2 micro)`, also for `micro = 0`. -/
def RoundsTo (a : Q) (whole micro : Nat) : Prop :=
  pow2 (2 * micro + 1) < (((2 ^ whole : Nat) : Q) * a) ^ 2000000 ∧
    (((2 ^ whole : Nat) : Q) * a) ^ 2000000 ≤ 2 * pow2 (2 * micro)

/-- Values between two others that round to the same bits do so too. -/
theorem RoundsTo.between {a lower upper : Q} {whole micro : Nat} (hl : lower ≤ a) (hu : a ≤ upper)
    (low : pow2 (2 * micro + 1) < (((2 ^ whole : Nat) : Q) * lower) ^ 2000000)
    (high : (((2 ^ whole : Nat) : Q) * upper) ^ 2000000 ≤ 2 * pow2 (2 * micro)) :
    a.RoundsTo whole micro :=
  ⟨lt_of_lt_of_le low (pow_le_pow (mul_le_mul_left hl _) _),
    le_trans (pow_le_pow (mul_le_mul_left hu _) _) high⟩

/-- An integer number of bits has both halves of its interval: `2^(-129)` times
`1 ± 200 / 2^30` is less than half a millionth of a bit away from 129. -/
example : RoundsTo ⟨2 ^ 30 + 200, 2 ^ 159, Nat.two_pow_pos _⟩ 129 0 ∧
    RoundsTo ⟨2 ^ 30 - 200, 2 ^ 159, Nat.two_pow_pos _⟩ 129 0 := by
  unfold RoundsTo
  decide +kernel

end Q

end Rvm
