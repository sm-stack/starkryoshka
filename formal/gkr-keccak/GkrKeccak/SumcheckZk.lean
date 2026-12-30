import GkrKeccak.Char2Field

namespace GkrKeccak.ZK
open BinarySpace Char2Field

abbrev Triple (F : Type) := F × F × F
abbrev Tape (F : Type) (n : Nat) := F × (Fin n → Triple F)

variable {F : Type} [Char2Field F] {n : Nat}

/-- The constant, quadratic and cubic innovations. Set the last coordinate to
zero for a quadratic. The incoming claim determines the linear coefficient. -/
def step (prev : F) (u : Triple F) (x : F) :=
  u.1 + x * prev + u.2.1 * (x*x + x) + u.2.2 * (x*x*x + x)

theorem innovation_boolean_sum_zero (prev : F) (u : Triple F) :
    (∀ x : F, x = 0 ∨ x = 1 → x*x + x = 0 ∧ x*x*x + x = 0) ∧
    step prev u 0 + step prev u 1 = prev := by
  constructor
  · rintro _ (rfl | rfl) <;> simp
  · simp [step, ← add_assoc]

def tail {A : Type} (f : Fin (n+1) → A) : Fin n → A := fun i => f i.succ

def evalMask : {n : Nat} → F → (Fin n → Triple F) → (Fin n → F) → F
  | 0, sum, _, _ => sum
  | _+1, sum, u, r => evalMask (step sum (u 0) (r 0)) (tail u) (tail r)

/-- Fix the first k coordinates and branch independently over 0,1 thereafter. -/
def suffixSum : {n : Nat} → Nat → (Fin n → F) → ((Fin n → F) → F) → F
  | 0, _, r, f => f r
  | n+1, k, r, f =>
    let branch := fun x => suffixSum (n := n) (k-1) (tail r) (fun v => f (Fin.cases x v))
    if k = 0 then branch 0 + branch 1 else branch (r 0)

theorem all_partial_sums_match (k : Nat) (hk : k ≤ n) (sum : F)
    (u : Fin n → Triple F) (r : Fin n → F) :
    suffixSum k r (evalMask sum u) =
      evalMask (n := k) sum (fun i => u (i.castLE hk)) (fun i => r (i.castLE hk)) := by
  induction n generalizing k sum with
  | zero => have : k = 0 := Nat.eq_zero_of_le_zero hk; subst k; rfl
  | succ n ih =>
    cases k with
    | zero =>
      change suffixSum 0 (tail r) (evalMask (step sum (u 0) 0) (tail u)) +
        suffixSum 0 (tail r) (evalMask (step sum (u 0) 1) (tail u)) = sum
      rw [ih 0 (Nat.zero_le _), ih 0 (Nat.zero_le _)]
      exact (innovation_boolean_sum_zero sum (u 0)).2
    | succ k =>
      exact ih k (Nat.le_of_succ_le_succ hk) (step sum (u 0) (r 0)) (tail u) (tail r)

def mix (ρ a m : F) := a + ρ * m

def mixTriple (ρ : F) (a m : Triple F) : Triple F :=
  (mix ρ a.1 m.1, mix ρ a.2.1 m.2.1, mix ρ a.2.2 m.2.2)

def shiftTriple (ρ : F) (a b : Triple F) : Triple F :=
  ((a.1+b.1)*ρ⁻¹, (a.2.1+b.2.1)*ρ⁻¹, (a.2.2+b.2.2)*ρ⁻¹)

theorem quadratic_shift (ρ : F) (a b m : Triple F)
    (ha : a.2.2 = 0) (hb : b.2.2 = 0) (hm : m.2.2 = 0) :
    (m + shiftTriple ρ a b).2.2 = 0 ∧ (mixTriple ρ a m).2.2 = 0 := by
  change m.2.2 + (a.2.2+b.2.2)*ρ⁻¹ = 0 ∧ mix ρ a.2.2 m.2.2 = 0
  simp [mix, ha, hb, hm]

private theorem shifted (ρ a b m : F) (hr : ρ ≠ 0) :
    mix ρ a m = mix ρ b (m + (a+b)*ρ⁻¹) := by
  unfold mix
  rw [mul_add, scale_inv ρ _ hr, translate_eq]

private theorem shiftedTriple (ρ : F) (a b m : Triple F) (hr : ρ ≠ 0) :
    mixTriple ρ a m = mixTriple ρ b (m + shiftTriple ρ a b) :=
  Prod.ext (shifted _ _ _ _ hr) (Prod.ext (shifted _ _ _ _ hr) (shifted _ _ _ _ hr))

theorem step_linear (ρ a c : F) (u m : Triple F) (x : F) :
    mix ρ (step a u x) (step c m x) = step (mix ρ a c) (mixTriple ρ u m) x := by
  unfold step mixTriple mix
  simp only [mul_add, add_mul]
  ac_rfl

def roundShift (ρ a b : F) (u v : Triple F) : Bijection (F × Triple F) (F × Triple F) :=
  Bijection.translate ((a+b)*ρ⁻¹, shiftTriple ρ u v)

theorem round_message_bijection (ρ a b : F) (hr : ρ ≠ 0) (u v : Triple F) (r : F)
    (p : F × Triple F) :
    let f := roundShift ρ a b u v
    let q := f.toFun p
    f.toFun q = p ∧ mix ρ a p.1 = mix ρ b q.1 ∧
    (∀ x, step a u x + ρ * step p.1 p.2 x = step b v x + ρ * step q.1 q.2 x) ∧
    step q.1 q.2 r = step p.1 p.2 r + (step a u r + step b v r) * ρ⁻¹ := by
  let q := (roundShift ρ a b u v).toFun p
  have e : mix ρ a p.1 = mix ρ b q.1 := shifted _ _ _ _ hr
  have g : mixTriple ρ u p.2 = mixTriple ρ v q.2 := shiftedTriple _ _ _ _ hr
  have poly (x : F) : mix ρ (step a u x) (step p.1 p.2 x) =
      mix ρ (step b v x) (step q.1 q.2 x) := by rw [step_linear, step_linear, e, g]
  refine ⟨(roundShift ρ a b u v).left_inv p, e, poly, ?_⟩
  have eq := (poly r).symm.trans (shifted ρ _ (step b v r) _ hr)
  have cancel := add_left_cancel eq
  have undo (x : F) : ρ * x * ρ⁻¹ = x := by rw [mul_comm ρ, mul_assoc, mul_inv_cancel ρ hr, mul_one]
  exact (undo _).symm.trans ((congrArg (· * ρ⁻¹) cancel).trans (undo _))

/-- A public polynomial is encoded by its incoming claim and three free
coefficients. The terminal claim is retained for the opening. -/
abbrev Stream (F : Type) := List (F × Triple F) × F

def stream : {n : Nat} → (Fin n → F) → Tape F n → Stream F
  | 0, _, t => ([], t.1)
  | _+1, r, t =>
    let rest := stream (tail r) (step t.1 (t.2 0) (r 0), tail t.2)
    ((t.1, t.2 0) :: rest.1, rest.2)

def maskedStream (ρ : F) : {n : Nat} → (Fin n → F) → Tape F n → Tape F n → Stream F
  | 0, _, a, m => ([], mix ρ a.1 m.1)
  | _+1, r, a, m =>
    let rest := maskedStream ρ (tail r) (step a.1 (a.2 0) (r 0), tail a.2)
      (step m.1 (m.2 0) (r 0), tail m.2)
    ((mix ρ a.1 m.1, mixTriple ρ (a.2 0) (m.2 0)) :: rest.1, rest.2)

def mixTape (ρ : F) (a m : Tape F n) : Tape F n :=
  (mix ρ a.1 m.1, fun i => mixTriple ρ (a.2 i) (m.2 i))

theorem stream_coupling (ρ : F) (r : Fin n → F) (a m : Tape F n) :
    maskedStream ρ r a m = stream r (mixTape ρ a m) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [maskedStream, stream, ih]
    simp only [mixTape, step_linear]
    rfl

def streamShift (ρ : F) (a b : Tape F n) : Bijection (Tape F n) (Tape F n) :=
  Bijection.translate ((a.1+b.1)*ρ⁻¹, fun i => shiftTriple ρ (a.2 i) (b.2 i))

theorem sumcheck_stream_perfect_zk (ρ : F) (hr : ρ ≠ 0) (r : Fin n → F)
    (a b m : Tape F n) :
    maskedStream ρ r a m = maskedStream ρ r b ((streamShift ρ a b).toFun m) := by
  rw [stream_coupling, stream_coupling]
  exact congrArg (stream r) (Prod.ext (shifted _ _ _ _ hr)
    (funext fun i => shiftedTriple ρ (a.2 i) (b.2 i) (m.2 i) hr))

def chi (b : Fin 25 → F) (i j k : Fin 25) := b i + (1 + b j) * b k

theorem masked_chi_identity (b hat : Fin 25 → F) (i j k : Fin 25) :
    let m := b + hat
    chi b i j k = chi hat i j k +
      (m i + (1 + hat j) * m k + hat k * m j + m j * m k) := by
  let m := b + hat
  have unmask (x : Fin 25) : b x = hat x + m x := by
    change b x = hat x + (b x + hat x)
    rw [add_comm (b x), ← add_assoc, add_self, zero_add]
  change chi b i j k = chi hat i j k + (m i + (1 + hat j) * m k + hat k * m j + m j * m k)
  unfold chi
  rw [unmask i, unmask j, unmask k, ← add_assoc 1, add_mul, mul_add, mul_add]
  ac_rfl

end GkrKeccak.ZK
