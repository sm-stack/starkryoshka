import Rvm.Schedule
import Rvm.Soundcalc.Jbr

/-! The union bound of a WHIR opening, as in `WHIR` of `soundcalc_wrapper/whir_jbr.py`.

`WhirConfig` has the fields of `WHIRConfig` with the regime and the field. Its errors are those
of Theorem 5.2 of the WHIR paper with the bounds of `Rvm.Soundcalc.Jbr`. Each term out of the
domain is replaced once by `conservative_oods`, as `profiles.analyze` does. `Valid` has the
conditions that `WHIR.__init__` and `profiles.analyze` check.

The errors are functions of one inverse root for each round. `whirUnion` takes `invRoot`, and
`whirUnionAt_mono` says that no smaller roots give a larger union. That these errors bound those
of the protocol is the theorem of the paper and not proved. This module is constructive. -/
namespace Rvm.Soundcalc

/-- `WHIRConfig`, with the multiplicity of the Johnson regime, the field and the arity of the
trees. A batch uses the powers of one challenge. Lists have one entry for each round, and
those of the points out of the domain have one for each round but the last. -/
structure WhirConfig where
  /-- Variables of the committed polynomials. -/
  logDegree : Nat
  logInvRate : Nat
  foldingFactors : List Nat
  domainShrink : List Nat
  queries : List Nat
  /-- Bits of work before the queries. -/
  queryWork : List Nat
  oodSamples : List Nat
  oodWork : List Nat
  /-- Bits of work before each folding challenge, a list for each round. -/
  foldWork : List (List Nat)
  batchSize : Nat
  batchWork : Nat
  constraintDegree : Nat
  /-- `explicit_m`. -/
  johnsonM : Nat
  fieldSize : Nat
  twoAdicity : Nat
  /-- Whether the trees are quaternary. -/
  algebraic : Bool

/-- `Profile.config` for a schedule of Rust. These fields are literals and not exported: no work
before foldings, batches and points out of the domain, and constraints of degree three. The Rust
test checks the degree of every schedule that it exports. -/
def _root_.Rvm.WhirSchedule.toSoundcalc (s : WhirSchedule) (m fieldSize twoAdicity : Nat)
    (algebraic : Bool) : WhirConfig where
  logDegree := s.logDegree
  logInvRate := s.logInvRate
  foldingFactors := s.foldingFactors
  domainShrink := s.domainShrink
  queries := s.queries
  queryWork := s.workBits
  oodSamples := s.oodSamples
  oodWork := List.replicate (s.rounds - 1) 0
  foldWork := s.foldingFactors.map fun k => List.replicate k 0
  batchSize := s.batchSize
  batchWork := 0
  constraintDegree := 3
  johnsonM := m
  fieldSize := fieldSize
  twoAdicity := twoAdicity
  algebraic := algebraic

namespace WhirConfig

variable (c : WhirConfig)

def rounds : Nat := c.foldingFactors.length

/-! ## The codes of the rounds

Round `i` folds `k` variables and its domain shrinks by `2^δ`, so the logarithm of the inverse
rate grows by `k - δ`. Index `rounds` is the final polynomial, which has no queries. -/

/-- `log_degrees[i]`. -/
def logDegrees (i : Nat) : Nat := c.logDegree - (c.foldingFactors.take i).sum
/-- `log_inv_rates[i]`. -/
def logInvRates (i : Nat) : Nat :=
  c.logInvRate + (c.foldingFactors.take i).sum - (c.domainShrink.take i).sum
/-- `log_domain_sizes[i]`. -/
def logDomainSizes (i : Nat) : Nat := c.logDegree + c.logInvRate - (c.domainShrink.take i).sum

def folding (i : Nat) : Nat := c.foldingFactors.getD i 0
def shrink (i : Nat) : Nat := c.domainShrink.getD i 0
def queryCount (i : Nat) : Nat := c.queries.getD i 0
def work (i : Nat) : Nat := c.queryWork.getD i 0
/-- Points out of the domain between rounds `i` and `i + 1`, and the work before them. -/
def samples (i : Nat) : Nat := c.oodSamples.getD i 0
def sampleWork (i : Nat) : Nat := c.oodWork.getD i 0
/-- Work before the folding challenge `s + 1` of round `i`. -/
def coinWork (i s : Nat) : Nat := (c.foldWork.getD i []).getD s 0

/-- The smallest depth of the tree of round zero, `FRONTIER` of `sizes.py`. -/
def FRONTIER : Nat := 9

/-- The conditions of one round in `WHIR.__init__` and `profiles.analyze`. -/
def ValidRound (i : Nat) : Prop :=
  (1 ≤ c.folding i ∧ c.folding i ≤ c.logDegrees i) ∧
  (1 ≤ c.shrink i ∧ c.shrink i ≤ min (c.folding i) 2) ∧
  (c.folding i ≤ c.logDomainSizes i ∧ c.logDomainSizes i ≤ c.twoAdicity ∧
    c.logDomainSizes i - c.folding i ≤ 32) ∧
  (1 ≤ c.queryCount i ∧ c.queryCount i ≤ 2 ^ (c.logDomainSizes i - c.folding i) ∧
    c.queryCount i ≤ 255) ∧
  (c.foldWork.getD i []).length = c.folding i ∧
  2 ^ c.logDegrees i + 2 ^ c.logDomainSizes i < c.fieldSize ∧
  (1 ≤ c.logInvRates (i + 1) ∧
    c.logDegrees (i + 1) + c.logInvRates (i + 1) = c.logDomainSizes (i + 1)) ∧
  (c.algebraic = true → (c.logDomainSizes i - c.folding i) % 2 = 0) ∧
  StrictJbr c.johnsonM (c.logInvRates i) (invRoot (c.logInvRates i))

/-- What `WHIR.__init__` and `profiles.analyze` check, and the even height of quaternary trees.
Every round with queries is in the strict regime, also the last one. The size of a digest, which
is always 256 bits, is not part of a `WhirConfig`. -/
def Valid : Prop :=
  (1 ≤ c.logDegree ∧ c.logDegree ≤ 32) ∧ (1 ≤ c.logInvRate ∧ c.logInvRate ≤ 32) ∧
  (2 ≤ c.rounds ∧ c.rounds ≤ c.logDegree) ∧
  (1 ≤ c.batchSize ∧ c.batchSize ≤ 2) ∧ (3 ≤ c.constraintDegree ∧ c.constraintDegree < 2 ^ 32) ∧
  (1 ≤ c.johnsonM ∧ c.johnsonM < 2 ^ 32) ∧
  (c.domainShrink.length = c.rounds ∧ c.queries.length = c.rounds ∧
    c.queryWork.length = c.rounds ∧ c.foldWork.length = c.rounds ∧
    c.oodSamples.length = c.rounds - 1 ∧ c.oodWork.length = c.rounds - 1) ∧
  FRONTIER ≤ c.logDomainSizes 0 - c.folding 0 ∧
  (∀ s ∈ c.oodSamples, 1 ≤ s ∧ s ≤ 255) ∧
  (∀ w ∈ c.batchWork :: c.queryWork ++ c.oodWork ++ c.foldWork.flatten, w ≤ 63) ∧
  ∀ i < c.rounds, c.ValidRound i

instance (i : Nat) : Decidable (c.ValidRound i) := by unfold ValidRound; infer_instance
instance : Decidable c.Valid := by unfold Valid; infer_instance

/-! ## Errors -/

/-- The dimension of the code of round `i`. -/
def dimension (i : Nat) : Nat := 2 ^ c.logDegrees i

/-- The labels of `WHIR.errors`, without the points out of the domain. Here `shift i` is
`Shift(i+1)`, and `fold i s` is `fold(i, s+1)`. -/
inductive Event where
  | batching
  | shift (i : Nat)
  | fold (i s : Nat)
  | fin

/-- `(1 - γ)^q`: all queries of round `i` miss. -/
def missAll (root : Nat → Q) (i : Nat) : Q :=
  miss c.johnsonM (c.logInvRates i) (root i) ^ c.queryCount i

/-- The error of one event in `WHIR.errors`, where `root i` stands for `1 / √ρ` of round `i`.
- `batching`: the proximity gap of a batch with the powers of one challenge.
- `shift i`: all queries of round `i` miss, or the batch of its claims is bad for some
  polynomial in the list of round `i + 1`.
- `fold i s`: a sumcheck challenge is bad for some polynomial in the list, or the gap of a fold
  fails for the folded dimension.
- `fin`: all queries of the last round miss.

Work of `w` bits before the challenge divides the error by `2^w`. -/
def errorAt (root : Nat → Q) : Event → Q
  | .batching => errorPowers c.johnsonM (c.logInvRates 0) (c.dimension 0) c.fieldSize c.batchSize
      (root 0) * Q.pow2 c.batchWork
  | .shift i => (c.missAll root i + listSize c.johnsonM (root (i + 1)) *
      Q.over (c.queryCount i + 1) c.fieldSize) * Q.pow2 (c.work i)
  | .fold i s => (listSize c.johnsonM (root i) * Q.over c.constraintDegree c.fieldSize +
      errorPowers c.johnsonM (c.logInvRates i) (c.dimension i / 2 ^ (s + 1)) c.fieldSize 2
        (root i)) * Q.pow2 (c.coinWork i s)
  | .fin => c.missAll root (c.rounds - 1) * Q.pow2 (c.work (c.rounds - 1))

/-- All events. A single function needs no batch. -/
def events : List Event :=
  (if 1 < c.batchSize then [.batching] else []) ++
  (List.range (c.rounds - 1)).map .shift ++
  (List.range c.rounds).flatMap (fun i => (List.range (c.folding i)).map (.fold i)) ++ [.fin]

/-- `WHIR.errors(ExplicitBounds)` without the points out of the domain. -/
def whirErrorsAt (root : Nat → Q) : List Q := c.events.map (c.errorAt root)

/-- The square of the list size for the exact root, `(m + 1/2)^2 / ρ`. -/
def exactListSizeSq (m b : Nat) : Q := ⟨(2 * m + 1) ^ 2 * 2 ^ b, 4, by decide⟩

/-- The points out of the domain before round `i + 1` in `conservative_oods`: a union over all
pairs of the list, for points that are neither in the folded subgroup nor in the domain. -/
def conservativeOod (i : Nat) : Q :=
  let n := c.dimension (i + 1)
  exactListSizeSq c.johnsonM (c.logInvRates (i + 1)) * ⟨1, 2, by decide⟩ *
    Q.over n (c.fieldSize - n - 2 ^ c.logDomainSizes (i + 1)) ^ c.samples i *
    Q.pow2 (c.sampleWork i)

/-- `WHIR.conservative_oods`. It needs no root, because the square of the list size is
rational. -/
def conservativeOods : List Q := (List.range (c.rounds - 1)).map c.conservativeOod

/-- The union bound of the opening for given roots. -/
def whirUnionAt (root : Nat → Q) : Q := Q.sum (c.whirErrorsAt root ++ c.conservativeOods)

/-- The roots that `ExplicitBounds` uses. -/
def roots (i : Nat) : Q := invRoot (c.logInvRates i)

/-- The union bound of `profiles.analyze` without its terms `piop`. -/
def whirUnion : Q := c.whirUnionAt c.roots

/-! ### Another multiplicity

Only the multiplicity changes in the comparisons of several ones. Here it is an argument of its own,
so the kernel evaluates the rates, the dimensions and the roots of a schedule once for all of them. -/

/-- `errorAt` with the roots of `ExplicitBounds`, for the multiplicity `m`. -/
private def errorWith (m : Nat) : Event → Q
  | .batching => errorPowers m (c.logInvRates 0) (c.dimension 0) c.fieldSize c.batchSize
      (c.roots 0) * Q.pow2 c.batchWork
  | .shift i => (miss m (c.logInvRates i) (c.roots i) ^ c.queryCount i +
      listSize m (c.roots (i + 1)) * Q.over (c.queryCount i + 1) c.fieldSize) * Q.pow2 (c.work i)
  | .fold i s => (listSize m (c.roots i) * Q.over c.constraintDegree c.fieldSize +
      errorPowers m (c.logInvRates i) (c.dimension i / 2 ^ (s + 1)) c.fieldSize 2 (c.roots i)) *
        Q.pow2 (c.coinWork i s)
  | .fin => miss m (c.logInvRates (c.rounds - 1)) (c.roots (c.rounds - 1)) ^
      c.queryCount (c.rounds - 1) * Q.pow2 (c.work (c.rounds - 1))

/-- `conservativeOod` for the multiplicity `m`. -/
private def oodWith (m i : Nat) : Q :=
  exactListSizeSq m (c.logInvRates (i + 1)) * ⟨1, 2, by decide⟩ *
    Q.over (c.dimension (i + 1))
      (c.fieldSize - c.dimension (i + 1) - 2 ^ c.logDomainSizes (i + 1)) ^ c.samples i *
    Q.pow2 (c.sampleWork i)

/-- `whirUnion` for the multiplicity `m`. -/
def whirUnionWith (m : Nat) : Q :=
  Q.sum (c.events.map (c.errorWith m) ++ (List.range (c.rounds - 1)).map (c.oodWith m))

/-- It is the union of the schedule with this multiplicity. -/
theorem whirUnion_with (m : Nat) : { c with johnsonM := m }.whirUnion = c.whirUnionWith m := by
  have errors : errorAt { c with johnsonM := m } (roots { c with johnsonM := m }) = c.errorWith m :=
    funext fun e => by cases e <;> rfl
  show Q.sum (c.events.map (errorAt { c with johnsonM := m } (roots { c with johnsonM := m })) ++
    (List.range (c.rounds - 1)).map (conservativeOod { c with johnsonM := m })) = _
  rw [errors]
  rfl

/-! ## Outward rounding -/

variable {c}

theorem missAll_mono {r₁ r₂ : Nat → Q} {i : Nat} (h : r₁ i ≤ r₂ i) :
    c.missAll r₁ i ≤ c.missAll r₂ i := Q.pow_le_pow (miss_mono h) _

/-- Every error grows with the roots of the rounds. -/
theorem errorAt_mono {r₁ r₂ : Nat → Q} (pos : 0 < c.rounds) (h : ∀ i < c.rounds, r₁ i ≤ r₂ i) :
    ∀ e ∈ c.events, c.errorAt r₁ e ≤ c.errorAt r₂ e := by
  intro e he
  simp only [events, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
    List.mem_singleton] at he
  rcases he with ((he | ⟨i, hi, rfl⟩) | ⟨i, hi, s, _, rfl⟩) | rfl
  · split at he
    · rw [List.mem_singleton.1 he]
      exact Q.mul_le_mul_right (errorPowers_mono (h 0 (by omega))) _
    · exact absurd he List.not_mem_nil
  · exact Q.mul_le_mul_right (Q.add_le_add (missAll_mono (h i (by omega)))
      (Q.mul_le_mul_right (listSize_mono (h (i + 1) (by omega))) _)) _
  · exact Q.mul_le_mul_right (Q.add_le_add (Q.mul_le_mul_right (listSize_mono (h i hi)) _)
      (errorPowers_mono (h i hi))) _
  · exact Q.mul_le_mul_right (missAll_mono (h _ (by omega))) _

/-- Larger roots give a larger union. -/
theorem whirUnionAt_mono {r₁ r₂ : Nat → Q} (pos : 0 < c.rounds)
    (h : ∀ i < c.rounds, r₁ i ≤ r₂ i) : c.whirUnionAt r₁ ≤ c.whirUnionAt r₂ :=
  (Q.eqv_le_iff (Q.sum_append ..)).2 <| (Q.le_eqv_iff (Q.sum_append ..)).2 <|
    Q.add_le_add (Q.sum_map_le (errorAt_mono pos h)) (Q.le_refl _)

/-- `whirUnion` is an upper bound of the union for any rational numbers up to `1 / √ρ`. For an
even `b` the root itself is one of them. For an odd `b` it is irrational and no value of `Q`, so
this is about every rational number below it. That the union for the root is not larger either
follows because it depends continuously on the roots, which is not stated in Lean. -/
theorem whirUnionAt_le_whirUnion {r : Nat → Q} (pos : 0 < c.rounds)
    (h : ∀ i < c.rounds, r i ^ 2 ≤ ((2 ^ c.logInvRates i : Nat) : Q)) :
    c.whirUnionAt r ≤ c.whirUnion :=
  whirUnionAt_mono pos fun i hi => le_invRoot (h i hi)

/-- Every round of a valid schedule has a radius `γ` between `(1 - ρ) / 2` and `1 - √ρ`, and
`factor m < 1 / √ρ`, so the difference in `errorLinear` is not cut off at zero. -/
theorem Valid.radius (valid : c.Valid) : ∀ i < c.rounds,
    StrictJbr c.johnsonM (c.logInvRates i) (c.roots i) ∧
    miss c.johnsonM (c.logInvRates i) (c.roots i) < 1 ∧
    rho (c.logInvRates i) < miss c.johnsonM (c.logInvRates i) (c.roots i) ^ 2 ∧
    factor c.johnsonM < c.roots i := by
  intro i hi
  obtain ⟨_, _, _, _, _, ⟨m, _⟩, _, _, _, _, round⟩ := valid
  obtain ⟨_, _, _, _, _, _, _, _, strict⟩ := round i hi
  exact ⟨strict, strict.miss_lt_one, rho_lt_miss_sq m (invRoot_sq_ge _),
    strict.factor_lt (invRoot_sq_ge _)⟩

/-! ## Points out of the domain -/

/-- Without the points of the subgroup and the domain fewer are left, and a bad one is more
likely. -/
theorem excluded_ge {n d F : Nat} (h : n + d < F) : Q.over n F ≤ Q.over n (F - n - d) :=
  Q.over_le_over (by omega) (by omega)

/-- `conservative_oods` is at least the term `OOD(i)` of `WHIR.errors`, which is
`L^2 * (n / (2 F))^s`, if `L` is the exact list size. -/
theorem conservative_ge (m b : Nat) {n d F s : Nat} (h : n + d < F) (pos : 1 ≤ s) :
    exactListSizeSq m b * Q.over n (2 * F) ^ s ≤
      exactListSizeSq m b * ⟨1, 2, by decide⟩ * Q.over n (F - n - d) ^ s := by
  refine (Q.le_eqv_iff (Q.mul_assoc ..)).2 (Q.mul_le_mul_left ?_ _)
  show n ^ s * (2 * max (F - n - d) 1 ^ s) ≤ 1 * n ^ s * max (2 * F) 1 ^ s
  rw [Nat.one_mul, Nat.max_eq_left (by omega), Nat.max_eq_left (by omega), Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right (n := 2) (by decide) pos) (Nat.pow_le_pow_left (by omega) s))

/-- The list size of `ExplicitBounds` is at least the exact one. -/
theorem exactListSizeSq_le (m b : Nat) : exactListSizeSq m b ≤ listSize m (invRoot b) ^ 2 := by
  have root : 2 ^ b * (invRoot b).den ^ 2 ≤ (invRoot b).num ^ 2 * 1 := invRoot_sq_ge b
  rw [Nat.mul_one] at root
  show (2 * m + 1) ^ 2 * 2 ^ b * (2 * (invRoot b).den) ^ 2 ≤ ((2 * m + 1) * (invRoot b).num) ^ 2 * 4
  calc (2 * m + 1) ^ 2 * 2 ^ b * (2 * (invRoot b).den) ^ 2
      = (2 * m + 1) ^ 2 * 4 * (2 ^ b * (invRoot b).den ^ 2) := by
        rw [Nat.mul_pow, show 2 ^ 2 = 4 from rfl]
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    _ ≤ (2 * m + 1) ^ 2 * 4 * (invRoot b).num ^ 2 := Nat.mul_le_mul_left _ root
    _ = ((2 * m + 1) * (invRoot b).num) ^ 2 * 4 := by
        rw [Nat.mul_pow]
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

end WhirConfig

end Rvm.Soundcalc
