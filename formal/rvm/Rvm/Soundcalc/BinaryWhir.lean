import Rvm.Soundcalc.Whir

/-! Openings over `GF(2^192)`, as in `_binary_terms` of `soundcalc_wrapper/track2.py`, in
`soundcalc_wrapper/leanpcs.py` and in `paired_opening` of `soundcalc_wrapper/gkr_keccak.py`.

Three proofs have such an opening: the guest bytecode of leanVM, leanPCS and gkr-keccak. Their
levels share the events of `BinaryLevel`, with the bounds of `Rvm.Soundcalc.Jbr`. Level zero of
leanPCS uses unique decoding instead, where a query misses with probability `(1 + ρ) / 2`.

The unions are functions of a number `root b` for each rate `2^(-b)`, in place of `√(2^b)`. They
grow with it, so `invRoot` rounds them outward.

That these errors bound those of a protocol is assumed. The levels in the Johnson regime use
Theorem 4.2 of BCHKS25 as a bound for mutual correlated agreement on an additive domain in
characteristic two. Each of them has a multiplicity of at least three (`BinaryLevel.Johnson`).
Level zero with unique decoding uses BCIKS20.
This module is constructive. -/
namespace Rvm.Soundcalc

open Soundness

/-- Size of `GF(2^192)`: `LEANVM_EXTENSION_ORDER` and `leanpcs.E`. -/
def binarySize : Nat := 2 ^ 192

/-- `n / 2^192`. -/
def overBinary (n : Nat) : Q := ⟨n, binarySize, Nat.two_pow_pos 192⟩

theorem overBinary_le {n n' : Nat} (h : n ≤ n') : overBinary n ≤ overBinary n' :=
  Nat.mul_le_mul_right _ h

/-- One level of an opening. A nonce for `w` bits of work is checked on a Goldilocks element, so
it divides an error by less than `2^w`: `grindingProb w` is `leanvm_work_inflation(w) / 2^w`. -/
structure BinaryLevel where
  /-- Variables before the folds. -/
  vars : Nat
  logInvRate : Nat
  /-- Variables that the level folds. -/
  folds : Nat
  queries : Nat
  /-- Bits of work before each folding challenge. -/
  foldWork : Nat
  /-- Bits of work before the queries. -/
  queryWork : Nat
  /-- `explicit_m`, or zero for unique decoding. -/
  johnsonM : Nat

namespace BinaryLevel

variable (l : BinaryLevel)

/-- The logarithm of the domain. -/
def domain : Nat := l.vars + l.logInvRate
/-- The bits of a query index. Each leaf has the values that a query folds. -/
def depth : Nat := l.domain - l.folds

/-! ## The events of a level in the Johnson regime

The number `r` stands for `√(2^b)`. -/

/-- A multilinear point out of the domain does not separate two polynomials of the list. -/
def oodAt (r : Q) : Q := listSize l.johnsonM r ^ 2 * Q.over l.vars (2 * binarySize)

/-- Folding challenge `j + 1`: the sumcheck fails for a polynomial of the list, or the proximity
gap of the folded dimension fails. -/
def foldAt (r : Q) (j : Nat) : Q :=
  (3 * listSize l.johnsonM r * overBinary 1 +
    errorLinear l.johnsonM l.logInvRate (2 ^ (l.vars - (j + 1))) binarySize r) *
      grindingProb l.foldWork

def foldsAt (r : Q) : Q := Q.sum ((List.range l.folds).map (l.foldAt r))

/-- All queries miss. -/
def missAllAt (r : Q) : Q := miss l.johnsonM l.logInvRate r ^ l.queries

/-- The batch of the claims of `previous` queries and of one point out of the domain fails for a
polynomial of the list. -/
def batchAt (r : Q) (previous : Nat) : Q := listSize l.johnsonM r * overBinary (previous + 1)

/-- What an analysis in the strict regime needs, with a multiplicity of at least three. For a level
over `GF(2^192)` `soundcalc` does not check the radius, and the multiplicity only for the levels of
leanPCS and gkr-keccak. -/
def Johnson : Prop :=
  3 ≤ l.johnsonM ∧ (1 ≤ l.folds ∧ l.folds ≤ l.vars) ∧ (1 ≤ l.queries ∧ l.queries ≤ 2 ^ l.depth) ∧
    l.foldWork ≤ 32 ∧ l.queryWork ≤ 32 ∧ StrictJbr l.johnsonM l.logInvRate (invRoot l.logInvRate)

instance : Decidable l.Johnson := by unfold Johnson; infer_instance

variable {l} {r₁ r₂ : Q}

theorem oodAt_mono (h : r₁ ≤ r₂) : l.oodAt r₁ ≤ l.oodAt r₂ :=
  Q.mul_le_mul_right (Q.pow_le_pow (listSize_mono h) 2) _

theorem foldsAt_mono (h : r₁ ≤ r₂) : l.foldsAt r₁ ≤ l.foldsAt r₂ :=
  Q.sum_map_le fun _ _ => Q.mul_le_mul_right (Q.add_le_add
    (Q.mul_le_mul_right (Q.mul_le_mul_left (listSize_mono h) 3) _) (errorLinear_mono h)) _

theorem missAllAt_mono (h : r₁ ≤ r₂) : l.missAllAt r₁ ≤ l.missAllAt r₂ :=
  Q.pow_le_pow (miss_mono h) _

theorem batchAt_mono (h : r₁ ≤ r₂) (q : Nat) : l.batchAt r₁ q ≤ l.batchAt r₂ q :=
  Q.mul_le_mul_right (listSize_mono h) _

/-- The radius `γ` of such a level is between `(1 - ρ) / 2` and `1 - √ρ`, and the difference in
`errorLinear` is not cut off at zero. -/
theorem Johnson.radius (h : l.Johnson) :
    miss l.johnsonM l.logInvRate (invRoot l.logInvRate) < 1 ∧
    rho l.logInvRate < miss l.johnsonM l.logInvRate (invRoot l.logInvRate) ^ 2 ∧
    factor l.johnsonM < invRoot l.logInvRate :=
  have ⟨three, _, _, _, _, strict⟩ := h
  have pos : 0 < l.johnsonM := Nat.lt_of_lt_of_le (by decide) three
  ⟨strict.miss_lt_one, rho_lt_miss_sq pos (invRoot_sq_ge _), strict.factor_lt (invRoot_sq_ge _)⟩

end BinaryLevel

/-! ## Unique decoding -/

/-- `leanpcs.unique_miss`: `(1 + ρ) / 2`. -/
def uniqueMiss (b : Nat) : Q := (1 + rho b) * ⟨1, 2, by decide⟩

/-- The radius is half of the distance, `(1 - ρ) / 2`. -/
theorem uniqueMiss_radius (b : Nat) : 1 - uniqueMiss b ≈ (1 - rho b) * ⟨1, 2, by decide⟩ := by
  show (1 * (1 * 2 ^ b * 2) - (1 * 2 ^ b + 1 * 1) * 1 * 1) * (1 * 2 ^ b * 2) =
    (1 * 2 ^ b - 1 * 1) * 1 * (1 * (1 * 2 ^ b * 2))
  simp only [Nat.one_mul, Nat.mul_one]
  congr 1
  omega

/-- A query misses with probability above one half, and below one for a rate below one. -/
theorem uniqueMiss_bounds {b : Nat} (pos : 0 < b) :
    ⟨1, 2, by decide⟩ < uniqueMiss b ∧ uniqueMiss b < 1 := by
  have one := Nat.two_pow_pos b
  have two : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) pos
  constructor
  · show 1 * (1 * 2 ^ b * 2) < (1 * 2 ^ b + 1 * 1) * 1 * 2
    omega
  · show (1 * 2 ^ b + 1 * 1) * 1 * 1 < 1 * (1 * 2 ^ b * 2)
    omega

/-- The strict regime is where the Johnson radius in use is above the unique decoding radius, so
that a query misses less often. -/
theorem strictJbr_iff_uniqueMiss {m b : Nat} {r : Q} :
    StrictJbr m b r ↔ miss m b r < uniqueMiss b := by
  show 2 * (miss m b r).num * (1 * 2 ^ b) < (1 * 2 ^ b + 1 * 1) * (1 * (miss m b r).den) ↔
    (miss m b r).num * (1 * 2 ^ b * 2) < (1 * 2 ^ b + 1 * 1) * 1 * (miss m b r).den
  simp only [Nat.mul_one, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-! ## The guest bytecode of leanVM -/

/-- `BYTECODE`: four levels with 17 bits of work. The multiplicity is 4. -/
def bytecodeLevels : List BinaryLevel :=
  [⟨23, 4, 6, 66, 0, 17, 4⟩, ⟨17, 7, 4, 38, 0, 17, 4⟩, ⟨13, 10, 4, 26, 0, 17, 4⟩,
    ⟨9, 13, 4, 21, 0, 17, 4⟩]

/-- `_binary_terms`: a level whose batch has at most 128 claims and a list of at most 4096. -/
def guestLevelAt (root : Nat → Q) (l : BinaryLevel) : Q :=
  let r := root l.logInvRate
  l.oodAt r + l.foldsAt r + (l.missAllAt r + overBinary (4096 * 128)) * grindingProb l.queryWork

/-- `bytecode_terms`, with its batch and tail. -/
def bytecodeErrorAt (root : Nat → Q) : Q :=
  Q.sum (bytecodeLevels.map (guestLevelAt root)) + overBinary 128

def bytecodeError : Q := bytecodeErrorAt invRoot

/-- Every level is in the strict regime, and within the limits on its list and its batch. -/
theorem bytecode_levels_valid : ∀ l ∈ bytecodeLevels, l.Johnson ∧
    listSize l.johnsonM (invRoot l.logInvRate) ≤ (4096 : Nat) ∧ l.queries + 1 ≤ 128 := by
  decide +kernel

/-! ## leanPCS -/

/-- A row of `leanpcs.TABLES`, with one entry for each level: queries, bits of work before each
folding challenge, and the multiplicity. -/
structure Ladder where
  queries : List Nat
  foldWork : List Nat
  johnsonM : List Nat

/-- `TABLES[4, n]` for `n` from 16 to 28. Larger sizes are not in use. -/
def ladders16 : List Ladder := [
  ⟨[130, 40], [0, 0], [0, 32]⟩,
  ⟨[130, 40, 24], [0, 6, 7], [0, 92, 55]⟩,
  ⟨[130, 40, 24], [0, 7, 8], [0, 92, 55]⟩,
  ⟨[130, 40, 24], [0, 8, 9], [0, 92, 55]⟩,
  ⟨[130, 40, 24], [0, 9, 10], [0, 92, 55]⟩,
  ⟨[130, 40, 24], [0, 10, 11], [0, 92, 55]⟩,
  ⟨[130, 41, 25, 18], [0, 0, 0, 0], [0, 10, 4, 3]⟩,
  ⟨[130, 41, 25, 18], [0, 0, 0, 0], [0, 10, 4, 3]⟩,
  ⟨[130, 41, 25, 18], [0, 0, 0, 0], [0, 10, 4, 3]⟩,
  ⟨[130, 41, 25, 18], [0, 0, 0, 0], [0, 10, 4, 3]⟩,
  ⟨[130, 41, 25, 18], [0, 0, 0, 0], [0, 10, 4, 3]⟩,
  ⟨[130, 41, 25, 18, 14], [0, 2, 0, 2, 5], [0, 12, 4, 3, 3]⟩,
  ⟨[130, 41, 25, 18, 14], [0, 3, 0, 3, 6], [0, 12, 4, 3, 3]⟩]

/-- `TABLES[2, n]` for the same sizes. -/
def ladders4 : List Ladder := [
  ⟨[175, 61], [0, 0], [0, 19]⟩,
  ⟨[176, 61, 31], [0, 0, 0], [0, 24, 6]⟩,
  ⟨[176, 61, 31], [0, 0, 0], [0, 24, 6]⟩,
  ⟨[176, 61, 31], [0, 0, 0], [0, 24, 6]⟩,
  ⟨[176, 61, 31], [0, 0, 0], [0, 24, 6]⟩,
  ⟨[176, 61, 31], [0, 0, 0], [0, 24, 6]⟩,
  ⟨[176, 61, 31, 21], [0, 0, 0, 0], [0, 32, 7, 3]⟩,
  ⟨[176, 61, 31, 21], [0, 0, 0, 0], [0, 32, 7, 3]⟩,
  ⟨[176, 61, 31, 21], [0, 1, 0, 0], [0, 32, 7, 3]⟩,
  ⟨[176, 61, 31, 21], [0, 2, 0, 0], [0, 32, 7, 3]⟩,
  ⟨[176, 61, 31, 21], [0, 3, 0, 0], [0, 32, 7, 3]⟩,
  ⟨[178, 60, 31, 21, 16], [0, 6, 0, 0, 1], [0, 41, 8, 3, 3]⟩,
  ⟨[178, 60, 31, 21, 16], [0, 7, 0, 0, 2], [0, 41, 8, 3, 3]⟩]

/-- The two suites with Poseidon2. -/
inductive Rate where
  | rate16
  | rate4

namespace Rate

/-- `RATE16` and `RATE4`, the logarithm of the inverse rate. -/
def log : Rate → Nat
  | rate16 => 4
  | rate4 => 2

def ladder (rate : Rate) (n : Nat) : Ladder :=
  (match rate with
    | rate16 => ladders16
    | rate4 => ladders4).getD (n - 16) ⟨[], [], []⟩

end Rate

/-- `leanpcs.geometry` for `n` variables with the entries of the table. Level zero folds six
variables and its domain shrinks by `2^4`. The others fold five and shrink by two, as long as more
than five variables are left. Each has 17 bits of work before its queries. -/
def levels (rate : Rate) (n : Nat) : List BinaryLevel :=
  let row := rate.ladder n
  (List.range (1 + (n - 7) / 5)).map fun i =>
    { vars := if i = 0 then n else n - 6 - 5 * (i - 1)
      logInvRate := if i = 0 then rate.log else rate.log + 4 * i - 2
      folds := if i = 0 then 6 else 5
      queries := row.queries.getD i 0
      foldWork := row.foldWork.getD i 0
      queryWork := 17
      johnsonM := row.johnsonM.getD i 0 }

/-- Level zero in `opening_terms`, with unique decoding: each fold has a sumcheck of degree two and
a proximity gap with one bad challenge for each leaf, and all queries miss. -/
def uniqueLevel (l : BinaryLevel) : Q :=
  (l.folds : Q) * overBinary (2 + 2 ^ l.depth) +
    uniqueMiss l.logInvRate ^ l.queries * grindingProb l.queryWork

/-- A later level in `opening_terms`. It batches the claims of the `previous` queries. -/
def johnsonLevelAt (root : Nat → Q) (previous : Nat) (l : BinaryLevel) : Q :=
  let r := root l.logInvRate
  l.oodAt r + l.batchAt r previous + l.foldsAt r + l.missAllAt r * grindingProb l.queryWork

/-- Each level but the first with the one before it. -/
def steps (ls : List BinaryLevel) : List (BinaryLevel × BinaryLevel) := ls.zip ls.tail

/-- `sum(opening_terms(n, rate))`. -/
def openingErrorAt (root : Nat → Q) (rate : Rate) (n : Nat) : Q :=
  let ls := levels rate n
  overBinary (2 * n + 64) + Q.sum ((ls.take 1).map uniqueLevel) +
    Q.sum ((steps ls).map fun (previous, l) => johnsonLevelAt root previous.queries l)

def openingError : Rate → Nat → Q := openingErrorAt invRoot

/-- `sum(paired_opening(n, rate))`: two words with one set of queries. The challenge `gamma` joins
them, with one more proximity gap and a batch of two values, and `eta` another batch of two.
`PairedOpening` in `formal/gkr-keccak` proves the two batches. The proximity gap is unique
decoding. -/
def pairedErrorAt (root : Nat → Q) (rate : Rate) (n : Nat) : Q :=
  openingErrorAt root rate n + Q.sum ((levels rate n).take 1 |>.map fun l =>
    overBinary (2 ^ l.depth + 1)) + overBinary 1

def pairedError : Rate → Nat → Q := pairedErrorAt invRoot

/-- The shape of an opening: a size with a row in the table, one entry of the row for each level,
unique decoding without work before the folds in level zero, the strict regime in all others, and
levels that continue each other until at most five variables are left. Without the lower bound a
size below 16 would take the row of 16, because `n - 16` stops at zero in `Rate.ladder`. -/
def ValidOpening (rate : Rate) (n : Nat) : Prop :=
  let ls := levels rate n
  let row := rate.ladder n
  (16 ≤ n ∧ n ≤ 28) ∧
  (row.queries.length = ls.length ∧ row.foldWork.length = ls.length ∧
    row.johnsonM.length = ls.length) ∧
  (∀ l ∈ ls.take 1, (l.vars = n ∧ l.logInvRate = rate.log) ∧ l.johnsonM = 0 ∧ l.foldWork = 0 ∧
    1 ≤ l.queries ∧ l.queries ≤ 2 ^ l.depth) ∧
  (∀ l ∈ ls.drop 1, l.Johnson ∧ 5 < l.vars) ∧
  (∀ s ∈ steps ls, s.2.vars = s.1.vars - s.1.folds ∧
    s.2.domain + (if s.1.johnsonM = 0 then 4 else 1) = s.1.domain) ∧
  ∀ l ∈ ls.drop (ls.length - 1), l.vars - l.folds ≤ 5

instance (rate : Rate) (n : Nat) : Decidable (ValidOpening rate n) := by
  unfold ValidOpening; infer_instance

/-- All sizes in use. -/
theorem openings_valid : ∀ n < 13,
    ValidOpening .rate16 (16 + n) ∧ ValidOpening .rate4 (16 + n) := by
  decide +kernel

/-! ## Outward rounding -/

section
variable {root₁ root₂ : Nat → Q}

/-- A larger number for each root gives a larger error of the bytecode opening. -/
theorem bytecodeErrorAt_mono (h : ∀ b, root₁ b ≤ root₂ b) :
    bytecodeErrorAt root₁ ≤ bytecodeErrorAt root₂ :=
  Q.add_le_add_right (Q.sum_map_le fun _ _ => Q.add_le_add
    (Q.add_le_add (BinaryLevel.oodAt_mono (h _)) (BinaryLevel.foldsAt_mono (h _)))
    (Q.mul_le_mul_right (Q.add_le_add_right (BinaryLevel.missAllAt_mono (h _)) _) _)) _

/-- The same for an opening of leanPCS. -/
theorem openingErrorAt_mono (h : ∀ b, root₁ b ≤ root₂ b) (rate : Rate) (n : Nat) :
    openingErrorAt root₁ rate n ≤ openingErrorAt root₂ rate n :=
  Q.add_le_add (Q.le_refl _) (Q.sum_map_le fun _ _ => Q.add_le_add (Q.add_le_add (Q.add_le_add
    (BinaryLevel.oodAt_mono (h _)) (BinaryLevel.batchAt_mono (h _) _))
    (BinaryLevel.foldsAt_mono (h _))) (Q.mul_le_mul_right (BinaryLevel.missAllAt_mono (h _)) _))

/-- The same for a paired opening. -/
theorem pairedErrorAt_mono (h : ∀ b, root₁ b ≤ root₂ b) (rate : Rate) (n : Nat) :
    pairedErrorAt root₁ rate n ≤ pairedErrorAt root₂ rate n :=
  Q.add_le_add_right (Q.add_le_add_right (openingErrorAt_mono h rate n) _) _

/-- So `invRoot` gives at least the error of any numbers whose squares are at most `2^b`. -/
theorem binary_outward (h : ∀ b, root₁ b ^ 2 ≤ ((2 ^ b : Nat) : Q)) :
    bytecodeErrorAt root₁ ≤ bytecodeError ∧
    ∀ rate n, openingErrorAt root₁ rate n ≤ openingError rate n ∧
      pairedErrorAt root₁ rate n ≤ pairedError rate n :=
  have up := fun b => le_invRoot (h b)
  ⟨bytecodeErrorAt_mono up, fun rate n =>
    ⟨openingErrorAt_mono up rate n, pairedErrorAt_mono up rate n⟩⟩

end

/-- The rates of leanPCS are even powers of 1/2. So its errors have exact roots, and only the
bytecode opening, with `b = 7` and `b = 13`, is rounded. -/
theorem opening_roots_exact (rate : Rate) (n : Nat) : ∀ l ∈ levels rate n,
    invRoot l.logInvRate ^ 2 ≈ ((2 ^ l.logInvRate : Nat) : Q) := by
  intro l hl
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hl
  refine (invRoot_tight _).1 ?_
  cases rate <;> simp only [Rate.log] <;> split <;> omega

end Rvm.Soundcalc
