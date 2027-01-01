import Rvm.Chips

/-! The lookup argument of `core/rvm/src/air.rs`: its terms, its equations and what they
enforce.

A term is a signed multiplicity and a tuple of at most eight entries. `term` has the 24
terms of a row and `publicTerm` the nine of the statement. The denominator of a term is
`gamma` minus the fingerprint of its tuple in `beta`. `lookup` has the equations of
`lookups`, whose denominators are cleared.

`gamma` is chosen after the columns that the terms read. If the equations hold for as many
values of `gamma` as there are terms, none of them a pole, then the multiplicities of every
tuple cancel, for a `beta` that gives no two different tuples one fingerprint
(`tuples_cancel`). Two distinct tuples have one fingerprint for at most seven values of `beta`
(`tuple_fingerprint_distinct`).

No such `beta` has to be known. To show that one tuple cancels, it is enough to tell this tuple
from the others, and seven values for each other term are too few to prevent that
(`exists_separating_for`). So the multiplicities of all tuples cancel if the equations hold for
more than seven values of `beta` for each term but one, each with its own values of `gamma`
(`tuples_cancel_of_betas`). This is linear in the number of terms, while a `beta` that separates
all pairs of tuples at once would exclude a number of values that is quadratic in it.

This is the algebraic part of the soundness of the argument: for a trace whose multiplicities do
not cancel, the equations hold for few values of `beta`, and for every other one for fewer values
of `gamma` than there are terms, besides the poles. No theorem here counts the probability of a
bad challenge. -/
namespace Rvm

open Lean.Grind (Semiring)

namespace Bus

/-! ## Fingerprints -/

/-- `bus::WIDTH`. -/
def WIDTH : Nat := 8

/-- A signed multiplicity and a tuple, zero from entry `WIDTH` on. -/
structure Term where
  num : Ef
  entry : Nat → Ef

/-- `sum_i beta^i t_i`. -/
def fingerprint (beta : Ef) (t : Nat → Ef) : Ef := batch beta WIDTH t

/-- The denominator of a term. -/
def Term.den (beta gamma : Ef) (t : Term) : Ef := gamma - fingerprint beta t.entry

/-- Two tuples have the same entries. -/
def Same (t u : Nat → Ef) : Prop := ∀ i < WIDTH, t i = u i

theorem Same.symm {t u : Nat → Ef} (h : Same t u) : Same u t := fun i hi => (h i hi).symm
theorem Same.trans {t u v : Nat → Ef} (h : Same t u) (k : Same u v) : Same t v :=
  fun i hi => (h i hi).trans (k i hi)

theorem Same.fingerprint {t u : Nat → Ef} (h : Same t u) (beta : Ef) :
    fingerprint beta t = fingerprint beta u := batch_congr h

/-- Different tuples have the same fingerprint for at most seven values of `beta`. -/
theorem tuple_fingerprint_distinct {t u : Nat → Ef} (ne : ¬Same t u) {betas : List Ef}
    (nodup : betas.Nodup) (h : ∀ beta ∈ betas, fingerprint beta t = fingerprint beta u) :
    betas.length ≤ 7 := by
  refine Nat.le_of_not_lt fun many => ne fun i hi => Ef.sub_eq_zero ?_
  refine batch_roots (n := WIDTH) (e := fun i => t i - u i) nodup many (fun beta m => ?_) i hi
  rw [batch_sub, show batch beta WIDTH t = _ from h beta m]
  exact Ef.sub_self _

/-! ## Terms of a row

`s` are the selectors of the row, `m` its columns and `n` the leading columns of the next
row. Rust adds the contributions of all chips to each slot, and so does this. -/

section
variable (l : Layout) (s m n : Nat → Ef)

/-- A tuple from its first entries. -/
def tuple (xs : List Ef) (i : Nat) : Ef := xs.getD i 0

def wired : Ef := s Sel.GATE + s Sel.DOT + s Sel.SBOX
def fold : Ef := s (Sel.BASE + 1) + s (Sel.EXT + 1)
def leaf : Ef := s Sel.BASE + s Sel.EXT
/-- All rows of the program. -/
def program : Ef := wired s + fold s + leaf s + s Sel.DIGITS + s Sel.EQUALITY
/-- The next permutation of a chain starts another chain. -/
def stop : Ef := 1 - m 60 - m 61
/-- One third. -/
def THIRD : Fp := Fp.ofNat 12297829379609722881
/-- The number of the permutation of a third row, `(row - 2) / 3`. -/
def index : Ef := Ef.ofBase THIRD * s Sel.INDEX - 2 * Ef.ofBase THIRD
/-- First tape cell of the block that follows this permutation. -/
def tapeBlock : Ef := 4 * index s - ((4 * l.hash : Nat) : Ef)

/-- The multiplicity of port `k`: one for each chip that reads it, and minus the count of
the memory cell that a memory row has there. The second summand is the same for all rows
of a kind. -/
def portReads (k : Nat) : Ef :=
  (if k < 12 then wired s + s Sel.EQUALITY else s Sel.GATE + s Sel.DOT + s Sel.TRANSCRIPT) +
  (if k ≤ 12 then s Sel.BASE else 0) + s Sel.EXT +
  (if k = 0 ∨ k = 6 ∨ k = 14 ∨ k = 15 then 0
    else if k = 10 ∨ k = 11 then s (Sel.BASE + 1) else fold s) +
  (if k < 2 then s Sel.DIGITS else 0)

/-- The address of port `k`, by the kind of the row. -/
def portAddress (k : Nat) : Ef :=
  let q := fun i => m (60 + i)
  -- Memory rows hold consecutive cells.
  s Sel.MEMORY * (16 * s Sel.INDEX - ((16 * l.memoryStart : Nat) : Ef) + (k : Ef)) +
  -- Gates, dots and seventh powers have one address for each port.
  (if k < 12 then wired s else s Sel.GATE + s Sel.DOT) * m (48 + k) +
  -- The outputs of a transcript permutation.
  (if k < 12 then 0 else s Sel.TRANSCRIPT * (tapeBlock l s + (l.tapeOut : Ef) + ((k - 12 : Nat) : Ef))) +
  -- An equality row: eight factors, the point, the weight, and both outputs.
  s Sel.EQUALITY * (if k < 8 then q 0 + (k : Ef) else if k < 11 then q (k - 7)
    else if k = 11 then q 3 + 1 else 0) +
  -- The first row of a base fold: two leaves and the batching coin.
  s Sel.BASE * (if k < 6 then q 0 + (k : Ef) else if k < 12 then q 1 + ((k - 6 : Nat) : Ef)
    else if k = 12 then q 2 else 0) +
  -- The first row of an extension fold: one leaf.
  s Sel.EXT * (q 0 + (k : Ef)) +
  -- The second row of a fold: coins, value, index, roots, generator and point.
  fold s * (if k = 0 then 0 else if k < 5 then q 0 + ((k - 1 : Nat) : Ef) else if k = 5 then q 1
    else if k = 7 then q 2 else if k = 8 then m 48 else if k = 9 then m 48 + 1
    else if k = 12 then q 3 else if k = 13 then q 1 + 1 else 0) +
  s (Sel.BASE + 1) * (if k = 10 then m 49 else if k = 11 then m 49 + 1 else 0) +
  -- A digit row: input and output.
  s Sel.DIGITS * (if k = 0 then q 0 else if k = 1 then q 1 else 0)

/-- `quaternary::LEAF16`. -/
def LEAF16 : Fp := Fp.ofNat 0x4c45414600000002

/-- A base opening reads two more cells in the slots of ports 0 and 1: on a chain
transition they have the lanes 12 to 15 of the next input. -/
def tail (k i : Nat) : Ef :=
  if k = 0 then n (12 + i) else if i = 0 then n 15 - Ef.ofBase LEAF16 else 0

/-- Slots `0..16`: the ports, with tag 1 for memory. -/
def portTerm (k : Nat) : Term where
  num := portReads s k - s Sel.MEMORY * m (48 + k) +
    (if k < 2 then s Sel.TO_CHAIN * stop m * m 59 else 0)
  entry := fun j =>
    let chain := if k < 2 then s Sel.TO_CHAIN else 0
    tuple [1, portAddress l s m k + chain * (((4 + k : Nat) : Ef) + m 52),
      m (3 * k) + chain * (tail n k 0 - m (3 * k)),
      m (3 * k + 1) + chain * (tail n k 1 - m (3 * k + 1)),
      m (3 * k + 2) + chain * (tail n k 2 - m (3 * k + 2))] j

/-- `rate`: cell `j` of the next input block, with tag 1. A tree node reads none. -/
def rateTerm (j : Nat) : Term where
  num := s Sel.TRANSCRIPT + s Sel.TO_CHAIN - s Sel.TO_CHAIN * m 61
  entry := fun i =>
    let reads := s Sel.TRANSCRIPT + s Sel.TO_CHAIN
    let first := s Sel.TO_CHAIN * m 52 + s Sel.TRANSCRIPT * (tapeBlock l s + (l.tapeIn : Ef))
    tuple [reads, first + reads * (j : Ef), reads * n (3 * j), reads * n (3 * j + 1),
      reads * n (3 * j + 2)] i

/-- `COSET_SHIFT`, the point of a leaf with index zero. The generator `subgroup(4)` is
`ROOT16` of `Rvm.Circuit`. -/
def SHIFT : Ef := 7

/-- `requests`: a fold starts chain `i` at its first permutation (tag 3), says what
its last one outputs (tag 5), and that a leaf of its kind starts there (tag 4). -/
def request (i kind : Nat) (j : Nat) : Ef :=
  let base := s (Sel.BASE + 1)
  let d := fun k => m (3 * (8 + 2 * i) + k)
  match kind with
  | 0 => tuple [3, m (50 + i), 4 + m (54 + i), 1 - base, m 21, SHIFT, m 36] j
  | 1 => tuple [5, m (52 + i), m 19, d 0, d 1, d 2, d 3, Ef.ofBase ROOT16] j
  | _ => tuple [4, m (50 + i), m (54 + i), base] j

/-- Four columns as one word of a program, `ADDRESS_BITS` for each. -/
def word (i : Nat) : Ef :=
  m i + ((2 ^ 16 : Nat) : Ef) * m (i + 1) + ((2 ^ 32 : Nat) : Ef) * m (i + 2) +
    ((2 ^ 48 : Nat) : Ef) * m (i + 3)

/-- `instructions`: a program row sends its position and its packed columns, with tag 2. -/
def instruction (j : Nat) : Ef :=
  let second := wired s + fold s + s Sel.DIGITS
  tuple [program s * 2, program s * (s Sel.INDEX - (l.programStart : Ef)), program s * word m 60,
    second * word m 48, second * word m 52, wired s * word m 56] j

/-- `program_hash`: a row of constants sends chunk `j` of its cells. -/
def constantChunk (j i : Nat) : Ef :=
  tuple [2, 4 * s Sel.INDEX + ((l.programRows : Ef) - ((4 * (l.memoryStart + 1) : Nat) : Ef) + (j : Ef)),
    m (12 * j), m (12 * j + 3), m (12 * j + 6), m (12 * j + 9)] i

/-- `program_hash`: the next permutation of the program hash absorbs chunk `j`. -/
def hashChunk (j i : Nat) : Ef :=
  tuple [2, s Sel.INDEX + ((j : Ef) - 2), n (4 * j), n (4 * j + 1), n (4 * j + 2), n (4 * j + 3)] i

/-- `chains`: the state of this permutation of a chain, with tag 3. -/
def ownState (j : Nat) : Ef := tuple [3, index s, m 53, m 54, m 55, m 56, m 57] j

/-- `chains`: the output of a chain that ends here, with tag 5. -/
def ownEnd (j : Nat) : Ef :=
  tuple [5, index s, m 56, m 36 + m 16, m 37 + m 17, m 38 + m 18, m 39 + m 19, m 57] j

/-- `chains`: the state that the next permutation continues, with tag 3. A node takes two
bits from the index. -/
def nextState (j : Nat) : Ef :=
  let half := Ef.ofBase Digits.HALF
  let quarter := half * half
  tuple [3, index s + 1, 4 + m 52, m 60,
    m 55 + m 61 * ((quarter - 1) * m 55 - quarter * m 62 - half * m 63), m 58, m 59] j

/-- `chains`: the start of a chain in the next permutation, with tag 4. -/
def nextStart (j : Nat) : Ef := tuple [4, index s + 1, m 52, m 59] j

/-- Slots `16..24`. -/
def otherTerm (k : Nat) : Term :=
  let base := s (Sel.BASE + 1)
  let constant := s Sel.CONSTANT
  let hash := s Sel.HASH
  let own := s Sel.CHAIN
  let chain := s Sel.TO_CHAIN
  match k with
  | 16 => ⟨(rateTerm l s m n 0).num + base,
      fun j => (rateTerm l s m n 0).entry j + base * request s m 1 0 j⟩
  | 17 => ⟨(rateTerm l s m n 1).num - base,
      fun j => (rateTerm l s m n 1).entry j + base * request s m 1 1 j⟩
  | 18 => ⟨(rateTerm l s m n 2).num - base,
      fun j => (rateTerm l s m n 2).entry j + base * request s m 1 2 j⟩
  | 19 => rateTerm l s m n 3
  | 20 => ⟨program s + constant - hash - own, fun j => instruction l s m j +
      constant * constantChunk l s m 0 j + hash * hashChunk s n 0 j + own * ownState s m j⟩
  | 21 => ⟨fold s + constant - hash + chain * (1 - stop m), fun j => fold s * request s m 0 0 j +
      constant * constantChunk l s m 1 j + hash * hashChunk s n 1 j + chain * nextState s m j⟩
  | 22 => ⟨constant - fold s - hash + own * stop m, fun j => fold s * request s m 0 1 j +
      constant * constantChunk l s m 2 j + hash * hashChunk s n 2 j + own * ownEnd s m j⟩
  | _ => ⟨constant - fold s + chain * stop m, fun j => fold s * request s m 0 2 j +
      constant * constantChunk l s m 3 j + chain * nextStart s m j⟩

/-- `Air::terms`: term `k` of a row, for `k < TERMS`. -/
def term (k : Nat) : Term := if k < 16 then portTerm l s m n k else otherTerm l s m n k

end

/-- `TERMS`. -/
def TERMS : Nat := 24
/-- `PUBLIC_CELL`. -/
def PUBLIC_CELL : Nat := 4

/-- The verifier reads the cell of public word `i`. -/
def publicTerm (words : Nat → Ef) (i : Nat) : Term where
  num := 1
  entry := tuple [1, ((PUBLIC_CELL + i : Nat) : Ef), words i]

/-- `Air::public_sum`. -/
def publicSum (beta gamma : Ef) (words : Nat → Ef) : Ef :=
  sumTo (fun i => ((publicTerm words i).den beta gamma).inv) 9

/-! ## The equations -/

/-- `lookups`: twelve pairs of terms with cleared denominators, the running sum, and its
start. `x k` is the sum of pair `k`. The last row also adds the public terms. -/
def lookup (num den x : Nat → Ef) (sum sumNext pub first last : Ef) (i : Nat) : Ef :=
  if i < 12 then (x i * den (2 * i + 1) - num (2 * i + 1)) * den (2 * i) -
    den (2 * i + 1) * num (2 * i)
  else if i = 12 then sumNext - (sumTo x 12 + sum + last * pub)
  else first * sum

/-- `PAIRS + 2`. -/
def LOOKUPS : Nat := 14

/-- The constraint of a row: the chips, and from the power `Chips.COUNT` of `alpha` on the
lookup equations. By `rust_air_symbolic_equiv` the recorded operations of `evaluate` in `air.rs`
compute this function for all inputs, and `Rvm.Drift` has its value at one sample.
`Trace.constraint` is this function on the rows of a trace. -/
def rowConstraint (s m next program : Nat → Ef) (hashEnd : Ef) (lookups : Nat → Ef) (alpha : Ef) :
    Ef :=
  Chips.evaluate s m next program hashEnd alpha + alpha ^ Chips.COUNT * batch alpha LOOKUPS lookups

/-- It is one batch of 82 equations: the 68 of the chips and the 14 lookup equations. -/
theorem row_constraint_eq_batch (s m next program : Nat → Ef) (hashEnd : Ef) (lookups : Nat → Ef)
    (alpha : Ef) : rowConstraint s m next program hashEnd lookups alpha =
      batch alpha (Chips.COUNT + LOOKUPS) fun i =>
        if i < Chips.COUNT then Chips.equation s m next program hashEnd i
        else lookups (i - Chips.COUNT) := by
  rw [rowConstraint, Chips.evaluate_eq_batch, batch_append]
  refine congr (congrArg _ (batch_congr fun i hi => (ite_eq_left hi).symm))
    (congrArg _ (batch_congr fun i _ => ?_))
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- A pair equation says that `x` is the sum of its two fractions. -/
theorem cleared_pair_eq_sum {x n₀ n₁ d₀ d₁ : Ef} (h₀ : d₀ ≠ 0) (h₁ : d₁ ≠ 0) :
    (x * d₁ - n₁) * d₀ - d₁ * n₀ = 0 ↔ x = n₀ * d₀.inv + n₁ * d₁.inv := by
  have i₀ := Ef.mul_inv_cancel h₀
  have i₁ := Ef.mul_inv_cancel h₁
  generalize d₀.inv = u at *
  generalize d₁.inv = v at *
  constructor <;> intro h
  · grobner
  · subst h
    grobner

/-- If every row adds `change` to the running sum, the last one also `pub`, and the sum
starts at zero and is cyclic, then all changes and `pub` cancel. -/
theorem running_sum_telescopes {n : Nat} (pos : 0 < n) {sum change : Nat → Ef} {pub : Ef}
    (start : sum 0 = 0)
    (step : ∀ r < n, sum ((r + 1) % n) = change r + sum r + (if r + 1 = n then pub else 0)) :
    sumTo change n + pub = 0 := by
  have before : ∀ r < n, sum r = sumTo change r := by
    intro r
    induction r with
    | zero => exact fun _ => start
    | succ r ih =>
      intro hr
      have h := step r (by omega)
      rw [Nat.mod_eq_of_lt hr, ite_eq_right (by omega), ih (by omega)] at h
      rw [h, sumTo]
      grobner
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  have h := step k (by omega)
  rw [Nat.mod_self, start, ite_eq_left rfl, before k (by omega)] at h
  rw [sumTo, h]
  grobner

/-! ## Cancellation -/

instance (t u : Nat → Ef) : Decidable (Same t u) :=
  inferInstanceAs (Decidable (∀ i < WIDTH, t i = u i))

/-- The sum of the fractions of all terms at one `gamma`. -/
def total (beta gamma : Ef) (terms : List Term) : Ef :=
  fractions gamma (terms.map fun t => (t.num, fingerprint beta t.entry))

/-- The net multiplicity of a tuple. -/
def balance (e : Nat → Ef) : List Term → Ef
  | [] => 0
  | t :: ts => (if Same t.entry e then t.num else 0) + balance e ts

/-- The net multiplicity of the tuple of every term is zero. -/
def AllBalanced (terms : List Term) : Prop := ∀ u ∈ terms, balance u.entry terms = 0

/-- `beta` tells the tuples of these terms apart. -/
def Separates (beta : Ef) (terms : List Term) : Prop := ∀ t ∈ terms, ∀ u ∈ terms,
  fingerprint beta t.entry = fingerprint beta u.entry → Same t.entry u.entry

/-- The lookup argument holds for `points`: they are distinct, at least as many as the
terms, none is a pole, and at each of them the fractions of all terms cancel. -/
structure Balanced (beta : Ef) (points : List Ef) (terms : List Term) : Prop where
  nodup : points.Nodup
  enough : terms.length ≤ points.length
  poles : ∀ gamma ∈ points, ∀ t ∈ terms, t.den beta gamma ≠ 0
  zero : ∀ gamma ∈ points, total beta gamma terms = 0

private theorem balance_eq {beta : Ef} {u : Term} : ∀ {ts : List Term},
    (∀ t ∈ ts, fingerprint beta t.entry = fingerprint beta u.entry → Same t.entry u.entry) →
    balance u.entry ts = multiplicity (fingerprint beta u.entry)
      (ts.map fun t => (t.num, fingerprint beta t.entry))
  | [], _ => rfl
  | t :: ts, h => by
    rw [balance, List.map_cons, multiplicity, balance_eq fun t m => h t (List.mem_cons_of_mem _ m)]
    by_cases same : Same t.entry u.entry
    · rw [ite_eq_left same, ite_eq_left (same.fingerprint beta)]
    · rw [ite_eq_right same, ite_eq_right fun e => same (h t List.mem_cons_self e)]

/-- The multiplicities of one tuple cancel, if `beta` tells it from all others. -/
private theorem tuple_cancels {beta : Ef} {points : List Ef} {terms : List Term}
    (h : Balanced beta points terms) {u : Term} (apart : ∀ t ∈ terms,
      fingerprint beta t.entry = fingerprint beta u.entry → Same t.entry u.entry) :
    balance u.entry terms = 0 := by
  rw [balance_eq apart]
  refine multiplicities_vanish h.nodup (by rw [List.length_map]; exact h.enough)
    (fun gamma hg => ⟨fun p m e => ?_, h.zero gamma hg⟩) _
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 m
  refine h.poles gamma hg t ht ?_
  rw [Term.den, show gamma = fingerprint beta t.entry from e]
  exact Ef.sub_self _

/-- The multiplicities of every tuple cancel, if `beta` tells all tuples apart. -/
theorem tuples_cancel {beta : Ef} {points : List Ef} {terms : List Term}
    (h : Balanced beta points terms) (apart : Separates beta terms) : AllBalanced terms :=
  fun u mem => tuple_cancels h fun t m => apart t m u mem

/-- Each term excludes at most seven values of `beta`. So some value of a list with more than
seven for each term tells the tuple `u` from every other one. -/
private theorem exists_separating {u : Nat → Ef} : ∀ {ts : List Term} {betas : List Ef},
    betas.Nodup → 7 * ts.length < betas.length →
    ∃ beta ∈ betas, ∀ t ∈ ts, fingerprint beta t.entry = fingerprint beta u → Same t.entry u
  | [], beta :: _, _, _ => ⟨beta, List.mem_cons_self, fun _ m => absurd m List.not_mem_nil⟩
  | t :: ts, betas, nodup, many => by
    rw [List.length_cons] at many
    by_cases same : Same t.entry u
    · obtain ⟨beta, mem, apart⟩ := exists_separating (ts := ts) nodup (by omega)
      exact ⟨beta, mem, List.forall_mem_cons.2 ⟨fun _ => same, apart⟩⟩
    · let meets := fun beta => decide (fingerprint beta t.entry = fingerprint beta u)
      have few : (betas.filter meets).length ≤ 7 :=
        tuple_fingerprint_distinct same (nodup.sublist List.filter_sublist) fun _ m =>
          of_decide_eq_true (List.mem_filter.1 m).2
      have split := List.length_eq_countP_add_countP (l := betas) meets
      rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at split
      obtain ⟨beta, mem, apart⟩ := exists_separating (ts := ts)
        (nodup.sublist (List.filter_sublist (p := fun beta => ¬meets beta))) (by omega)
      have ⟨mem, other⟩ := List.mem_filter.1 mem
      exact ⟨beta, mem, List.forall_mem_cons.2
        ⟨fun e => absurd (decide_eq_true e) (of_decide_eq_true other), apart⟩⟩

/-- More than seven values of `beta` for each other term have one that tells the tuple of `u` from
every other tuple. It can depend on `u`, so it need not separate all pairs. -/
theorem exists_separating_for {terms : List Term} {u : Term} (mem : u ∈ terms) {betas : List Ef}
    (nodup : betas.Nodup) (many : 7 * (terms.length - 1) < betas.length) :
    ∃ beta ∈ betas, ∀ t ∈ terms,
      fingerprint beta t.entry = fingerprint beta u.entry → Same t.entry u.entry := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem mem
  obtain ⟨beta, mem, apart⟩ := exists_separating (u := u.entry) (ts := before ++ after) nodup (by
    rw [List.length_append, List.length_cons] at many
    rw [List.length_append]
    omega)
  refine ⟨beta, mem, fun t m e => ?_⟩
  rcases List.mem_append.1 m with m | m
  · exact apart t (List.mem_append_left _ m) e
  · rcases List.mem_cons.1 m with rfl | m
    · exact fun _ _ => rfl
    · exact apart t (List.mem_append_right _ m) e

/-- The multiplicities of every tuple cancel, if the argument holds for enough values of `beta`,
each with its own values of `gamma`. None of them has to separate the tuples. -/
theorem tuples_cancel_of_betas {terms : List Term} {betas : List Ef} (nodup : betas.Nodup)
    (many : 7 * (terms.length - 1) < betas.length)
    (h : ∀ beta ∈ betas, ∃ points, Balanced beta points terms) : AllBalanced terms := by
  intro u mem
  obtain ⟨beta, m, apart⟩ := exists_separating_for mem nodup many
  obtain ⟨_, balanced⟩ := h beta m
  exact tuple_cancels balanced apart

/-- A sum of zeros and `c` that has a `c` is not zero, because the number of terms is
below the characteristic. -/
private theorem balance_units {e : Nat → Ef} {c : Ef} : ∀ {ts : List Term},
    (∀ t ∈ ts, Same t.entry e → t.num = 0 ∨ t.num = c) →
    ∃ n : Nat, balance e ts = (n : Ef) * c ∧ n ≤ ts.length ∧
      ((∃ t ∈ ts, Same t.entry e ∧ t.num = c) → c ≠ 0 → 0 < n)
  | [], _ => ⟨0, (Semiring.zero_mul c).symm, Nat.le_refl _, fun ⟨_, m, _⟩ => absurd m List.not_mem_nil⟩
  | t :: ts, h => by
    obtain ⟨n, value, small, pos⟩ := balance_units fun t m => h t (List.mem_cons_of_mem _ m)
    have skip (zero : (if Same t.entry e then t.num else 0) = 0)
        (none : c ≠ 0 → ¬(Same t.entry e ∧ t.num = c)) :
        ∃ n : Nat, balance e (t :: ts) = (n : Ef) * c ∧ n ≤ (t :: ts).length ∧
          ((∃ v ∈ t :: ts, Same v.entry e ∧ v.num = c) → c ≠ 0 → 0 < n) := by
      refine ⟨n, by rw [balance, zero, Ef.zero_add, value], Nat.le_succ_of_le small, ?_⟩
      intro ⟨u, m, hu⟩ unit
      rcases List.mem_cons.1 m with rfl | m
      · exact absurd hu (none unit)
      · exact pos ⟨u, m, hu⟩ unit
    by_cases same : Same t.entry e
    · rcases h t List.mem_cons_self same with zero | one
      · exact skip (by rw [ite_eq_left same, zero]) fun unit x => unit (x.2.symm.trans zero)
      · refine ⟨n + 1, ?_, Nat.succ_le_succ small, fun _ _ => Nat.succ_pos n⟩
        rw [balance, ite_eq_left same, one, value, Ef.natCast_add, show ((1 : Nat) : Ef) = 1 from rfl]
        grobner
    · exact skip (ite_eq_right same) fun _ x => same x.1

/-- A tuple that a term has with multiplicity `c`, which is `1` or `-1` below, has a
supplier: if all other terms with this tuple have multiplicity zero or `c`, nothing can
cancel it. -/
theorem supplier {terms : List Term} (h : AllBalanced terms) (few : terms.length < P)
    {c : Ef} (unit : c ≠ 0) {u : Term} (mem : u ∈ terms) (one : u.num = c) {S : Term → Prop}
    (kinds : ∀ t ∈ terms, Same t.entry u.entry → (t.num = 0 ∨ t.num = c) ∨ S t) :
    ∃ t ∈ terms, Same t.entry u.entry ∧ S t := by
  apply Classical.byContradiction
  intro none
  obtain ⟨n, value, small, pos⟩ := balance_units (e := u.entry) (ts := terms) fun t m same =>
    (kinds t m same).resolve_right fun s => none ⟨t, m, same, s⟩
  have := pos ⟨u, mem, fun _ _ => rfl, one⟩ unit
  rw [h u mem] at value
  have := (Ef.natCast_inj (m := 0) (by decide) (by omega)).1
    ((Ef.mul_eq_zero value.symm).resolve_right unit).symm
  omega

/-! ## From the columns of a trace to a balanced bus -/

theorem total_append (beta gamma : Ef) (ts us : List Term) :
    total beta gamma (ts ++ us) = total beta gamma ts + total beta gamma us := by
  rw [total, List.map_append, fractions_append]
  rfl

private theorem total_flat (beta gamma : Ef) (f : Nat → List Term) : ∀ n,
    total beta gamma ((List.range n).flatMap f) = sumTo (fun r => total beta gamma (f r)) n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, total_append, total_flat beta gamma f n, sumTo,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]

private theorem total_range (beta gamma : Ef) (f : Nat → Term) : ∀ n,
    total beta gamma ((List.range n).map f) =
      sumTo (fun k => (f k).num * ((f k).den beta gamma).inv) n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, total_append, total_range beta gamma f n, sumTo]
    exact congrArg _ (Semiring.add_zero _)

private theorem pairs_sum (f : Nat → Ef) : ∀ n,
    sumTo (fun i => f (2 * i) + f (2 * i + 1)) n = sumTo f (2 * n)
  | 0 => rfl
  | n + 1 => by
    rw [sumTo, pairs_sum f n, show 2 * (n + 1) = 2 * n + 1 + 1 from rfl, sumTo, sumTo]
    exact (Semiring.add_assoc _ _ _).symm

/-- The public terms and the terms of all rows. -/
def allTerms (rows : Nat) (row : Nat → Nat → Term) (words : Nat → Ef) : List Term :=
  (List.range 9).map (publicTerm words) ++
    (List.range rows).flatMap fun r => (List.range TERMS).map (row r)

theorem allTerms_length (rows : Nat) (row : Nat → Nat → Term) (words : Nat → Ef) :
    (allTerms rows row words).length = 9 + rows * TERMS := by
  rw [allTerms, List.length_append, List.length_map, List.length_range, List.length_flatMap]
  simp only [List.length_map, List.length_range, List.map_const', List.sum_replicate_nat]

theorem mem_allTerms {rows : Nat} {row : Nat → Nat → Term} {words : Nat → Ef} {t : Term} :
    t ∈ allTerms rows row words ↔
      (∃ i < 9, t = publicTerm words i) ∨ ∃ r < rows, ∃ k < TERMS, t = row r k := by
  simp only [allTerms, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range, eq_comm]

/-- The equations of all rows say that the fractions of all terms cancel. `x r k` is the
sum of pair `k` in row `r` and `sum r` the running sum. The opening of the next row does
not wrap around, so the last row reads zero there. This is `sum 0`. -/
theorem lookups_cancel {rows : Nat} (pos : 0 < rows) {row : Nat → Nat → Term} {words : Nat → Ef}
    {beta gamma : Ef} {x : Nat → Nat → Ef} {sum first last : Nat → Ef}
    (poles : ∀ t ∈ allTerms rows row words, t.den beta gamma ≠ 0)
    (start : first 0 = 1) (stop : ∀ r < rows, last r = if r + 1 = rows then 1 else 0)
    (h : ∀ r < rows, ∀ i < LOOKUPS, lookup (fun k => (row r k).num)
      (fun k => (row r k).den beta gamma) (x r) (sum r) (if r + 1 < rows then sum (r + 1) else 0)
      (publicSum beta gamma words) (first r) (last r) i = 0) :
    total beta gamma (allTerms rows row words) = 0 := by
  let value := fun r k => (row r k).num * ((row r k).den beta gamma).inv
  have change (r : Nat) (hr : r < rows) : sumTo (x r) 12 = sumTo (value r) TERMS := by
    rw [show TERMS = 2 * 12 from rfl, ← pairs_sum]
    refine sumTo_congr fun i hi => ?_
    have pole (k : Nat) (hk : k < TERMS) := poles _ (mem_allTerms.2 (.inr ⟨r, hr, k, hk, rfl⟩))
    have e := h r hr i (by unfold LOOKUPS; omega)
    rw [lookup, ite_eq_left hi] at e
    exact (cleared_pair_eq_sum (pole (2 * i) (by unfold TERMS; omega))
      (pole (2 * i + 1) (by unfold TERMS; omega))).1 e
  have zero : sum 0 = 0 := by
    have e := h 0 pos 13 (by decide)
    simpa only [lookup, start, Nat.reduceLT, Nat.reduceEqDiff, ite_false, Semiring.one_mul] using e
  have all := running_sum_telescopes pos (change := fun r => sumTo (value r) TERMS)
    (pub := publicSum beta gamma words) zero fun r hr => by
      have e := h r hr 12 (by decide)
      simp only [lookup, Nat.reduceLT, ite_false, ite_true, change r hr, stop r hr] at e
      have wrap : sum ((r + 1) % rows) = if r + 1 < rows then sum (r + 1) else 0 := by
        by_cases inside : r + 1 < rows
        · rw [ite_eq_left inside, Nat.mod_eq_of_lt inside]
        · rw [ite_eq_right inside, show r + 1 = rows by omega, Nat.mod_self, zero]
      have := wrap.trans (Ef.sub_eq_zero e)
      split at this <;> rename_i c
      · rw [ite_eq_left c, this, Semiring.one_mul]
      · rw [ite_eq_right c, this, Semiring.zero_mul]
  rw [allTerms, total_append, total_flat, total_range]
  simp only [total_range]
  rw [← all, show sumTo (fun k => (publicTerm words k).num *
    ((publicTerm words k).den beta gamma).inv) 9 = publicSum beta gamma words from
      sumTo_congr fun k _ => Semiring.one_mul _]
  exact Semiring.add_comm _ _

/-! ## Addresses -/

/-- Cell `16 (row - memory_start) + k` of a memory row, as the bus computes it. -/
def cellAddress (l : Layout) (row k : Nat) : Ef :=
  16 * (row : Ef) - ((16 * l.memoryStart : Nat) : Ef) + (k : Ef)

theorem cellAddress_eq {l : Layout} {row : Nat} (k : Nat) (h : l.memoryStart ≤ row) :
    cellAddress l row k = ((16 * (row - l.memoryStart) + k : Nat) : Ef) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  simp only [cellAddress, Ef.natCast_add, Ef.natCast_mul]
  rw [show ((16 : Nat) : Ef) = 16 from rfl]
  grobner

/-- Every cell has one place in the memory rows: no address wraps around the modulus. -/
theorem memory_address_injective {l : Layout} (valid : l.Valid) {row row' k k' : Nat}
    (low : l.memoryStart ≤ row) (low' : l.memoryStart ≤ row') (high : row < l.rows)
    (high' : row' < l.rows) (hk : k < 16) (hk' : k' < 16)
    (h : cellAddress l row k = cellAddress l row' k') : row = row' ∧ k = k' := by
  have := valid.rows_le
  have := P_val
  rw [cellAddress_eq k low, cellAddress_eq k' low', Ef.natCast_inj (by omega) (by omega)] at h
  omega

/-! ## Kinds of rows -/

/-- The selectors that a lookup term reads, besides the index of the row. -/
def used : List Nat := [3, 4, 5, 6, 19, 20, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]

/-- The selectors in `used` that can be one in the same row. -/
def kinds : List (List Nat) :=
  [[], [3], [4], [5], [5, 6], [6], [9], [10], [11], [12], [13], [14], [15], [16], [17], [18],
    [18, 19], [18, 20]]

/-- The selectors of a kind of row. -/
def ofKind (K : List Nat) (i : Nat) : Ef := if K.contains i then 1 else 0

/-- `s` are the selectors of the kind `K`. -/
def IsKind (s : Nat → Ef) (K : List Nat) : Prop := ∀ i ∈ used, s i = ofKind K i

theorem block_range {l : Layout} (valid : l.Valid) {row : Nat} (_ : l.programStart ≤ row) :
    (l.block row = none ∧ l.usedRows ≤ row) ∨
      (l.block row = some Sel.MEMORY ∧ l.memoryStart ≤ row ∧ row < l.usedRows) ∨
      ∃ b, l.block row = some b ∧ 9 ≤ b ∧ b < 18 ∧ row < l.memoryStart := by
  have ⟨_, _, o₂, o₃, o₄, o₅, o₆, o₇, _⟩ := valid.order
  rcases l.block_cases row with ⟨c, e⟩ | ⟨_, c, e⟩ | ⟨_, c, e⟩ | ⟨_, c, e⟩ | ⟨_, c, e⟩ | ⟨_, c, e⟩ |
    ⟨_, c, e⟩ | ⟨low, c, e⟩ | ⟨high, e⟩
  rotate_left 7
  · exact .inr (.inl ⟨e, low, c⟩)
  · exact .inl ⟨e, high⟩
  all_goals exact .inr (.inr ⟨_, e, by omega⟩)

/-- Every row has one of these kinds. -/
theorem row_kind {l : Layout} (valid : l.Valid) (restarts : List Nat) (row : Nat) :
    ∃ K ∈ kinds, IsKind (markedAtRow l restarts row) K := by
  have order := valid.order
  have value (i : Nat) (h : i ∈ used) : markedAtRow l restarts row i = flag (l.isSet row i) := by
    have : i ≠ Sel.HASH_LAST ∧ i ≠ Sel.INDEX := by
      revert i
      decide
    rw [markedAtRow, ite_eq_right fun e => this.1 e.1, Layout.selectorsAtRow, ite_eq_right this.2]
  have program : ∀ i ∈ [9, 10, 11, 12, 13, 14, 15, 16, 17, 18], l.isSet row i ↔
      ¬row < 3 * l.permutations ∧ l.programStart ≤ row ∧ l.block row = some i := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩
  have pick (K : List Nat) (hK : K ∈ kinds)
      (low : ∀ i ∈ [3, 4, 5, 6, 19, 20], l.isSet row i ↔ K.contains i)
      (high : ∀ i ∈ [9, 10, 11, 12, 13, 14, 15, 16, 17, 18],
        (¬row < 3 * l.permutations ∧ l.programStart ≤ row ∧ l.block row = some i) ↔ K.contains i) :
      ∃ K ∈ kinds, IsKind (markedAtRow l restarts row) K := by
    refine ⟨K, hK, fun i hi => (value i hi).trans (flag_congr ?_)⟩
    rcases List.mem_append.1 (show i ∈ [3, 4, 5, 6, 19, 20] ++ _ from hi) with h | h
    · exact low i h
    · exact (program i h).trans (high i h)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
    Layout.isSet] at pick
  by_cases perm : row < 3 * l.permutations
  · simp only [perm, not_true, true_and, false_and, false_iff] at pick
    by_cases third : row % 3 = 2
    · by_cases hash : row / 3 < l.hash
      · exact pick [3] (by decide) (by simp; omega) (by decide)
      by_cases tape : row / 3 < l.hash + l.transcript
      · exact pick [4] (by decide) (by simp; omega) (by decide)
      by_cases first : row / 3 = l.hash + l.transcript
      · by_cases some : 0 < l.chain
        · exact pick [5] (by decide) (by simp; omega) (by decide)
        · exact pick [] (by decide) (by simp; omega) (by decide)
      by_cases last : row / 3 < l.hash + l.transcript + l.chain
      · exact pick [5, 6] (by decide) (by simp; omega) (by decide)
      · exact pick [6] (by decide) (by simp; omega) (by decide)
    · exact pick [] (by decide) (by simp; omega) (by decide)
  · simp only [perm, not_false_iff, true_and, false_and] at pick
    by_cases start : l.programStart ≤ row
    · simp only [start, true_and] at pick
      rcases block_range valid start with ⟨e, h⟩ | ⟨e, h⟩ | ⟨b, e, h⟩
      · rw [e] at pick
        exact pick [] (by decide) (by simp; omega) (by decide)
      · rw [e] at pick
        by_cases fixed : row = l.memoryStart
        · exact pick [18, 20] (by decide) (by simp; omega) (by decide)
        by_cases constant : row ≤ l.memoryStart + l.constants
        · exact pick [18, 19] (by decide) (by simp; omega) (by decide)
        · exact pick [18] (by decide) (by simp; omega) (by decide)
      · rw [e] at pick
        have : b ∈ [9, 10, 11, 12, 13, 14, 15, 16, 17] := by
          have small : b < 18 := h.2.1
          have big := h.1
          clear pick h e
          revert b
          decide
        refine pick [b] (by clear pick h e; revert b; decide) ?_ (by clear pick h e; revert b; decide)
        rw [show List.contains [b] 3 = false from by clear pick h e; revert b; decide,
          show List.contains [b] 4 = false from by clear pick h e; revert b; decide,
          show List.contains [b] 5 = false from by clear pick h e; revert b; decide,
          show List.contains [b] 6 = false from by clear pick h e; revert b; decide,
          show List.contains [b] 19 = false from by clear pick h e; revert b; decide,
          show List.contains [b] 20 = false from by clear pick h e; revert b; decide]
        simp only [Bool.false_eq_true, iff_false, true_and]
        omega
    · simp only [start, false_and] at pick
      exact pick [] (by decide) (by simp; omega) (by decide)

/-! ## What a slot can be in a row of each kind -/

/-- The first entry of the tuple of slot `k`. -/
def tag (s : Nat → Ef) (k : Nat) : Ef :=
  let base := s (Sel.BASE + 1)
  let reads := s Sel.TRANSCRIPT + s Sel.TO_CHAIN
  if k < 16 then 1 else if k = 16 then reads + base * 3 else if k = 17 then reads + base * 5
  else if k = 18 then reads + base * 4 else if k = 19 then reads
  else if k = 20 then program s * 2 + s Sel.CONSTANT * 2 + s Sel.HASH * 2 + s Sel.CHAIN * 3
  else if k = 21 then fold s * 3 + s Sel.CONSTANT * 2 + s Sel.HASH * 2 + s Sel.TO_CHAIN * 3
  else if k = 22 then fold s * 5 + s Sel.CONSTANT * 2 + s Sel.HASH * 2 + s Sel.CHAIN * 5
  else fold s * 4 + s Sel.CONSTANT * 2 + s Sel.TO_CHAIN * 4

theorem tag_eq (l : Layout) (s m n : Nat → Ef) {k : Nat} (hk : k < TERMS) :
    (term l s m n k).entry 0 = tag s k := by
  by_cases port : k < 16
  · rw [term, tag, ite_eq_left port, ite_eq_left port]
    rfl
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt port)
    have : j < 8 := by unfold TERMS at hk; omega
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    | j + 8 => omega

section
variable {l : Layout} {s : Nat → Ef} {K : List Nat}

private theorem IsKind.values (h : IsKind s K) :
    s 3 = ofKind K 3 ∧ s 4 = ofKind K 4 ∧ s 5 = ofKind K 5 ∧ s 6 = ofKind K 6 ∧
      s 19 = ofKind K 19 ∧ s 20 = ofKind K 20 ∧ s 9 = ofKind K 9 ∧ s 10 = ofKind K 10 ∧
      s 11 = ofKind K 11 ∧ s 12 = ofKind K 12 ∧ s 13 = ofKind K 13 ∧ s 14 = ofKind K 14 ∧
      s 15 = ofKind K 15 ∧ s 16 = ofKind K 16 ∧ s 17 = ofKind K 17 ∧ s 18 = ofKind K 18 := by
  simpa only [IsKind, used, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] using h

/-- The parts of a term without columns depend on the kind of the row alone. -/
theorem IsKind.closed (h : IsKind s K) (k : Nat) :
    portReads s k = portReads (ofKind K) k ∧ tag s k = tag (ofKind K) k ∧ fold s = fold (ofKind K) := by
  obtain ⟨h3, h4, h5, h6, h19, h20, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := h.values
  refine ⟨?_, ?_, ?_⟩
  · simp only [portReads, wired, fold, Sel.GATE, Sel.DOT, Sel.SBOX, Sel.EQUALITY, Sel.TRANSCRIPT,
      Sel.BASE, Sel.EXT, Sel.DIGITS, Nat.reduceAdd, h4, h9, h10, h11, h12, h13, h14, h15, h16, h17]
  · simp only [tag, program, leaf, wired, fold, Sel.GATE, Sel.DOT, Sel.SBOX, Sel.EQUALITY,
      Sel.TRANSCRIPT, Sel.TO_CHAIN, Sel.CHAIN, Sel.HASH, Sel.CONSTANT, Sel.BASE, Sel.EXT,
      Sel.DIGITS, Nat.reduceAdd, h3, h4, h5, h6, h9, h10, h11, h12, h13, h14, h15, h16, h17, h19]
  · simp only [fold, Sel.BASE, Sel.EXT, Nat.reduceAdd, h10, h12]

/-- The rows of the program are the ones of its blocks. -/
theorem IsKind.program (h : IsKind s K) :
    program s = program (ofKind K) ∧ wired s = wired (ofKind K) := by
  have v := fun i m => h i m
  constructor <;>
    simp only [Bus.program, leaf, wired, fold, Sel.GATE, Sel.DOT, Sel.SBOX, Sel.EQUALITY, Sel.BASE,
      Sel.EXT, Sel.DIGITS, Nat.reduceAdd, v 9 (by decide), v 10 (by decide), v 11 (by decide),
      v 12 (by decide), v 13 (by decide), v 14 (by decide), v 15 (by decide), v 16 (by decide),
      v 17 (by decide)]

/-- A memory row has no reads. A chain transition has none in its ports. Every other row
reads a port at most once. -/
private theorem port_kinds : ∀ K ∈ kinds, ∀ k < 16,
    (ofKind K 18 = 1 ∧ ofKind K 5 = 0 ∧ portReads (ofKind K) k = 0) ∨
    (ofKind K 18 = 0 ∧ ofKind K 5 = 1 ∧ portReads (ofKind K) k = 0) ∨
    (ofKind K 18 = 0 ∧ ofKind K 5 = 0 ∧
      (portReads (ofKind K) k = 0 ∨ portReads (ofKind K) k = 1)) := by decide +kernel

/-- The ports of a memory row have no other use. -/
private theorem cell_kinds : ∀ K ∈ kinds, ofKind K 18 = 1 →
    ofKind K 4 = 0 ∧ ofKind K 5 = 0 ∧ ofKind K 9 = 0 ∧ ofKind K 10 = 0 ∧ ofKind K 11 = 0 ∧
      ofKind K 12 = 0 ∧ ofKind K 13 = 0 ∧ ofKind K 14 = 0 ∧ ofKind K 15 = 0 ∧ ofKind K 16 = 0 ∧
      ofKind K 17 = 0 := by decide +kernel

/-- Only ports and reads of a rate have the tag of a memory cell. -/
private theorem memory_kinds : ∀ K ∈ kinds, ∀ k < TERMS, tag (ofKind K) k = 1 →
    k < 16 ∨ (k < 20 ∧ ofKind K 10 = 0 ∧
      (ofKind K 4 = 1 ∧ ofKind K 5 = 0 ∨ ofKind K 4 = 0 ∧ ofKind K 5 = 1)) := by decide +kernel

/-- A chain transition has no other use, except that it can be in a chain itself. -/
theorem chain_kinds : ∀ K ∈ kinds, ofKind K 5 = 1 →
    ofKind K 3 = 0 ∧ ofKind K 4 = 0 ∧ ofKind K 10 = 0 ∧ ofKind K 18 = 0 ∧ ofKind K 19 = 0 ∧
      fold (ofKind K) = 0 := by decide +kernel

/-- Only a fold and a chain transition have the tag of the start of a chain. -/
theorem start_slots : ∀ K ∈ kinds, ∀ k < TERMS, tag (ofKind K) k = 4 → k = 18 ∨ k = 23 := by
  decide +kernel

/-- In slot 18 it is the second tree of a base fold. In slot 23 it is a chain transition or
the first tree of a fold. -/
theorem start_kinds : ∀ K ∈ kinds,
    (tag (ofKind K) 18 = 4 → ofKind K 10 = 1 ∧ ofKind K 4 = 0 ∧ ofKind K 5 = 0) ∧
    (tag (ofKind K) 23 = 4 → ofKind K 19 = 0 ∧
      (ofKind K 5 = 1 ∧ fold (ofKind K) = 0 ∨ ofKind K 5 = 0 ∧ fold (ofKind K) = 1)) := by
  decide +kernel

theorem ofKind_bit (K : List Nat) (i : Nat) : ofKind K i = 0 ∨ ofKind K i = 1 := by
  unfold ofKind
  split
  · exact .inr rfl
  · exact .inl rfl

end

end Bus

/-! ## An accepted trace -/

/-- The main columns of all rows. They are base elements. -/
structure Trace where
  main : Nat → Nat → Fp

namespace Trace
variable (l : Layout) (restarts : List Nat) (T : Trace)

/-- The columns of row `r`. -/
def row (r i : Nat) : Ef := Ef.ofBase (T.main r i)
/-- The columns of the row after `r`. After the last row come zeros, because the shifted
kernel in `kernels` of `core/rvm/src/proof.rs` does not wrap around. -/
def next (r : Nat) : Nat → Ef := if r + 1 < l.rows then T.row (r + 1) else fun _ => 0
/-- Lookup term `k` of row `r`. -/
def term (r k : Nat) : Bus.Term := Bus.term l (markedAtRow l restarts r) (T.row r) (T.next l r) k
/-- All lookup terms, with those of the public words. -/
def terms (words : Nat → Fp) : List Bus.Term :=
  Bus.allTerms l.rows (T.term l restarts) fun i => Ef.ofBase (words i)
/-- Equation `i` of the chips in row `r`, for the claimed program digest. -/
def chip (program : Nat → Fp) (r i : Nat) : Ef :=
  Chips.equation (markedAtRow l restarts r) (T.row r) (T.next l r) (fun i => Ef.ofBase (program i))
    (hashEnd l restarts (markedAtRow l restarts r)) i

/-- What the constraints of a trace say without any challenge: every chip equation holds in
every row, and the multiplicities of every tuple on the bus cancel. Both
`Rvm.Trace.accepted_of_bivariate_constraints` and `Rvm.Trace.accepted_of_constraints` assume
`valid` and `restartsValid` and derive `chips` and `bus` from the batched constraints. The
first does not assume that a `beta` tells the tuples of the trace apart.
No theorem builds a trace that is accepted. -/
structure Accepted (program words : Nat → Fp) : Prop where
  valid : l.Valid
  restartsValid : RestartsValid l restarts
  chips : ∀ r < l.rows, ∀ i < Chips.COUNT, T.chip l restarts program r i = 0
  bus : Bus.AllBalanced (T.terms l restarts words)

/-- The value of memory cell `c`: port `c % 16` of memory row `c / 16`. -/
def memory (c : Nat) : Ef := port (T.row (l.memoryStart + c / 16)) (c % 16)

end Trace

namespace Trace
variable {l : Layout} {restarts : List Nat} {T : Trace} {program words : Nat → Fp}

theorem mem_terms {t : Bus.Term} : t ∈ T.terms l restarts words ↔
    (∃ i < 9, t = Bus.publicTerm (fun i => Ef.ofBase (words i)) i) ∨
      ∃ r < l.rows, ∃ k < Bus.TERMS, t = T.term l restarts r k := Bus.mem_allTerms

/-- A term with multiplicity `c` has a supplier, for `c = 1` a term that puts its tuple on
the bus, and for `c = -1` one that takes it. -/
theorem Accepted.supplier (h : T.Accepted l restarts program words) {c : Ef} {u : Bus.Term}
    (mem : u ∈ T.terms l restarts words) (one : u.num = c) {S : Bus.Term → Prop}
    (kinds : ∀ t ∈ T.terms l restarts words, Bus.Same t.entry u.entry →
      (t.num = 0 ∨ t.num = c) ∨ S t) (unit : c ≠ 0 := by decide) :
    ∃ t ∈ T.terms l restarts words, Bus.Same t.entry u.entry ∧ S t := by
  refine Bus.supplier h.bus ?_ unit mem one kinds
  have := h.valid.rows_le
  have := P_val
  rw [terms, Bus.allTerms_length, Bus.TERMS]
  omega

/-! ### The batched constraints -/

/-- All selectors but the mark of a restart and the index are the ones of the layout. -/
theorem selector_eq (l : Layout) (restarts : List Nat) (r : Nat) {i : Nat}
    (h : i ≠ Sel.HASH_LAST ∧ i ≠ Sel.INDEX) :
    markedAtRow l restarts r i = flag (l.isSet r i) := by
  rw [markedAtRow, ite_eq_right fun e => h.1 e.1, Layout.selectorsAtRow, ite_eq_right h.2]

/-- `generic_constraints` in row `r`, with powers of one challenge as coefficients. `x r k`
is the sum of pair `k` and `sum r` the running sum, which are columns after `gamma`. -/
def constraint (l : Layout) (restarts : List Nat) (T : Trace) (program words : Nat → Fp)
    (beta gamma : Ef) (x : Nat → Nat → Ef) (sum : Nat → Ef) (alpha : Ef) (r : Nat) : Ef :=
  let s := markedAtRow l restarts r
  Bus.rowConstraint s (T.row r) (T.next l r) (fun i => Ef.ofBase (program i)) (hashEnd l restarts s)
    (Bus.lookup (fun k => (T.term l restarts r k).num)
      (fun k => (T.term l restarts r k).den beta gamma) (x r) (sum r)
      (if r + 1 < l.rows then sum (r + 1) else 0)
      (Bus.publicSum beta gamma fun i => Ef.ofBase (words i)) (s Sel.FIRST) (s Sel.LAST)) alpha

/-- For one `beta`, and for each of `9 + 24 rows` values of `gamma`, which are not poles, there are
lookup columns with which the constraint of every row vanishes at 82 values of `alpha`. Then all
chip equations hold, and the bus is balanced at this `beta`. -/
private theorem balanced_of_constraints {beta : Ef} {gammas : List Ef} (nodup : gammas.Nodup)
    (enough : 9 + l.rows * Bus.TERMS ≤ gammas.length)
    (poles : ∀ gamma ∈ gammas, ∀ t ∈ T.terms l restarts words, t.den beta gamma ≠ 0)
    (h : ∀ gamma ∈ gammas, ∃ x sum, ∃ alphas : List Ef, alphas.Nodup ∧ 82 ≤ alphas.length ∧
      ∀ alpha ∈ alphas, ∀ r < l.rows,
        T.constraint l restarts program words beta gamma x sum alpha r = 0) :
    (∀ r < l.rows, ∀ i < Chips.COUNT, T.chip l restarts program r i = 0) ∧
      Bus.Balanced beta gammas (T.terms l restarts words) := by
  have pos : 0 < l.rows := Nat.two_pow_pos _
  have all : ∀ gamma ∈ gammas, ∃ (x : Nat → Nat → Ef) (sum : Nat → Ef), ∀ r < l.rows,
      (∀ i < Chips.COUNT, T.chip l restarts program r i = 0) ∧
      ∀ i < Bus.LOOKUPS, Bus.lookup (fun k => (T.term l restarts r k).num)
        (fun k => (T.term l restarts r k).den beta gamma) (x r) (sum r)
        (if r + 1 < l.rows then sum (r + 1) else 0)
        (Bus.publicSum beta gamma fun i => Ef.ofBase (words i))
        (markedAtRow l restarts r Sel.FIRST) (markedAtRow l restarts r Sel.LAST) i = 0 := by
    intro gamma mem
    obtain ⟨x, sum, alphas, distinct, many, zero⟩ := h gamma mem
    refine ⟨x, sum, fun r hr => ?_⟩
    simp only [constraint, Bus.row_constraint_eq_batch] at zero
    have each := batch_roots (n := Chips.COUNT + Bus.LOOKUPS) distinct many fun alpha m =>
      zero alpha m r hr
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have e := each i (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))
      rwa [ite_eq_left hi] at e
    · have e := each (Chips.COUNT + i) (Nat.add_lt_add_left hi _)
      rwa [ite_eq_right (by omega), Nat.add_sub_cancel_left] at e
  refine ⟨fun r hr i hi => ?_,
    ⟨nodup, by rw [terms, Bus.allTerms_length]; exact enough, poles, fun gamma mem => ?_⟩⟩
  · match gammas, enough, all with
    | gamma :: _, _, all =>
      obtain ⟨_, _, each⟩ := all gamma List.mem_cons_self
      exact (each r hr).1 i hi
    | [], enough, _ => exact absurd enough (by rw [List.length_nil]; omega)
  · obtain ⟨x, sum, each⟩ := all gamma mem
    refine Bus.lookups_cancel pos (poles gamma mem) ?_ (fun r _ => ?_) fun r hr => (each r hr).2
    · exact (selector_eq l restarts 0 (by decide)).trans (flag_true rfl)
    · exact selector_eq l restarts r (by decide)

/-- A trace is accepted if its constraints hold at enough challenges: for one `beta` that tells
its tuples apart and for each of `9 + 24 rows` values of `gamma`, which are not poles, there are
lookup columns with which the constraint of every row vanishes at 82 values of `alpha`. -/
theorem accepted_of_constraints (valid : l.Valid) (restartsValid : RestartsValid l restarts)
    {beta : Ef} {gammas : List Ef} (nodup : gammas.Nodup)
    (enough : 9 + l.rows * Bus.TERMS ≤ gammas.length)
    (poles : ∀ gamma ∈ gammas, ∀ t ∈ T.terms l restarts words, t.den beta gamma ≠ 0)
    (apart : Bus.Separates beta (T.terms l restarts words))
    (h : ∀ gamma ∈ gammas, ∃ x sum, ∃ alphas : List Ef, alphas.Nodup ∧ 82 ≤ alphas.length ∧
      ∀ alpha ∈ alphas, ∀ r < l.rows,
        T.constraint l restarts program words beta gamma x sum alpha r = 0) :
    T.Accepted l restarts program words :=
  have ⟨chips, balanced⟩ := balanced_of_constraints nodup enough poles h
  ⟨valid, restartsValid, chips, Bus.tuples_cancel balanced apart⟩

/-- A trace is accepted if its constraints hold for seven values of `beta` for each of its
`9 + 24 rows` terms. Each `beta` has its own values of `gamma`, as many as there are terms and
none of them a pole, and each `gamma` its own lookup columns and 82 values of `alpha`. Nothing is
assumed about the fingerprints of the tuples. -/
theorem accepted_of_bivariate_constraints (valid : l.Valid)
    (restartsValid : RestartsValid l restarts) {betas : List Ef} (nodup : betas.Nodup)
    (enough : 7 * (9 + l.rows * Bus.TERMS) ≤ betas.length)
    (h : ∀ beta ∈ betas, ∃ gammas : List Ef, gammas.Nodup ∧
      9 + l.rows * Bus.TERMS ≤ gammas.length ∧
      (∀ gamma ∈ gammas, ∀ t ∈ T.terms l restarts words, t.den beta gamma ≠ 0) ∧
      ∀ gamma ∈ gammas, ∃ x sum, ∃ alphas : List Ef, alphas.Nodup ∧ 82 ≤ alphas.length ∧
        ∀ alpha ∈ alphas, ∀ r < l.rows,
          T.constraint l restarts program words beta gamma x sum alpha r = 0) :
    T.Accepted l restarts program words := by
  have each : ∀ beta ∈ betas, (∀ r < l.rows, ∀ i < Chips.COUNT, T.chip l restarts program r i = 0) ∧
      ∃ gammas, Bus.Balanced beta gammas (T.terms l restarts words) := fun beta mem =>
    have ⟨gammas, distinct, many, poles, zero⟩ := h beta mem
    have ⟨chips, balanced⟩ := balanced_of_constraints distinct many poles zero
    ⟨chips, gammas, balanced⟩
  refine ⟨valid, restartsValid, ?_, Bus.tuples_cancel_of_betas nodup ?_ fun beta mem =>
    (each beta mem).2⟩
  · match betas, enough, each with
    | beta :: _, _, each => exact (each beta List.mem_cons_self).1
    | [], enough, _ => exact absurd enough (by rw [List.length_nil]; omega)
  · rw [terms, Bus.allTerms_length]
    omega

/-! ### Selectors of a row -/

theorem flag_one {p : Prop} [Decidable p] (h : flag p = 1) : p :=
  Classical.byContradiction fun n => Ef.zero_ne_one ((flag_false n).symm.trans h)

/-- The equations of a permutation row. -/
theorem chip_permutation (valid : l.Valid) {r : Nat} (perm : r < 3 * l.permutations) (i : Nat) :
    T.chip l restarts program r i =
      flag (r % 3 = 0) * Poseidon2.firstEquation (T.row r) (T.next l r) i +
      flag (r % 3 = 1) * Poseidon2.secondEquation (T.row r) (T.next l r) i +
      flag (r % 3 = 2) * (Poseidon2.thirdEquation (T.row r) i +
        piece 36 4 (Chips.placed (T.row r) (T.next l r)) i +
        piece 40 12 (Chips.flags (markedAtRow l restarts r) (T.row r)) i) +
      piece 52 4 (Chips.capacityEquation (markedAtRow l restarts r)
        (Chips.thirdRow (T.row r) (T.next l r))) i +
      hashEnd l restarts (markedAtRow l restarts r) *
        piece 56 4 (fun i => T.row r (36 + i) - Ef.ofBase (program i)) i := by
  have order := valid.order
  have third (j : Nat) (hj : j < 3) : markedAtRow l restarts r j = flag (r % 3 = j) := by
    rw [selector_eq _ _ _ (by unfold Sel.HASH_LAST Sel.INDEX; omega)]
    match j with
    | 0 | 1 | 2 => exact flag_congr ⟨fun h => h.2, fun h => ⟨perm, h⟩⟩
    | j + 3 => omega
  have zero : ∀ j ∈ [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], markedAtRow l restarts r j = 0 := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [selector_eq _ _ _ (by decide)] <;> refine flag_false ?_
    iterate 10 exact fun h => h.1 perm
    · show ¬(l.memoryStart + 1 ≤ r ∧ r ≤ l.memoryStart + l.constants)
      omega
    · show ¬r = l.memoryStart
      omega
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at zero
  obtain ⟨h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := zero
  rw [chip, Chips.equation, Chips.folds_absent h9 h11 h10 h12, third 0 (by decide),
    third 1 (by decide), third 2 (by decide)]
  simp only [Sel.DIGITS, Sel.EQUALITY, Sel.DOT, Sel.SBOX, Sel.GATE, Sel.FIXED, Sel.CONSTANT, h13,
    h14, h15, h16, h17, h19, h20, Semiring.zero_mul, Semiring.add_zero]

/-- The equations of the other rows. -/
theorem chip_program (valid : l.Valid) (hr : RestartsValid l restarts) {r : Nat} (lt : r < l.rows)
    (perm : ¬r < 3 * l.permutations) (i : Nat) :
    T.chip l restarts program r i =
      Chips.folds (markedAtRow l restarts r) (T.row r) (T.next l r) i +
      flag (l.isSet r Sel.DIGITS) * piece 0 47 (Digits.equation (T.row r)) i +
      flag (l.isSet r Sel.EQUALITY) * piece 0 8 (Chips.equality (T.row r)) i +
      flag (l.isSet r Sel.DOT) * piece 0 2 (Chips.dot (T.row r)) i +
      flag (l.isSet r Sel.SBOX) * piece 0 8 (Chips.sbox (T.row r)) i +
      flag (l.isSet r Sel.GATE) * piece 0 4 (Chips.gate (T.row r)) i +
      flag (l.isSet r Sel.FIXED) * piece 0 4 (Chips.fixed (T.row r)) i +
      flag (l.isSet r Sel.CONSTANT) * piece 0 16 (Chips.constant (T.row r)) i := by
  have order := valid.order
  have turn_lt (b : Nat) (hb : b < l.transcript) : turn l b < 3 * l.permutations := by
    unfold turn
    omega
  have zero : ∀ j ∈ [0, 1, 2, 3, 4, 5, 6, 7], markedAtRow l restarts r j = 0 := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [selector_eq _ _ _ (by decide)] <;> refine flag_false ?_
    iterate 3 exact fun h => perm h.1
    iterate 5 exact fun h => perm h.1.1
  have last : markedAtRow l restarts r Sel.HASH_LAST = 0 := by
    rw [markedAtRow, ite_eq_right, Layout.selectorsAtRow, ite_eq_right (by decide)]
    · exact flag_false fun h => perm h.1.1
    · rintro ⟨-, m⟩
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 m
      exact perm (turn_lt b (hr.2 b hb))
  have stop : hashEnd l restarts (markedAtRow l restarts r) = 0 := by
    rw [(hash_end_exact valid hr).2 r lt, ite_eq_right]
    exact fun e => perm (e ▸ turn_lt 0 valid.2.2.2.1)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at zero
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := zero
  have capacity : piece 52 4 (Chips.capacityEquation (markedAtRow l restarts r)
      (Chips.thirdRow (T.row r) (T.next l r))) i = 0 := by
    refine piece_zero fun j _ => ?_
    simp only [Chips.capacityEquation, Sel.TO_CHAIN, Sel.HASH, Sel.TRANSCRIPT, Sel.HASH_FIRST, h3,
      h4, h5, h7, last]
    split <;> grobner
  rw [chip, Chips.equation, capacity, stop, h0, h1, h2]
  simp only [selector_eq l restarts r (i := Sel.DIGITS) (by decide),
    selector_eq l restarts r (i := Sel.EQUALITY) (by decide),
    selector_eq l restarts r (i := Sel.DOT) (by decide),
    selector_eq l restarts r (i := Sel.SBOX) (by decide),
    selector_eq l restarts r (i := Sel.GATE) (by decide),
    selector_eq l restarts r (i := Sel.FIXED) (by decide),
    selector_eq l restarts r (i := Sel.CONSTANT) (by decide), Semiring.zero_mul, Ef.zero_add]

/-- The equations of a row after the folds: those of its block, and of the fixed and
constant cells. -/
theorem chip_block (valid : l.Valid) (hr : RestartsValid l restarts) {r b : Nat} (lt : r < l.rows)
    (start : l.programStart ≤ r) (block : l.block r = some b) (rest : 13 ≤ b) (i : Nat) :
    T.chip l restarts program r i =
      flag (b = 13) * piece 0 47 (Digits.equation (T.row r)) i +
      flag (b = 14) * piece 0 8 (Chips.equality (T.row r)) i +
      flag (b = 15) * piece 0 2 (Chips.dot (T.row r)) i +
      flag (b = 16) * piece 0 8 (Chips.sbox (T.row r)) i +
      flag (b = 17) * piece 0 4 (Chips.gate (T.row r)) i +
      flag (r = l.memoryStart) * piece 0 4 (Chips.fixed (T.row r)) i +
      flag (l.memoryStart + 1 ≤ r ∧ r ≤ l.memoryStart + l.constants) *
        piece 0 16 (Chips.constant (T.row r)) i := by
  have order := valid.order
  have perm : ¬r < 3 * l.permutations := by omega
  have set (j : Nat) (h : ¬r < 3 * l.permutations ∧ l.programStart ≤ r ∧ l.block r = some j ↔
      l.isSet r j) : flag (l.isSet r j) = flag (b = j) :=
    flag_congr (h.symm.trans ⟨fun ⟨_, _, e⟩ => Option.some.inj (block.symm.trans e),
      fun e => ⟨perm, start, block.trans (congrArg some e)⟩⟩)
  have fold (j : Nat) (hj : j < 13 ∧ j ≠ Sel.HASH_LAST) (h : ¬r < 3 * l.permutations ∧
      l.programStart ≤ r ∧ l.block r = some j ↔ l.isSet r j) : markedAtRow l restarts r j = 0 := by
    rw [selector_eq _ _ _ ⟨hj.2, by unfold Sel.INDEX; omega⟩, set j h, flag_false (by omega)]
  rw [chip_program valid hr lt perm, Chips.folds_absent (fold 9 (by decide) Iff.rfl)
    (fold 11 (by decide) Iff.rfl) (fold 10 (by decide) Iff.rfl) (fold 12 (by decide) Iff.rfl),
    set Sel.DIGITS Iff.rfl, set Sel.EQUALITY Iff.rfl, set Sel.DOT Iff.rfl, set Sel.SBOX Iff.rfl,
    set Sel.GATE Iff.rfl, Ef.zero_add]
  rfl

theorem next_eq {r : Nat} (h : r + 1 < l.rows) : T.next l r = T.row (r + 1) := ite_eq_left h

/-- The number of the permutation that a third row ends. -/
theorem index_eq {r : Nat} (third : r % 3 = 2) :
    Bus.index (markedAtRow l restarts r) = ((r / 3 : Nat) : Ef) := by
  have inverse : Ef.ofBase Bus.THIRD * 3 = 1 := by decide
  show Ef.ofBase Bus.THIRD * (r : Ef) - 2 * Ef.ofBase Bus.THIRD = _
  rw [show (r : Ef) = ((3 * (r / 3) + 2 : Nat) : Ef) from congrArg _ (by omega), Ef.natCast_add,
    Ef.natCast_mul, show ((3 : Nat) : Ef) = 3 from rfl, show ((2 : Nat) : Ef) = 2 from rfl]
  grobner

/-- A chain transition is the third row of a permutation. -/
theorem third_of_chain {r : Nat} (chain : markedAtRow l restarts r Sel.TO_CHAIN = 1) :
    r < 3 * l.permutations ∧ r % 3 = 2 :=
  (flag_one ((selector_eq l restarts r (by decide)).symm.trans chain) : l.isSet r Sel.TO_CHAIN).1

/-- In every third row of a permutation, the equations of its flags hold, and those that
place the digest of a tree node in the next input. -/
theorem Accepted.third_row (h : T.Accepted l restarts program words) {r : Nat}
    (third : r < 3 * l.permutations ∧ r % 3 = 2) :
    (∀ i < 12, Chips.flags (markedAtRow l restarts r) (T.row r) i = 0) ∧
      ∀ i < 4, Chips.placed (T.row r) (T.next l r) i = 0 := by
  have order := h.valid.order
  constructor <;> intro i hi
  · have e := h.chips r (by omega) (40 + i) (by unfold Chips.COUNT; omega)
    rw [chip_permutation h.valid third.1, flag_false (by omega), flag_false (by omega),
      flag_true third.2, piece_off _ (by omega), piece_at _ hi, piece_off _ (by omega),
      piece_off _ (by omega), Poseidon2.thirdEquation, piece_off _ (by omega),
      piece_off _ (by omega)] at e
    grobner
  · have e := h.chips r (by omega) (36 + i) (by unfold Chips.COUNT; omega)
    rw [chip_permutation h.valid third.1, flag_false (by omega), flag_false (by omega),
      flag_true third.2, piece_at _ hi, piece_off _ (by omega), piece_off _ (by omega),
      piece_off _ (by omega), Poseidon2.thirdEquation, piece_off _ (by omega),
      piece_off _ (by omega)] at e
    grobner

/-- The two flags of the next permutation in a chain. -/
theorem Accepted.stop (h : T.Accepted l restarts program words) {r : Nat}
    (third : r < 3 * l.permutations ∧ r % 3 = 2) :
    (T.row r 61 = 0 ∨ T.row r 61 = 1) ∧
      (Bus.stop (T.row r) = 0 ∨ Bus.stop (T.row r) = 1) := by
  have flags := (h.third_row third).1
  have absorb := flags 0 (by decide)
  have node := flags 1 (by decide)
  have both := flags 2 (by decide)
  simp only [Chips.flags, List.getD_cons_zero, List.getD_cons_succ] at absorb node both
  have bit {x : Ef} (e : x * (x - 1) = 0) : x = 0 ∨ x = 1 :=
    (Ef.mul_eq_zero e).imp_right Ef.sub_eq_zero
  refine ⟨bit node, ?_⟩
  unfold Bus.stop
  rcases bit absorb with a | a <;> rcases bit node with b | b <;> rw [a, b] at both ⊢
  · exact .inr (by grobner)
  · exact .inl (by grobner)
  · exact .inl (by grobner)
  · exact absurd both (by decide)

/-- A chain that starts is of one of the two leaf kinds, because a fold asked for it. -/
theorem Accepted.start (h : T.Accepted l restarts program words) {r : Nat} (hr : r < l.rows)
    (chain : markedAtRow l restarts r Sel.TO_CHAIN = 1) (stop : Bus.stop (T.row r) = 1) :
    T.row r 59 = 0 ∨ T.row r 59 = 1 := by
  obtain ⟨K, hK, kind⟩ := Bus.row_kind h.valid restarts r
  have s := fun i m => kind i m
  replace chain : markedAtRow l restarts r 5 = 1 := chain
  have ⟨_, _, _, _, constant, fold⟩ :=
    Bus.chain_kinds K hK ((s 5 (by decide)).symm.trans chain)
  rw [← s 19 (by decide)] at constant
  rw [← (kind.closed 0).2.2] at fold
  let u := T.term l restarts r 23
  have num : u.num = 1 := by
    show markedAtRow l restarts r 19 - Bus.fold _ + markedAtRow l restarts r 5 * Bus.stop _ = 1
    rw [constant, fold, chain, stop]
    decide
  have tag : u.entry 0 = 4 := by
    rw [show u.entry 0 = _ from Bus.tag_eq l _ _ _ (by decide)]
    show Bus.fold _ * 4 + markedAtRow l restarts r 19 * 2 + markedAtRow l restarts r 5 * 4 = 4
    rw [constant, fold, chain]
    decide
  have kindEntry : u.entry 3 = T.row r 59 := by
    show Bus.fold _ * _ + markedAtRow l restarts r 19 * _ +
      markedAtRow l restarts r 5 * T.row r 59 = T.row r 59
    rw [constant, fold, chain]
    grobner
  obtain ⟨t, _, same, bit⟩ := h.supplier (u := u) (mem_terms.2 (.inr ⟨r, hr, 23, by decide, rfl⟩))
    num (S := fun t => t.entry 3 = 0 ∨ t.entry 3 = 1) fun t mem same => by
      have first : t.entry 0 = 4 := (same 0 (by decide)).trans tag
      rcases mem_terms.1 mem with ⟨i, _, rfl⟩ | ⟨r', hr', k, hk, rfl⟩
      · exact absurd first (by show (1 : Ef) ≠ 4; decide)
      obtain ⟨K', hK', kind'⟩ := Bus.row_kind h.valid restarts r'
      have s' := fun i m => kind' i m
      rw [show (T.term l restarts r' k).entry 0 = _ from Bus.tag_eq l _ _ _ hk,
        (kind'.closed k).2.1] at first
      have baseBit := Bus.ofKind_bit K' 10
      rcases Bus.start_slots K' hK' k hk first with rfl | rfl
      · have ⟨base, tape, chain'⟩ := (Bus.start_kinds K' hK').1 first
        rw [← s' _ (by decide)] at base tape chain'
        refine .inr (.inr ?_)
        show (markedAtRow l restarts r' 4 + markedAtRow l restarts r' 5) * _ +
          markedAtRow l restarts r' 10 * markedAtRow l restarts r' 10 = 1
        rw [base, tape, chain']
        grobner
      · have ⟨constant', use⟩ := (Bus.start_kinds K' hK').2 first
        rw [← s' _ (by decide), ← (kind'.closed 0).2.2] at use
        rw [← s' _ (by decide)] at constant' baseBit
        rcases use with ⟨chain', fold'⟩ | ⟨chain', fold'⟩
        · refine .inl ?_
          show markedAtRow l restarts r' 19 - Bus.fold _ +
            markedAtRow l restarts r' 5 * Bus.stop _ = 0 ∨ markedAtRow l restarts r' 19 -
              Bus.fold _ + markedAtRow l restarts r' 5 * Bus.stop _ = 1
          rw [constant', fold', chain']
          rcases (h.stop (third_of_chain chain')).2 with e | e <;> rw [e]
          · exact .inl (by decide)
          · exact .inr (by decide)
        · refine .inr ?_
          show Bus.fold _ * markedAtRow l restarts r' 10 + markedAtRow l restarts r' 19 * _ +
            markedAtRow l restarts r' 5 * _ = 0 ∨ Bus.fold _ * markedAtRow l restarts r' 10 +
              markedAtRow l restarts r' 19 * _ + markedAtRow l restarts r' 5 * _ = 1
          rw [constant', fold', chain']
          rcases baseBit with e | e <;> rw [e]
          · exact .inl (by grobner)
          · exact .inr (by grobner)
  rw [← kindEntry, ← same 3 (by decide)]
  exact bit

/-- Slot `k` of row `r` puts the cell of port `k` of a memory row on the bus. -/
private def Supplies (l : Layout) (T : Trace) (t : Bus.Term) : Prop :=
  ∃ r k, l.memoryStart ≤ r ∧ r < l.usedRows ∧ k < 16 ∧ t.entry 1 = Bus.cellAddress l r k ∧
    t.entry 2 = T.row r (3 * k) ∧ t.entry 3 = T.row r (3 * k + 1) ∧ t.entry 4 = T.row r (3 * k + 2)

private theorem memory_row (valid : l.Valid) {r : Nat} (h : markedAtRow l restarts r 18 = 1) :
    l.memoryStart ≤ r ∧ r < l.usedRows := by
  have ⟨_, start, e⟩ : l.isSet r 18 := flag_one ((selector_eq l restarts r (by decide)).symm.trans h)
  rcases Bus.block_range valid start with ⟨n, _⟩ | ⟨_, h⟩ | ⟨b, eq, _, lt, _⟩
  · rw [n] at e
    exact absurd e (by decide)
  · exact h
  · rw [eq] at e
    have := Option.some.inj e
    omega

/-- A tuple with the tag of memory is a cell, or its multiplicity is zero or one. -/
private theorem Accepted.memory_terms (h : T.Accepted l restarts program words) {t : Bus.Term}
    (mem : t ∈ T.terms l restarts words) (first : t.entry 0 = 1) :
    (t.num = 0 ∨ t.num = 1) ∨ Supplies l T t := by
  rcases mem_terms.1 mem with ⟨i, _, rfl⟩ | ⟨r, hr, k, hk, rfl⟩
  · exact .inl (.inr rfl)
  obtain ⟨K, hK, kind⟩ := Bus.row_kind h.valid restarts r
  have s := fun i m => kind i m
  have reads := (kind.closed k).1
  rw [show (T.term l restarts r k).entry 0 = _ from Bus.tag_eq l _ _ _ hk, (kind.closed k).2.1]
    at first
  by_cases port : k < 16
  · have e : T.term l restarts r k = Bus.portTerm l (markedAtRow l restarts r) (T.row r)
        (T.next l r) k := by rw [term, Bus.term, ite_eq_left port]
    rw [e]
    simp only [Bus.portTerm, reads]
    rcases Bus.port_kinds K hK k port with ⟨cell, chain, none⟩ | ⟨cell, chain, none⟩ |
      ⟨cell, chain, bit⟩
    · refine .inr ?_
      have ⟨h4, h5, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := Bus.cell_kinds K hK cell
      rw [← s _ (by decide)] at h4 h5 h9 h10 h11 h12 h13 h14 h15 h16 h17 cell
      have ⟨low, high⟩ := memory_row h.valid cell
      have zero : (if k < 2 then markedAtRow l restarts r Sel.TO_CHAIN else 0) = 0 := by
        split
        · exact h5
        · rfl
      refine ⟨r, k, low, high, port, ?_, ?_, ?_, ?_⟩ <;>
        simp only [zero, Bus.tuple, List.getD_cons_zero, List.getD_cons_succ]
      · simp only [Bus.portAddress, Bus.wired, Bus.fold, Sel.MEMORY, Sel.GATE, Sel.DOT, Sel.SBOX,
          Sel.TRANSCRIPT, Sel.EQUALITY, Sel.BASE, Sel.EXT, Sel.DIGITS, Nat.reduceAdd, h4, h9, h10,
          h11, h12, h13, h14, h15, h16, h17, cell]
        rw [show markedAtRow l restarts r Sel.INDEX = (r : Ef) from rfl, Bus.cellAddress]
        have zeros : (if k < 12 then (0 : Ef) + 0 + 0 else 0 + 0) = 0 := by split <;> decide
        have zeros' (x : Ef) : (if k < 12 then (0 : Ef) else 0 * x) = 0 := by
          split
          · rfl
          · exact Semiring.zero_mul _
        rw [zeros, zeros']
        grobner
      all_goals grobner
    · refine .inl ?_
      rw [← s _ (by decide)] at chain cell
      rw [none, show markedAtRow l restarts r Sel.MEMORY = 0 from cell,
        show markedAtRow l restarts r Sel.TO_CHAIN = 1 from chain]
      by_cases low : k < 2
      · rw [ite_eq_left low]
        rcases (h.stop (third_of_chain chain)).2 with e | e
        · exact .inl (by rw [e]; grobner)
        · rcases h.start hr chain e with b | b <;> rw [e, b]
          · exact .inl (by grobner)
          · exact .inr (by grobner)
      · rw [ite_eq_right low]
        exact .inl (by grobner)
    · refine .inl ?_
      rw [← s _ (by decide)] at chain cell
      rw [show markedAtRow l restarts r Sel.MEMORY = 0 from cell,
        show markedAtRow l restarts r Sel.TO_CHAIN = 0 from chain]
      have zero (x y : Ef) : (if k < 2 then 0 * x * y else 0) = 0 := by split <;> grobner
      rw [zero]
      rcases bit with b | b <;> rw [b]
      · exact .inl (by grobner)
      · exact .inr (by grobner)
  · have ⟨lt, base, kinds⟩ := (Bus.memory_kinds K hK k hk first).resolve_left port
    have num : (T.term l restarts r k).num = markedAtRow l restarts r 4 +
        markedAtRow l restarts r 5 - markedAtRow l restarts r 5 * T.row r 61 := by
      rw [← s _ (by decide)] at base
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt port)
      have : j < 4 := by omega
      have e : markedAtRow l restarts r (Sel.BASE + 1) = 0 := base
      match j with
      | 0 | 1 | 2 =>
        simp only [term, Bus.term, Nat.reduceLT, ite_false, Nat.reduceAdd, Bus.otherTerm, e,
          Bus.rateTerm, Sel.TRANSCRIPT, Sel.TO_CHAIN]
        grobner
      | 3 => rfl
      | j + 4 => omega
    rw [num]
    rw [← s _ (by decide), ← s _ (by decide)] at kinds
    refine .inl ?_
    rcases kinds with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
    · exact .inr (by grobner)
    · rcases (h.stop (third_of_chain b)).1 with e | e <;> rw [e]
      · exact .inr (by grobner)
      · exact .inl (by grobner)

/-- Every read of the memory bus has the value of its cell. A term with multiplicity one
and the tag of memory names a cell below the size of the memory, and its three lanes are
the lanes of that cell. -/
theorem Accepted.memory_bus_coherent (h : T.Accepted l restarts program words) {t : Bus.Term}
    (mem : t ∈ T.terms l restarts words) (read : t.num = 1) (tag : t.entry 0 = 1) :
    ∃ c < 16 * l.memory, t.entry 1 = (c : Ef) ∧
      t.entry 2 + Ef.U * t.entry 3 + Ef.U2 * t.entry 4 = T.memory l c := by
  obtain ⟨u, _, same, r, k, low, high, hk, address, h2, h3, h4⟩ := h.supplier mem read
    (S := Supplies l T) fun u mu same => h.memory_terms mu ((same 0 (by decide)).trans tag)
  have : l.usedRows = l.memoryStart + l.memory := rfl
  refine ⟨16 * (r - l.memoryStart) + k, by omega, ?_, ?_⟩
  · rw [← same 1 (by decide), address, Bus.cellAddress_eq k low]
  · rw [← same 2 (by decide), ← same 3 (by decide), ← same 4 (by decide), h2, h3, h4, memory,
      show l.memoryStart + (16 * (r - l.memoryStart) + k) / 16 = r by omega,
      show (16 * (r - l.memoryStart) + k) % 16 = k by omega]
    rfl

/-! ### What the bus says about ports -/

/-- A port with one reader and the address `a` has the value of cell `a`. -/
theorem Accepted.port_read (h : T.Accepted l restarts program words) {r k : Nat} (hr : r < l.rows)
    (hk : k < 16) (cell : markedAtRow l restarts r Sel.MEMORY = 0)
    (chain : markedAtRow l restarts r Sel.TO_CHAIN = 0)
    (reads : Bus.portReads (markedAtRow l restarts r) k = 1) {a : Fp}
    (address : Bus.portAddress l (markedAtRow l restarts r) (T.row r) k = Ef.ofBase a) :
    a.val < 16 * l.memory ∧ port (T.row r) k = T.memory l a.val := by
  have zero (x y : Ef) : (if k < 2 then 0 * x * y else 0) = 0 := by split <;> grobner
  have off : (if k < 2 then (0 : Ef) else 0) = 0 := by split <;> rfl
  obtain ⟨c, lt, e, value⟩ := h.memory_bus_coherent (t := T.term l restarts r k)
    (mem_terms.2 (.inr ⟨r, hr, k, by unfold Bus.TERMS; omega, rfl⟩))
    (by
      rw [term, Bus.term, ite_eq_left hk]
      simp only [Bus.portTerm, reads, cell, chain, zero]
      grobner)
    (by rw [show (T.term l restarts r k).entry 0 = _ from Bus.tag_eq l _ _ _
          (by unfold Bus.TERMS; omega), Bus.tag, ite_eq_left hk])
  rw [term, Bus.term, ite_eq_left hk] at e value
  simp only [Bus.portTerm, chain, off, Bus.tuple, List.getD_cons_zero, List.getD_cons_succ,
    address] at e value
  have small : 16 * l.memory < P := by
    have := h.valid.2.2.2.2.2.2.2.1
    simp only [Layout.PORTS, Layout.MAX_CELLS] at this
    have := P_val
    omega
  have : c = a.val := by
    refine (Ef.natCast_inj (by omega) a.val_lt).1 ?_
    rw [Ef.ofBase_val, ← e]
    grobner
  subst this
  refine ⟨lt, ?_⟩
  rw [← value, port, triple]
  grobner

private theorem memory_at {r k : Nat} (hk : k < 16) :
    T.memory l (16 * r + k) = port (T.row (l.memoryStart + r)) k := by
  rw [memory, show (16 * r + k) / 16 = r by omega, show (16 * r + k) % 16 = k by omega]

private theorem memory_block (valid : l.Valid) {r : Nat} (low : l.memoryStart ≤ r)
    (high : r < l.usedRows) : l.block r = some Sel.MEMORY := by
  have order := valid.order
  rcases Bus.block_range valid (row := r) (by omega) with ⟨_, h⟩ | ⟨e, _⟩ | ⟨_, _, _, _, h⟩
  · omega
  · exact e
  · omega

/-- The first four cells are `0`, `1`, `u` and `u²`. -/
theorem Accepted.fixed_cells (h : T.Accepted l restarts program words) :
    T.memory l 0 = 0 ∧ T.memory l 1 = 1 ∧ T.memory l 2 = Ef.U ∧ T.memory l 3 = Ef.U2 := by
  have order := h.valid.order
  have equations : ∀ i < 4, Chips.fixed (T.row l.memoryStart) i = 0 := fun i hi => by
    have e := h.chips l.memoryStart (by omega) (0 + i) (by unfold Chips.COUNT; omega)
    rw [chip_block h.valid h.restartsValid (by omega) (by omega)
      (memory_block h.valid (Nat.le_refl _) (by omega)) (by decide), flag_false (by decide),
      flag_false (by decide), flag_false (by decide), flag_false (by decide), flag_false (by decide),
      flag_true rfl, flag_false (by omega)] at e
    simpa only [Semiring.zero_mul, Semiring.one_mul, Ef.zero_add, Semiring.add_zero,
      piece_at _ hi] using e
  exact Chips.fixed_equations_iff.1 equations

/-- The cells after them hold the public words, because the verifier reads them. -/
theorem Accepted.public_cells (h : T.Accepted l restarts program words) {i : Nat} (hi : i < 9) :
    T.memory l (Bus.PUBLIC_CELL + i) = Ef.ofBase (words i) := by
  obtain ⟨c, lt, e, value⟩ := h.memory_bus_coherent (mem_terms.2 (.inl ⟨i, hi, rfl⟩)) rfl rfl
  have : Bus.PUBLIC_CELL + i = c := by
    have := h.valid.2.2.2.2.2.2.2.1
    simp only [Layout.PORTS, Layout.MAX_CELLS] at this
    have := P_val
    exact (Ef.natCast_inj (by unfold Bus.PUBLIC_CELL; omega) (by omega)).1 e
  rw [this, ← value]
  show Ef.ofBase (words i) + Ef.U * 0 + Ef.U2 * 0 = _
  grobner

/-- Row `q` of the constants has sixteen base elements in its cells. -/
theorem Accepted.constant_cells (h : T.Accepted l restarts program words) {q k : Nat}
    (hq : q < l.constants) (hk : k < 16) :
    T.memory l (16 * (1 + q) + k) = Ef.ofBase (T.main (l.memoryStart + (1 + q)) (3 * k)) := by
  have order := h.valid.order
  have e := h.chips (l.memoryStart + (1 + q)) (by omega) (0 + k) (by unfold Chips.COUNT; omega)
  rw [chip_block h.valid h.restartsValid (by omega) (by omega)
    (memory_block h.valid (by omega) (by omega)) (by decide), flag_false (by decide),
    flag_false (by decide), flag_false (by decide), flag_false (by decide), flag_false (by decide),
    flag_false (by omega), flag_true (by omega)] at e
  simp only [Semiring.zero_mul, Semiring.one_mul, Ef.zero_add, piece_at _ hk, Chips.constant] at e
  exact (memory_at hk).trans (Ef.sub_eq_zero e)

end Trace

end Rvm
