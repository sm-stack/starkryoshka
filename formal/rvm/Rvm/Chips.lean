import Rvm.Circuit
import Rvm.Poseidon2
import Rvm.Restart

/-! The row constraints of `core/rvm/src/air.rs` and what they say about a row.

A chip is a list of equations in the columns `m` of a row and the leading columns
`next` of the row after it. `evaluate_with` multiplies equation `i` of every chip by the
same power `alpha^i`, so the constraint of a row is `batch alpha COUNT` of
`equation` (`evaluate_eq_batch`). By `batch_zero_iff` it vanishes at that many distinct challenges
exactly if every equation holds. A verifier checks one random challenge, and that error
is not part of any theorem here.

Each chip has a theorem that turns its equations into the row contract of
`Rvm.Circuit`. Some columns are witnesses of a chip and not ports. A theorem about
such a chip names them, because the ports alone do not make a given row valid. -/
namespace Rvm

open Lean.Grind (Semiring)

/-- `triple`: an extension element from three columns. -/
def triple (m : Nat → Ef) (i : Nat) : Ef := m i + Ef.U * m (i + 1) + Ef.U2 * m (i + 2)

/-- The value of port `k`. -/
def port (m : Nat → Ef) (k : Nat) : Ef := triple m (3 * k)

theorem triple_base (f : Nat → Fp) (i : Nat) :
    triple (fun c => Ef.ofBase (f c)) i = ⟨f i, f (i + 1), f (i + 2)⟩ := Ef.pack_eq _ _ _

namespace Chips

/-! ## Rows with free wiring -/

/-- `sel::GATE`: lane `i` says `p₀ p₁ + p₂ = p₃` for its four ports. -/
def gate (m : Nat → Ef) (i : Nat) : Ef :=
  let p := fun j => port m (4 * i + j)
  p 0 * p 1 + (p 2 - p 3)

/-- `sel::DOT`: lane `i` says `p₀ p₁ + p₂ p₃ + p₄ p₅ + p₆ = p₇` for its eight ports. -/
def dot (m : Nat → Ef) (i : Nat) : Ef :=
  let p := fun j => port m (8 * i + j)
  p 6 - p 7 + p 0 * p 1 + p 2 * p 3 + p 4 * p 5

/-- `Chips::sboxes`: equations `2 i` and `2 i + 1` of lane `i` are the cube of the sum
of two ports, in the columns of an unused port, and its seventh power. -/
def sbox (m : Nat → Ef) (i : Nat) : Ef :=
  let j := i / 2
  let x := port m j + port m (4 + j)
  let cube := port m (12 + j)
  if i % 2 = 0 then cube - x * (x * x) else port m (8 + j) - x * (cube * cube)

/-- The four fixed cells `0, 1, u, u²`. -/
def fixedValue (i : Nat) : Ef :=
  if i = 0 then 0 else if i = 1 then 1 else if i = 2 then Ef.U else Ef.U2

/-- `sel::FIXED`: the first four ports hold the fixed values. -/
def fixed (m : Nat → Ef) (i : Nat) : Ef := port m i + (0 - fixedValue i)

/-- `sel::CONSTANT`: port `k` has no part outside of its first column. -/
def constant (m : Nat → Ef) (k : Nat) : Ef := port m k - m (3 * k)

/-! ## Equality rows -/

/-- `Chips::equality`: eight steps of an equality product. Two steps are done at a time,
from the point and weight `at i` to those of `i + 1`. -/
def equality (m : Nat → Ef) (i : Nat) : Ef :=
  let point := fun j => if j = 0 then port m 8 else if j = 4 then port m 11
    else triple m (36 + 3 * (j - 1))
  let weight := fun j => if j = 0 then port m 9 else if j = 4 then port m 10
    else triple m (45 + 3 * (j - 1))
  let j := i / 2
  let x := point j
  let square := x * x
  if i % 2 = 0 then
    weight j * (port m (2 * j) * (x + -1) + 1) * (port m (2 * j + 1) * (square + -1) + 1)
      - weight (j + 1)
  else square * square - point (j + 1)

/-! ## Coset folds -/

/-- `twiddle(4, j)`: powers of the inverse of the root of order sixteen. -/
def twiddle (j : Nat) : Ef := Ef.ofBase (ROOT16 ^ 15) ^ j

/-- `fold4`: two folds of four values with the coins `r₀` and `r₁`. -/
def fold4 (v : Nat → Ef) (x₀ x₁ r₀ r₁ t₀ t₁ t₂ : Ef) : Ef :=
  let half := fun t lo hi => (1 - r₀ + r₀ * x₀ * t) * lo + (1 - r₀ - r₀ * x₀ * t) * hi
  let p := half t₀ (v 0) (v 2)
  let q := half t₁ (v 1) (v 3)
  (1 - r₁ + r₁ * x₁ * t₂) * p + (1 - r₁ - r₁ * x₁ * t₂) * q

/-- The first step of `coset_fold`: value `g` of four. -/
def foldFirst (leaf x coins : Nat → Ef) (g : Nat) : Ef :=
  fold4 (fun j => leaf (g + 4 * j)) (x 0) (x 1) (coins 0) (coins 1)
    (twiddle g) (twiddle (g + 4)) (twiddle (2 * g))

/-- The second step of `coset_fold`, from four middle values. -/
def foldLast (middle x coins : Nat → Ef) : Ef :=
  fold4 middle (x 2) (x 3) (coins 2) (coins 3) 1 (twiddle 4) 1

/-- `2^-4`. -/
def SIXTEENTH : Ef := Ef.ofBase (Digits.HALF ^ 4)

/-- `coset_fold` of sixteen values at a point, with the scale of its output: four folds with
one coin each, over the coset of the point. The equations of a fold row say that its value
is this function of its leaf (`fold_rows`). -/
def cosetFold (values : Nat → Ef) (point : Ef) (coins : Nat → Ef) : Ef :=
  let inverses := fun j => point.inv ^ 2 ^ j
  foldLast (foldFirst values inverses coins) inverses coins * SIXTEENTH

/-- The values that the first row of a fold has: the ports of an extension fold, or the
first columns of a base fold, where a coin batches the two leaves. -/
def foldValues (base : Bool) (m : Nat → Ef) (i : Nat) : Ef :=
  if base then m i + port m 12 * m (18 + i) else port m i

/-- `Chips::folds`: the first and second rows of both kinds of folds. The kinds have
their own selectors and share the equations. -/
def folds (s m next : Nat → Ef) (i : Nat) : Ef :=
  let base := s Sel.BASE
  let ext := s Sel.EXT
  let base' := s (Sel.BASE + 1)
  let ext' := s (Sel.EXT + 1)
  let leaf := fun i => ext * port m i + base * m i + base * port m 12 * m (18 + i)
  let middle := fun g => triple m (48 + 3 * g)
  let inverses := fun j => if j = 3 then next 18 else next j
  let coins := fun j => port next (1 + j)
  -- First row: the folds, in two steps, and pointers that it does not use.
  piece 0 4 (fun g => foldFirst leaf inverses coins g - (base + ext) * middle g) i +
  piece 4 1 (fun _ => (base + ext) * (foldLast middle inverses coins * SIXTEENTH - port next 5)) i +
  piece 5 3 (fun j => if j = 0 then ext * m 61 else if j = 1 then ext * m 62
    else (base + ext) * m 63) i +
  -- Second row: the powers of the inverse point, the point, and the point of the value.
  (base' + ext') * piece 0 7 (fun j =>
    if j = 0 then m 1 - m 0 * m 0 else if j = 1 then m 2 - m 1 * m 1
    else if j = 2 then m 18 - m 2 * m 2 else if j = 3 then m 0 * m 19 + -1
    else if j = 4 then m 18 * m 18 * m 39 + -1 else m (35 + j)) i +
  ext' * piece 7 4 (fun j => m (49 + 2 * j)) i

/-! ## The third permutation row -/

/-- `quaternary::NODE`. -/
def NODE_TAG : Fp := Fp.ofNat 0x4e4f444500000001

/-- `placed` of `Chips::third`: a tree node has the digest of this permutation at the
position of its two bits. -/
def placed (m next : Nat → Ef) (i : Nat) : Ef :=
  let both := m 62 * m 63
  let only₀ := m 62 - both
  let only₁ := m 63 - both
  let none := 1 - m 62 - only₁
  m 61 * (none * next i + only₀ * next (4 + i) + only₁ * next (8 + i) +
    both * (next (12 + i) - (if i = 3 then Ef.ofBase NODE_TAG else 0)) - m (16 + i) - m (36 + i))

/-- `flags` of `Chips::third`: Boolean flags, and the state that a chain passes on. -/
def flags (s m : Nat → Ef) (i : Nat) : Ef :=
  let absorb := m 60
  let node := m 61
  let stop := 1 - absorb - node
  let generator := m 57
  let square := generator * generator
  let point := (m 62 * (generator - 1) + 1) * (m 63 * (square - 1) + 1) * m 56
  let base := s Sel.TO_CHAIN * stop * m 59
  [absorb * (absorb - 1), node * (node - 1), absorb * node, m 62 * (m 62 - 1),
    m 63 * (m 63 - 1), (1 - node) * m 62, (1 - node) * m 63, absorb * (1 - m 54),
    absorb * (m 52 - m 53), stop * m 55, m 58 - point,
    m 59 - (absorb * generator + node * (square * square) + base)].getD i 0

/-- The equations of `Rvm.capacity`. -/
def capacityEquation (s : Nat → Ef) (row : ThirdRow) (i : Nat) : Ef :=
  let chain := s Sel.TO_CHAIN
  let sponge := s Sel.HASH + s Sel.TRANSCRIPT
  let fresh := chain * (1 - row.absorb - row.node)
  let base := fresh * row.nextGenerator
  (chain * (1 - row.node) + sponge - base) * row.next (12 + i) +
    (s Sel.HASH_FIRST + s Sel.HASH_LAST - (chain * row.absorb + sponge)) * row.out (12 + i) -
    (if i = 0 then Ef.ofBase HASH_TAG * s Sel.HASH_FIRST + Ef.ofBase TRANSCRIPT_TAG * s Sel.HASH_LAST +
      Ef.ofBase LEAF_TAG * (fresh - base) else 0)

theorem capacity_eq_batch (s : Nat → Ef) (row : ThirdRow) (alpha : Ef) :
    capacity s row alpha = batch alpha 4 (capacityEquation s row) := by
  simp only [capacity, batch, capacityEquation, batch4, Ef.ofBase_neg, ite_true, Nat.reduceAdd,
    Nat.reduceEqDiff, ite_false]
  grobner

/-- The columns of a row that `Rvm.capacity` reads. -/
def thirdRow (m next : Nat → Ef) : ThirdRow where
  next := next
  out i := m (36 + i)
  absorb := m 60
  node := m 61
  nextGenerator := m 59

/-! ## All chips -/

/-- `CHIP_CONSTRAINTS`. -/
def COUNT : Nat := 68

/-- Equation `i` of a row with the selectors `s`. `hashEnd` is the selector of the end
of the program hash, and `program` has the digest that is claimed there. -/
def equation (s m next program : Nat → Ef) (hashEnd : Ef) (i : Nat) : Ef :=
  s 0 * Poseidon2.firstEquation m next i + s 1 * Poseidon2.secondEquation m next i +
  s 2 * (Poseidon2.thirdEquation m i + piece 36 4 (placed m next) i + piece 40 12 (flags s m) i) +
  piece 52 4 (capacityEquation s (thirdRow m next)) i +
  hashEnd * piece 56 4 (fun i => m (36 + i) - program i) i +
  folds s m next i +
  s Sel.DIGITS * piece 0 47 (Digits.equation m) i +
  s Sel.EQUALITY * piece 0 8 (equality m) i +
  s Sel.DOT * piece 0 2 (dot m) i +
  s Sel.SBOX * piece 0 8 (sbox m) i +
  s Sel.GATE * piece 0 4 (gate m) i +
  s Sel.FIXED * piece 0 4 (fixed m) i +
  s Sel.CONSTANT * piece 0 16 (constant m) i

/-- The same constraint in the shape of `evaluate_with`: every chip batches its own
equations, and the permutation rows use the weights of `external_transposed`. -/
def evaluate (s m next program : Nat → Ef) (hashEnd alpha : Ef) : Ef :=
  s 0 * Poseidon2.first alpha m next + s 1 * Poseidon2.second alpha m next +
  s 2 * (Poseidon2.third alpha m + alpha ^ 36 * batch alpha 4 (placed m next) +
    alpha ^ 40 * batch alpha 12 (flags s m)) +
  alpha ^ 52 * capacity s (thirdRow m next) alpha +
  hashEnd * (alpha ^ 56 * batch alpha 4 fun i => m (36 + i) - program i) +
  batch alpha COUNT (folds s m next) +
  s Sel.DIGITS * batch alpha 47 (Digits.equation m) +
  s Sel.EQUALITY * batch alpha 8 (equality m) +
  s Sel.DOT * batch alpha 2 (dot m) +
  s Sel.SBOX * batch alpha 8 (sbox m) +
  s Sel.GATE * batch alpha 4 (gate m) +
  s Sel.FIXED * batch alpha 4 (fixed m) +
  s Sel.CONSTANT * batch alpha 16 (constant m)

theorem evaluate_eq_batch (s m next program : Nat → Ef) (hashEnd alpha : Ef) :
    evaluate s m next program hashEnd alpha =
      batch alpha COUNT (equation s m next program hashEnd) := by
  have front {n : Nat} (e : Nat → Ef) (h : n ≤ COUNT) :
      batch alpha COUNT (piece 0 n e) = batch alpha n e := by
    rw [batch_piece alpha e (by omega), Semiring.pow_zero, Semiring.one_mul]
  unfold evaluate equation
  simp only [batch_add, batch_mul]
  rw [front _ (by decide), front _ (by decide), front _ (by decide), front _ (by decide),
    front _ (by decide), front _ (by decide), front _ (by decide), batch_piece alpha _ (by decide),
    batch_piece alpha _ (by decide), batch_piece alpha _ (by decide),
    batch_piece alpha _ (by decide), Poseidon2.first_eq_batch alpha m next (n := COUNT) (by decide),
    Poseidon2.second_eq_batch alpha m next (n := COUNT) (by decide),
    Poseidon2.third_eq_batch alpha m (n := COUNT) (by decide),
    capacity_eq_batch]

/-! ## The contracts of the rows

`points` are distinct challenges, at least as many as the chip has equations. -/

section
variable {points : List Ef} {m : Nat → Ef} {a : Assignment} {c : Nat → Nat}

/-- Every port has the value of the cell that its address `c k` names. `Rvm.Trace` proves
this from the lookup argument. -/
def Reads (a : Assignment) (m : Nat → Ef) (c : Nat → Nat) : Prop := ∀ k < 16, port m k = a (c k)

/-- Gate `i` of a row with the addresses `c`. -/
def gateLane (c : Nat → Nat) (i : Nat) : Gate :=
  ⟨c (4 * i), c (4 * i + 1), c (4 * i + 2), c (4 * i + 3)⟩

/-- Sum `i` of a row with the addresses `c`. -/
def dotLane (c : Nat → Nat) (i : Nat) : Dot :=
  ⟨c (8 * i), c (8 * i + 1), c (8 * i + 2), c (8 * i + 3), c (8 * i + 4), c (8 * i + 5),
    c (8 * i + 6), c (8 * i + 7)⟩

theorem gate_equations_iff (reads : Reads a m c) :
    (∀ i < 4, gate m i = 0) ↔ ∀ i < 4, (gateLane c i).Holds a := by
  have lane (i : Nat) (hi : i < 4) : gate m i = 0 ↔ (gateLane c i).Holds a := by
    simp only [gate, Gate.Holds, gateLane, reads (4 * i + 0) (by omega),
      reads (4 * i + 1) (by omega), reads (4 * i + 2) (by omega), reads (4 * i + 3) (by omega)]
    constructor <;> intro h
    · exact Ef.sub_eq_zero (by rw [← h]; grobner)
    · rw [show 4 * i + 0 = 4 * i from rfl, ← h]
      grobner
  exact ⟨fun h i hi => (lane i hi).1 (h i hi), fun h i hi => (lane i hi).2 (h i hi)⟩

theorem dot_equations_iff (reads : Reads a m c) :
    (∀ i < 2, dot m i = 0) ↔ ∀ i < 2, (dotLane c i).Holds a := by
  have lane (i : Nat) (hi : i < 2) : dot m i = 0 ↔ (dotLane c i).Holds a := by
    simp only [dot, Dot.Holds, dotLane, reads (8 * i + 0) (by omega),
      reads (8 * i + 1) (by omega), reads (8 * i + 2) (by omega), reads (8 * i + 3) (by omega),
      reads (8 * i + 4) (by omega), reads (8 * i + 5) (by omega), reads (8 * i + 6) (by omega),
      reads (8 * i + 7) (by omega)]
    constructor <;> intro h
    · exact Ef.sub_eq_zero (by rw [← h]; grobner)
    · rw [show 8 * i + 0 = 8 * i from rfl, ← h]
      grobner
  exact ⟨fun h i hi => (lane i hi).1 (h i hi), fun h i hi => (lane i hi).2 (h i hi)⟩

/-- A gate row is accepted exactly if its four gates hold on the cells it reads. -/
theorem gate_chip_iff_row (nodup : points.Nodup) (enough : 4 ≤ points.length)
    (reads : Reads a m c) :
    (∀ alpha ∈ points, batch alpha 4 (gate m) = 0) ↔ ∀ i < 4, (gateLane c i).Holds a :=
  (batch_zero_iff nodup enough).trans (gate_equations_iff reads)

/-- A dot row is accepted exactly if its two sums hold on the cells it reads. -/
theorem dot_chip_iff_row (nodup : points.Nodup) (enough : 2 ≤ points.length)
    (reads : Reads a m c) :
    (∀ alpha ∈ points, batch alpha 2 (dot m) = 0) ↔ ∀ i < 2, (dotLane c i).Holds a :=
  (batch_zero_iff nodup enough).trans (dot_equations_iff reads)

theorem sbox_equations_iff : (∀ i < 8, sbox m i = 0) ↔ ∀ i < 4,
    port m (12 + i) = (port m i + port m (4 + i)) ^ 3 ∧
      port m (8 + i) = (port m i + port m (4 + i)) ^ 7 := by
  constructor
  · intro h i hi
    have even := h (2 * i) (by omega)
    have odd := h (2 * i + 1) (by omega)
    simp only [sbox, show 2 * i / 2 = i by omega, show (2 * i + 1) / 2 = i by omega,
      show 2 * i % 2 = 0 by omega, show (2 * i + 1) % 2 = 1 by omega, ite_true, Nat.one_ne_zero,
      ite_false] at even odd
    generalize port m i + port m (4 + i) = x at *
    have cube : port m (12 + i) = x ^ 3 := by grobner
    rw [cube] at odd
    exact ⟨cube, by grobner⟩
  · intro h i hi
    have ⟨cube, seventh⟩ := h (i / 2) (by omega)
    simp only [sbox, cube, seventh]
    generalize port m (i / 2) + port m (4 + i / 2) = x
    split <;> grobner

/-- A seventh power row is accepted exactly if the ports `12 + i`, which are not wired and
only help the proof, have the cubes, and the ports `8 + i` have the seventh powers. -/
theorem sbox_chip_iff_seventh (nodup : points.Nodup) (enough : 8 ≤ points.length) :
    (∀ alpha ∈ points, batch alpha 8 (sbox m) = 0) ↔ ∀ i < 4,
      port m (12 + i) = (port m i + port m (4 + i)) ^ 3 ∧
        port m (8 + i) = (port m i + port m (4 + i)) ^ 7 :=
  (batch_zero_iff nodup enough).trans sbox_equations_iff

theorem fixed_equations_iff : (∀ i < 4, fixed m i = 0) ↔
    port m 0 = 0 ∧ port m 1 = 1 ∧ port m 2 = Ef.U ∧ port m 3 = Ef.U2 := by
  have value (i : Nat) : fixed m i = 0 ↔ port m i = fixedValue i := by
    unfold fixed
    exact ⟨fun h => Ef.sub_eq_zero (by rw [← h]; grobner), fun h => by rw [h]; grobner⟩
  simp only [value]
  exact ⟨fun h => ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)⟩,
    fun ⟨h0, h1, h2, h3⟩ i hi => match i, hi with
      | 0, _ => h0
      | 1, _ => h1
      | 2, _ => h2
      | 3, _ => h3⟩

/-- The first memory row is accepted exactly if its first four cells are `0, 1, u, u²`. -/
theorem fixed_chip_iff (nodup : points.Nodup) (enough : 4 ≤ points.length) :
    (∀ alpha ∈ points, batch alpha 4 (fixed m) = 0) ↔
      port m 0 = 0 ∧ port m 1 = 1 ∧ port m 2 = Ef.U ∧ port m 3 = Ef.U2 :=
  (batch_zero_iff nodup enough).trans fixed_equations_iff

theorem constant_equations_iff {f : Nat → Fp} :
    (∀ k < 16, constant (fun i => Ef.ofBase (f i)) k = 0) ↔
      ∀ k < 16, (port (fun i => Ef.ofBase (f i)) k).isBase := by
  have cell (k : Nat) : constant (fun i => Ef.ofBase (f i)) k = 0 ↔
      (port (fun i => Ef.ofBase (f i)) k).isBase := by
    rw [constant, port, triple_base, Ef.sub_def]
    exact ⟨fun h => ⟨by have := congrArg Ef.c1 h; simp only [Ef.ofBase, Ef.zero_def] at this; grobner,
        by have := congrArg Ef.c2 h; simp only [Ef.ofBase, Ef.zero_def] at this; grobner⟩,
      fun ⟨h1, h2⟩ => by
        simp only at h1 h2
        ext <;> simp only [Ef.ofBase, Ef.zero_def, h1, h2] <;> grobner⟩
  simp only [cell]

/-- A row of constants, whose columns are base elements, is accepted exactly if all of
its cells are base elements. -/
theorem constant_chip_iff_base {f : Nat → Fp} (nodup : points.Nodup)
    (enough : 16 ≤ points.length) :
    (∀ alpha ∈ points, batch alpha 16 (constant fun i => Ef.ofBase (f i)) = 0) ↔
      ∀ k < 16, (port (fun i => Ef.ofBase (f i)) k).isBase :=
  (batch_zero_iff nodup enough).trans constant_equations_iff

/-- An equality row multiplies its weight by eight factors and squares its point eight
times. The columns from 36 on have the values between. -/
theorem equality_row_sound (h : ∀ i < 8, equality m i = 0) :
    port m 10 = port m 9 * equalityProduct (port m) (port m 8) 8 ∧
      port m 11 = port m 8 ^ 256 := by
  have w0 := h 0 (by decide)
  have x1 := h 1 (by decide)
  have w1 := h 2 (by decide)
  have x2 := h 3 (by decide)
  have w2 := h 4 (by decide)
  have x3 := h 5 (by decide)
  have w3 := h 6 (by decide)
  have x4 := h 7 (by decide)
  simp only [equality, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub,
    ite_true, Nat.one_ne_zero, Nat.reduceEqDiff, ite_false, Nat.zero_div, Nat.zero_mod,
    Nat.mul_zero, Nat.zero_add] at w0 x1 w1 x2 w2 x3 w3 x4
  generalize triple m 36 = p1 at *
  generalize triple m 39 = p2 at *
  generalize triple m 42 = p3 at *
  generalize triple m 45 = v1 at *
  generalize triple m 48 = v2 at *
  generalize triple m 51 = v3 at *
  generalize port m 8 = x at *
  have power (y : Ef) (n : Nat) : y ^ (4 * n) = (y ^ n) * (y ^ n) * ((y ^ n) * (y ^ n)) := by
    rw [show 4 * n = (n + n) + (n + n) by omega, Semiring.pow_add, Semiring.pow_add]
  have e1 : p1 = x ^ 4 := by grobner
  have e2 : p2 = x ^ 16 := by rw [show 16 = 4 * 4 from rfl, power, ← e1]; grobner
  have e3 : p3 = x ^ 64 := by rw [show 64 = 4 * 16 from rfl, power, ← e2]; grobner
  have e4 : port m 11 = x ^ 256 := by rw [show 256 = 4 * 64 from rfl, power, ← e3]; grobner
  refine ⟨?_, e4⟩
  have double (n : Nat) : x ^ (n + n) = x ^ n * x ^ n := Semiring.pow_add ..
  have minus (y : Ef) : y + -1 = y - 1 := by grobner
  have x2 : x ^ 2 = x * x := Semiring.pow_two x
  simp only [equalityProduct, Nat.reducePow]
  rw [show x ^ 8 = _ from double 4, show x ^ 32 = _ from double 16, show x ^ 128 = _ from double 64,
    x2, ← e1, ← e2, ← e3, Semiring.pow_one]
  simp only [minus] at w0 w1 w2 w3
  clear h x1 e1 e2 e3 e4 power double minus x2
  generalize port m 0 * (x - 1) + 1 = a0 at *
  generalize port m 1 * (x * x - 1) + 1 = a1 at *
  generalize port m 2 * (p1 - 1) + 1 = a2 at *
  generalize port m 3 * (p1 * p1 - 1) + 1 = a3 at *
  generalize port m 4 * (p2 - 1) + 1 = a4 at *
  generalize port m 5 * (p2 * p2 - 1) + 1 = a5 at *
  generalize port m 6 * (p3 - 1) + 1 = a6 at *
  generalize port m 7 * (p3 * p3 - 1) + 1 = a7 at *
  grobner

/-- A digit row is accepted exactly if its 47 equations hold. `Digits.digits_sound` says
what they mean. -/
theorem digits_chip_iff (nodup : points.Nodup) (enough : 47 ≤ points.length) :
    (∀ alpha ∈ points, batch alpha 47 (Digits.equation m) = 0) ↔ Digits.Satisfied m :=
  batch_zero_iff nodup enough

end

/-! ## A fold with zero coins -/

/-- The value and the point of a compression. All coins are zero, so the fold is the
mean of the sixteen cells. The point is that of index zero, the shift `7` of the
coset, to the power of sixteen. -/
def compressionFolding : Folding := fun leaf =>
  (sumTo (fun i => leaf (Fin.ofNat 16 i)) 16 * SIXTEENTH, 7 ^ 16)

/-- With zero coins no step depends on the point or on a root of unity. -/
theorem coset_fold_zero_coins (leaf x : Nat → Ef) {coins : Nat → Ef} (zero : ∀ i < 4, coins i = 0) :
    (∀ g, foldFirst leaf x coins g =
      leaf g + leaf (g + 4) + leaf (g + 8) + leaf (g + 12)) ∧
    (∀ middle, foldLast middle x coins = middle 0 + middle 1 + middle 2 + middle 3) ∧
    foldLast (foldFirst leaf x coins) x coins = sumTo leaf 16 := by
  have first (g : Nat) : foldFirst leaf x coins g =
      leaf g + leaf (g + 4) + leaf (g + 8) + leaf (g + 12) := by
    simp only [foldFirst, fold4, zero 0 (by decide), zero 1 (by decide), Nat.mul_zero, Nat.mul_one,
      Nat.reduceMul, Nat.add_zero]
    grobner
  have last (middle : Nat → Ef) : foldLast middle x coins =
      middle 0 + middle 1 + middle 2 + middle 3 := by
    simp only [foldLast, fold4, zero 2 (by decide), zero 3 (by decide)]
    grobner
  refine ⟨first, last, ?_⟩
  rw [last, first, first, first, first]
  simp only [sumTo, Nat.reduceAdd, Nat.zero_add]
  grobner

/-- Without the selectors of the first rows only the equations of the second are left. -/
private theorem folds_second {s m next : Nat → Ef} (base : s Sel.BASE = 0) (ext : s Sel.EXT = 0)
    (i : Nat) : folds s m next i = (s (Sel.BASE + 1) + s (Sel.EXT + 1)) * piece 0 7 (fun j =>
      if j = 0 then m 1 - m 0 * m 0 else if j = 1 then m 2 - m 1 * m 1
      else if j = 2 then m 18 - m 2 * m 2 else if j = 3 then m 0 * m 19 + -1
      else if j = 4 then m 18 * m 18 * m 39 + -1 else m (35 + j)) i +
    s (Sel.EXT + 1) * piece 7 4 (fun j => m (49 + 2 * j)) i := by
  have leaf : (fun i => 0 * port m i + 0 * m i + 0 * port m 12 * m (18 + i)) = fun _ => 0 :=
    funext fun i => by grobner
  simp only [folds, base, ext, leaf]
  rw [piece_zero (start := 0) (n := 4) fun g _ => by simp only [foldFirst, fold4]; grobner,
    piece_zero (start := 4) fun _ _ => by grobner,
    piece_zero (start := 5) fun j _ => by split <;> (try split) <;> grobner]
  grobner

/-- Rows of other chips satisfy these equations. -/
theorem folds_absent {s m next : Nat → Ef} (base : s Sel.BASE = 0) (ext : s Sel.EXT = 0)
    (base' : s (Sel.BASE + 1) = 0) (ext' : s (Sel.EXT + 1) = 0) (i : Nat) :
    folds s m next i = 0 := by
  rw [folds_second base ext, base', ext']
  grobner

/-- The two rows of a fold. The first has the leaf in its ports. The second has the coins in
ports 1 to 4, the value in port 5, its point in port 13, and in column 19 the point `X` of
the leaf, which its Merkle chain computes. The value is the fold of the leaf at `X`, and its
point is `X^16`. -/
theorem fold_rows {base : Bool} {s s' m m' next : Nat → Ef}
    (first : s Sel.BASE = (if base then 1 else 0) ∧ s Sel.EXT = (if base then 0 else 1) ∧
      s (Sel.BASE + 1) = 0 ∧ s (Sel.EXT + 1) = 0)
    (second : s' Sel.BASE = 0 ∧ s' Sel.EXT = 0 ∧ s' (Sel.BASE + 1) = (if base then 1 else 0) ∧
      s' (Sel.EXT + 1) = if base then 0 else 1)
    (hold : ∀ i < COUNT, folds s m m' i = 0) (hold' : ∀ i < COUNT, folds s' m' next i = 0) :
    port m' 5 = cosetFold (foldValues base m) (m' 19) (fun j => port m' (1 + j)) ∧
      port m' 13 = m' 19 ^ 16 := by
  have on : (if base then 1 else 0) + (if base then 0 else 1) = (1 : Ef) := by
    cases base <;> decide
  -- Each equation of the second row squares the point and its inverse.
  obtain ⟨base₂, ext₂, base', ext'⟩ := second
  have row (j : Nat) (hj : j < 7) := hold' (0 + j) (by unfold COUNT; omega)
  simp only [folds_second base₂ ext₂, base', ext', on] at row
  have value (j : Nat) (hj : j < 7) := by
    have h := row j hj
    rw [piece_at _ hj, piece_off _ (by omega), Semiring.mul_zero, Semiring.add_zero,
      Semiring.one_mul] at h
    exact h
  have e0 := value 0 (by decide)
  have e1 := value 1 (by decide)
  have e2 := value 2 (by decide)
  have e3 := value 3 (by decide)
  have e4 := value 4 (by decide)
  have e5 := value 5 (by decide)
  have e6 := value 6 (by decide)
  simp only [ite_true, Nat.reduceEqDiff, ite_false, Nat.reduceAdd] at e0 e1 e2 e3 e4 e5 e6
  have nonzero : m' 19 ≠ 0 := fun zero => by
    rw [zero] at e3
    exact absurd (show (1 : Ef) = 0 by grobner) (by decide)
  have cancel := Ef.mul_inv_cancel nonzero
  have i0 : m' 0 = (m' 19).inv ^ 2 ^ 0 := by
    show m' 0 = (m' 19).inv ^ 1
    grobner
  have i1 : m' 1 = (m' 19).inv ^ 2 ^ 1 := by
    rw [show (2 : Nat) ^ 1 = 2 ^ 0 + 2 ^ 0 from rfl, Semiring.pow_add, ← i0]
    grobner
  have i2 : m' 2 = (m' 19).inv ^ 2 ^ 2 := by
    rw [show (2 : Nat) ^ 2 = 2 ^ 1 + 2 ^ 1 from rfl, Semiring.pow_add, ← i1]
    grobner
  have i3 : m' 18 = (m' 19).inv ^ 2 ^ 3 := by
    rw [show (2 : Nat) ^ 3 = 2 ^ 2 + 2 ^ 2 from rfl, Semiring.pow_add, ← i2]
    grobner
  constructor
  · obtain ⟨base₁, ext₁, base₀, ext₀⟩ := first
    have values : (fun i => (if base then 0 else 1) * port m i + (if base then 1 else 0) * m i +
        (if base then 1 else 0) * port m 12 * m (18 + i)) = foldValues base m := funext fun i => by
      unfold foldValues
      cases base
      · simp only [Bool.false_eq_true, ite_false]
        grobner
      · simp only [ite_true]
        grobner
    have middle (g : Nat) (hg : g < 4) : triple m (48 + 3 * g) =
        foldFirst (foldValues base m) (fun j => (m' 19).inv ^ 2 ^ j) (fun j => port m' (1 + j)) g := by
      have h := hold (0 + g) (by unfold COUNT; omega)
      simp only [folds, ext₁, base₁, base₀, ext₀, piece_at _ hg, values, on] at h
      rw [piece_off _ (by omega), piece_off _ (by omega)] at h
      have same : foldFirst (foldValues base m) (fun j => if j = 3 then m' 18 else m' j)
          (fun j => port m' (1 + j)) g = foldFirst (foldValues base m)
            (fun j => (m' 19).inv ^ 2 ^ j) (fun j => port m' (1 + j)) g := by
        simp only [foldFirst, show ¬(0 = 3) by decide, Nat.reduceEqDiff, ite_false, ← i0, ← i1]
      rw [same] at h
      grobner
    have h := hold (4 + 0) (by decide)
    simp only [folds, ext₁, base₁, base₀, ext₀, piece_at _ (show 0 < 1 by decide), on] at h
    rw [piece_off _ (by omega), piece_off _ (by omega)] at h
    have same : foldLast (fun g => triple m (48 + 3 * g)) (fun j => if j = 3 then m' 18 else m' j)
        (fun j => port m' (1 + j)) = foldLast (foldFirst (foldValues base m)
          (fun j => (m' 19).inv ^ 2 ^ j) fun j => port m' (1 + j))
            (fun j => (m' 19).inv ^ 2 ^ j) fun j => port m' (1 + j) := by
      simp only [foldLast, fold4, Nat.reduceEqDiff, ite_false, ite_true, ← i2, ← i3,
        middle 0 (by decide), middle 1 (by decide), middle 2 (by decide), middle 3 (by decide)]
    rw [same] at h
    unfold cosetFold
    dsimp only
    grobner
  · show m' 39 + Ef.U * m' 40 + Ef.U2 * m' 41 = m' 19 ^ 16
    have h1 : m' 19 * m' 0 = 1 := by grobner
    have h2 : m' 19 ^ 2 * m' 1 = 1 := by grobner
    have h4 : (m' 19 ^ 2) ^ 2 * m' 2 = 1 := by grobner
    have h8 : ((m' 19 ^ 2) ^ 2) ^ 2 * m' 18 = 1 := by grobner
    have h16 : (((m' 19 ^ 2) ^ 2) ^ 2) ^ 2 * (m' 18 * m' 18) = 1 := by grobner
    have power : m' 19 ^ 16 = (((m' 19 ^ 2) ^ 2) ^ 2) ^ 2 := by grobner
    rw [power]
    generalize (((m' 19 ^ 2) ^ 2) ^ 2) ^ 2 = y at h16 ⊢
    grobner

/-- A fold depends on sixteen values and four coins. -/
theorem cosetFold_congr {v w : Nat → Ef} {x y : Ef} {c d : Nat → Ef} (values : ∀ i < 16, v i = w i)
    (point : x = y) (coins : ∀ j < 4, c j = d j) : cosetFold v x c = cosetFold w y d := by
  subst point
  have first (z : Nat → Ef) (g : Nat) (hg : g < 4) : foldFirst v z c g = foldFirst w z d g := by
    unfold foldFirst fold4
    dsimp only
    rw [coins 0 (by decide), coins 1 (by decide), values (g + 4 * 0) (by omega),
      values (g + 4 * 1) (by omega), values (g + 4 * 2) (by omega), values (g + 4 * 3) (by omega)]
  unfold cosetFold foldLast fold4
  dsimp only
  rw [coins 2 (by decide), coins 3 (by decide), first _ 0 (by decide), first _ 1 (by decide),
    first _ 2 (by decide), first _ 3 (by decide)]

/-- With zero coins the value is the mean of the leaf. -/
theorem cosetFold_zero_coins (values : Nat → Ef) (point : Ef) {coins : Nat → Ef}
    (zero : ∀ i < 4, coins i = 0) :
    cosetFold values point coins = sumTo values 16 * SIXTEENTH :=
  congrArg (· * SIXTEENTH) (coset_fold_zero_coins values _ zero).2.2

/-- The control columns that the two rows of an extension fold do not use are zero: the
pointers 61 to 63 of the first row, and in the second the columns of a second tree. -/
theorem extension_fold_unused {s s' m m' next next' : Nat → Ef}
    (first : s Sel.EXT = 1 ∧ s Sel.BASE = 0 ∧ s (Sel.BASE + 1) = 0 ∧ s (Sel.EXT + 1) = 0)
    (second : s' (Sel.EXT + 1) = 1 ∧ s' Sel.BASE = 0 ∧ s' (Sel.BASE + 1) = 0 ∧ s' Sel.EXT = 0)
    (hold : ∀ i < COUNT, folds s m next i = 0) (hold' : ∀ i < COUNT, folds s' m' next' i = 0) :
    (∀ j < 3, m (61 + j) = 0) ∧ ∀ j < 4, m' (49 + 2 * j) = 0 := by
  obtain ⟨ext, base, base', ext'⟩ := first
  constructor
  · intro j hj
    have h := hold (5 + j) (by unfold COUNT; omega)
    simp only [folds, ext, base, base', ext', piece_at _ hj] at h
    rw [piece_off _ (by omega), piece_off _ (by omega)] at h
    match j with
    | 0 | 1 | 2 =>
      simp only [ite_true, Nat.reduceEqDiff, ite_false] at h
      grobner
    | j + 3 => omega
  · obtain ⟨ext', base, base', ext⟩ := second
    intro j hj
    have h := hold' (7 + j) (by unfold COUNT; omega)
    rw [folds_second base ext, base', ext', piece_off _ (by omega), piece_at _ hj] at h
    grobner

end Chips

end Rvm
