import Rvm.Commitment
import Rvm.Digits

/-! Rows of a compiled program and their meaning.

The exporter reads these rows back from the control columns and constants of a
finished `Circuit`, which are what the program digest hashes. A cell is a
memory address. The bus makes all reads of one address equal, so an assignment
is one function from addresses to values. -/
namespace Rvm

open Lean.Grind (Semiring)

/-- Values of the memory cells. -/
abbrev Assignment := Nat → Ef

/-- `a b + d = out`. An equality of `x` and `y` is the gate `x · 1 + 0 = y`. -/
structure Gate where
  a : Nat
  b : Nat
  d : Nat
  out : Nat
deriving DecidableEq

/-- `a₀ b₀ + a₁ b₁ + a₂ b₂ + d = out`. -/
structure Dot where
  a₀ : Nat
  b₀ : Nat
  a₁ : Nat
  b₁ : Nat
  a₂ : Nat
  b₂ : Nat
  d : Nat
  out : Nat
deriving DecidableEq

/-- A digit row with its input cell, output cell and number of digits. -/
structure DigitRow where
  input : Nat
  output : Nat
  width : Nat
deriving DecidableEq

/-- One of the four lanes of a seventh power row. -/
structure Sbox where
  x : Nat
  y : Nat
  out : Nat
deriving DecidableEq

/-- Eight steps of an equality product. -/
structure EqualityRow where
  /-- First of eight coins. -/
  coins : Nat
  point : Nat
  weight : Nat
  /-- The new weight. The new point is the next cell. -/
  out : Nat
deriving DecidableEq

/-- An extension fold with the Merkle chain of its leaf. -/
structure FoldRow where
  /-- First of sixteen leaf cells. -/
  leaf : Nat
  /-- First of the two cells with the root of the chain. -/
  digest : Nat
  /-- First of four folding coins. -/
  coins : Nat
  /-- The folded value. Its point is the next cell. -/
  value : Nat
  index : Nat
  generator : Nat
  /-- Permutations of the chain. -/
  permutations : Nat
deriving DecidableEq

/-- A base fold with the Merkle chains of its two leaves. -/
structure BaseFoldRow where
  /-- First of the six cells of a leaf. They have its sixteen base elements. -/
  leaf₀ : Nat
  leaf₁ : Nat
  /-- The coin that batches the two leaves. -/
  batch : Nat
  digest₀ : Nat
  digest₁ : Nat
  coins : Nat
  value : Nat
  index : Nat
  generator : Nat
  permutations₀ : Nat
  permutations₁ : Nat
deriving DecidableEq

/-- The wiring of one compiled program. -/
structure Program where
  /-- Cells that every program fixes, with their three lanes. -/
  fixed : List (Nat × Nat × Nat × Nat)
  /-- Cells of the nine public words. -/
  publicCells : List Nat
  /-- Constant cells with their base values. -/
  constants : List (Nat × Nat)
  folds : List FoldRow
  digits : List DigitRow
  dots : List Dot
  gates : List Gate

/-- Cells of a child statement and of the leaf that is computed from it. -/
structure LeafPorts where
  /-- The four lanes of the program digest. -/
  program : List Nat
  /-- The nine public words. -/
  words : List Nat
  /-- The three packed cells. -/
  packed : List Nat
deriving DecidableEq

/-- The value and the point of a fold of sixteen cells with zero coins, as a function
of the leaf. The theorems about commitments hold for any such function. In an accepted
trace it is `Chips.compressionFolding`. -/
abbrev Folding := (Fin 16 → Ef) → Ef × Ef

/-- `subgroup(4)`, the generator of the domain of a tree without levels. -/
def ROOT16 : Fp := Fp.ofNat 17293822564807737345

theorem ROOT16_order : ROOT16 ^ 16 = 1 ∧ ROOT16 ^ 8 = -1 := by decide

def Gate.Holds (a : Assignment) (g : Gate) : Prop := a g.a * a g.b + a g.d = a g.out

def Dot.Holds (a : Assignment) (g : Dot) : Prop :=
  a g.a₀ * a g.b₀ + a g.a₁ * a g.b₁ + a g.a₂ * a g.b₂ + a g.d = a g.out

def DigitRow.Holds (a : Assignment) (g : DigitRow) : Prop :=
  Digits.Check (a g.input) (a g.output) g.width

def Sbox.Holds (a : Assignment) (g : Sbox) : Prop := a g.out = (a g.x + a g.y) ^ 7

/-- `prod_(i < n) (c_i (x^(2^i) - 1) + 1)`. For a Boolean `c` this is `x` to the power of the
number with the bits `c`. -/
def equalityProduct (coins : Nat → Ef) (x : Ef) : Nat → Ef
  | 0 => 1
  | n + 1 => equalityProduct coins x n * (coins n * (x ^ 2 ^ n - 1) + 1)

/-- The weight takes eight more factors, and the point is squared eight times. -/
def EqualityRow.Holds (a : Assignment) (g : EqualityRow) : Prop :=
  a g.out = a g.weight * equalityProduct (fun i => a (g.coins + i)) (a g.point) 8 ∧
    a (g.out + 1) = a g.point ^ 256

/-- The fold opens position zero of a tree without levels: its chain has two
permutations, and the generator has the order of the leaf. A tree node would
raise the generator to its fourth power, so both permutations absorb. -/
def FoldRow.Compresses (a : Assignment) (f : FoldRow) : Prop :=
  f.permutations = 2 ∧ a f.index = 0 ∧ a f.generator = Ef.ofBase ROOT16 ∧
    ∀ i < 4, a (f.coins + i) = 0

/-- Such a fold binds the first digest cell and one lane of the second. The
lookup carries four digest lanes, so the other two lanes of the second cell are
free. -/
def FoldRow.Holds (C : Compression) (F : Folding) (a : Assignment) (f : FoldRow) : Prop :=
  f.Compresses a →
    (a f.digest = (C fun i => a (f.leaf + i)).1 ∧
      (a (f.digest + 1)).c0 = (C fun i => a (f.leaf + i)).2) ∧
    a f.value = (F fun i => a (f.leaf + i)).1 ∧ a (f.value + 1) = (F fun i => a (f.leaf + i)).2

/-- All rows of a list of rows hold. -/
structure Rows where
  folds : List FoldRow := []
  digits : List DigitRow := []
  dots : List Dot := []
  gates : List Gate := []
deriving DecidableEq

namespace Rows

instance : Append Rows := ⟨fun r s =>
  ⟨r.folds ++ s.folds, r.digits ++ s.digits, r.dots ++ s.dots, r.gates ++ s.gates⟩⟩

structure Holds (C : Compression) (F : Folding) (a : Assignment) (r : Rows) : Prop where
  folds : ∀ f ∈ r.folds, f.Holds C F a
  digits : ∀ d ∈ r.digits, d.Holds a
  dots : ∀ d ∈ r.dots, d.Holds a
  gates : ∀ g ∈ r.gates, g.Holds a

variable {C : Compression} {F : Folding} {a b : Assignment} {r s : Rows}

theorem holds_append : (r ++ s).Holds C F a ↔ r.Holds C F a ∧ s.Holds C F a := by
  constructor
  · intro ⟨f, d, t, g⟩
    exact ⟨⟨fun x h => f x (List.mem_append_left _ h), fun x h => d x (List.mem_append_left _ h),
      fun x h => t x (List.mem_append_left _ h), fun x h => g x (List.mem_append_left _ h)⟩,
      ⟨fun x h => f x (List.mem_append_right _ h), fun x h => d x (List.mem_append_right _ h),
        fun x h => t x (List.mem_append_right _ h), fun x h => g x (List.mem_append_right _ h)⟩⟩
  · intro ⟨⟨f, d, t, g⟩, ⟨f', d', t', g'⟩⟩
    exact ⟨fun x h => (List.mem_append.1 h).elim (f x) (f' x),
      fun x h => (List.mem_append.1 h).elim (d x) (d' x),
      fun x h => (List.mem_append.1 h).elim (t x) (t' x),
      fun x h => (List.mem_append.1 h).elim (g x) (g' x)⟩

/-- Every cell of every row lies below `n`. -/
structure Below (n : Nat) (r : Rows) : Prop where
  folds : ∀ f ∈ r.folds, f.leaf + 15 < n ∧ f.digest + 1 < n ∧ f.coins + 3 < n ∧ f.value + 1 < n ∧
    f.index < n ∧ f.generator < n
  digits : ∀ d ∈ r.digits, d.input < n ∧ d.output < n
  dots : ∀ d ∈ r.dots, d.a₀ < n ∧ d.b₀ < n ∧ d.a₁ < n ∧ d.b₁ < n ∧ d.a₂ < n ∧ d.b₂ < n ∧ d.d < n ∧
    d.out < n
  gates : ∀ g ∈ r.gates, g.a < n ∧ g.b < n ∧ g.d < n ∧ g.out < n

theorem below_append {n : Nat} (hr : r.Below n) (hs : s.Below n) : (r ++ s).Below n where
  folds x h := (List.mem_append.1 h).elim (hr.folds x) (hs.folds x)
  digits x h := (List.mem_append.1 h).elim (hr.digits x) (hs.digits x)
  dots x h := (List.mem_append.1 h).elim (hr.dots x) (hs.dots x)
  gates x h := (List.mem_append.1 h).elim (hr.gates x) (hs.gates x)

theorem Below.mono {m n : Nat} (h : r.Below m) (le : m ≤ n) : r.Below n :=
  have up {c : Nat} (hc : c < m) : c < n := Nat.lt_of_lt_of_le hc le
  { folds := fun x hx =>
      have ⟨a, b, c, d, e, f⟩ := h.folds x hx
      ⟨up a, up b, up c, up d, up e, up f⟩
    digits := fun x hx => ⟨up (h.digits x hx).1, up (h.digits x hx).2⟩
    dots := fun x hx =>
      have ⟨a, b, c, d, e, f, g, k⟩ := h.dots x hx
      ⟨up a, up b, up c, up d, up e, up f, up g, up k⟩
    gates := fun x hx =>
      have ⟨a, b, c, d⟩ := h.gates x hx
      ⟨up a, up b, up c, up d⟩ }

/-- Rows do not see cells above their own. -/
theorem Holds.agree {n : Nat} (h : r.Holds C F a) (below : r.Below n)
    (same : ∀ c < n, b c = a c) : r.Holds C F b where
  folds f hf := by
    have := below.folds f hf
    have leaf : (fun i : Fin 16 => b (f.leaf + i)) = fun i : Fin 16 => a (f.leaf + i) :=
      funext fun i => same _ (by omega)
    have head : (fun i : Fin 8 => b (f.leaf + i)) = fun i : Fin 8 => a (f.leaf + i) :=
      funext fun i => same _ (by omega)
    unfold FoldRow.Holds FoldRow.Compresses
    rw [leaf, head, same f.digest (by omega), same (f.digest + 1) (by omega),
      same f.value (by omega), same (f.value + 1) (by omega), same f.index (by omega),
      same f.generator (by omega)]
    exact fun ⟨p, i, g, c⟩ => h.folds f hf ⟨p, i, g, fun k hk =>
      (same (f.coins + k) (by omega)).symm.trans (c k hk)⟩
  digits d hd := by
    have := below.digits d hd
    unfold DigitRow.Holds
    rw [same _ this.1, same _ this.2]
    exact h.digits d hd
  dots d hd := by
    have := below.dots d hd
    unfold Dot.Holds
    rw [same d.a₀ (by omega), same d.b₀ (by omega), same d.a₁ (by omega), same d.b₁ (by omega),
      same d.a₂ (by omega), same d.b₂ (by omega), same d.d (by omega), same d.out (by omega)]
    exact h.dots d hd
  gates g hg := by
    have := below.gates g hg
    unfold Gate.Holds
    rw [same g.a (by omega), same g.b (by omega), same g.d (by omega), same g.out (by omega)]
    exact h.gates g hg

end Rows

namespace Program

/-- The rows of a program. -/
def rows (p : Program) : Rows := ⟨p.folds, p.digits, p.dots, p.gates⟩

/-- The pinned cells: fixed cells, public words and constants. A public word is
a base element because the bus tuple of the statement has no other lanes. -/
structure Pinned (p : Program) (words : Nat → Fp) (a : Assignment) : Prop where
  fixed : ∀ c ∈ p.fixed, a c.1 = ⟨Fp.ofNat c.2.1, Fp.ofNat c.2.2.1, Fp.ofNat c.2.2.2⟩
  publicCells : ∀ i < 9, a (p.publicCells.getD i 0) = Ef.ofBase (words i)
  constants : ∀ c ∈ p.constants, a c.1 = Ef.ofBase (Fp.ofNat c.2)

/-- The assignment satisfies the program for these public words. -/
structure Satisfies (p : Program) (C : Compression) (F : Folding) (words : Nat → Fp)
    (a : Assignment) : Prop where
  pinned : p.Pinned words a
  rows : p.rows.Holds C F a

end Program

/-! ## What the commitment enforces -/

/-- The statement of a child: the first lanes of its cells. -/
def LeafPorts.statement (a : Assignment) (p : LeafPorts) : Statement where
  program i := (a (p.program.getD i 0)).c0
  zkvm := (a (p.words.getD 0 0)).c0
  vkey i := (a (p.words.getD (1 + i) 0)).c0
  hash i := (a (p.words.getD (5 + i) 0)).c0

/-- What `leaf` enforces on the cells of one child. -/
structure LeafSpec (C : Compression) (a : Assignment) (p : LeafPorts) : Prop where
  /-- All cells of the program digest and of the statement are base elements. -/
  base : ∀ c ∈ p.program ++ p.words, (a c).isBase
  /-- The identifier is below `2^16` and is not the one of an aggregate. -/
  admitted : (p.statement a).Admitted
  /-- The first output is the chain key of the child. -/
  key : a (p.packed.getD 0 0) = (C (p.statement a).step).1
  /-- The cell after it has the last lane of the key and no other limbs. -/
  keyLane : a (p.packed.getD 0 0 + 1) = Ef.ofBase (C (p.statement a).step).2
  /-- `key.at(1) + u zkvm + u² h₀`. -/
  second : a (p.packed.getD 1 0) = a (p.packed.getD 0 0 + 1) + Ef.U * a (p.words.getD 0 0) +
    Ef.U2 * a (p.words.getD 5 0)
  /-- `h₁ + u h₂ + u² h₃`. -/
  third : a (p.packed.getD 2 0) = a (p.words.getD 6 0) + Ef.U * a (p.words.getD 7 0) +
    Ef.U2 * a (p.words.getD 8 0)

/-- What a commitment program enforces: every child satisfies its leaf rows and
the nine public words are `(4, AGGREGATE_VKEY_V1, aggregate_public_hash)`. -/
structure CommitSpec (C : Compression) (a : Assignment) (words : Nat → Fp)
    (ports : List LeafPorts) : Prop where
  leaves : ∀ p ∈ ports, LeafSpec C a p
  words : ∃ d, aggregatePublicHash C (ports.map fun p => (p.statement a).leaf C) = some d ∧
    ∀ i < 9, words i = statementWords d i

end Rvm
