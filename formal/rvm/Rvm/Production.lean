import Rvm.Aggregate
import Rvm.Memory
import Rvm.Compiled.Production
import Rvm.Reflect.Table

/-! The commitments inside the programs of `Aggregate::KEY` and `Aggregate4::KEY`.

`Compiled/Production` has the packed chunks of the two compiled aggregates that
`leaf` and `commit` fill. `ProductionSlice.Satisfies` reads their rows from the
words. The kernel checks that these rows are the ones of the standalone
commitments in `Compiled/Commit` at other cells, so the theorems about those
apply. A row can also have lanes of a child verifier. They are listed, and they
belong to the hypothesis of soundness and to the conclusion of completeness.

The slice also has the second row of every fold of the program, in `chains`. The kernel
checks that they agree with the folds of the commitment (`Canonical.shared`), and that the
Merkle chains they name are disjoint ranges of the chain permutations (`Canonical.region`
and `Canonical.disjoint`).

The verifiers themselves are not here. Nothing below says that the statement of
a child has a valid proof. -/
noncomputable section

namespace Rvm

open Lean.Grind (Semiring)
open Reflect (force force_eq select select_eq andThen andThen_eq orElse orElse_eq allBelow allBelow_sound)

/-! ## The meaning of a slice -/

namespace ProductionSlice

/-- The constants in the order of their cells. -/
def values (s : ProductionSlice) : List Nat := s.constants.flatMap Packed.words

def foldRows (s : ProductionSlice) : List (Option FoldRow) :=
  s.folds.map fun r => decodeFoldRow r.first.chunk r.second.chunk
def digitRows (s : ProductionSlice) : List (Option DigitRow) :=
  s.digits.map fun r => decodeDigitRow r.words.chunk
/-- Both lanes of every dot row, whoever uses them. -/
def dotLanes (s : ProductionSlice) : List Dot := s.dots.flatMap fun r => decodeDotRow r.words.chunk
/-- All four lanes of every gate row, whoever uses them. -/
def gateLanes (s : ProductionSlice) : List Gate :=
  s.gates.flatMap fun r => decodeGateRow r.words.chunk

/-- The assignment satisfies every chunk of the commitment for these public words. A chunk
is unpacked first, and all of its lanes must hold, also those that a child verifier uses.
This says nothing about `chains`. They only matter for `Canonical` and `Trace.Absorbs`. -/
structure Satisfies (s : ProductionSlice) (C : Compression) (F : Folding) (words : Nat → Fp)
    (a : Assignment) : Prop where
  fixed : ∀ c ∈ s.fixed, a c.1 = ⟨Fp.ofNat c.2.1, Fp.ofNat c.2.2.1, Fp.ofNat c.2.2.2⟩
  publicCells : ∀ i < 9, a (s.publicCells.getD i 0) = Ef.ofBase (words i)
  constants : ∀ i < s.values.length, a (Layout.PORTS + i) = Ef.ofBase (Fp.ofNat (s.values.getD i 0))
  folds : ∀ r ∈ s.foldRows, ∃ f, r = some f ∧ f.Holds C F a
  digits : ∀ r ∈ s.digitRows, ∃ d, r = some d ∧ d.Holds a
  dots : ∀ d ∈ s.dotLanes, d.Holds a
  gates : ∀ g ∈ s.gateLanes, g.Holds a

/-- Two lists of ranges in the order of their starts, if both are in this order. -/
def merge : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | [], ys => ys
  | x :: xs, ys =>
    ys.takeWhile (·.1 < x.1) ++ x :: merge xs (ys.dropWhile (·.1 < x.1))

theorem mem_merge {p : Nat × Nat} : ∀ {xs ys : List (Nat × Nat)}, p ∈ xs ∨ p ∈ ys → p ∈ merge xs ys
  | [], _, h => h.resolve_left List.not_mem_nil
  | x :: xs, ys, h => by
    rw [merge, List.mem_append, List.mem_cons]
    rcases h with h | h
    · rcases List.mem_cons.1 h with h | h
      · exact .inr (.inl h)
      · exact .inr (.inr (mem_merge (.inl h)))
    · rw [← List.takeWhile_append_dropWhile (p := (·.1 < x.1)) (l := ys), List.mem_append] at h
      exact h.imp_right fun h => .inr (mem_merge (.inr h))

/-- First and last permutation of every Merkle chain of the program, by their position: two
chains for each base fold and one for each extension fold. -/
def spans (s : ProductionSlice) (baseFolds : Nat) : List (Nat × Nat) :=
  merge ((s.chains.take baseFolds).flatMap fun c => [foldChain c.words.chunk,
      (unpackControl c.words.chunk 3, unpackControl c.words.chunk 5)])
    ((s.chains.drop baseFolds).map fun c => foldChain c.words.chunk)

/-- Positions increase, so no chunk is listed twice. -/
abbrev Increasing (rows : List Nat) : Prop := ∀ p ∈ rows.zip rows.tail, p.1 < p.2

/-- The chunks are canonical and lie in the blocks of their chips. -/
structure Canonical (s : ProductionSlice) (l : Layout) : Prop where
  /-- All words are below the modulus. -/
  words : ∀ w ∈ s.values ++ s.folds.flatMap (fun r => r.first.words ++ r.second.words) ++
    (s.digits ++ s.dots ++ s.gates ++ s.chains).flatMap (·.words.words), w < P
  /-- All control entries are below `2^15`, so `pack_injective` applies. -/
  foldEntries : ∀ r ∈ s.folds,
    ValidControl (unpackControl r.first.chunk) ∧ ValidControl (unpackControl r.second.chunk)
  entries : ∀ r ∈ s.digits ++ s.dots ++ s.gates ++ s.chains,
    ValidControl (unpackControl r.words.chunk)
  /-- Every fold and digit row has a meaning. -/
  decodes : none ∉ s.foldRows ∧ none ∉ s.digitRows
  /-- The machine row of chunk `i` is `programStart + i`. -/
  folds : ∀ r ∈ s.folds, r.index % 2 = 0 ∧ l.extStart ≤ l.programStart + r.index ∧
    l.programStart + r.index + 1 < l.digitsStart
  digits : ∀ r ∈ s.digits,
    l.digitsStart ≤ l.programStart + r.index ∧ l.programStart + r.index < l.equalityStart
  dots : ∀ r ∈ s.dots,
    l.dotsStart ≤ l.programStart + r.index ∧ l.programStart + r.index < l.sboxesStart
  gates : ∀ r ∈ s.gates,
    l.gatesStart ≤ l.programStart + r.index ∧ l.programStart + r.index < l.memoryStart
  increasing : Increasing (s.folds.map (·.index)) ∧ Increasing (s.digits.map (·.index)) ∧
    Increasing (s.dots.map (·.index)) ∧ Increasing (s.gates.map (·.index))
  /-- The constants follow the last program row and fill their block. -/
  constants : s.constantRow = l.programRows ∧ s.constants.length = Layout.CHUNK * l.constants
  /-- `chains` has every fold of the program once. -/
  complete : s.chains.map (·.index) =
    (List.range (l.baseFolds + l.extFolds)).map fun j => 2 * j + 1
  /-- The second row of a fold of the commitment is the entry of `chains` at its position.
  If the two were different, no trace could absorb both. -/
  shared : ∀ r ∈ s.folds, s.chains[r.index / 2]? = some ⟨r.index + 1, r.second⟩
  /-- The chains of the whole program are ranges of chain permutations. By `shared` this
  includes the folds of the commitment. -/
  region : ∀ p ∈ s.spans l.baseFolds, 1 + l.hash + l.transcript ≤ p.1 ∧ p.2 < l.permutations
  /-- The chains of the whole program are disjoint, also those of the child verifiers. -/
  disjoint : (∀ p ∈ s.spans l.baseFolds, p.1 ≤ p.2) ∧
    ∀ p ∈ (s.spans l.baseFolds).zip (s.spans l.baseFolds).tail, p.1.2 < p.2.1

/-- The cells that the constraints fix, with their three lanes: `0`, `1`, `u` and `u²`. -/
def FIXED_CELLS : List (Nat × Nat × Nat × Nat) :=
  [(0, 0, 0, 0), (1, 1, 0, 0), (2, 0, 1, 0), (3, 0, 0, 1)]

/-- The fixed and public cells that the slice names are the ones that the constraints of
every machine pin. This says nothing about a trace. -/
structure PinsFixedPublic (s : ProductionSlice) : Prop where
  fixed : s.fixed = FIXED_CELLS
  publicCells : s.publicCells = (List.range 9).map (Bus.PUBLIC_CELL + ·)

/-- The named cells hold the constants of the commitment to `count` children, and
the frame is the output of a dot lane. -/
structure Names (s : ProductionSlice) (k : CommitCells) (count : Nat) : Prop where
  fixed : (k.u, 0, 1, 0) ∈ s.fixed ∧ (k.u2, 0, 0, 1) ∈ s.fixed
  constants : ∀ c ∈ [(k.limb28, 2 ^ 28), (k.limb56, 2 ^ 56), (k.foldGenerator, ROOT16.val),
      (k.minusOne, P - 1), (k.aggregateId, AGGREGATE_ID.val), (k.leafTag, AGG_LEAF_V1.val),
      (k.count, count)] ++ k.vkey.zip ((List.range 4).map (lane AGGREGATE_VKEY_V1)),
    Layout.PORTS ≤ c.1 ∧ s.values[c.1 - Layout.PORTS]? = some c.2
  vkey : k.vkey.length = 4
  frame : (⟨k.u, k.leafTag, k.u2, k.count, 0, 0, 0, k.frame⟩ : Dot) ∈ s.dotLanes

end ProductionSlice

/-! ## Relocation -/

section
variable {ρ : Nat → Nat} {C : Compression} {F : Folding} {a : Assignment}

private def Gate.map (ρ : Nat → Nat) (g : Gate) : Gate := ⟨ρ g.a, ρ g.b, ρ g.d, ρ g.out⟩
private def Dot.map (ρ : Nat → Nat) (g : Dot) : Dot :=
  ⟨ρ g.a₀, ρ g.b₀, ρ g.a₁, ρ g.b₁, ρ g.a₂, ρ g.b₂, ρ g.d, ρ g.out⟩
private def DigitRow.map (ρ : Nat → Nat) (g : DigitRow) : DigitRow := ⟨ρ g.input, ρ g.output, g.width⟩
private def FoldRow.map (ρ : Nat → Nat) (f : FoldRow) : FoldRow :=
  ⟨ρ f.leaf, ρ f.digest, ρ f.coins, ρ f.value, ρ f.index, ρ f.generator, f.permutations⟩
private def LeafPorts.map (ρ : Nat → Nat) (p : LeafPorts) : LeafPorts :=
  ⟨p.program.map ρ, p.words.map ρ, p.packed.map ρ⟩

/-- The cells that a fold reads by their distance stay together. -/
private def FoldRow.Together (ρ : Nat → Nat) (f : FoldRow) : Prop :=
  (∀ i < 16, ρ (f.leaf + i) = ρ f.leaf + i) ∧ ρ (f.digest + 1) = ρ f.digest + 1 ∧
    (∀ i < 4, ρ (f.coins + i) = ρ f.coins + i) ∧ ρ (f.value + 1) = ρ f.value + 1

private instance (f : FoldRow) : Decidable (f.Together ρ) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

private theorem fold_map {f : FoldRow} (t : f.Together ρ) :
    ((f.map ρ).Compresses a ↔ f.Compresses fun c => a (ρ c)) ∧
      ((f.map ρ).Holds C F a ↔ f.Holds C F fun c => a (ρ c)) := by
  obtain ⟨leaf, digest, coins, value⟩ := t
  have compresses : (f.map ρ).Compresses a ↔ f.Compresses fun c => a (ρ c) := by
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    show a (ρ f.coins + i) = 0 ↔ a (ρ (f.coins + i)) = 0
    rw [coins i hi]
  have all : (fun i : Fin 16 => a (ρ (f.leaf + i))) = fun i : Fin 16 => a (ρ f.leaf + i) :=
    funext fun i => by rw [leaf i i.isLt]
  have head : (fun i : Fin 8 => a (ρ (f.leaf + i))) = fun i : Fin 8 => a (ρ f.leaf + i) :=
    funext fun i => by rw [leaf i (by omega)]
  refine ⟨compresses, ?_⟩
  unfold FoldRow.Holds
  rw [compresses]
  dsimp only [FoldRow.map]
  rw [all, head, digest, value]

private theorem getD_map (zero : ρ 0 = 0) (l : List Nat) (i : Nat) :
    (l.map ρ).getD i 0 = ρ (l.getD i 0) := by
  induction l generalizing i with
  | nil => exact zero.symm
  | cons x l ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

private theorem statement_map (zero : ρ 0 = 0) (p : LeafPorts) :
    (p.map ρ).statement a = p.statement fun c => a (ρ c) := by
  simp only [LeafPorts.statement, LeafPorts.map, getD_map zero]

private theorem leaf_spec_map (zero : ρ 0 = 0) {p : LeafPorts}
    (next : ρ (p.packed.getD 0 0 + 1) = ρ (p.packed.getD 0 0) + 1)
    (s : LeafSpec C (fun c => a (ρ c)) p) : LeafSpec C a (p.map ρ) := by
  have packed := fun i => getD_map zero p.packed i
  have words := fun i => getD_map zero p.words i
  obtain ⟨base, admitted, key, keyLane, second, third⟩ := s
  rw [next] at keyLane second
  constructor
  · intro c m
    rw [show (p.map ρ).program ++ (p.map ρ).words = (p.program ++ p.words).map ρ from
      List.map_append.symm] at m
    obtain ⟨c, m', rfl⟩ := List.mem_map.1 m
    exact base c m'
  · rw [statement_map zero]
    exact admitted
  · rw [statement_map zero, show (p.map ρ).packed = p.packed.map ρ from rfl, packed]
    exact key
  · rw [statement_map zero, show (p.map ρ).packed = p.packed.map ρ from rfl, packed]
    exact keyLane
  · rw [show (p.map ρ).packed = p.packed.map ρ from rfl,
      show (p.map ρ).words = p.words.map ρ from rfl]
    simp only [packed, words]
    exact second
  · rw [show (p.map ρ).packed = p.packed.map ρ from rfl,
      show (p.map ρ).words = p.words.map ρ from rfl]
    simp only [packed, words]
    exact third

end

/-- The new cell of each old cell. The moves cover the old cells in order. The
tests are Boolean, and the recursion is that of `List.rec`, because the kernel evaluates
those faster. -/
private def relocate (ms : List Move) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun m _ rest c =>
    select (Nat.blt c (Nat.add m.source m.count)) (Nat.add m.target (Nat.sub c m.source)) (rest c)) ms

/-- The old cell of a new cell, if it has one. -/
private def origin (ms : List Move) : Nat → Option Nat :=
  List.rec (motive := fun _ => Nat → Option Nat) (fun _ => none) (fun m _ rest x =>
    select (andThen (Nat.ble m.target x) (Nat.blt x (Nat.add m.target m.count)))
      (some (Nat.add m.source (Nat.sub x m.target))) (rest x)) ms

namespace ProductionSlice

/-- Fixed cells, public words and constants, which end at `top`. -/
private def pinned (top x : Nat) : Bool := Nat.blt x 13 || Nat.ble 16 x && Nat.blt x top

/-- The cell is the zero cell or belongs to a child verifier. -/
private def idle (top : Nat) (ms : List Move) (x : Nat) : Bool :=
  Nat.beq x 0 || !pinned top x && (origin ms x).isNone

/-- Cell `c` keeps its place, is a constant, or can be found again. -/
private def separate (constants : List (Nat × Nat)) (top : Nat) (ms : List Move) (c : Nat) : Bool :=
  force (relocate ms c) fun x =>
    orElse (orElse (andThen (Nat.blt c 13) (Nat.beq x c))
      (andThen (!pinned top x) (Option.rec (motive := fun _ => Bool) false (Nat.beq · c) (origin ms x))))
      (constants.any fun v => Nat.beq v.1 c)

private theorem not_pinned {top x : Nat} (h : (!pinned top x) = true) :
    ¬x < 13 ∧ ¬(Layout.PORTS ≤ x ∧ x < top) := by
  simp only [pinned, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff] at h
  refine ⟨fun lt => ?_, fun mid => ?_⟩
  · have := Nat.ble_eq_true_of_le (Nat.succ_le_of_lt lt)
    exact absurd h.1 (by simp only [Nat.blt, this, Bool.true_eq_false, not_false_eq_true])
  · have low : Nat.ble 16 x = true := Nat.ble_eq_true_of_le mid.1
    have high := Nat.ble_eq_true_of_le (Nat.succ_le_of_lt mid.2)
    rcases h.2 with h | h
    · rw [low] at h; cases h
    · rw [Nat.blt, high] at h; cases h

private theorem idle_cases {top : Nat} {ms : List Move} {x : Nat} (h : idle top ms x) :
    x = 0 ∨ (!pinned top x) = true ∧ origin ms x = none := by
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · exact .inl (Nat.eq_of_beq_eq_true h)
  · have ⟨free, gone⟩ := Bool.and_eq_true _ _ ▸ h
    exact .inr ⟨free, Option.isNone_iff_eq_none.1 gone⟩

private theorem separate_cases {constants : List (Nat × Nat)} {top : Nat} {ms : List Move}
    {c : Nat} (h : separate constants top ms c) :
    (c < 13 ∧ relocate ms c = c) ∨
      ((!pinned top (relocate ms c)) = true ∧ origin ms (relocate ms c) = some c) ∨
      ∃ v ∈ constants, v.1 = c := by
  rw [separate, force_eq, orElse_eq, orElse_eq, andThen_eq, andThen_eq] at h
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · rcases Bool.or_eq_true _ _ ▸ h with h | h
    · have ⟨low, same⟩ := Bool.and_eq_true _ _ ▸ h
      exact .inl ⟨Nat.le_of_ble_eq_true low, Nat.eq_of_beq_eq_true same⟩
    · have ⟨free, back⟩ := Bool.and_eq_true _ _ ▸ h
      refine .inr (.inl ⟨free, ?_⟩)
      cases eq : origin ms (relocate ms c) with
      | none => rw [eq] at back; cases back
      | some c' => rw [eq] at back; rw [Nat.eq_of_beq_eq_true back]
  · obtain ⟨v, m, eq⟩ := List.any_eq_true.1 h
    exact .inr (.inr ⟨v, m, Nat.eq_of_beq_eq_true eq⟩)

/-- The rows of `s` are the rows of `p` at the cells `relocate ms`, the lanes of
the child verifiers in `dots` and `gates`, and empty lanes. The cells of `p` lie
below `n`, and the constants of `s` below `top`. The kernel evaluates every field
on the exported data. -/
private structure Embeds (p : Program) (old : List LeafPorts) (s : ProductionSlice)
    (new : List LeafPorts) (ms : List Move) (sharedDots : List Dot) (sharedGates : List Gate)
    (n top : Nat) : Prop where
  zero : relocate ms 0 = 0
  fixed : s.fixed = p.fixed ∧ (0, 0, 0, 0) ∈ p.fixed ∧
    ∀ c ∈ p.fixed, c.1 < 13 ∧ relocate ms c.1 = c.1
  publicCells : s.publicCells = p.publicCells ∧ ∀ i < 9,
    p.publicCells.getD i 0 < 13 ∧ relocate ms (p.publicCells.getD i 0) = p.publicCells.getD i 0
  lastConstant : Layout.PORTS + s.values.length = top
  constants : ∀ c ∈ p.constants, relocate ms c.1 = 0 ∧ c.2 = 0 ∨
    Layout.PORTS ≤ relocate ms c.1 ∧ relocate ms c.1 - Layout.PORTS < s.values.length ∧
      s.values.getD (relocate ms c.1 - Layout.PORTS) 0 = c.2
  folds : s.foldRows = p.folds.map fun f => some (f.map (relocate ms))
  digits : s.digitRows = p.digits.map fun d => some (d.map (relocate ms))
  dots : s.dotLanes.filter (fun d => ¬(d = ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ ∨ d ∈ sharedDots)) =
    p.dots.map (Dot.map (relocate ms))
  gates : s.gateLanes.filter (fun g => ¬(g = ⟨0, 0, 0, 0⟩ ∨ g ∈ sharedGates)) =
    p.gates.map (Gate.map (relocate ms))
  together : ∀ f ∈ p.folds, f.Together (relocate ms)
  ports : new = old.map (LeafPorts.map (relocate ms))
  packed : ∀ q ∈ old,
    relocate ms (q.packed.getD 0 0 + 1) = relocate ms (q.packed.getD 0 0) + 1
  /-- The rest is for completeness. -/
  belowFolds : ∀ f ∈ p.folds, f.leaf + 15 < n ∧ f.digest + 1 < n ∧ f.coins + 3 < n ∧
    f.value + 1 < n ∧ f.index < n ∧ f.generator < n
  belowDigits : ∀ d ∈ p.digits, d.input < n ∧ d.output < n
  belowDots : ∀ d ∈ p.dots, d.a₀ < n ∧ d.b₀ < n ∧ d.a₁ < n ∧ d.b₁ < n ∧ d.a₂ < n ∧ d.b₂ < n ∧
    d.d < n ∧ d.out < n
  belowGates : ∀ g ∈ p.gates, g.a < n ∧ g.b < n ∧ g.d < n ∧ g.out < n
  belowPorts : ∀ q ∈ old, (∀ i < 4, q.program.getD i 0 < n) ∧ ∀ i < 9, q.words.getD i 0 < n
  /-- No two cells of `p` meet, except constants of one value. -/
  separate : allBelow (separate p.constants top ms) n = true
  idleDots : ∀ d ∈ sharedDots, (idle top ms d.a₀ ∨ idle top ms d.b₀) ∧
    (idle top ms d.a₁ ∨ idle top ms d.b₁) ∧ (idle top ms d.a₂ ∨ idle top ms d.b₂) ∧
    idle top ms d.d ∧ idle top ms d.out
  idleGates : ∀ g ∈ sharedGates, (idle top ms g.a ∨ idle top ms g.b) ∧ idle top ms g.d ∧
    idle top ms g.out

section
variable {p : Program} {ports ports' : List LeafPorts} {s : ProductionSlice} {ms : List Move}
  {dots : List Dot} {gates : List Gate} {n top : Nat} {C : Compression} {F : Folding}
  {words : Nat → Fp} {a : Assignment}

/-- The old cells of an assignment to the slice satisfy the old program. -/
private theorem Embeds.sound (e : Embeds p ports s ports' ms dots gates n top)
    (h : s.Satisfies C F words a) : p.Satisfies C F words fun c => a (relocate ms c) where
  pinned :=
    { fixed := fun c m => by
        rw [(e.fixed.2.2 c m).2]
        exact h.fixed c (e.fixed.1 ▸ m)
      publicCells := fun i hi => by
        rw [(e.publicCells.2 i hi).2, ← e.publicCells.1]
        exact h.publicCells i hi
      constants := fun c m => by
        rcases e.constants c m with ⟨to, value⟩ | ⟨low, high, value⟩
        · rw [to, value]
          exact h.fixed (0, 0, 0, 0) (e.fixed.1 ▸ e.fixed.2.1)
        · have := h.constants _ high
          rwa [Nat.add_sub_cancel' low, value] at this }
  rows :=
    { folds := fun f m => by
        obtain ⟨f', eq, hold⟩ := h.folds (some (f.map (relocate ms)))
          (e.folds ▸ List.mem_map.2 ⟨f, m, rfl⟩)
        cases eq
        exact (fold_map (e.together f m)).2.1 hold
      digits := fun d m => by
        obtain ⟨d', eq, hold⟩ := h.digits (some (d.map (relocate ms)))
          (e.digits ▸ List.mem_map.2 ⟨d, m, rfl⟩)
        cases eq
        exact hold
      dots := fun d m => h.dots (d.map (relocate ms))
        (List.mem_filter.1 (e.dots ▸ List.mem_map.2 ⟨d, m, rfl⟩)).1
      gates := fun g m => h.gates (g.map (relocate ms))
        (List.mem_filter.1 (e.gates ▸ List.mem_map.2 ⟨g, m, rfl⟩)).1 }

/-- The leaves are read from the same cells. -/
private theorem Embeds.leaves (e : Embeds p ports s ports' ms dots gates n top) :
    (ports'.map fun q => (q.statement a).leaf C) =
      ports.map fun q => (q.statement fun c => a (relocate ms c)).leaf C := by
  rw [e.ports, List.map_map]
  exact List.map_congr_left fun q _ => congrArg (Statement.leaf C) (statement_map e.zero q)

private theorem Embeds.spec (e : Embeds p ports s ports' ms dots gates n top)
    (h : CommitSpec C (fun c => a (relocate ms c)) words ports) : CommitSpec C a words ports' := by
  obtain ⟨leaves, d, hash, eq⟩ := h
  refine ⟨fun q m => ?_, d, ?_, eq⟩
  · rw [e.ports] at m
    obtain ⟨q, m', rfl⟩ := List.mem_map.1 m
    exact leaf_spec_map e.zero (e.packed q m') (leaves q m')
  · exact (congrArg _ e.leaves).trans hash

/-- An assignment to the old cells, with the constants of the slice. The cells of
the child verifiers are zero. -/
private def extend (s : ProductionSlice) (ms : List Move) (a : Assignment) : Assignment := fun x =>
  if x < 13 then a x
  else if Layout.PORTS ≤ x ∧ x < Layout.PORTS + s.values.length then
    Ef.ofBase (Fp.ofNat (s.values.getD (x - Layout.PORTS) 0))
  else match origin ms x with
    | some c => a c
    | none => 0

private theorem extend_low {x : Nat} (h : x < 13) : s.extend ms a x = a x := ite_eq_left h

private theorem extend_free (last : Layout.PORTS + s.values.length = top) {x : Nat}
    (h : (!pinned top x) = true) : s.extend ms a x =
    match origin ms x with
      | some c => a c
      | none => 0 := by
  subst last
  unfold extend
  have ⟨low, mid⟩ := not_pinned h
  rw [ite_eq_right low, ite_eq_right mid]

private theorem extend_constant {i : Nat} (h : i < s.values.length) :
    s.extend ms a (Layout.PORTS + i) = Ef.ofBase (Fp.ofNat (s.values.getD i 0)) := by
  have : Layout.PORTS = 16 := rfl
  unfold extend
  rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

private theorem idle_zero (last : Layout.PORTS + s.values.length = top) {x : Nat}
    (zero : a 0 = 0) (h : idle top ms x) : s.extend ms a x = 0 := by
  rcases idle_cases h with rfl | ⟨free, none⟩
  · exact (extend_low (by decide)).trans zero
  · rw [extend_free last free, none]

private theorem idle_mul (last : Layout.PORTS + s.values.length = top) {x y : Nat}
    (zero : a 0 = 0) (h : idle top ms x ∨ idle top ms y) :
    s.extend ms a x * s.extend ms a y = 0 := by
  rcases h with h | h <;> rw [idle_zero last zero h]
  · exact Semiring.zero_mul _
  · exact Semiring.mul_zero _

private theorem Embeds.extends (e : Embeds p ports s ports' ms dots gates n top)
    (h : p.Satisfies C F words a) : ∀ c < n, s.extend ms a (relocate ms c) = a c := by
  have zero : a 0 = 0 := h.pinned.fixed _ e.fixed.2.1
  intro c hc
  rcases separate_cases (allBelow_sound e.separate c hc) with
    ⟨low, same⟩ | ⟨free, back⟩ | ⟨v, m, rfl⟩
  · rw [same, extend_low low]
  · rw [extend_free e.lastConstant free, back]
  · rw [h.pinned.constants v m]
    rcases e.constants v m with ⟨to, value⟩ | ⟨low, high, value⟩
    · rw [to, value, extend_low (by decide), zero]
      rfl
    · have := extend_constant (ms := ms) (a := a) high
      rwa [Nat.add_sub_cancel' low, value] at this

/-- An assignment to the old program extends to every lane of the slice. -/
private theorem Embeds.complete (e : Embeds p ports s ports' ms dots gates n top)
    (h : p.Satisfies C F words a) : s.Satisfies C F words (s.extend ms a) := by
  have zero : a 0 = 0 := h.pinned.fixed _ e.fixed.2.1
  have rows := h.rows.agree ⟨e.belowFolds, e.belowDigits, e.belowDots, e.belowGates⟩ (e.extends h)
  constructor
  · intro c m
    rw [e.fixed.1] at m
    rw [extend_low (e.fixed.2.2 c m).1]
    exact h.pinned.fixed c m
  · intro i hi
    rw [e.publicCells.1, extend_low (e.publicCells.2 i hi).1]
    exact h.pinned.publicCells i hi
  · exact fun i hi => extend_constant hi
  · intro r m
    rw [e.folds] at m
    obtain ⟨f, m', rfl⟩ := List.mem_map.1 m
    exact ⟨_, rfl, (fold_map (e.together f m')).2.2 (rows.folds f m')⟩
  · intro r m
    rw [e.digits] at m
    obtain ⟨d, m', rfl⟩ := List.mem_map.1 m
    exact ⟨_, rfl, rows.digits d m'⟩
  · intro d m
    by_cases other : d = ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ ∨ d ∈ dots
    · have idles : (idle top ms d.a₀ ∨ idle top ms d.b₀) ∧ (idle top ms d.a₁ ∨ idle top ms d.b₁) ∧
          (idle top ms d.a₂ ∨ idle top ms d.b₂) ∧ idle top ms d.d ∧ idle top ms d.out := by
        rcases other with rfl | m
        · exact ⟨.inl rfl, .inl rfl, .inl rfl, rfl, rfl⟩
        · exact e.idleDots d m
      obtain ⟨h₀, h₁, h₂, hd, ho⟩ := idles
      have last := e.lastConstant
      unfold Dot.Holds
      rw [idle_mul last zero h₀, idle_mul last zero h₁, idle_mul last zero h₂,
        idle_zero last zero hd, idle_zero last zero ho]
      simp only [Semiring.add_zero]
    · have m : d ∈ s.dotLanes.filter fun d => ¬(d = ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ ∨ d ∈ dots) :=
        List.mem_filter.2 ⟨m, decide_eq_true other⟩
      rw [e.dots] at m
      obtain ⟨d, m', rfl⟩ := List.mem_map.1 m
      exact rows.dots d m'
  · intro g m
    by_cases other : g = ⟨0, 0, 0, 0⟩ ∨ g ∈ gates
    · have idles : (idle top ms g.a ∨ idle top ms g.b) ∧ idle top ms g.d ∧ idle top ms g.out := by
        rcases other with rfl | m
        · exact ⟨.inl rfl, rfl, rfl⟩
        · exact e.idleGates g m
      obtain ⟨h₀, hd, ho⟩ := idles
      have last := e.lastConstant
      unfold Gate.Holds
      rw [idle_mul last zero h₀, idle_zero last zero hd, idle_zero last zero ho]
      exact Semiring.add_zero _
    · have m : g ∈ s.gateLanes.filter fun g => ¬(g = ⟨0, 0, 0, 0⟩ ∨ g ∈ gates) :=
        List.mem_filter.2 ⟨m, decide_eq_true other⟩
      rw [e.gates] at m
      obtain ⟨g, m', rfl⟩ := List.mem_map.1 m
      exact rows.gates g m'

/-- The extended assignment has the same statements. -/
private theorem Embeds.statements (e : Embeds p ports s ports' ms dots gates n top)
    (h : p.Satisfies C F words a) :
    ports'.map (·.statement (s.extend ms a)) = ports.map (·.statement a) := by
  have same := e.extends h
  rw [e.ports, List.map_map]
  refine List.map_congr_left fun q m => ?_
  refine (statement_map e.zero q).trans ?_
  have ⟨program, cells⟩ := e.belowPorts q m
  simp only [LeafPorts.statement, Statement.mk.injEq]
  refine ⟨funext fun i => ?_, ?_, funext fun i => ?_, funext fun i => ?_⟩
  · rw [same _ (program i i.isLt)]
  · rw [same _ (cells 0 (by decide))]
  · rw [same _ (cells (1 + i) (by omega))]
  · rw [same _ (cells (5 + i) (by omega))]

private theorem Embeds.compress (e : Embeds p ports s ports' ms dots gates n top)
    (h : ∀ f ∈ p.folds, f.Compresses fun c => a (relocate ms c)) :
    ∀ r ∈ s.foldRows, ∃ f, r = some f ∧ f.Compresses a := by
  intro r m
  rw [e.folds] at m
  obtain ⟨f, m', rfl⟩ := List.mem_map.1 m
  exact ⟨_, rfl, (fold_map (C := fun _ => (0, 0)) (F := fun _ => (0, 0)) (e.together f m')).1.2 (h f m')⟩

end

/-! ## The two programs -/

/-- These rows have the input, the output and the width of these digits, in this order. -/
private def sameDigits (ρ : Nat → Nat) : List RowChunk → List DigitRow → Bool
  | [], [] => true
  | r :: rs, d :: ds => (match digitFields r.words with
      | some e => Nat.beq e.input (ρ d.input) && (Nat.beq e.output (ρ d.output) && Nat.beq e.width d.width)
      | none => false) && sameDigits ρ rs ds
  | _, _ => false

private theorem same_digits {ρ : Nat → Nat} : ∀ {rs : List RowChunk} {ds : List DigitRow},
    sameDigits ρ rs ds = true →
      (rs.map fun r => decodeDigitRow r.words.chunk) = ds.map fun d => some (d.map ρ)
  | [], [], _ => rfl
  | r :: rs, d :: ds, h => by
    rw [sameDigits, Bool.and_eq_true] at h
    obtain ⟨first, rest⟩ := h
    split at first
    · next e fields =>
      simp only [Bool.and_eq_true] at first
      obtain ⟨input, output, width⟩ := first
      rw [List.map_cons, List.map_cons, digit_fields_sound fields, same_digits rest]
      obtain ⟨i, o, w⟩ := e
      obtain rfl := Nat.eq_of_beq_eq_true input
      obtain rfl := Nat.eq_of_beq_eq_true output
      obtain rfl := Nat.eq_of_beq_eq_true width
      rfl
    · cases first
  | [], _ :: _, h | _ :: _, [], h => nomatch h

private theorem folds2 : Compiled.Production.Two.slice.foldRows =
    Compiled.Commit2.program.folds.map fun f => some (f.map (relocate Compiled.Production.Two.moves)) := by
  decide +kernel

private theorem digits2 : Compiled.Production.Two.slice.digitRows =
    Compiled.Commit2.program.digits.map fun d => some (d.map (relocate Compiled.Production.Two.moves)) :=
  same_digits (by decide +kernel)

private theorem embeds2 : Embeds Compiled.Commit2.program Compiled.Commit2.ports
    Compiled.Production.Two.slice Compiled.Production.Two.ports Compiled.Production.Two.moves
    Compiled.Production.Two.sharedDots Compiled.Production.Two.sharedGates 252 288 := by
  constructor
  case folds => exact folds2
  case digits => exact digits2
  all_goals decide +kernel

private theorem folds4 : Compiled.Production.Four.slice.foldRows =
    Compiled.Commit4.program.folds.map fun f => some (f.map (relocate Compiled.Production.Four.moves)) := by
  decide +kernel

private theorem digits4 : Compiled.Production.Four.slice.digitRows =
    Compiled.Commit4.program.digits.map fun d => some (d.map (relocate Compiled.Production.Four.moves)) :=
  same_digits (by decide +kernel)

private theorem embeds4 : Embeds Compiled.Commit4.program Compiled.Commit4.ports
    Compiled.Production.Four.slice Compiled.Production.Four.ports Compiled.Production.Four.moves
    Compiled.Production.Four.sharedDots Compiled.Production.Four.sharedGates 467 288 := by
  constructor
  case folds => exact folds4
  case digits => exact digits4
  all_goals decide +kernel

/-- The words and the entries of a slice. -/
private def canonicalWords (s : ProductionSlice) : Bool :=
  s.values.all (Nat.blt · P) && s.folds.all (fun r => controlCheck r.first && controlCheck r.second) &&
    (s.digits ++ s.dots ++ s.gates ++ s.chains).all (controlCheck ·.words)

private theorem canonical_words {s : ProductionSlice} (h : canonicalWords s = true) :
    (∀ w ∈ s.values ++ s.folds.flatMap (fun r => r.first.words ++ r.second.words) ++
      (s.digits ++ s.dots ++ s.gates ++ s.chains).flatMap (·.words.words), w < P) ∧
    (∀ r ∈ s.folds,
      ValidControl (unpackControl r.first.chunk) ∧ ValidControl (unpackControl r.second.chunk)) ∧
    ∀ r ∈ s.digits ++ s.dots ++ s.gates ++ s.chains, ValidControl (unpackControl r.words.chunk) := by
  simp only [canonicalWords, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨values, folds⟩, rows⟩ := h
  refine ⟨fun w m => ?_, fun r m => ⟨(control_check_sound (folds r m).1).2,
    (control_check_sound (folds r m).2).2⟩, fun r m => (control_check_sound (rows r m)).2⟩
  rcases List.mem_append.1 m with m | m
  · rcases List.mem_append.1 m with m | m
    · exact Nat.le_of_ble_eq_true (values w m)
    · obtain ⟨r, m, hw⟩ := List.mem_flatMap.1 m
      rcases List.mem_append.1 hw with hw | hw
      · exact (control_check_sound (folds r m).1).1 w hw
      · exact (control_check_sound (folds r m).2).1 w hw
  · obtain ⟨r, m, hw⟩ := List.mem_flatMap.1 m
    exact (control_check_sound (rows r m)).1 w hw

private theorem none_not_mem {α β : Type} {f : α → β} {xs : List α} {ys : List (Option β)}
    (h : ys = xs.map fun x => some (f x)) : none ∉ ys := fun m => by
  obtain ⟨_, _, e⟩ := List.mem_map.1 (h ▸ m)
  cases e

end ProductionSlice

open ProductionSlice Compiled.Production

/-- The exported chunks of both keys are canonical and lie in the blocks of
`Compiled/Machines`. The slices have the program digests of the keys, and the
named cells hold the constants of the commitment. -/
theorem aggregate_commit_slices_canonical :
    (Two.slice.Canonical Compiled.Two.machine.layout ∧
      Two.slice.program = Compiled.Two.program ∧ Names Two.slice Two.cells 2) ∧
    (Four.slice.Canonical Compiled.Four.machine.layout ∧
      Four.slice.program = Compiled.Four.program ∧ Names Four.slice Four.cells 4) := by
  -- `decide` finds a classical instance for the members of `fixed`.
  have two : (2, 0, 1, 0) ∈ Two.slice.fixed ∧ (3, 0, 0, 1) ∈ Two.slice.fixed :=
    ⟨.tail _ (.tail _ (.head _)), .tail _ (.tail _ (.tail _ (.head _)))⟩
  have four : (2, 0, 1, 0) ∈ Four.slice.fixed ∧ (3, 0, 0, 1) ∈ Four.slice.fixed :=
    ⟨.tail _ (.tail _ (.head _)), .tail _ (.tail _ (.tail _ (.head _)))⟩
  have ⟨words₂, folds₂, entries₂⟩ := canonical_words (s := Two.slice) (by decide +kernel)
  have ⟨words₄, folds₄, entries₄⟩ := canonical_words (s := Four.slice) (by decide +kernel)
  exact ⟨⟨by
      constructor
      case words => exact words₂
      case foldEntries => exact folds₂
      case entries => exact entries₂
      case decodes => exact ⟨none_not_mem folds2, none_not_mem digits2⟩
      all_goals decide +kernel, by decide +kernel,
      two, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by
      constructor
      case words => exact words₄
      case foldEntries => exact folds₄
      case entries => exact entries₄
      case decodes => exact ⟨none_not_mem folds4, none_not_mem digits4⟩
      all_goals decide +kernel, by decide +kernel,
      four, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩

/-- Both slices name the fixed and public cells of every machine. -/
theorem aggregate_commit_slices_pin_cells :
    Two.slice.PinsFixedPublic ∧ Four.slice.PinsFixedPublic :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

section
variable {C : Compression} {F : Folding} {words : Nat → Fp} {a b : Assignment}

/-- The commitment inside the program of `Aggregate::KEY` is sound. The ports are
the cells that the two child verifiers write. -/
theorem production_commit2_sound (h : Two.slice.Satisfies C F words a) :
    CommitSpec C a words Two.ports :=
  embeds2.spec (commit2_compiled_sound (embeds2.sound h))

/-- The commitment inside the program of `Aggregate4::KEY` is sound. -/
theorem production_commit4_sound (h : Four.slice.Satisfies C F words a) :
    CommitSpec C a words Four.ports :=
  embeds4.spec (commit4_compiled_sound (embeds4.sound h))

/-- The commitment inside the program of `Aggregate::KEY` is complete. The
assignment satisfies all lanes of the exported chunks. It sets the other cells of
the child verifiers to zero, so it is no execution of a verifier. -/
theorem production_commit2_complete (C : Compression) (F : Folding) {s₀ s₁ : Statement}
    (h₀ : s₀.Admitted) (h₁ : s₁.Admitted) :
    ∃ d a, aggregatePublicHash C [s₀.leaf C, s₁.leaf C] = some d ∧
      Two.slice.Satisfies C F (statementWords d) a ∧
      Two.ports.map (·.statement a) = [s₀, s₁] := by
  obtain ⟨d, a, hash, sat, read⟩ := commit2_compiled_complete C F h₀ h₁
  exact ⟨d, _, hash, embeds2.complete sat, (embeds2.statements sat).trans read⟩

/-- The commitment inside the program of `Aggregate4::KEY` is complete. -/
theorem production_commit4_complete (C : Compression) (F : Folding) {s₀ s₁ s₂ s₃ : Statement}
    (h₀ : s₀.Admitted) (h₁ : s₁.Admitted) (h₂ : s₂.Admitted) (h₃ : s₃.Admitted) :
    ∃ d a, aggregatePublicHash C [s₀.leaf C, s₁.leaf C, s₂.leaf C, s₃.leaf C] = some d ∧
      Four.slice.Satisfies C F (statementWords d) a ∧
      Four.ports.map (·.statement a) = [s₀, s₁, s₂, s₃] := by
  obtain ⟨d, a, hash, sat, read⟩ := commit4_compiled_complete C F h₀ h₁ h₂ h₃
  exact ⟨d, _, hash, embeds4.complete sat, (embeds4.statements sat).trans read⟩

/-- Assignments to the two production programs with the same public words give a
collision of the compression function. -/
theorem production_domain_separation (h : Two.slice.Satisfies C F words a)
    (k : Four.slice.Satisfies C F words b) :
    ∃ w, extractBatchCollision C (Two.ports.map fun p => (p.statement a).leaf C)
      (Four.ports.map fun p => (p.statement b).leaf C) = some w ∧ IsCollision C w := by
  have ⟨w, extract, collision⟩ := compiled_domain_separation (embeds2.sound h) (embeds4.sound k)
  refine ⟨w, ?_, collision⟩
  rw [← extract, embeds2.leaves, embeds4.leaves]

/-- Every fold of the slices is a compression, so `FoldRow.Holds` is never
vacuous for them. -/
theorem production_folds_compress :
    (Two.slice.Satisfies C F words a →
      ∀ r ∈ Two.slice.foldRows, ∃ f, r = some f ∧ f.Compresses a) ∧
    (Four.slice.Satisfies C F words a →
      ∀ r ∈ Four.slice.foldRows, ∃ f, r = some f ∧ f.Compresses a) :=
  ⟨fun h => embeds2.compress (compiled_folds_compress (.inr (.inl rfl)) (embeds2.sound h)),
    fun h => embeds4.compress (compiled_folds_compress (.inr (.inr rfl)) (embeds4.sound h))⟩

end

end Rvm
