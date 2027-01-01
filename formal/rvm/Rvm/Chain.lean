import Rvm.Memory

/-! The Merkle chains of `core/rvm/src/air.rs` and the hashes of `core/merkle/src/quaternary.rs`.

The first part defines the quaternary tree hash over the permutation of `Rvm.Poseidon2`:
the digest of a leaf (`quaternaryLeaf`, `quaternaryLeaf16`), of a node (`quaternaryNode`)
and of a path (`merkleRoot`). `quaternaryLeaf8` is the compression of eight cells that the
commitment uses. The sample of `Rvm.Drift` compares them with Rust.

The second part follows a chain through an accepted trace. A fold row puts three tuples on
the bus: the state in which its chain starts, the leaf that it starts from, and what it
ends in. Each chain permutation hands a state to the next one, by absorbing four more
cells of the leaf or by climbing to the parent node. `Accepted.chain_sound` is the
result: the fold row has the root of a path from its leaf, and the point of the position
that the path takes in the domain. It holds for every number of blocks and levels.

A chain stops where another one starts. A program could let one chain start inside the
permutations of another, and then the first one would end in what the second computed. The
trace alone does not exclude this, so `chain_sound` has a hypothesis about the starts of
the other chains. `Rvm.Trace` derives it from the chunks of the program. -/
namespace Rvm

open Lean.Grind (Semiring)
open Poseidon2 (State permute)

/-! ## The quaternary tree hash -/

/-- Lane `i` of an extension element. -/
def Ef.limb (x : Ef) (i : Nat) : Fp := if i = 0 then x.c0 else if i = 1 then x.c1 else x.c2

namespace Digest

/-- Lane `i` of a digest. -/
def lane (d : Digest) (i : Nat) : Fp := if i < 3 then d.1.limb i else d.2

/-- A digest from its four lanes. -/
def ofLanes (x : Nat → Fp) : Digest := (⟨x 0, x 1, x 2⟩, x 3)

theorem lane_ofLanes (x : Nat → Fp) {i : Nat} (h : i < 4) : (ofLanes x).lane i = x i :=
  match i, h with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  | _ + 4, h => absurd h (by omega)

theorem ext_lane {d e : Digest} (h : ∀ i < 4, d.lane i = e.lane i) : d = e :=
  Prod.ext (Ef.ext (h 0 (by decide)) (h 1 (by decide)) (h 2 (by decide))) (h 3 (by decide))

/-- The digest of one permutation: its first four output lanes plus its first four input
lanes. All inputs of the tree hash are base elements. -/
def ofState (s : State) : Digest :=
  ofLanes fun i => (Poseidon2.get (permute s) i + Poseidon2.get s i).c0

end Digest

/-- The input of permutation `n` of a leaf. It absorbs cells `4 n` to `4 n + 3`, three
lanes each, and overwrites the rate with them. The capacity starts as `[LEAF_TAG, 0, 0, 0]`. -/
def leafState (cells : Nat → Ef) : Nat → State
  | 0 => fun i => if i.val < 12 then Ef.ofBase ((cells (i / 3)).limb (i % 3))
      else if i = 12 then Ef.ofBase LEAF_TAG else 0
  | n + 1 => fun i => if i.val < 12 then Ef.ofBase ((cells (4 * (n + 1) + i / 3)).limb (i % 3))
      else permute (leafState cells n) i

/-- `quaternary::leaf` of `4 blocks` extension cells, for `0 < blocks`. Rust refuses a leaf
without cells. Here zero blocks have the digest of one, and every theorem about a chain
has `0 < blocks`. -/
def quaternaryLeaf (cells : Nat → Ef) (blocks : Nat) : Digest :=
  .ofState (leafState cells (blocks - 1))

theorem quaternaryLeaf_congr {c d : Nat → Ef} {blocks : Nat} (pos : 0 < blocks)
    (h : ∀ k < 4 * blocks, c k = d k) : quaternaryLeaf c blocks = quaternaryLeaf d blocks := by
  have states : ∀ n, (∀ k < 4 * (n + 1), c k = d k) → leafState c n = leafState d n := by
    intro n
    induction n with
    | zero =>
      intro h
      funext i
      unfold leafState
      by_cases low : i.val < 12
      · rw [ite_eq_left low, ite_eq_left low, h _ (by omega)]
      · rw [ite_eq_right low, ite_eq_right low]
    | succ n ih =>
      intro h
      funext i
      unfold leafState
      by_cases low : i.val < 12
      · rw [ite_eq_left low, ite_eq_left low, h _ (by omega)]
      · rw [ite_eq_right low, ite_eq_right low, ih fun k hk => h k (by omega)]
  rw [quaternaryLeaf, quaternaryLeaf, states _ fun k hk => h k (by omega)]

/-- `quaternary::leaf` of eight extension cells, which is `Circuit::compress` and the
compression of `aggregate_public_hash`. -/
def quaternaryLeaf8 : Compression := fun cells => quaternaryLeaf (fun i => cells (Fin.ofNat 8 i)) 2

theorem quaternaryLeaf_eight (f : Nat → Ef) (a : Nat) :
    quaternaryLeaf (fun c => f (a + c)) 2 = quaternaryLeaf8 fun i => f (a + i) := by
  rw [quaternaryLeaf8]
  refine quaternaryLeaf_congr (by decide) fun k hk => ?_
  rw [show (Fin.ofNat 8 k).val = k from Nat.mod_eq_of_lt hk]

/-- The input of the one permutation of a leaf of sixteen base elements. -/
def leaf16State (values : Fin 16 → Fp) : State := fun i =>
  Ef.ofBase (values i) + if i = 15 then Ef.ofBase Bus.LEAF16 else 0

/-- `quaternary::leaf` of sixteen base elements. -/
def quaternaryLeaf16 (values : Fin 16 → Fp) : Digest := .ofState (leaf16State values)

/-- The input of the permutation of a node. -/
def nodeState (children : Fin 4 → Digest) : State := fun i =>
  Ef.ofBase ((children ⟨i / 4, by omega⟩).lane (i % 4)) +
    if i = 15 then Ef.ofBase Chips.NODE_TAG else 0

/-- `quaternary::node`. -/
def quaternaryNode (children : Fin 4 → Digest) : Digest := .ofState (nodeState children)

/-- One level of a path: the position of the lower node among the children of the next
one, and the digests of the children. The digest at `child` is not used. -/
structure Level where
  child : Fin 4
  digests : Fin 4 → Digest

/-- The parent of a node with the digest `d`. -/
def Level.parent (v : Level) (d : Digest) : Digest :=
  quaternaryNode fun i => if i = v.child then d else v.digests i

/-- The root that a path, leaf first, leads to. -/
def merkleRoot (leaf : Digest) (path : List Level) : Digest := path.foldl (fun d v => v.parent d) leaf

/-- The position of the leaf, two bits for each level, low bits first. -/
def pathIndex : List Level → Nat
  | [] => 0
  | v :: path => v.child + 4 * pathIndex path

theorem pathIndex_lt : ∀ path : List Level, pathIndex path < 4 ^ path.length
  | [] => by decide
  | v :: path => by
    have := pathIndex_lt path
    rw [pathIndex, List.length_cons, Nat.pow_succ]
    omega

private theorem pathIndex_append (v : Level) : ∀ path : List Level,
    pathIndex (path ++ [v]) = pathIndex path + 4 ^ path.length * v.child
  | [] => by simp only [List.nil_append, pathIndex, List.length_nil]; omega
  | w :: path => by
    rw [List.cons_append, pathIndex, pathIndex_append v path, pathIndex, List.length_cons,
      Nat.pow_succ, Nat.mul_add, Nat.add_assoc, Nat.mul_comm (4 ^ path.length) 4, Nat.mul_assoc]

/-- The digest of the leaf that a chain opens. A base tree has one leaf of sixteen base
elements, in five cells and the first lane of a sixth. -/
def chainLeaf (base : Bool) (cells : Nat → Ef) (blocks : Nat) : Digest :=
  if base then quaternaryLeaf16 fun i => (cells (i / 3)).limb (i % 3) else quaternaryLeaf cells blocks

/-! ## Powers -/

theorem pow_mul {R : Type} [Semiring R] (x : R) (m : Nat) : ∀ n, x ^ (m * n) = (x ^ m) ^ n
  | 0 => by rw [Nat.mul_zero, Semiring.pow_zero, Semiring.pow_zero]
  | n + 1 => by rw [Nat.mul_succ, Semiring.pow_add, pow_mul x m n, Semiring.pow_succ]

theorem Ef.ofBase_pow (x : Fp) : ∀ n : Nat, Ef.ofBase (x ^ n) = Ef.ofBase x ^ n
  | 0 => by rw [Semiring.pow_zero, Semiring.pow_zero]; rfl
  | n + 1 => by rw [Semiring.pow_succ, Semiring.pow_succ, Ef.ofBase_mul, Ef.ofBase_pow x n]

/-- The generator of a tree fixes its number of levels, and there are at most 14 of them: the
order of an element is at most `P - 1`, which has 32 factors of two. -/
theorem generator_levels {g : Fp} {m : Nat} (h : g ^ 4 ^ m = ROOT16) :
    m ≤ 14 ∧ ∀ n, g ^ 4 ^ n = ROOT16 → n = m := by
  have split (x : Fp) (a b : Nat) : x ^ (a * b) = (x ^ a) ^ b := pow_mul x a b
  have eighth : g ^ (4 ^ m * 8) = -1 := by rw [split, h, ROOT16_order.2]
  constructor
  · refine Nat.le_of_not_lt fun big => ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 15 ≤ m from big)
    have nonzero : g ≠ 0 := by
      rintro rfl
      obtain ⟨c, e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.pow_pos (n := 15 + k)
        (show 0 < 4 by decide)))
      rw [e, Semiring.pow_succ, Semiring.mul_zero] at h
      exact absurd h (by decide)
    have odd : (-1 : Fp) ^ (2 ^ 32 - 1) = -1 := by
      rw [← Fp.powFast_eq 32 _ _ (by decide)]
      decide +kernel
    have one : (-1 : Fp) ^ (2 ^ 32 - 1) = 1 := by
      rw [← eighth, ← split, show 4 ^ (15 + k) * 8 * (2 ^ 32 - 1) = (P - 1) * (2 * 4 ^ k) by
        rw [Nat.pow_add, P_val]; omega, split, Fp.pow_order g nonzero, Semiring.one_pow]
    exact absurd (odd.symm.trans one) (by decide)
  · -- A tree with more levels would have the root of the smaller one as a power.
    have grow (a d : Nat) (ha : g ^ 4 ^ a = ROOT16) (hd : g ^ 4 ^ (a + (d + 1)) = ROOT16) : False := by
      rw [Nat.pow_add, split, ha] at hd
      match d with
      | 0 => exact absurd hd (by decide)
      | d + 1 =>
        rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, split, ROOT16_order.1,
          Semiring.one_pow] at hd
        exact absurd hd (by decide)
    intro n hn
    rcases Nat.lt_trichotomy n m with lt | eq | lt
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt lt
      exact (grow n d hn h).elim
    · exact eq
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt lt
      exact (grow m d h hn).elim

/-- Over the domain of sixteen points a path has no levels. -/
theorem path_empty {g : Fp} {path : List Level} (h : g ^ 4 ^ path.length = ROOT16)
    (generator : g = ROOT16) : path = [] :=
  List.length_eq_zero_iff.1 ((generator_levels h).2 0
    (by rw [generator]; exact Semiring.pow_one _)).symm

/-! ## What a fold enforces -/

/-- The two cells from `digest` have the root of a tree in their first four lanes, and `path`
leads to it from a leaf with the digest `leaf` at the position in the cell `index`. The
order of the generator fixes the number of levels (`generator_levels`). -/
structure Authenticates (a : Assignment) (digest index generator : Nat) (leaf : Digest)
    (path : List Level) : Prop where
  root : (a digest, (a (digest + 1)).c0) = merkleRoot leaf path
  index : (a index).c0.val = pathIndex path
  generator : (a generator).c0 ^ 4 ^ path.length = ROOT16

/-- The cell `value` has the fold of sixteen values over the coset of the leaf at `position`,
and the next cell has the point of the folded value. -/
structure Folds (a : Assignment) (coins value generator position : Nat) (values : Nat → Ef) :
    Prop where
  folded : a value = Chips.cosetFold values (Ef.ofBase (7 * (a generator).c0 ^ position))
    fun j => a (coins + j)
  point : a (value + 1) = Ef.ofBase (7 * (a generator).c0 ^ position) ^ 16

/-- An extension fold, of two parts that start at the same cell. The chain authenticates
the `4 blocks` consecutive cells from `leaf`, and climbs `path`. The value is
`Chips.cosetFold` of the sixteen cells from `leaf`. The number of permutations and the
generator fix `blocks`. The two parts are about the same cells if `blocks = 4`. With fewer
blocks the fold also takes cells that the chain does not authenticate. This is the case
for a compression, which has two. -/
structure FoldRow.Opens (a : Assignment) (f : FoldRow) (blocks : Nat) (path : List Level) :
    Prop where
  length : 0 < blocks ∧ blocks + path.length = f.permutations
  chain : Authenticates a f.digest f.index f.generator
    (quaternaryLeaf (fun i => a (f.leaf + i)) blocks) path
  fold : Folds a f.coins f.value f.generator (pathIndex path) fun i => a (f.leaf + i)

/-- Element `i` of a base leaf: it has five cells and the first lane of a sixth. -/
def baseLeaf (a : Assignment) (leaf i : Nat) : Fp := (a (leaf + i / 3)).limb (i % 3)

/-- A base fold: each of the two chains authenticates all sixteen elements of its leaf, at
the same position of both trees. The fold takes the combination of exactly these elements
with the batching coin. -/
structure BaseFoldRow.Opens (a : Assignment) (f : BaseFoldRow) (path₀ path₁ : List Level) :
    Prop where
  length : 1 + path₀.length = f.permutations₀ ∧ 1 + path₁.length = f.permutations₁
  base : (a (f.leaf₀ + 5)).isBase ∧ (a (f.leaf₁ + 5)).isBase
  chain₀ : Authenticates a f.digest₀ f.index f.generator
    (quaternaryLeaf16 fun i => baseLeaf a f.leaf₀ i) path₀
  chain₁ : Authenticates a f.digest₁ f.index f.generator
    (quaternaryLeaf16 fun i => baseLeaf a f.leaf₁ i) path₁
  fold : Folds a f.coins f.value f.generator (pathIndex path₀) fun i =>
    Ef.ofBase (baseLeaf a f.leaf₀ i) + a f.batch * Ef.ofBase (baseLeaf a f.leaf₁ i)

private theorem merkleRoot_nil (d : Digest) : merkleRoot d [] = d := rfl

/-- A fold that opens a tree without levels, with zero coins and two permutations, is a
compression. -/
theorem FoldRow.Opens.holds {a : Assignment} {f : FoldRow} {blocks : Nat} {path : List Level}
    (h : f.Opens a blocks path) : f.Holds quaternaryLeaf8 Chips.compressionFolding a := by
  intro ⟨two, _, generator, zero⟩
  obtain rfl : path = [] := path_empty h.chain.generator (congrArg Ef.c0 generator)
  obtain rfl : blocks = 2 := by
    have := h.length.2
    rw [List.length_nil] at this
    omega
  have root := h.chain.root
  rw [merkleRoot_nil, quaternaryLeaf_eight] at root
  have point : Ef.ofBase (7 * (a f.generator).c0 ^ pathIndex []) = 7 := by
    rw [pathIndex, Semiring.pow_zero, Semiring.mul_one]
    rfl
  refine ⟨⟨congrArg Prod.fst root, congrArg Prod.snd root⟩, h.fold.folded.trans ?_,
    h.fold.point.trans (by rw [point]; rfl)⟩
  rw [Chips.cosetFold_zero_coins _ _ zero]
  simp only [Chips.compressionFolding, sumTo]
  rfl

/-! ## The tuples of a chain -/

namespace Bus

private theorem state_slots : ∀ K ∈ kinds, ∀ k < TERMS, tag (ofKind K) k = 3 →
    k = 16 ∨ k = 20 ∨ k = 21 := by decide +kernel

private theorem state_kinds : ∀ K ∈ kinds,
    (tag (ofKind K) 16 = 3 → ofKind K 10 = 1 ∧ ofKind K 4 = 0 ∧ ofKind K 5 = 0) ∧
    (tag (ofKind K) 20 = 3 → ofKind K 6 = 1) ∧
    (tag (ofKind K) 21 = 3 → ofKind K 19 = 0 ∧ ofKind K 3 = 0 ∧
      (fold (ofKind K) = 1 ∧ ofKind K 5 = 0 ∨ fold (ofKind K) = 0 ∧ ofKind K 5 = 1)) := by
  decide +kernel

private theorem end_slots : ∀ K ∈ kinds, ∀ k < TERMS, tag (ofKind K) k = 5 → k = 17 ∨ k = 22 := by
  decide +kernel

private theorem end_kinds : ∀ K ∈ kinds,
    (tag (ofKind K) 17 = 5 → ofKind K 10 = 1 ∧ ofKind K 4 = 0 ∧ ofKind K 5 = 0) ∧
    (tag (ofKind K) 22 = 5 → ofKind K 19 = 0 ∧ ofKind K 3 = 0 ∧
      (fold (ofKind K) = 1 ∧ ofKind K 6 = 0 ∨ fold (ofKind K) = 0 ∧ ofKind K 6 = 1)) := by
  decide +kernel

/-- A chain permutation has no other use, except that it can be a transition. -/
private theorem own_kinds : ∀ K ∈ kinds, ofKind K 6 = 1 →
    program (ofKind K) = 0 ∧ wired (ofKind K) = 0 ∧ fold (ofKind K) = 0 ∧ ofKind K 13 = 0 ∧
      ofKind K 19 = 0 ∧ ofKind K 3 = 0 := by decide +kernel

private theorem fold_kinds : ∀ K ∈ kinds, fold (ofKind K) = 1 → K = [10] ∨ K = [12] := by
  decide +kernel

private theorem fold_single : ∀ K ∈ kinds, (ofKind K 10 = 1 → K = [10]) ∧
    (ofKind K 12 = 1 → K = [12]) := by decide +kernel

end Bus

namespace Trace
variable {l : Layout} {restarts : List Nat} {T : Trace} {program words : Nat → Fp}

/-- Row `r` is the second row of a fold with a tree `i`. A base fold has two trees and an
extension fold has one. -/
def Requests (l : Layout) (base : Bool) (r i : Nat) : Prop :=
  l.programStart ≤ r ∧ l.block r = some (if base then 10 else 12) ∧ i ≤ if base then 1 else 0

/-- The first and the last permutation of chain `i` of a fold row, and its leaf. -/
def chainFirst (T : Trace) (r i : Nat) : Nat := (T.main r (50 + i)).val
def chainLast (T : Trace) (r i : Nat) : Nat := (T.main r (52 + i)).val
def chainCell (T : Trace) (r i : Nat) : Nat := (T.main r (54 + i)).val

/-- No chain of a fold starts in the half-open interval `(first, last]` of the permutations
of chain `i` of row `r`. A chain that starts at `first` itself is not excluded, because
this one does. `ProductionSlice.Canonical.disjoint` says more about the program of a slice:
the ranges of all its chains are pairwise disjoint. -/
def Alone (l : Layout) (T : Trace) (r i : Nat) : Prop := ∀ base' r' i', Requests l base' r' i' →
  ¬(T.chainFirst r i < T.chainFirst r' i' ∧ T.chainFirst r' i' ≤ T.chainLast r i)

/-- The input of permutation `p`. -/
def input (T : Trace) (p : Nat) : State := Poseidon2.columns (T.row (3 * p)) 0

/-- The selectors of a permutation in a chain. -/
private theorem own_selectors (valid : l.Valid) (restarts : List Nat) {r : Nat}
    (own : markedAtRow l restarts r Sel.CHAIN = 1) :
    let s := markedAtRow l restarts r
    (∃ p, r = 3 * p + 2 ∧ l.hash + l.transcript < p ∧ p < l.permutations) ∧
      Bus.program s = 0 ∧ Bus.wired s = 0 ∧ Bus.fold s = 0 ∧ s 13 = 0 ∧ s 19 = 0 ∧ s 3 = 0 := by
  intro s
  obtain ⟨K, hK, kind⟩ := Bus.row_kind valid restarts r
  have ⟨a, b, c, d, e, f⟩ := Bus.own_kinds K hK ((kind 6 (by decide)).symm.trans own)
  rw [← kind.program.1] at a
  rw [← kind.program.2] at b
  rw [← (kind.closed 0).2.2] at c
  rw [← kind _ (by decide)] at d e f
  have ⟨⟨perm, third⟩, low⟩ : l.isSet r 6 := flag_one ((selector_eq l restarts r (by decide)).symm.trans own)
  exact ⟨⟨r / 3, by omega, low, by omega⟩, a, b, c, d, e, f⟩

/-- The selectors of a permutation that hands on to a chain. -/
private theorem pass_selectors (valid : l.Valid) (restarts : List Nat) {p : Nat}
    (low : l.hash + l.transcript ≤ p) (high : p + 1 < l.permutations) :
    let s := markedAtRow l restarts (3 * p + 2)
    s 5 = 1 ∧ s 3 = 0 ∧ s 4 = 0 ∧ s 10 = 0 ∧ s 18 = 0 ∧ s 19 = 0 ∧ Bus.fold s = 0 := by
  intro s
  have order := valid.order
  have chain : s 5 = 1 := (selector_eq _ _ _ (by decide)).trans
    (flag_true ⟨⟨by omega, by omega⟩, by omega, by omega⟩)
  obtain ⟨K, hK, kind⟩ := Bus.row_kind valid restarts (3 * p + 2)
  have ⟨a, b, c, d, e, f⟩ := Bus.chain_kinds K hK ((kind 5 (by decide)).symm.trans chain)
  rw [← (kind.closed 0).2.2] at f
  rw [← kind _ (by decide)] at a b c d e
  exact ⟨chain, a, b, c, d, e, f⟩

/-- A row with a request is the second row of a fold. -/
private theorem request_of_fold {r : Nat} (valid : l.Valid)
    (fold : Bus.fold (markedAtRow l restarts r) = 1) :
    Requests l (markedAtRow l restarts r 10 = 1) r 0 := by
  obtain ⟨K, hK, kind⟩ := Bus.row_kind valid restarts r
  rw [(kind.closed 0).2.2] at fold
  have set (b : Nat) (hb : b = 10 ∨ b = 12) (one : markedAtRow l restarts r b = 1) :
      l.programStart ≤ r ∧ l.block r = some b := by
    rcases hb with rfl | rfl
    · have h : l.isSet r 10 := flag_one ((selector_eq l restarts r (by decide)).symm.trans one)
      exact h.2
    · have h : l.isSet r 12 := flag_one ((selector_eq l restarts r (by decide)).symm.trans one)
      exact h.2
  rcases Bus.fold_kinds K hK fold with rfl | rfl
  · have one : markedAtRow l restarts r 10 = 1 := kind 10 (by decide)
    have ⟨start, block⟩ := set 10 (.inl rfl) one
    exact ⟨start, by rw [block, decide_eq_true one]; rfl, Nat.zero_le _⟩
  · have ⟨start, block⟩ := set 12 (.inr rfl) (kind 12 (by decide))
    have zero : markedAtRow l restarts r 10 = 0 := kind 10 (by decide)
    refine ⟨start, ?_, Nat.zero_le _⟩
    rw [block, decide_eq_false (by rw [zero]; decide)]
    rfl

/-- The kind of such a row. -/
private theorem Requests.kind {base : Bool} {r i : Nat} (req : Requests l base r i) (valid : l.Valid)
    (restarts : List Nat) :
    Bus.IsKind (markedAtRow l restarts r) [if base then 10 else 12] := by
  have order := valid.order
  have perm : ¬r < 3 * l.permutations := by have := req.1; omega
  obtain ⟨K, hK, kind⟩ := Bus.row_kind valid restarts r
  match base, req with
  | true, ⟨start, block, _⟩ =>
    have one : markedAtRow l restarts r 10 = 1 := (selector_eq _ _ _ (by decide)).trans
      (flag_true ⟨perm, start, block⟩)
    exact (Bus.fold_single K hK).1 ((kind 10 (by decide)).symm.trans one) ▸ kind
  | false, ⟨start, block, _⟩ =>
    have one : markedAtRow l restarts r 12 = 1 := (selector_eq _ _ _ (by decide)).trans
      (flag_true ⟨perm, start, block⟩)
    exact (Bus.fold_single K hK).2 ((kind 12 (by decide)).symm.trans one) ▸ kind

private theorem Requests.lt {base : Bool} {r i : Nat} (req : Requests l base r i) (valid : l.Valid) :
    r < l.rows := by
  have order := valid.order
  rcases Bus.block_range valid req.1 with ⟨e, _⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩
  · exact absurd (e.symm.trans req.2.1) (by cases base <;> decide)
  · omega
  · omega

/-- Without a transcript or a chain, a rate reads nothing. -/
private theorem rate_zero {s m n : Nat → Ef} (tape : s 4 = 0) (chain : s 5 = 0) (j : Nat) :
    (Bus.rateTerm l s m n j).num = 0 ∧ ∀ i, (Bus.rateTerm l s m n j).entry i = 0 := by
  constructor
  · show s 4 + s 5 - s 5 * m 61 = 0
    rw [tape, chain]
    grobner
  · intro i
    simp only [Bus.rateTerm, Sel.TRANSCRIPT, Sel.TO_CHAIN, tape, chain, Semiring.zero_mul,
      Semiring.add_zero, Bus.tuple]
    match i with
    | 0 | 1 | 2 | 3 | 4 | _ + 5 => rfl

/-- The three tuples of tree `i` of a fold row: the start of its chain with multiplicity
one, and its end and its leaf with minus one. -/
private theorem Requests.terms {base : Bool} {r i : Nat} (req : Requests l base r i)
    (valid : l.Valid) (restarts : List Nat) (T : Trace) :
    let s := markedAtRow l restarts r
    ∀ k < 3, ∃ c < Bus.TERMS, (T.term l restarts r c).num = (if k = 0 then 1 else -1) ∧
      ∀ j, (T.term l restarts r c).entry j = Bus.request s (T.row r) i k j := by
  intro s k hk
  have kind := req.kind valid restarts
  have fold : Bus.fold s = 1 := (kind.closed 0).2.2.trans (by cases base <;> decide)
  have s3 : s 3 = 0 := (kind 3 (by decide)).trans (by cases base <;> decide)
  have s4 : s 4 = 0 := (kind 4 (by decide)).trans (by cases base <;> decide)
  have s5 : s 5 = 0 := (kind 5 (by decide)).trans (by cases base <;> decide)
  have s6 : s 6 = 0 := (kind 6 (by decide)).trans (by cases base <;> decide)
  have s19 : s 19 = 0 := (kind 19 (by decide)).trans (by cases base <;> decide)
  match i, req with
  | 0, _ =>
    refine ⟨21 + k, by unfold Bus.TERMS; omega, ?_, fun j => ?_⟩ <;>
      match k, hk with
      | 0, _ | 1, _ | 2, _ =>
        simp only [term, Bus.term, Nat.reduceLT, ite_false, Nat.reduceAdd, Bus.otherTerm,
          Sel.CONSTANT, Sel.HASH, Sel.CHAIN, Sel.TO_CHAIN, ite_true, Nat.reduceEqDiff,
          Nat.one_ne_zero, show Bus.fold (markedAtRow l restarts r) = 1 from fold,
          show markedAtRow l restarts r 3 = 0 from s3, show markedAtRow l restarts r 5 = 0 from s5,
          show markedAtRow l restarts r 6 = 0 from s6, show markedAtRow l restarts r 19 = 0 from s19]
        grobner
  | 1, req =>
    have one : s 10 = 1 := (kind 10 (by decide)).trans (by
      match base, req with
      | true, _ => decide
      | false, ⟨_, _, h⟩ => exact absurd h (by decide))
    have zero : (Bus.rateTerm l (markedAtRow l restarts r) (T.row r) (T.next l r) k).num = 0 ∧
      ∀ i, (Bus.rateTerm l (markedAtRow l restarts r) (T.row r) (T.next l r) k).entry i = 0 :=
        rate_zero s4 s5 k
    refine ⟨16 + k, by unfold Bus.TERMS; omega, ?_, fun j => ?_⟩ <;>
      match k, hk with
      | 0, _ | 1, _ | 2, _ =>
        simp only [term, Bus.term, Nat.reduceLT, ite_false, Nat.reduceAdd, Bus.otherTerm, zero.1,
          zero.2, ite_true, Nat.reduceEqDiff, Nat.one_ne_zero, Sel.BASE,
          show markedAtRow l restarts r 10 = 1 from one]
        grobner
  | i + 2, ⟨_, _, h⟩ => exact absurd h (by cases base <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> omega)

/-- A state that a term asks for is the state of a chain permutation. -/
private theorem Accepted.state_supplier (h : T.Accepted l restarts program words) {t : Bus.Term}
    (mem : t ∈ T.terms l restarts words) (one : t.num = 1) (tag : t.entry 0 = 3) :
    ∃ p, l.hash + l.transcript < p ∧ p < l.permutations ∧ t.entry 1 = (p : Ef) ∧
      ∀ j < 5, t.entry (2 + j) = T.row (3 * p + 2) (53 + j) := by
  obtain ⟨u, _, same, p, low, high, position, state⟩ := h.supplier mem one
    (S := fun t => ∃ p, l.hash + l.transcript < p ∧ p < l.permutations ∧ t.entry 1 = (p : Ef) ∧
      ∀ j < 5, t.entry (2 + j) = T.row (3 * p + 2) (53 + j)) fun t mem same => by
      have first : t.entry 0 = 3 := (same 0 (by decide)).trans tag
      rcases mem_terms.1 mem with ⟨i, _, rfl⟩ | ⟨r, hr, k, hk, rfl⟩
      · exact absurd first (by show (1 : Ef) ≠ 3; decide)
      obtain ⟨K, hK, kind⟩ := Bus.row_kind h.valid restarts r
      have s := fun i m => kind i m
      rw [show (T.term l restarts r k).entry 0 = _ from Bus.tag_eq l _ _ _ hk,
        (kind.closed k).2.1] at first
      have ⟨second, state, pass⟩ := Bus.state_kinds K hK
      rcases Bus.state_slots K hK k hk first with rfl | rfl | rfl
      · have ⟨base, tape, chain⟩ := second first
        rw [← s _ (by decide)] at base tape chain
        refine .inl (.inr ?_)
        show (Bus.rateTerm l _ _ _ 0).num + markedAtRow l restarts r 10 = 1
        rw [(rate_zero tape chain 0).1, base]
        decide
      · have own : markedAtRow l restarts r 6 = 1 := (s 6 (by decide)).trans (state first)
        obtain ⟨⟨p, rfl, low, high⟩, empty, wired, fold, digits, constant, hash⟩ :=
          own_selectors h.valid restarts own
        have entry (j : Nat) (hj : j < 7) : (T.term l restarts (3 * p + 2) 20).entry j =
            Bus.ownState (markedAtRow l restarts (3 * p + 2)) (T.row (3 * p + 2)) j := by
          have zero : Bus.instruction l (markedAtRow l restarts (3 * p + 2)) (T.row (3 * p + 2)) j = 0 := by
            simp only [Bus.instruction, empty, wired, fold, Sel.DIGITS, digits, Semiring.zero_mul,
              Semiring.add_zero, Bus.tuple]
            match j with
            | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl
          simp only [term, Bus.term, Nat.reduceLT, ite_false, Bus.otherTerm, zero, Sel.CONSTANT,
            Sel.HASH, Sel.CHAIN, own, constant, hash]
          grobner
        refine .inr ⟨p, low, high, (entry 1 (by decide)).trans ?_, fun j hj => (entry _ (by omega)).trans ?_⟩
        · exact (index_eq (by omega)).trans (by rw [show (3 * p + 2) / 3 = p by omega])
        · match j, hj with
          | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
      · have ⟨constant, hash, use⟩ := pass first
        rw [← (kind.closed 0).2.2, ← s _ (by decide)] at use
        rw [← s _ (by decide)] at constant hash
        refine .inl ?_
        show Bus.fold _ + markedAtRow l restarts r 19 - markedAtRow l restarts r 3 +
            markedAtRow l restarts r 5 * (1 - Bus.stop _) = 0 ∨
          Bus.fold _ + markedAtRow l restarts r 19 - markedAtRow l restarts r 3 +
            markedAtRow l restarts r 5 * (1 - Bus.stop _) = 1
        rw [constant, hash]
        rcases use with ⟨fold, chain⟩ | ⟨fold, chain⟩ <;> rw [fold, chain]
        · exact .inr (by grobner)
        · rcases (h.stop (third_of_chain chain)).2 with e | e <;> rw [e]
          · exact .inr (by grobner)
          · exact .inl (by grobner)
  exact ⟨p, low, high, (same 1 (by decide)).symm.trans position, fun j hj =>
    (same _ (by unfold Bus.WIDTH; omega)).symm.trans (state j hj)⟩

/-- An end that a term takes is the output of a chain permutation that stops. -/
private theorem Accepted.end_supplier (h : T.Accepted l restarts program words) {t : Bus.Term}
    (mem : t ∈ T.terms l restarts words) (one : t.num = -1) (tag : t.entry 0 = 5) :
    ∃ p, l.hash + l.transcript < p ∧ p < l.permutations ∧ Bus.stop (T.row (3 * p + 2)) = 1 ∧
      t.entry 1 = (p : Ef) ∧ t.entry 2 = T.row (3 * p + 2) 56 ∧
      (∀ k < 4, t.entry (3 + k) = T.row (3 * p + 2) (36 + k) + T.row (3 * p + 2) (16 + k)) ∧
      t.entry 7 = T.row (3 * p + 2) 57 := by
  obtain ⟨u, _, same, p, low, high, halt, state⟩ := h.supplier mem one
    (S := fun t => ∃ p, l.hash + l.transcript < p ∧ p < l.permutations ∧
      Bus.stop (T.row (3 * p + 2)) = 1 ∧ ∀ j < 8, t.entry j =
        Bus.ownEnd (markedAtRow l restarts (3 * p + 2)) (T.row (3 * p + 2)) j) fun t mem same => by
      have first : t.entry 0 = 5 := (same 0 (by decide)).trans tag
      rcases mem_terms.1 mem with ⟨i, _, rfl⟩ | ⟨r, hr, k, hk, rfl⟩
      · exact absurd first (by show (1 : Ef) ≠ 5; decide)
      obtain ⟨K, hK, kind⟩ := Bus.row_kind h.valid restarts r
      have s := fun i m => kind i m
      rw [show (T.term l restarts r k).entry 0 = _ from Bus.tag_eq l _ _ _ hk,
        (kind.closed k).2.1] at first
      have ⟨second, pass⟩ := Bus.end_kinds K hK
      rcases Bus.end_slots K hK k hk first with rfl | rfl
      · have ⟨base, tape, chain⟩ := second first
        rw [← s _ (by decide)] at base tape chain
        refine .inl (.inr ?_)
        show (Bus.rateTerm l _ _ _ 1).num - markedAtRow l restarts r 10 = -1
        rw [(rate_zero tape chain 1).1, base]
        decide
      · have ⟨constant, hash, use⟩ := pass first
        rw [← (kind.closed 0).2.2, ← s _ (by decide)] at use
        rw [← s _ (by decide)] at constant hash
        have num : (T.term l restarts r 22).num = markedAtRow l restarts r 19 - Bus.fold _ -
          markedAtRow l restarts r 3 + markedAtRow l restarts r 6 * Bus.stop _ := rfl
        rw [constant, hash] at num
        rcases use with ⟨fold, own⟩ | ⟨fold, own⟩ <;> rw [fold, own] at num
        · exact .inl (.inr (num.trans (by grobner)))
        · obtain ⟨⟨p, rfl, low, high⟩, _⟩ := own_selectors h.valid restarts own
          rcases (h.stop (r := 3 * p + 2) (by omega)).2 with e | e
          · exact .inl (.inl (num.trans (by rw [e]; grobner)))
          · refine .inr ⟨p, low, high, e, fun j _ => ?_⟩
            show Bus.fold _ * _ + markedAtRow l restarts (3 * p + 2) 19 * _ +
              markedAtRow l restarts (3 * p + 2) 3 * _ + markedAtRow l restarts (3 * p + 2) 6 * _ = _
            rw [constant, hash, fold, own]
            grobner
  have entry (j : Nat) (hj : j < 8) := (same j hj).symm.trans (state j hj)
  refine ⟨p, low, high, halt, (entry 1 (by decide)).trans ?_, entry 2 (by decide), fun k hk =>
    (entry _ (by omega)).trans ?_, entry 7 (by decide)⟩
  · exact (index_eq (by omega)).trans (by rw [show (3 * p + 2) / 3 = p by omega])
  · match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl

/-- The tuples of a start: a fold takes one, and a permutation that stops puts one on the
bus. -/
private theorem Accepted.start_terms (h : T.Accepted l restarts program words) {t : Bus.Term}
    (mem : t ∈ T.terms l restarts words) (tag : t.entry 0 = 4) :
    t.num = 0 ∨
      (t.num = -1 ∧ ∃ base r i, Requests l base r i ∧ t.entry 1 = T.row r (50 + i)) ∨
      (t.num = 1 ∧ ∃ p, l.hash + l.transcript ≤ p ∧ p + 1 < l.permutations ∧
        Bus.stop (T.row (3 * p + 2)) = 1 ∧ t.entry 1 = ((p + 1 : Nat) : Ef) ∧
        t.entry 2 = T.row (3 * p + 2) 52 ∧ t.entry 3 = T.row (3 * p + 2) 59) := by
  rcases mem_terms.1 mem with ⟨i, _, rfl⟩ | ⟨r, hr, k, hk, rfl⟩
  · exact absurd tag (by show (1 : Ef) ≠ 4; decide)
  obtain ⟨K, hK, kind⟩ := Bus.row_kind h.valid restarts r
  have s := fun i m => kind i m
  rw [show (T.term l restarts r k).entry 0 = _ from Bus.tag_eq l _ _ _ hk, (kind.closed k).2.1] at tag
  rcases Bus.start_slots K hK k hk tag with rfl | rfl
  · have ⟨base, tape, chain⟩ := (Bus.start_kinds K hK).1 tag
    have single := (Bus.fold_single K hK).1 base
    subst single
    have request := request_of_fold (restarts := restarts) h.valid
      ((kind.closed 0).2.2.trans (show Bus.fold (Bus.ofKind [10]) = 1 by decide))
    rw [← s _ (by decide)] at base tape chain
    refine .inr (.inl ⟨?_, _, r, 1, ⟨request.1, request.2.1, ?_⟩, ?_⟩)
    · show (Bus.rateTerm l _ _ _ 2).num - markedAtRow l restarts r 10 = -1
      rw [(rate_zero tape chain 2).1, base]
      decide
    · rw [decide_eq_true base]
      exact Nat.le_refl _
    · show (Bus.rateTerm l _ _ _ 2).entry 1 + markedAtRow l restarts r 10 * T.row r (50 + 1) = _
      rw [(rate_zero tape chain 2).2, base]
      grobner
  · have ⟨constant, use⟩ := (Bus.start_kinds K hK).2 tag
    rw [← s _ (by decide), ← (kind.closed 0).2.2] at use
    rw [← s _ (by decide)] at constant
    have num : (T.term l restarts r 23).num = markedAtRow l restarts r 19 - Bus.fold _ +
      markedAtRow l restarts r 5 * Bus.stop _ := rfl
    have entry (j : Nat) : (T.term l restarts r 23).entry j = Bus.fold (markedAtRow l restarts r) *
      Bus.request (markedAtRow l restarts r) (T.row r) 0 2 j + markedAtRow l restarts r 19 *
        Bus.constantChunk l (markedAtRow l restarts r) (T.row r) 3 j + markedAtRow l restarts r 5 *
          Bus.nextStart (markedAtRow l restarts r) (T.row r) j := rfl
    rw [constant] at num entry
    rcases use with ⟨chain, fold⟩ | ⟨chain, fold⟩ <;> rw [chain, fold] at num entry
    · have ⟨⟨perm, third⟩, low, high⟩ : l.isSet r 5 :=
        flag_one ((selector_eq l restarts r (by decide)).symm.trans chain)
      have order := h.valid.order
      obtain ⟨p, rfl⟩ : ∃ p, r = 3 * p + 2 := ⟨r / 3, by omega⟩
      rw [show (3 * p + 2) / 3 = p by omega] at low high
      rcases (h.stop (r := 3 * p + 2) (by omega)).2 with e | e
      · exact .inl (num.trans (by rw [e]; grobner))
      · refine .inr (.inr ⟨num.trans (by rw [e]; grobner), p, low, by omega, e, ?_, ?_, ?_⟩)
        · refine (entry 1).trans ?_
          rw [show Bus.nextStart _ _ 1 = Bus.index (markedAtRow l restarts (3 * p + 2)) + 1 from rfl,
            index_eq (by omega), show (3 * p + 2) / 3 = p by omega, Ef.natCast_add,
            show ((1 : Nat) : Ef) = 1 from rfl]
          grobner
        · refine (entry 2).trans ?_
          rw [show Bus.nextStart _ _ 2 = T.row (3 * p + 2) 52 from rfl]
          grobner
        · refine (entry 3).trans ?_
          rw [show Bus.nextStart _ _ 3 = T.row (3 * p + 2) 59 from rfl]
          grobner
    · refine .inr (.inl ⟨num.trans (by grobner), _, r, 0, request_of_fold h.valid fold, ?_⟩)
      refine (entry 1).trans ?_
      rw [show Bus.request _ _ 0 2 1 = T.row r (50 + 0) from rfl]
      grobner

/-- Where a permutation starts no chain, the next one continues its state. -/
private theorem Accepted.chain_pass (h : T.Accepted l restarts program words) {p : Nat}
    (low : l.hash + l.transcript ≤ p) (high : p + 1 < l.permutations)
    (go : Bus.stop (T.row (3 * p + 2)) = 0) :
    let m := T.row (3 * p + 2)
    let n := T.row (3 * (p + 1) + 2)
    let half := Ef.ofBase Digits.HALF
    n 53 = 4 + m 52 ∧ n 54 = m 60 ∧
      n 55 = m 55 + m 61 * ((half * half - 1) * m 55 - half * half * m 62 - half * m 63) ∧
      n 56 = m 58 ∧ n 57 = m 59 := by
  have order := h.valid.order
  obtain ⟨chain, hash, _, _, _, constant, fold⟩ := pass_selectors h.valid restarts low high
  have entry (j : Nat) : (T.term l restarts (3 * p + 2) 21).entry j =
      Bus.nextState (markedAtRow l restarts (3 * p + 2)) (T.row (3 * p + 2)) j := by
    show Bus.fold _ * _ + markedAtRow l restarts (3 * p + 2) 19 * _ +
      markedAtRow l restarts (3 * p + 2) 3 * _ + markedAtRow l restarts (3 * p + 2) 5 * _ = _
    rw [chain, hash, constant, fold]
    grobner
  obtain ⟨q, _, hq, position, state⟩ := h.state_supplier
    (mem_terms.2 (.inr ⟨3 * p + 2, by omega, 21, by decide, rfl⟩))
    (by
      show Bus.fold _ + markedAtRow l restarts (3 * p + 2) 19 - markedAtRow l restarts (3 * p + 2) 3 +
        markedAtRow l restarts (3 * p + 2) 5 * (1 - Bus.stop _) = 1
      rw [chain, hash, constant, fold, go]
      grobner)
    (entry 0)
  have : p + 1 = q := by
    have := h.valid.rows_le
    have := P_val
    refine (Ef.natCast_inj (by omega) (by omega)).1 (Eq.trans ?_ position)
    rw [entry, show Bus.nextState _ _ 1 = Bus.index (markedAtRow l restarts (3 * p + 2)) + 1 from rfl,
      index_eq (by omega), show (3 * p + 2) / 3 = p by omega, Ef.natCast_add]
    rfl
  subst this
  exact ⟨(state 0 (by decide)).symm.trans (entry 2), (state 1 (by decide)).symm.trans (entry 3),
    (state 2 (by decide)).symm.trans (entry 4), (state 3 (by decide)).symm.trans (entry 5),
    (state 4 (by decide)).symm.trans (entry 6)⟩

/-- A permutation in front of a chain stops, so the next one starts a chain, only if some
fold has a chain that starts there. -/
private theorem Accepted.chain_start (h : T.Accepted l restarts program words) {p : Nat}
    (low : l.hash + l.transcript ≤ p) (high : p + 1 < l.permutations)
    (halt : Bus.stop (T.row (3 * p + 2)) = 1) :
    ∃ base r i, Requests l base r i ∧ T.chainFirst r i = p + 1 := by
  have order := h.valid.order
  obtain ⟨chain, hash, _, _, _, constant, fold⟩ := pass_selectors h.valid restarts low high
  have entry (j : Nat) : (T.term l restarts (3 * p + 2) 23).entry j =
      Bus.nextStart (markedAtRow l restarts (3 * p + 2)) (T.row (3 * p + 2)) j := by
    show Bus.fold _ * _ + markedAtRow l restarts (3 * p + 2) 19 * _ +
      markedAtRow l restarts (3 * p + 2) 5 * _ = _
    rw [chain, constant, fold]
    grobner
  obtain ⟨t, _, same, base, r, i, request, position⟩ := h.supplier (c := 1)
    (u := T.term l restarts (3 * p + 2) 23)
    (mem_terms.2 (.inr ⟨3 * p + 2, by omega, 23, by decide, rfl⟩))
    (by
      show markedAtRow l restarts (3 * p + 2) 19 - Bus.fold _ +
        markedAtRow l restarts (3 * p + 2) 5 * Bus.stop _ = 1
      rw [chain, constant, fold, halt]
      decide)
    (S := fun t => ∃ base r i, Requests l base r i ∧ t.entry 1 = T.row r (50 + i))
    fun t mem same => by
      rcases h.start_terms mem ((same 0 (by decide)).trans (entry 0)) with e | ⟨_, e⟩ | ⟨e, _⟩
      · exact .inl (.inl e)
      · exact .inr e
      · exact .inl (.inr e)
  refine ⟨base, r, i, request, ?_⟩
  have := h.valid.rows_le
  have := P_val
  refine (Ef.natCast_inj (T.main r (50 + i)).val_lt (by omega)).1 ?_
  rw [Ef.ofBase_val]
  refine position.symm.trans ((same 1 (by decide)).trans ((entry 1).trans ?_))
  rw [show Bus.nextStart _ _ 1 = Bus.index (markedAtRow l restarts (3 * p + 2)) + 1 from rfl,
    index_eq (by omega), show (3 * p + 2) / 3 = p by omega, Ef.natCast_add]
  rfl

/-- Three columns that have the value of a memory cell are its lanes. -/
theorem limb_row {r c a : Nat} (e : T.row r c + Ef.U * T.row r (c + 1) + Ef.U2 *
    T.row r (c + 2) = T.memory l a) : ∀ i < 3, T.row r (c + i) = Ef.ofBase ((T.memory l a).limb i) := by
  intro i hi
  rw [← e, show T.row r c + Ef.U * T.row r (c + 1) + Ef.U2 * T.row r (c + 2) = _ from
    triple_base (T.main r) c]
  match i, hi with
  | 0, _ | 1, _ | 2, _ => rfl

/-- The next permutation of a chain absorbs the four cells from the address in column 52,
unless it is a node. -/
private theorem Accepted.chain_rate (h : T.Accepted l restarts program words) {p a : Nat}
    (low : l.hash + l.transcript ≤ p) (high : p + 1 < l.permutations)
    (rate : T.row (3 * p + 2) 61 = 0) (small : a < P) (address : T.row (3 * p + 2) 52 = (a : Ef)) :
    a < 16 * l.memory ∧ ∀ i < 12,
      T.row (3 * (p + 1)) i = Ef.ofBase ((T.memory l (a + i / 3)).limb (i % 3)) := by
  have order := h.valid.order
  have cells := h.valid.2.2.2.2.2.2.2.1
  simp only [Layout.PORTS, Layout.MAX_CELLS] at cells
  have := P_val
  obtain ⟨chain, _, tape, base, _⟩ := pass_selectors h.valid restarts low high
  have read (j : Nat) (hj : j < 4) : ∃ c < 16 * l.memory, (a : Ef) + (j : Ef) = (c : Ef) ∧
      T.row (3 * (p + 1)) (3 * j) + Ef.U * T.row (3 * (p + 1)) (3 * j + 1) +
        Ef.U2 * T.row (3 * (p + 1)) (3 * j + 2) = T.memory l c := by
    have next : T.next l (3 * p + 2) = T.row (3 * (p + 1)) := next_eq (by omega)
    have num : (T.term l restarts (3 * p + 2) (16 + j)).num =
        (Bus.rateTerm l (markedAtRow l restarts (3 * p + 2)) (T.row (3 * p + 2))
          (T.next l (3 * p + 2)) j).num ∧ ∀ k,
        (T.term l restarts (3 * p + 2) (16 + j)).entry k =
          (Bus.rateTerm l (markedAtRow l restarts (3 * p + 2)) (T.row (3 * p + 2))
            (T.next l (3 * p + 2)) j).entry k := by
      match j, hj with
      | 0, _ | 1, _ | 2, _ =>
        simp only [term, Bus.term, Nat.reduceLT, ite_false, Nat.reduceAdd, Bus.otherTerm, Sel.BASE,
          base]
        exact ⟨by grobner, fun k => by grobner⟩
      | 3, _ => exact ⟨rfl, fun _ => rfl⟩
    have entry (k : Nat) := (num.2 k).trans (show _ = Bus.tuple [1, (a : Ef) + (j : Ef),
        T.row (3 * (p + 1)) (3 * j), T.row (3 * (p + 1)) (3 * j + 1),
        T.row (3 * (p + 1)) (3 * j + 2)] k by
      simp only [Bus.rateTerm, Sel.TRANSCRIPT, Sel.TO_CHAIN, tape, chain, next, address,
        Ef.zero_add, Semiring.zero_mul, Semiring.one_mul, Semiring.add_zero])
    obtain ⟨c, lt, position, value⟩ := h.memory_bus_coherent
      (mem_terms.2 (.inr ⟨3 * p + 2, by omega, 16 + j, by unfold Bus.TERMS; omega, rfl⟩))
      (num.1.trans (by
        show markedAtRow l restarts (3 * p + 2) 4 + markedAtRow l restarts (3 * p + 2) 5 -
          markedAtRow l restarts (3 * p + 2) 5 * T.row (3 * p + 2) 61 = 1
        rw [tape, chain, rate]
        decide)) (entry 0)
    rw [entry, entry, entry] at value
    exact ⟨c, lt, (entry 1).symm.trans position, value⟩
  have first : a < 16 * l.memory := by
    obtain ⟨c, lt, e, _⟩ := read 0 (by decide)
    have : a = c := (Ef.natCast_inj small (by omega)).1 (Eq.trans (Semiring.add_zero _).symm e)
    omega
  refine ⟨first, fun i hi => ?_⟩
  obtain ⟨c, lt, e, value⟩ := read (i / 3) (by omega)
  have : a + i / 3 = c := (Ef.natCast_inj (by omega) (by omega)).1 ((Ef.natCast_add _ _).trans e)
  subst this
  have := limb_row value (i % 3) (Nat.mod_lt _ (by decide))
  rwa [show 3 * (i / 3) + i % 3 = i by omega] at this

/-- The first permutation of a base leaf also reads the lanes 12 to 15 of its input. -/
private theorem Accepted.chain_tail (h : T.Accepted l restarts program words) {p a : Nat}
    (low : l.hash + l.transcript ≤ p) (high : p + 1 < l.permutations)
    (halt : Bus.stop (T.row (3 * p + 2)) = 1) (base : T.row (3 * p + 2) 59 = 1)
    (small : a < 16 * l.memory) (address : T.row (3 * p + 2) 52 = (a : Ef)) :
    (∀ i < 4, T.row (3 * (p + 1)) (12 + i) = Ef.ofBase ((T.memory l (a + (12 + i) / 3)).limb (i % 3)) +
      if i = 3 then Ef.ofBase Bus.LEAF16 else 0) ∧ (T.memory l (a + 5)).isBase := by
  have order := h.valid.order
  have cells := h.valid.2.2.2.2.2.2.2.1
  simp only [Layout.PORTS, Layout.MAX_CELLS] at cells
  have := P_val
  obtain ⟨chain, hash, tape, base', cell, constant, fold⟩ :=
    pass_selectors h.valid restarts low high
  obtain ⟨K, hK, kind⟩ := Bus.row_kind h.valid restarts (3 * p + 2)
  have next : T.next l (3 * p + 2) = T.row (3 * (p + 1)) := next_eq (by omega)
  have none : ∀ K ∈ Bus.kinds, Bus.ofKind K 5 = 1 → Bus.wired (Bus.ofKind K) = 0 ∧
      Bus.ofKind K 9 = 0 ∧ Bus.ofKind K 11 = 0 ∧ Bus.ofKind K 13 = 0 ∧ Bus.ofKind K 14 = 0 ∧
      Bus.portReads (Bus.ofKind K) 0 = 0 ∧ Bus.portReads (Bus.ofKind K) 1 = 0 := by decide +kernel
  have ⟨wired, s9, s11, s13, s14, r0, r1⟩ := none K hK ((kind 5 (by decide)).symm.trans chain)
  rw [← kind.program.2] at wired
  rw [← kind _ (by decide)] at s9 s11 s13 s14
  rw [← (kind.closed _).1] at r0 r1
  have read (k : Nat) (hk : k < 2) :
      Bus.tail (T.next l (3 * p + 2)) k 0 + Ef.U * Bus.tail (T.next l (3 * p + 2)) k 1 +
        Ef.U2 * Bus.tail (T.next l (3 * p + 2)) k 2 = T.memory l (a + (4 + k)) := by
    have num : (T.term l restarts (3 * p + 2) k).num = 1 := by
      rw [term, Bus.term, ite_eq_left (by omega)]
      simp only [Bus.portTerm, hk, ite_true, Sel.MEMORY, Sel.TO_CHAIN, cell, chain, halt, base]
      match k, hk with
      | 0, _ => rw [r0]; grobner
      | 1, _ => rw [r1]; grobner
    have entry (j : Nat) : (T.term l restarts (3 * p + 2) k).entry j =
        Bus.tuple [1, ((4 + k : Nat) : Ef) + (a : Ef), Bus.tail (T.next l (3 * p + 2)) k 0,
          Bus.tail (T.next l (3 * p + 2)) k 1, Bus.tail (T.next l (3 * p + 2)) k 2] j := by
      have move (x y : Ef) : x + (y - x) = y := by grobner
      rw [term, Bus.term, ite_eq_left (by omega)]
      simp only [Bus.portTerm, Bus.portAddress, hk, ite_true, chain, wired, fold, tape, cell, s9, s11,
        s13, s14, base', Sel.TO_CHAIN, Sel.MEMORY, Sel.TRANSCRIPT, Sel.EQUALITY, Sel.BASE, Sel.EXT,
        Sel.DIGITS, Nat.reduceAdd, address, show k < 12 by omega, Semiring.zero_mul,
        Semiring.one_mul, Semiring.add_zero, Ef.zero_add, move]
    obtain ⟨c, lt, position, value⟩ := h.memory_bus_coherent
      (mem_terms.2 (.inr ⟨3 * p + 2, by omega, k, by unfold Bus.TERMS; omega, rfl⟩)) num (entry 0)
    rw [entry, entry, entry] at value
    have : a + (4 + k) = c := (Ef.natCast_inj (by omega) (by omega)).1
      ((Ef.natCast_add _ _).trans ((Semiring.add_comm _ _).trans ((entry 1).symm.trans position)))
    rw [this]
    exact value
  have four := read 0 (by decide)
  have five := read 1 (by decide)
  rw [next] at four five
  replace five : T.row (3 * (p + 1)) 15 - Ef.ofBase Bus.LEAF16 + Ef.U * 0 + Ef.U2 * 0 =
    T.memory l (a + 5) := five
  have value : T.memory l (a + 5) = Ef.ofBase (T.main (3 * (p + 1)) 15 - Bus.LEAF16) := by
    rw [← five, Ef.ofBase_sub]
    show T.row (3 * (p + 1)) 15 - _ + _ + _ = T.row (3 * (p + 1)) 15 - _
    grobner
  constructor
  · intro i hi
    have lanes := limb_row (c := 12) four
    match i, hi with
    | 0, _ | 1, _ | 2, _ => exact (lanes _ (by decide)).trans (Semiring.add_zero _).symm
    | 3, _ =>
      rw [show a + (12 + 3) / 3 = a + 5 from rfl, value]
      show T.row (3 * (p + 1)) 15 = Ef.ofBase (T.main (3 * (p + 1)) 15 - Bus.LEAF16) + Ef.ofBase Bus.LEAF16
      rw [Ef.ofBase_sub]
      show T.row (3 * (p + 1)) 15 = T.row (3 * (p + 1)) 15 - _ + _
      grobner
  · rw [value]
    exact Ef.ofBase_isBase _

/-- The end of the program hash is the only third row where `hash_end` is not zero. -/
private theorem hash_end_zero (valid : l.Valid) (hr : RestartsValid l restarts) {r : Nat}
    (lt : r < l.rows) (ne : r ≠ turn l 0) : hashEnd l restarts (markedAtRow l restarts r) = 0 := by
  rw [(hash_end_exact valid hr).2 r lt, ite_eq_right ne]

/-- The first two rows of a permutation have no selectors of a third row. -/
private theorem early_capacity {r : Nat} (early : r % 3 ≠ 2) (i : Nat) :
    piece 52 4 (Chips.capacityEquation (markedAtRow l restarts r)
      (Chips.thirdRow (T.row r) (T.next l r))) i = 0 := by
  have zero : ∀ j ∈ [3, 4, 5, 7], markedAtRow l restarts r j = 0 := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      exact (selector_eq _ _ _ (by decide)).trans (flag_false fun h => early h.1.2)
  have last : markedAtRow l restarts r Sel.HASH_LAST = 0 := by
    rw [markedAtRow, ite_eq_right, Layout.selectorsAtRow, ite_eq_right (by decide)]
    · exact flag_false fun h => early h.1.2
    · rintro ⟨-, m⟩
      obtain ⟨b, _, rfl⟩ := List.mem_map.1 m
      unfold turn at early
      omega
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at zero
  obtain ⟨h3, h4, h5, h7⟩ := zero
  refine piece_zero fun j _ => ?_
  simp only [Chips.capacityEquation, Sel.TO_CHAIN, Sel.HASH, Sel.TRANSCRIPT, Sel.HASH_FIRST, h3, h4,
    h5, h7, last]
  split <;> grobner

/-- Rows `3 p` to `3 p + 2` prove permutation `p`: columns 36 to 51 of the third row are the
Poseidon2 permutation of columns 0 to 15 of the first. -/
theorem Accepted.permutation (h : T.Accepted l restarts program words) {p : Nat}
    (hp : p < l.permutations) :
    Poseidon2.IsTrace (T.row (3 * p)) (T.row (3 * p + 1)) (T.row (3 * p + 2)) := by
  have order := h.valid.order
  refine Poseidon2.equations_iff.1 ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have e := h.chips (3 * p) (by omega) i hi
    rwa [chip_permutation h.valid (by omega), early_capacity (by omega),
      hash_end_zero h.valid h.restartsValid (by omega) (by unfold turn; omega),
      flag_true (by omega), flag_false (by omega), flag_false (by omega),
      next_eq (by omega), Semiring.zero_mul, Semiring.zero_mul, Semiring.zero_mul,
      Semiring.one_mul, Semiring.add_zero, Semiring.add_zero, Semiring.add_zero,
      Semiring.add_zero] at e
  · have e := h.chips (3 * p + 1) (by omega) i (by unfold Chips.COUNT; omega)
    rwa [chip_permutation h.valid (by omega), early_capacity (by omega),
      hash_end_zero h.valid h.restartsValid (by omega) (by unfold turn; omega),
      flag_false (by omega), flag_true (by omega), flag_false (by omega),
      next_eq (by omega), Semiring.zero_mul, Semiring.zero_mul, Semiring.zero_mul,
      Semiring.one_mul, Ef.zero_add, Semiring.add_zero, Semiring.add_zero, Semiring.add_zero] at e
  · have e := h.chips (3 * p + 2) (by omega) i (by unfold Chips.COUNT; omega)
    rwa [chip_permutation h.valid (by omega), flag_false (by omega), flag_false (by omega),
      flag_true (by omega), piece_off _ (by omega), piece_off _ (by omega), piece_off _ (by omega),
      piece_off _ (by omega), Semiring.zero_mul, Semiring.zero_mul, Semiring.mul_zero,
      Semiring.one_mul, Ef.zero_add, Ef.zero_add, Semiring.add_zero, Semiring.add_zero,
      Semiring.add_zero, Semiring.add_zero] at e

/-- The capacity of the input after a chain transition that is no node: carried on by an
absorption, and `[LEAF_TAG, 0, 0, 0]` where an extension leaf starts. -/
private theorem Accepted.chain_capacity (h : T.Accepted l restarts program words) {p : Nat}
    (low : l.hash + l.transcript ≤ p) (high : p + 1 < l.permutations)
    (rate : T.row (3 * p + 2) 61 = 0) {i : Nat} (hi : i < 4) :
    (T.row (3 * p + 2) 60 = 1 → T.row (3 * (p + 1)) (12 + i) = T.row (3 * p + 2) (48 + i)) ∧
    (T.row (3 * p + 2) 60 = 0 → T.row (3 * p + 2) 59 = 0 →
      T.row (3 * (p + 1)) (12 + i) = if i = 0 then Ef.ofBase LEAF_TAG else 0) := by
  have order := h.valid.order
  have pos : 0 < l.transcript := h.valid.2.2.2.1
  obtain ⟨s5, s3, s4, _⟩ := pass_selectors h.valid restarts low high
  have s7 : markedAtRow l restarts (3 * p + 2) 7 = 0 := (selector_eq _ _ _ (by decide)).trans
    (flag_false fun h => by have := h.2; omega)
  have s8 : markedAtRow l restarts (3 * p + 2) 8 = 0 := by
    rw [markedAtRow, ite_eq_right, Layout.selectorsAtRow, ite_eq_right (by decide)]
    · exact flag_false fun h => by have := h.2; omega
    · rintro ⟨-, m⟩
      obtain ⟨b, hb, e⟩ := List.mem_map.1 m
      have := h.restartsValid.2 b hb
      unfold turn at e
      omega
  have e := h.chips (3 * p + 2) (by omega) (52 + i) (by unfold Chips.COUNT; omega)
  rw [chip_permutation h.valid (by omega), flag_false (by omega), flag_false (by omega),
    flag_true (by omega), Poseidon2.thirdEquation, piece_off _ (by omega), piece_off _ (by omega),
    piece_off _ (by omega), piece_off _ (by omega), piece_at _ hi, piece_off _ (by omega),
    next_eq (by omega)] at e
  simp only [Chips.capacityEquation, Chips.thirdRow, Sel.TO_CHAIN, Sel.HASH, Sel.TRANSCRIPT,
    Sel.HASH_FIRST, Sel.HASH_LAST, s3, s4, s5, s7, s8, rate, ← Nat.add_assoc, Nat.reduceAdd] at e
  constructor
  · intro absorb
    rw [absorb] at e
    split at e <;> grobner
  · intro absorb free
    rw [absorb, free] at e
    split at e <;> rename_i c
    · rw [ite_eq_left c]
      grobner
    · rw [ite_eq_right c]
      grobner

/-- The digest of a permutation is in its third row. -/
private theorem Accepted.digest_lanes (h : T.Accepted l restarts program words) {p : Nat}
    (hp : p < l.permutations) {k : Nat} (hk : k < 4) :
    T.row (3 * p + 2) (36 + k) + T.row (3 * p + 2) (16 + k) =
      Ef.ofBase ((Digest.ofState (T.input p)).lane k) := by
  have ⟨out, carry⟩ := (h.permutation hp).output
  have value := congrFun out ⟨k, by omega⟩
  replace value : T.row (3 * p + 2) (36 + k) = permute (T.input p) ⟨k, by omega⟩ := value
  have start : Poseidon2.get (T.input p) k = T.row (3 * p) k :=
    (Poseidon2.get_val _ ⟨k, by omega⟩).trans (congrArg (T.row (3 * p)) (Nat.zero_add k))
  rw [Digest.ofState, Digest.lane_ofLanes _ hk, start,
    show Poseidon2.get (permute (T.input p)) k = _ from Poseidon2.get_val _ ⟨k, by omega⟩, ← value,
    carry k hk]
  show Ef.ofBase _ + Ef.ofBase _ = Ef.ofBase (Ef.ofBase _ + Ef.ofBase _).c0
  rw [← Ef.ofBase_add]
  rfl

/-- Where a chain is after some of its permutations. It has absorbed `blocks` blocks of the
leaf and climbed the levels of `path`, and permutation `p` was the last one. `index` and
`g` are what the fold asked for. -/
private structure Reached (T : Trace) (cells : Nat → Ef) (leaf : Nat) (base : Bool) (index g : Ef)
    (blocks : Nat) (path : List Level) (p : Nat) : Prop where
  some : 0 < blocks
  once : base = true → blocks = 1
  digest : Digest.ofState (T.input p) = merkleRoot (chainLeaf base cells blocks) path
  absorbing : path = [] → base = false → T.input p = leafState cells (blocks - 1) ∧
    T.row (3 * p + 2) 53 = ((leaf + 4 * blocks : Nat) : Ef)
  above : base = true ∨ path ≠ [] → T.row (3 * p + 2) 54 = 0
  index : index = (pathIndex path : Ef) + ((4 ^ path.length : Nat) : Ef) * T.row (3 * p + 2) 55
  point : T.row (3 * p + 2) 56 = 7 * g ^ pathIndex path
  generator : T.row (3 * p + 2) 57 = g ^ 4 ^ path.length

/-- One permutation of a chain: it absorbs another block, or climbs one level. -/
private theorem Accepted.chain_step (h : T.Accepted l restarts program words) {leaf : Nat}
    {base : Bool} {index g : Ef} {blocks p : Nat} {path : List Level}
    (at' : Reached T (fun c => T.memory l (leaf + c)) leaf base index g blocks path p)
    (low : l.hash + l.transcript ≤ p) (high : p + 1 < l.permutations)
    (small : leaf + 4 * blocks < P) (go : Bus.stop (T.row (3 * p + 2)) = 0) :
    (∃ v, Reached T (fun c => T.memory l (leaf + c)) leaf base index g blocks (path ++ [v]) (p + 1)) ∨
      (path = [] ∧
        Reached T (fun c => T.memory l (leaf + c)) leaf base index g (blocks + 1) path (p + 1)) := by
  have order := h.valid.order
  have ⟨address, inLeaf, half, point, generator⟩ := h.chain_pass low high go
  have ⟨flags, placed⟩ := h.third_row (r := 3 * p + 2) (by omega)
  have chain : markedAtRow l restarts (3 * p + 2) 5 = 1 := (pass_selectors h.valid restarts low high).1
  have next : T.next l (3 * p + 2) = T.row (3 * (p + 1)) := next_eq (by omega)
  have bit {x : Ef} (e : x * (x - 1) = 0) : x = 0 ∨ x = 1 :=
    (Ef.mul_eq_zero e).imp_right Ef.sub_eq_zero
  have f3 := flags 3 (by decide)
  have f4 := flags 4 (by decide)
  have f5 := flags 5 (by decide)
  have f6 := flags 6 (by decide)
  have f7 := flags 7 (by decide)
  have f8 := flags 8 (by decide)
  have f10 := flags 10 (by decide)
  have f11 := flags 11 (by decide)
  simp only [Chips.flags, List.getD_cons_zero, List.getD_cons_succ] at f3 f4 f5 f6 f7 f8 f10 f11
  replace go : 1 - T.row (3 * p + 2) 60 - T.row (3 * p + 2) 61 = 0 := go
  rcases (h.stop (r := 3 * p + 2) (by omega)).1 with node | node
  · -- Another block of the leaf.
    refine .inr ?_
    have absorb : T.row (3 * p + 2) 60 = 1 := by grobner
    have low₀ : T.row (3 * p + 2) 62 = 0 := by grobner
    have low₁ : T.row (3 * p + 2) 63 = 0 := by grobner
    have open' : T.row (3 * p + 2) 54 = 1 := by grobner
    have same : T.row (3 * p + 2) 52 = T.row (3 * p + 2) 53 := by grobner
    have never : ¬(base = true ∨ path ≠ []) := fun c =>
      Ef.zero_ne_one ((at'.above c).symm.trans open')
    have ext : base = false := Bool.eq_false_iff.2 fun c => never (.inl c)
    have empty : path = [] := by
      match path, never with
      | [], _ => rfl
      | v :: path, never => exact absurd (.inr (List.cons_ne_nil v path)) never
    subst empty ext
    have ⟨state, position⟩ := at'.absorbing rfl rfl
    have ⟨_, rates⟩ := h.chain_rate low high node small (same.trans position)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt at'.some)
    have state' : T.input (p + 1) = leafState (fun c => T.memory l (leaf + c)) (n + 1) := by
      funext i
      unfold leafState
      show T.row (3 * (p + 1)) (0 + i) = _
      rw [Nat.zero_add]
      by_cases rate : i.val < 12
      · rw [ite_eq_left rate, rates i rate, Nat.add_assoc]
      · rw [ite_eq_right rate]
        have e := (h.chain_capacity low high node (i := i - 12) (by omega)).1 absorb
        rw [show 12 + (i.val - 12) = i by omega, show 48 + (i.val - 12) = 36 + i by omega] at e
        have out := congrFun (h.permutation (p := p) (by omega)).output.1 i
        refine e.trans (Eq.trans out ?_)
        exact congrFun (congrArg permute state) i
    refine ⟨rfl, Nat.succ_pos _, fun c => absurd c (by decide), ?_, fun _ _ => ⟨state', ?_⟩,
      fun c => absurd c (by simp), ?_, ?_, ?_⟩
    · rw [state', merkleRoot, List.foldl_nil, chainLeaf, ite_eq_right Bool.false_ne_true, quaternaryLeaf,
        Nat.add_sub_cancel]
    · rw [address, same, position, show leaf + 4 * (n + 1 + 1) = 4 + (leaf + 4 * (n + 1)) by omega,
        Ef.natCast_add 4]
      rfl
    · rw [half, node]
      refine at'.index.trans ?_
      grobner
    · rw [point, ← at'.point]
      grobner
    · rw [generator, ← at'.generator, chain] at *
      grobner
  · -- One level up.
    refine .inl ?_
    have absorb : T.row (3 * p + 2) 60 = 0 := by grobner
    have quarter : Ef.ofBase Digits.HALF * 2 = 1 := by decide
    -- The digests of the children are in the next input.
    let digests : Fin 4 → Digest := fun c => .ofLanes fun k =>
      T.main (3 * (p + 1)) (4 * c + k) - if 4 * c.val + k = 15 then Chips.NODE_TAG else 0
    have state : T.input (p + 1) = nodeState digests := by
      funext i
      show T.row (3 * (p + 1)) (0 + i) = Ef.ofBase _ + _
      rw [Digest.lane_ofLanes _ (Nat.mod_lt _ (by decide)), Nat.zero_add,
        show 4 * (⟨i.val / 4, by omega⟩ : Fin 4).val + i.val % 4 = i by
          show 4 * (i.val / 4) + i.val % 4 = i.val; omega, Ef.ofBase_sub]
      by_cases last : i = 15
      · rw [ite_eq_left last, ite_eq_left (by rw [last]; rfl)]
        show T.row (3 * (p + 1)) i = T.row (3 * (p + 1)) i - _ + _
        grobner
      · rw [ite_eq_right last, ite_eq_right (show ¬i.val = 15 from fun e => last (Fin.ext e))]
        show T.row (3 * (p + 1)) i = T.row (3 * (p + 1)) i - 0 + 0
        grobner
    have lanes (c : Fin 4) (k : Nat) (hk : k < 4) : Ef.ofBase ((digests c).lane k) =
        T.row (3 * (p + 1)) (4 * c + k) - if 4 * c.val + k = 15 then Ef.ofBase Chips.NODE_TAG else 0 := by
      rw [Digest.lane_ofLanes _ hk, Ef.ofBase_sub]
      split <;> rfl
    -- The two bits say which child this permutation is.
    obtain ⟨child, low₀, low₁, value, same⟩ : ∃ child : Fin 4,
        (T.row (3 * p + 2) 62) * (T.row (3 * p + 2) 62 - 1) = 0 ∧
        (T.row (3 * p + 2) 63) * (T.row (3 * p + 2) 63 - 1) = 0 ∧
        T.row (3 * p + 2) 62 + 2 * T.row (3 * p + 2) 63 = ((child.val : Nat) : Ef) ∧
        ∀ k < 4, Ef.ofBase ((digests child).lane k) =
          T.row (3 * p + 2) (36 + k) + T.row (3 * p + 2) (16 + k) := by
      have choose (k : Nat) (hk : k < 4) := placed k hk
      simp only [Chips.placed, next, node] at choose
      rcases bit f3 with b₀ | b₀ <;> rcases bit f4 with b₁ | b₁ <;> simp only [b₀, b₁] at choose
      · refine ⟨0, f3, f4, by rw [b₀, b₁]; decide, fun k hk => ?_⟩
        have e := choose k hk
        rw [lanes 0 k hk, show 4 * (0 : Fin 4).val + k = k from Nat.zero_add k,
          ite_eq_right (by omega)]
        grobner
      · refine ⟨2, f3, f4, by rw [b₀, b₁]; decide, fun k hk => ?_⟩
        have e := choose k hk
        rw [lanes 2 k hk, show 4 * (2 : Fin 4).val + k = 8 + k from rfl, ite_eq_right (by omega)]
        grobner
      · refine ⟨1, f3, f4, by rw [b₀, b₁]; decide, fun k hk => ?_⟩
        have e := choose k hk
        rw [lanes 1 k hk, show 4 * (1 : Fin 4).val + k = 4 + k from rfl, ite_eq_right (by omega)]
        grobner
      · refine ⟨3, f3, f4, by rw [b₀, b₁]; decide, fun k hk => ?_⟩
        have e := choose k hk
        rw [lanes 3 k hk, show 4 * (3 : Fin 4).val + k = 12 + k from rfl]
        by_cases last : k = 3
        · rw [ite_eq_left last] at e
          rw [ite_eq_left (by omega)]
          grobner
        · rw [ite_eq_right last] at e
          rw [ite_eq_right (by omega)]
          grobner
    have own : digests child = merkleRoot (chainLeaf base (fun c => T.memory l (leaf + c)) blocks) path := by
      rw [← at'.digest]
      exact Digest.ext_lane fun k hk => Ef.ofBase_inj.1
        ((same k hk).trans (h.digest_lanes (by omega) hk))
    -- The point moves by the generator to the power of the child.
    have move : (T.row (3 * p + 2) 62 * (T.row (3 * p + 2) 57 - 1) + 1) *
        (T.row (3 * p + 2) 63 * (T.row (3 * p + 2) 57 * T.row (3 * p + 2) 57 - 1) + 1) =
          T.row (3 * p + 2) 57 ^ child.val := by
      have cases : ∀ child : Fin 4, child = 0 ∨ child = 1 ∨ child = 2 ∨ child = 3 := by decide
      rcases bit low₀ with b₀ | b₀ <;> rcases bit low₁ with b₁ | b₁ <;> rw [b₀, b₁] at value ⊢ <;>
        rcases cases child with rfl | rfl | rfl | rfl <;>
        first
        | exact absurd value (by decide)
        | (show _ = T.row (3 * p + 2) 57 ^ 0; grobner)
        | (show _ = T.row (3 * p + 2) 57 ^ 1; grobner)
        | (show _ = T.row (3 * p + 2) 57 ^ 2; grobner)
        | (show _ = T.row (3 * p + 2) 57 ^ 3; grobner)
    refine ⟨⟨child, digests⟩, at'.some, at'.once, ?_, fun c => absurd c (by simp), fun _ => ?_, ?_, ?_, ?_⟩
    · rw [state, merkleRoot, List.foldl_append, List.foldl_cons, List.foldl_nil, Level.parent]
      show quaternaryNode digests = quaternaryNode fun i =>
        if i = child then merkleRoot (chainLeaf base (fun c => T.memory l (leaf + c)) blocks) path
        else digests i
      refine congrArg _ (funext fun i => ?_)
      by_cases c : i = child
      · rw [ite_eq_left c, c, own]
      · rw [ite_eq_right c]
    · rw [inLeaf, absorb]
    · rw [half, node, pathIndex_append, List.length_append, Ef.natCast_add, Ef.natCast_mul, ← value,
        show path.length + [(⟨child, digests⟩ : Level)].length = path.length + 1 from rfl,
        Nat.pow_succ, Ef.natCast_mul, show ((4 : Nat) : Ef) = 4 from rfl]
      refine at'.index.trans ?_
      generalize ((4 ^ path.length : Nat) : Ef) = w
      generalize Ef.ofBase Digits.HALF = x at quarter
      grobner
    · rw [point, pathIndex_append, Semiring.pow_add, pow_mul, ← at'.generator]
      show _ = 7 * (g ^ pathIndex path * T.row (3 * p + 2) 57 ^ child.val)
      rw [← move]
      have := at'.point
      grobner
    · rw [generator, List.length_append,
        show path.length + [(⟨child, digests⟩ : Level)].length = path.length + 1 from rfl,
        Nat.pow_succ, pow_mul, ← at'.generator]
      show _ = T.row (3 * p + 2) 57 ^ 4
      rw [absorb, node] at f11
      grobner

/-- What the three tuples of a fold row say about its chain: where it starts, where it
ends, and which leaf it reads. -/
private theorem Accepted.chain_ends (h : T.Accepted l restarts program words) {base : Bool}
    {r i : Nat} (req : Requests l base r i) :
    (∃ q, T.chainFirst r i = q + 1 ∧ l.hash + l.transcript ≤ q ∧ q + 1 < l.permutations ∧
      Bus.stop (T.row (3 * q + 2)) = 1 ∧
      T.row (3 * q + 2) 52 = (T.chainCell r i : Ef) ∧
      T.row (3 * q + 2) 59 = (if base then 1 else 0) ∧
      T.row (3 * (q + 1) + 2) 53 = ((T.chainCell r i + 4 : Nat) : Ef) ∧
      T.row (3 * (q + 1) + 2) 54 = (if base then 0 else 1) ∧
      T.row (3 * (q + 1) + 2) 55 = T.row r 21 ∧ T.row (3 * (q + 1) + 2) 56 = 7 ∧
      T.row (3 * (q + 1) + 2) 57 = T.row r 36) ∧
    ∃ p, T.chainLast r i = p ∧ p < l.permutations ∧ Bus.stop (T.row (3 * p + 2)) = 1 ∧
      T.row (3 * p + 2) 56 = T.row r 19 ∧ T.row (3 * p + 2) 57 = Ef.ofBase ROOT16 ∧
      ∀ k < 4, T.row r (3 * (8 + 2 * i) + k) =
        T.row (3 * p + 2) (36 + k) + T.row (3 * p + 2) (16 + k) := by
  have := h.valid.rows_le
  have order := h.valid.order
  have := P_val
  have lt := req.lt h.valid
  have tuple := req.terms h.valid restarts T
  have flag : markedAtRow l restarts r (Sel.BASE + 1) = if base then 1 else 0 := by
    rw [req.kind h.valid restarts (Sel.BASE + 1) (by decide)]
    cases base <;> decide
  have number (c : Nat) {n : Nat} (hn : n < l.permutations) (e : T.row r c = (n : Ef)) :
      (T.main r c).val = n :=
    (Ef.natCast_inj (T.main r c).val_lt (by omega)).1 ((Ef.ofBase_val _).trans e)
  obtain ⟨c₀, h₀, num₀, state⟩ := tuple 0 (by decide)
  obtain ⟨c₁, h₁, num₁, stop⟩ := tuple 1 (by decide)
  obtain ⟨c₂, h₂, num₂, start⟩ := tuple 2 (by decide)
  obtain ⟨p, low, high, position, value⟩ := h.state_supplier
    (mem_terms.2 (.inr ⟨r, lt, c₀, h₀, rfl⟩)) num₀ (state 0)
  obtain ⟨u, _, same, q, hq, hq', halt, position', cell, kind⟩ := h.supplier (c := -1)
    (mem_terms.2 (.inr ⟨r, lt, c₂, h₂, rfl⟩)) num₂
    (S := fun t => ∃ p, l.hash + l.transcript ≤ p ∧ p + 1 < l.permutations ∧
      Bus.stop (T.row (3 * p + 2)) = 1 ∧ t.entry 1 = ((p + 1 : Nat) : Ef) ∧
      t.entry 2 = T.row (3 * p + 2) 52 ∧ t.entry 3 = T.row (3 * p + 2) 59)
    fun t mem same => by
      rcases h.start_terms mem ((same 0 (by decide)).trans (start 0)) with e | ⟨e, _⟩ | ⟨_, e⟩
      · exact .inl (.inl e)
      · exact .inl (.inr e)
      · exact .inr e
  obtain ⟨p', _, high', halt', last, point, digest, generator⟩ := h.end_supplier
    (mem_terms.2 (.inr ⟨r, lt, c₁, h₁, rfl⟩)) num₁ (stop 0)
  have first : (T.main r (50 + i)).val = p := number _ high ((state 1).symm.trans position)
  have next : p = q + 1 := first.symm.trans (number _ (by omega)
    ((start 1).symm.trans ((same 1 (by decide)).symm.trans position')))
  subst next
  refine ⟨⟨q, first, hq, hq', halt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    p', number _ high' ((stop 1).symm.trans last), high', halt', ?_, ?_, fun k hk => ?_⟩
  · exact (cell.symm.trans ((same 2 (by decide)).trans (start 2))).trans (Ef.ofBase_val _).symm
  · exact (kind.symm.trans ((same 3 (by decide)).trans (start 3))).trans flag
  · refine ((value 0 (by decide)).symm.trans (state 2)).trans ?_
    show 4 + Ef.ofBase (T.main r (54 + i)) = _
    rw [Ef.natCast_add, chainCell, Ef.ofBase_val]
    exact Semiring.add_comm _ _
  · refine ((value 1 (by decide)).symm.trans (state 3)).trans ?_
    show 1 - markedAtRow l restarts r (Sel.BASE + 1) = _
    rw [flag]
    cases base <;> decide
  · exact (value 2 (by decide)).symm.trans (state 4)
  · exact (value 3 (by decide)).symm.trans (state 5)
  · exact (value 4 (by decide)).symm.trans (state 6)
  · exact point.symm.trans (stop 2)
  · exact generator.symm.trans (stop 7)
  · refine Eq.trans (Eq.symm ?_) (digest k hk)
    refine (stop (3 + k)).trans ?_
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl

/-- The permutations and the leaf that a fold row names exist, so their numbers fit into the
packed words of the program. -/
theorem Accepted.chain_bounds (h : T.Accepted l restarts program words) {base : Bool} {r i : Nat}
    (req : Requests l base r i) :
    T.chainFirst r i < 2 ^ 15 ∧ T.chainLast r i < 2 ^ 15 ∧ T.chainCell r i < 2 ^ 15 := by
  have bound : l.permutations ≤ 2 ^ 15 := h.valid.2.2.2.2.2.2.2.2.1
  have cells : 16 * l.memory ≤ 2 ^ 15 := h.valid.2.2.2.2.2.2.2.1
  obtain ⟨⟨q, first, low, high, halt, address, _⟩, p, last, high', _⟩ := h.chain_ends req
  have rate : T.row (3 * q + 2) 61 = 0 := by
    rcases (h.stop (r := 3 * q + 2) (by omega)).1 with e | e
    · exact e
    · have both := (h.third_row (r := 3 * q + 2) (by omega)).1 2 (by decide)
      simp only [Chips.flags, List.getD_cons_zero, List.getD_cons_succ] at both
      replace halt : 1 - T.row (3 * q + 2) 60 - T.row (3 * q + 2) 61 = 1 := halt
      rw [e] at both halt
      exact absurd (show (1 : Ef) = 0 by grobner) (by decide)
  have := (h.chain_rate low high rate (Fp.val_lt _) address).1
  exact ⟨by omega, by omega, Nat.lt_of_lt_of_le this cells⟩

/-- What the chain of tree `i` of a fold row proves. The four digest lanes of the row are
the root of a path of tree nodes from its leaf, which has `blocks` blocks from cell
`chainCell` on. The index of the row is the position of this path, and column 19 is the
point of this position in the coset `7 · ⟨g⟩` of the domain. The order of the generator
`g` in the row fixes the number of levels (`generator_levels`). -/
structure Opens (l : Layout) (T : Trace) (base : Bool) (r i blocks : Nat) (path : List Level) :
    Prop where
  length : T.chainFirst r i + blocks + path.length = T.chainLast r i + 1
  some : 0 < blocks
  root : ∀ k < 4, T.main r (3 * (8 + 2 * i) + k) =
    (merkleRoot (chainLeaf base (fun c => T.memory l (T.chainCell r i + c)) blocks) path).lane k
  index : (T.main r 21).val = pathIndex path
  point : T.main r 19 = 7 * T.main r 36 ^ pathIndex path
  generator : T.main r 36 ^ 4 ^ path.length = ROOT16
  /-- A base leaf is one block, and its last cell has one lane. -/
  leaf : base = true → blocks = 1 ∧ (T.memory l (T.chainCell r i + 5)).isBase

/-- Every Merkle chain of an accepted trace authenticates its leaf, for any number of blocks
and levels, if no other chain starts inside of it. -/
theorem Accepted.chain_sound (h : T.Accepted l restarts program words) {base : Bool} {r i : Nat}
    (req : Requests l base r i) (order : T.chainFirst r i ≤ T.chainLast r i)
    (alone : T.Alone l r i) : ∃ blocks path, T.Opens l base r i blocks path := by
  have layout := h.valid.order
  have bound : l.permutations ≤ 2 ^ 15 := h.valid.2.2.2.2.2.2.2.2.1
  have := P_val
  have small := (h.chain_bounds req).2.2
  obtain ⟨⟨q, first, low, high, halt, address, kind, address', above, index, point, generator⟩,
    last, eLast, high', halt', point', generator', digest⟩ := h.chain_ends req
  unfold Alone at alone
  rw [eLast, first] at order alone
  have bit {x : Ef} (e : x * (x - 1) = 0) : x = 0 ∨ x = 1 :=
    (Ef.mul_eq_zero e).imp_right Ef.sub_eq_zero
  have flags := (h.third_row (r := 3 * q + 2) (by omega)).1
  have absorb := flags 0 (by decide)
  have both := flags 2 (by decide)
  simp only [Chips.flags, List.getD_cons_zero, List.getD_cons_succ] at absorb both
  have halt₀ : 1 - T.row (3 * q + 2) 60 - T.row (3 * q + 2) 61 = 1 := halt
  have ⟨off, rate⟩ : T.row (3 * q + 2) 60 = 0 ∧ T.row (3 * q + 2) 61 = 0 := by
    rcases bit absorb with e | e <;> rw [e] at both halt₀
    · exact ⟨e, by grobner⟩
    · exact absurd (show (1 : Ef) = 0 by grobner) (by decide)
  have ⟨inside, rates⟩ := h.chain_rate (a := T.chainCell r i) low high rate (Fp.val_lt _) address
  -- The first permutation absorbs the start of the leaf.
  have start : T.Reached (fun c => T.memory l (T.chainCell r i + c)) (T.chainCell r i) base
      (T.row r 21) (T.row r 36) 1 [] (q + 1) ∧
      (base = true → (T.memory l (T.chainCell r i + 5)).isBase) := by
    have rest (digest : Digest.ofState (T.input (q + 1)) =
          chainLeaf base (fun c => T.memory l (T.chainCell r i + c)) 1)
        (state : base = false → T.input (q + 1) =
          leafState (fun c => T.memory l (T.chainCell r i + c)) 0) :
        T.Reached (fun c => T.memory l (T.chainCell r i + c)) (T.chainCell r i) base
          (T.row r 21) (T.row r 36) 1 [] (q + 1) := by
      refine ⟨by decide, fun _ => rfl, digest, fun _ ext => ⟨state ext, address'⟩, fun c => ?_,
        ?_, ?_, ?_⟩
      · rw [above, ite_eq_left (c.resolve_right fun c => c rfl)]
      · rw [index]
        show _ = (0 : Ef) + 1 * _
        grobner
      · rw [point, pathIndex, Semiring.pow_zero]
        decide
      · exact generator.trans (Semiring.pow_one _).symm
    match base, rest with
    | true, rest =>
      have ⟨tail, isBase⟩ := h.chain_tail low high halt kind inside address
      refine ⟨rest (congrArg Digest.ofState (funext fun i => ?_)) fun c => absurd c (by decide),
        fun _ => isBase⟩
      show T.row (3 * (q + 1)) (0 + i) = Ef.ofBase _ + _
      rw [Nat.zero_add]
      by_cases low : i.val < 12
      · rw [rates i low, ite_eq_right fun e => by rw [e] at low; exact absurd low (by decide)]
        exact (Semiring.add_zero _).symm
      · have e := tail (i - 12) (by omega)
        rw [show 12 + (i.val - 12) = i by omega, show (i.val - 12) % 3 = i % 3 by omega] at e
        rw [e]
        by_cases c : i = 15
        · rw [ite_eq_left c, ite_eq_left (by rw [c]; rfl)]
        · rw [ite_eq_right c, ite_eq_right fun e => c (Fin.ext (show i.val = 15 by omega))]
    | false, rest =>
      have state : T.input (q + 1) = leafState (fun c => T.memory l (T.chainCell r i + c)) 0 := by
        funext i
        show T.row (3 * (q + 1)) (0 + i) = if _ then _ else _
        rw [Nat.zero_add]
        by_cases block : i.val < 12
        · rw [ite_eq_left block, rates i block]
        · rw [ite_eq_right block]
          have e := (h.chain_capacity low high rate (i := i - 12) (by omega)).2 off
            (kind.trans (ite_eq_right (by decide)))
          rw [show 12 + (i.val - 12) = i by omega] at e
          rw [e]
          by_cases c : i = 12
          · rw [ite_eq_left c, ite_eq_left (by rw [c]; rfl)]
          · rw [ite_eq_right c, ite_eq_right fun e => c (Fin.ext (show i.val = 12 by omega))]
      exact ⟨rest (congrArg Digest.ofState state) fun _ => state, fun c => absurd c (by decide)⟩
  -- No permutation before the last one stops, because another chain would start after it.
  have climb : ∀ n, q + 1 + n ≤ last → ∃ blocks path, blocks + path.length = n + 1 ∧
      T.Reached (fun c => T.memory l (T.chainCell r i + c)) (T.chainCell r i) base (T.row r 21)
        (T.row r 36) blocks path (q + 1 + n) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨1, [], rfl, start.1⟩
    | succ n ih =>
      intro le
      obtain ⟨blocks, path, count, at'⟩ := ih (by omega)
      have go : Bus.stop (T.row (3 * (q + 1 + n) + 2)) = 0 := by
        refine ((h.stop (r := 3 * (q + 1 + n) + 2) (by omega)).2).resolve_right fun e => ?_
        obtain ⟨base', r', i', other, start'⟩ := h.chain_start (by omega) (by omega) e
        exact alone base' r' i' other (by omega)
      rcases h.chain_step at' (by omega) (by omega) (by omega) go with ⟨v, next⟩ | ⟨_, next⟩
      · exact ⟨blocks, path ++ [v], by
          rw [List.length_append]; show blocks + (path.length + 1) = _; omega, next⟩
      · exact ⟨blocks + 1, path, by omega, next⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le order
  obtain ⟨blocks, path, count, at'⟩ := climb n (Nat.le_refl _)
  have generator : T.main r 36 ^ 4 ^ path.length = ROOT16 := Ef.ofBase_inj.1
    ((Ef.ofBase_pow _ _).trans (at'.generator.symm.trans generator'))
  refine ⟨blocks, path, ?_, at'.some, fun k hk => ?_, ?_, ?_, generator, fun c => ⟨at'.once c, start.2 c⟩⟩
  · rw [first, eLast]
    omega
  · refine Ef.ofBase_inj.1 ((digest k hk).trans ?_)
    rw [h.digest_lanes (by omega) hk, at'.digest]
  · -- The index has no bits above the ones that the levels took.
    have done := (h.third_row (r := 3 * (q + 1 + n) + 2) (by omega)).1 9 (by decide)
    simp only [Chips.flags, List.getD_cons_zero, List.getD_cons_succ] at done
    replace done : Bus.stop (T.row (3 * (q + 1 + n) + 2)) * T.row (3 * (q + 1 + n) + 2) 55 = 0 := done
    rw [halt', Semiring.one_mul] at done
    have value := at'.index
    rw [done, Semiring.mul_zero, Semiring.add_zero] at value
    have := pathIndex_lt path
    have : 4 ^ path.length ≤ 4 ^ 14 := Nat.pow_le_pow_right (by decide) (generator_levels generator).1
    exact (Ef.natCast_inj (Fp.val_lt _) (by omega)).1 ((Ef.ofBase_val _).trans value)
  · refine Ef.ofBase_inj.1 (point'.symm.trans (at'.point.trans ?_))
    rw [Ef.ofBase_mul, Ef.ofBase_pow]
    rfl

/-- The chain of `Circuit::compress`, without a hypothesis about its blocks: two
permutations over the domain of sixteen points have absorbed eight cells, because a level
would need a generator of order sixty-four. So columns 24 to 27 of the fold row have the
compression of these cells, and column 19 is the point of the index zero. -/
theorem Accepted.compression_chain_ends (h : T.Accepted l restarts program words) {r : Nat}
    (req : Requests l false r 0) (alone : T.Alone l r 0)
    (two : T.chainLast r 0 + 1 = T.chainFirst r 0 + 2) (generator : T.main r 36 = ROOT16) :
    T.row r 19 = 7 ∧
      triple (T.row r) 24 = (quaternaryLeaf8 fun i => T.memory l (T.chainCell r 0 + i)).1 ∧
      T.main r 27 = (quaternaryLeaf8 fun i => T.memory l (T.chainCell r 0 + i)).2 := by
  obtain ⟨blocks, path, opens⟩ := h.chain_sound req (by omega) alone
  have empty := path_empty opens.generator generator
  have blocks_eq : blocks = 2 := by
    have := opens.length
    rw [empty, List.length_nil] at this
    omega
  subst empty blocks_eq
  have point : T.main r 19 = 7 := opens.point.trans (by
    rw [pathIndex, Semiring.pow_zero, Semiring.mul_one])
  have cells := quaternaryLeaf_eight (T.memory l) (T.chainCell r 0)
  have root : ∀ {d : Digest}, (∀ k < 4, T.main r (3 * (8 + 2 * 0) + k) = d.lane k) →
      triple (T.row r) 24 = d.1 ∧ T.main r 27 = d.2 := fun root =>
    ⟨(triple_base (T.main r) 24).trans
      (Ef.ext (root 0 (by decide)) (root 1 (by decide)) (root 2 (by decide))), root 3 (by decide)⟩
  exact ⟨congrArg Ef.ofBase point, root fun k hk => cells ▸ opens.root k hk⟩

end Trace

end Rvm
