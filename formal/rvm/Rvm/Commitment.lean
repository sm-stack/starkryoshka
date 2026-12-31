import Rvm.Field

/-! The batch commitment of `core/rvm/src/aggregate.rs` over an abstract
compression function, and its collision extractors.

A compression into a smaller type always has collisions, so a hypothesis that
it is injective would be false. The binding results are therefore computable:
from two batches with one commitment they return two distinct inputs with the
same output, or certify that the batches are equal. This module is
constructive. -/
namespace Rvm

/-- Four digest lanes: three packed in one cell, then the fourth. -/
abbrev Digest := Ef × Fp

/-- The digest of eight cells, `Circuit::compress`. The theorems of this module hold for
any such function. The one of the circuit is `quaternaryLeaf8` of `Rvm.Chain`. -/
abbrev Compression := (Fin 8 → Ef) → Digest

/-- `ZkVmId::Aggregate`. -/
def AGGREGATE_ID : Fp := Fp.ofNat 4
/-- `AGG_LEAF_V1`. -/
def AGG_LEAF_V1 : Fp := Fp.ofNat 0x4147474c00000001

/-- `lanes`: big-endian words of eight bytes. -/
def lane (bytes : List Nat) (i : Nat) : Nat :=
  ((bytes.drop (8 * i)).take 8).foldl (fun n b => 256 * n + b) 0

/-- `b"starkryoshka/rvm/aggregate/v1\0\0\0"`. The conversion of a string literal to
characters is classical in core, so they are listed. -/
def AGGREGATE_VKEY_V1 : List Nat :=
  ['s', 't', 'a', 'r', 'k', 'r', 'y', 'o', 's', 'h', 'k', 'a', '/', 'r', 'v', 'm', '/', 'a',
    'g', 'g', 'r', 'e', 'g', 'a', 't', 'e', '/', 'v', '1'].map Char.toNat ++ [0, 0, 0]

/-! ## The commitment -/

/-- The statement of a child and the digest of the program that proves it. -/
structure Statement where
  program : Fin 4 → Fp
  zkvm : Fp
  vkey : Fin 4 → Fp
  hash : Fin 4 → Fp

/-- `AggregateLeaf`, with its keys and hashes as lanes. -/
structure Leaf where
  zkvm : Fp
  key : Digest
  hash : Fin 4 → Fp

/-- The input of `registry::step`: eight base cells. -/
def Statement.step (s : Statement) : Fin 8 → Ef := fun i =>
  Ef.ofBase (if h : i.val < 4 then s.program ⟨i.val, h⟩ else s.vkey ⟨i.val - 4, by omega⟩)

/-- `AggregateLeaf::new`: the chain key is one more step of the key. -/
def Statement.leaf (C : Compression) (s : Statement) : Leaf := ⟨s.zkvm, C s.step, s.hash⟩

/-- A statement that the leaf circuit accepts: a short zkVM identifier that is
not the one of an aggregate. -/
def Statement.Admitted (s : Statement) : Prop := s.zkvm.val < 2 ^ 16 ∧ s.zkvm ≠ AGGREGATE_ID

/-- `AggregateLeaf::cells`. -/
def Leaf.cells (l : Leaf) : Ef × Ef × Ef :=
  (l.key.1, ⟨l.key.2, l.zkvm, l.hash 0⟩, ⟨l.hash 1, l.hash 2, l.hash 3⟩)

/-- The eight cells that absorb one pair of leaves. -/
def absorb (count : Fp) (state : Digest) (pair : Leaf × Leaf) : Fin 8 → Ef
  | 0 => state.1
  | 1 => ⟨state.2, AGG_LEAF_V1, count⟩
  | 2 => pair.1.cells.1
  | 3 => pair.1.cells.2.1
  | 4 => pair.1.cells.2.2
  | 5 => pair.2.cells.1
  | 6 => pair.2.cells.2.1
  | 7 => pair.2.cells.2.2

/-- The running commitment after more pairs. -/
def run (C : Compression) (count : Fp) (state : Digest) (pairs : List (Leaf × Leaf)) : Digest :=
  pairs.foldl (fun s p => C (absorb count s p)) state

/-- `leaves.as_chunks::<2>()`, without a remainder. -/
def inPairs : List Leaf → Option (List (Leaf × Leaf))
  | [] => some []
  | [_] => none
  | l :: r :: rest => (inPairs rest).map ((l, r) :: ·)

/-- `aggregate_public_hash`: none for an empty batch, an odd length or a leaf
that is an aggregate. -/
def aggregatePublicHash (C : Compression) (leaves : List Leaf) : Option Digest :=
  if ∃ l ∈ leaves, l.zkvm = AGGREGATE_ID then none
  else match inPairs leaves with
    | none | some [] => none
    | some (p :: ps) => some (run C (Fp.ofNat leaves.length) (0, 0) (p :: ps))

/-- The public words of `(ZkVmId::Aggregate, AGGREGATE_VKEY_V1, digest)`. -/
def statementWords (digest : Digest) : Nat → Fp
  | 0 => AGGREGATE_ID
  | 5 => digest.1.c0
  | 6 => digest.1.c1
  | 7 => digest.1.c2
  | 8 => digest.2
  | i => Fp.ofNat (lane AGGREGATE_VKEY_V1 (i - 1))

/-- Nine words determine the digest. -/
theorem statement_words_injective {d e : Digest}
    (h : ∀ i < 9, statementWords d i = statementWords e i) : d = e :=
  Prod.ext (Ef.ext (h 5 (by decide)) (h 6 (by decide)) (h 7 (by decide))) (h 8 (by decide))

/-! ## Collisions -/

/-- Two distinct inputs with the same output. -/
def IsCollision {α β : Type} (f : α → β) (p : α × α) : Prop := p.1 ≠ p.2 ∧ f p.1 = f p.2

private theorem cells_injective {l m : Leaf} (h0 : l.cells.1 = m.cells.1)
    (h1 : l.cells.2.1 = m.cells.2.1) (h2 : l.cells.2.2 = m.cells.2.2) : l = m := by
  have ⟨k, z, a⟩ := Ef.mk.inj h1
  have ⟨b, c, d⟩ := Ef.mk.inj h2
  have hash : l.hash = m.hash := funext fun i => match i with
    | 0 => a
    | 1 => b
    | 2 => c
    | 3 => d
  cases l
  cases m
  simp only [Leaf.cells] at h0 k z hash
  rw [z, hash, Prod.ext h0 k]

/-- The cells determine the state, the count and both leaves. -/
theorem absorb_injective {m n : Fp} {s t : Digest} {p q : Leaf × Leaf}
    (h : ∀ i, absorb m s p i = absorb n t q i) : m = n ∧ s = t ∧ p = q := by
  have ⟨last, _, count⟩ := Ef.mk.inj (h 1)
  exact ⟨count, Prod.ext (h 0) last,
    Prod.ext (cells_injective (h 2) (h 3) (h 4)) (cells_injective (h 5) (h 6) (h 7))⟩

/-- The commitment with the last pair first. -/
private def back (C : Compression) (count : Fp) : List (Leaf × Leaf) → Digest
  | [] => (0, 0)
  | p :: ps => C (absorb count (back C count ps) p)

private theorem run_eq_back (C : Compression) (count : Fp) :
    ∀ pairs, run C count (0, 0) pairs = back C count pairs.reverse := by
  have step : ∀ (ps : List (Leaf × Leaf)) (qs : List (Leaf × Leaf)),
      run C count (back C count qs) ps = back C count (ps.reverse ++ qs) := by
    intro ps
    induction ps with
    | nil => exact fun _ => rfl
    | cons p ps ih =>
      intro qs
      rw [List.reverse_cons, List.append_assoc]
      exact ih (p :: qs)
  intro pairs
  have := step pairs []
  rwa [List.append_nil] at this

/-- Compare two chains from their last inputs back. -/
private def compare (C : Compression) (m n : Fp) :
    List (Leaf × Leaf) → List (Leaf × Leaf) → Option ((Fin 8 → Ef) × (Fin 8 → Ef))
  | p :: ps, q :: qs =>
    if ∀ i, absorb m (back C m ps) p i = absorb n (back C n qs) q i then compare C m n ps qs
    else some (absorb m (back C m ps) p, absorb n (back C n qs) q)
  | _, _ => none

private theorem compare_sound (C : Compression) (m n : Fp) : ∀ {ps qs : List (Leaf × Leaf)},
    back C m ps = back C n qs → ∀ {w}, compare C m n ps qs = some w → IsCollision C w
  | p :: ps, q :: qs, h, w, found => by
    unfold compare at found
    split at found
    · rename_i same
      exact compare_sound C m n (absorb_injective same).2.1 found
    · rename_i differ
      cases found
      exact ⟨fun e => differ fun i => congrFun e i, h⟩
  | [], _, _, _, found => nomatch found
  | _ :: _, [], _, _, found => nomatch found

private theorem compare_none (C : Compression) {m n : Fp} : ∀ {ps qs : List (Leaf × Leaf)},
    compare C m n ps qs = none →
      (ps.length = qs.length → ps = qs) ∧ (ps ≠ [] → qs ≠ [] → m = n)
  | p :: ps, q :: qs, h => by
    unfold compare at h
    split at h
    · rename_i same
      have ⟨count, _, pair⟩ := absorb_injective same
      exact ⟨fun len => by rw [pair, (compare_none C h).1 (Nat.succ.inj len)], fun _ _ => count⟩
    · cases h
  | [], [], _ => ⟨fun _ => rfl, fun h => absurd rfl h⟩
  | [], _ :: _, _ => ⟨fun h => (nomatch h), fun h => absurd rfl h⟩
  | _ :: _, [], _ => ⟨fun h => (nomatch h), fun _ h => absurd rfl h⟩

private theorem inPairs_inj : ∀ {ls ms : List Leaf} {ps : List (Leaf × Leaf)},
    inPairs ls = some ps → inPairs ms = some ps → ls = ms
  | [], ms, ps, h, k => by
    cases h
    match ms, k with
    | [], _ => rfl
    | [_], k => nomatch k
    | _ :: _ :: rest, k =>
      unfold inPairs at k
      match inPairs rest, k with
      | none, k => nomatch k
      | some _, k => nomatch k
  | [_], _, _, h, _ => nomatch h
  | l :: r :: ls, ms, ps, h, k => by
    unfold inPairs at h
    match e : inPairs ls with
    | none => rw [e] at h; nomatch h
    | some qs =>
      rw [e] at h
      cases h
      match ms, k with
      | [], k => nomatch k
      | [_], k => nomatch k
      | l' :: r' :: ms, k =>
        unfold inPairs at k
        match e' : inPairs ms with
        | none => rw [e'] at k; nomatch k
        | some qs' =>
          rw [e'] at k
          have ⟨head, tail⟩ := List.cons.inj (Option.some.inj k)
          have ⟨hl, hr⟩ := Prod.mk.inj head
          rw [hl, hr, inPairs_inj e (tail ▸ e')]

private theorem inPairs_length : ∀ {ls : List Leaf} {ps : List (Leaf × Leaf)},
    inPairs ls = some ps → ls.length = 2 * ps.length
  | [], _, h => by cases h; rfl
  | [_], _, h => nomatch h
  | l :: r :: ls, ps, h => by
    unfold inPairs at h
    match e : inPairs ls with
    | none => rw [e] at h; nomatch h
    | some qs =>
      rw [e] at h
      cases h
      have := inPairs_length e
      simp only [List.length_cons] at *
      omega

/-- Two inputs taken from the evaluations of two batches, if any differ. -/
def extractBatchCollision (C : Compression) (ls ms : List Leaf) :
    Option ((Fin 8 → Ef) × (Fin 8 → Ef)) :=
  match inPairs ls, inPairs ms with
  | some ps, some qs =>
    compare C (Fp.ofNat ls.length) (Fp.ofNat ms.length) ps.reverse qs.reverse
  | _, _ => none

private theorem public_hash_some {C : Compression} {ls : List Leaf} {d : Digest}
    (h : aggregatePublicHash C ls = some d) : ∃ p ps, inPairs ls = some (p :: ps) ∧
      d = back C (Fp.ofNat ls.length) (p :: ps).reverse := by
  unfold aggregatePublicHash at h
  split at h
  · nomatch h
  · split at h
    · nomatch h
    · nomatch h
    · rename_i p ps e
      exact ⟨p, ps, e, by rw [← run_eq_back]; exact (Option.some.inj h).symm⟩

/-- Two batches of any lengths below the modulus with one commitment are equal,
or the extractor returns a collision of the compression function. -/
theorem batch_binding {C : Compression} {ls ms : List Leaf} {d : Digest}
    (hl : ls.length < P) (hm : ms.length < P)
    (h : aggregatePublicHash C ls = some d) (k : aggregatePublicHash C ms = some d) :
    match extractBatchCollision C ls ms with
    | none => ls = ms
    | some w => IsCollision C w := by
  obtain ⟨p, ps, e, hd⟩ := public_hash_some h
  obtain ⟨q, qs, e', kd⟩ := public_hash_some k
  unfold extractBatchCollision
  rw [e, e']
  show match compare C _ _ (p :: ps).reverse (q :: qs).reverse with
    | none => _
    | some w => _
  split
  · rename_i none
    have ⟨same, count⟩ := compare_none C none
    have ne {x : Leaf × Leaf} {xs : List (Leaf × Leaf)} : (x :: xs).reverse ≠ [] := by
      rw [List.reverse_cons]
      exact fun h => nomatch (List.append_eq_nil_iff.1 h).2
    have len := Fp.ofNat_inj hl hm (count ne ne)
    have a := inPairs_length e
    have b := inPairs_length e'
    have eq := same (by rw [List.length_reverse, List.length_reverse]; omega)
    have eq := List.reverse_inj.1 eq
    exact inPairs_inj e (eq ▸ e')
  · rename_i w found
    exact compare_sound C _ _ (hd.symm.trans kd) found

/-- The last inputs of a batch of two and of a batch of four. -/
def separatingInputs (C : Compression) (l₀ l₁ m₀ m₁ m₂ m₃ : Leaf) :
    (Fin 8 → Ef) × (Fin 8 → Ef) :=
  (absorb (Fp.ofNat 2) (0, 0) (l₀, l₁),
    absorb (Fp.ofNat 4) (C (absorb (Fp.ofNat 4) (0, 0) (m₀, m₁))) (m₂, m₃))

/-- A batch of two and a batch of four never share a commitment without a
collision: their last inputs carry different counts. -/
theorem batch_domain_separation {C : Compression} {l₀ l₁ m₀ m₁ m₂ m₃ : Leaf} {d : Digest}
    (h : aggregatePublicHash C [l₀, l₁] = some d)
    (k : aggregatePublicHash C [m₀, m₁, m₂, m₃] = some d) :
    IsCollision C (separatingInputs C l₀ l₁ m₀ m₁ m₂ m₃) ∧
      extractBatchCollision C [l₀, l₁] [m₀, m₁, m₂, m₃] =
        some (separatingInputs C l₀ l₁ m₀ m₁ m₂ m₃) := by
  have differ : ¬∀ i, (separatingInputs C l₀ l₁ m₀ m₁ m₂ m₃).1 i =
      (separatingInputs C l₀ l₁ m₀ m₁ m₂ m₃).2 i :=
    fun e => absurd (absorb_injective e).1 (by decide)
  obtain ⟨_, _, e, hd⟩ := public_hash_some h
  obtain ⟨_, _, e', kd⟩ := public_hash_some k
  cases e
  cases e'
  exact ⟨⟨fun e => differ fun i => congrFun e i, hd.symm.trans kd⟩, ite_eq_right differ⟩

end Rvm
