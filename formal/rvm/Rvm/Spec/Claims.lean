import Rvm.Spec.Types
import Rvm.Spec.Inputs
import Rvm.Commitment
import Rvm.Circuit
import Rvm.Restart
import Rvm.Digits
import Rvm.Soundness
import Rvm.Production

/-! What this package proves about the two aggregates.

Every field below is a complete statement: its hypotheses are all written out, and
it is proved in `Rvm.SecurityClaimsConstructive` or `Rvm.SecurityClaims` without
further ones. The file has no proofs. `Rvm.Spec.Inputs` lists the data, and what no
claim covers. `README.md` lists the definitions that a reader has to look up. -/
namespace Rvm.Spec

open Inputs Soundness

/-! ## Claims without `Classical.choice` -/

structure ConstructiveClaims : Prop where
  /-- `Statement.Admitted` in the claims about circuits is the test of the
  identifier and nothing else. -/
  statement_id_gate : ∀ s : Statement, s.Admitted ↔ StatementIdEligible s.zkvm

  /-- A packed word does not wrap around the modulus. Unpacking recovers every row
  with entries below `2^15`, so different rows have different chunks. Packing
  recovers every chunk. -/
  pack_roundtrip_and_injective :
    (∀ c₀ c₁ c₂ c₃ : Nat, c₀ < 2 ^ 16 → c₁ < 2 ^ 16 → c₂ < 2 ^ 16 → c₃ < 2 ^ 15 →
      c₀ + 2 ^ 16 * c₁ + 2 ^ 32 * c₂ + 2 ^ 48 * c₃ < 2 ^ 63 ∧ 2 ^ 63 < P ∧
      (packWord c₀ c₁ c₂ c₃).val = c₀ + 2 ^ 16 * c₁ + 2 ^ 32 * c₂ + 2 ^ 48 * c₃) ∧
    (∀ c, ValidControl c → unpackControl (packControl c) = c) ∧
    (∀ c d, ValidControl c → ValidControl d → packControl c = packControl d → c = d) ∧
    ∀ w, packControl (unpackControl w) = w

  /-- The constants of the models are those of the Rust crate: the modulus, one
  half, the capacity and batch tags, the fold generator, the aggregate ID and key,
  and the cells of the public words. -/
  model_constants_match_rust :
    Compiled.Constants.modulus = P ∧
    Fp.ofNat Compiled.Constants.half = Digits.HALF ∧
    Fp.ofNat Compiled.Constants.hashTag = HASH_TAG ∧
    Fp.ofNat Compiled.Constants.transcriptTag = TRANSCRIPT_TAG ∧
    Fp.ofNat Compiled.Constants.leafTag = LEAF_TAG ∧
    Fp.ofNat Compiled.Constants.batchTag = AGG_LEAF_V1 ∧
    Fp.ofNat Compiled.Constants.foldGenerator = ROOT16 ∧
    Fp.ofNat Compiled.Constants.aggregateId = AGGREGATE_ID ∧
    Compiled.Constants.aggregateVkey = (List.range 4).map (lane AGGREGATE_VKEY_V1) ∧
    ∀ p ∈ [Compiled.Leaf.program, standalone2, standalone4],
      p.publicCells = (List.range 9).map (Compiled.Constants.publicCell + ·)

  /-- What Lean checks about the exported production chunks: their words and control
  entries are canonical, their positions lie in the blocks of their chips, the named
  cells hold the constants of the commitment, and the digest that was exported with
  the slice equals the exported digest of the key.

  Lean does not hash the chunks. That they are chunks of the program with this
  digest is checked by the Rust test alone, in `slice` of `lean_export.rs`. -/
  production_chunks_canonical :
    (production2.Canonical machine2.layout ∧ production2.program = programHash2 ∧
      production2.Names productionCells2 2) ∧
    (production4.Canonical machine4.layout ∧ production4.program = programHash4 ∧
      production4.Names productionCells4 4)

  /-- For any compression: two batches with one commitment are equal, or
  `extractBatchCollision` returns a collision. For a batch of two and a batch of
  four it returns their last inputs, which are always one. -/
  batch_binding_and_domain_separation : ∀ C : Compression,
    (∀ (ls ms : List Leaf) (d : Digest), ls.length < P → ms.length < P →
      aggregatePublicHash C ls = some d → aggregatePublicHash C ms = some d →
      match extractBatchCollision C ls ms with
      | none => ls = ms
      | some w => IsCollision C w) ∧
    ∀ (l₀ l₁ m₀ m₁ m₂ m₃ : Leaf) (d : Digest), aggregatePublicHash C [l₀, l₁] = some d →
      aggregatePublicHash C [m₀, m₁, m₂, m₃] = some d →
      IsCollision C (separatingInputs C l₀ l₁ m₀ m₁ m₂ m₃) ∧
        extractBatchCollision C [l₀, l₁] [m₀, m₁, m₂, m₃] =
          some (separatingInputs C l₀ l₁ m₀ m₁ m₂ m₃)

  /-- The error of the aggregate layer, from the layout, the stipulated sizes of the
  relation and the imported error of its commitment, is exactly that of
  `soundcalc`. It is at most `2^-131`. Both use the same row bits, rows, cells,
  constraint count, degree and lookup terms (`relation`), and the machines have at
  most `2^16` rows and `2^15` cells. -/
  budget_aggregate_layers_exact :
    (relation machine2.layout = Compiled.Budget.relation2 ∧
      aggregateLayerError machine2.layout ≈ aggregateLayer2 ∧
      aggregateLayerError machine2.layout ≤ Q.pow2 131 ∧
      machine2.layout.usedRows ≤ 2 ^ 16 ∧ cells machine2.layout ≤ 2 ^ 15) ∧
    (relation machine4.layout = Compiled.Budget.relation4 ∧
      aggregateLayerError machine4.layout ≈ aggregateLayer4 ∧
      aggregateLayerError machine4.layout ≤ Q.pow2 131 ∧
      machine4.layout.usedRows ≤ 2 ^ 16 ∧ cells machine4.layout ≤ 2 ^ 15)

  /-- Any two of the 15 profiles, in any order: every wrapper layer below the L1
  verifier has at most `2^-131`, and twice the sum of all errors is at most
  `2^-128`. No two profiles have the same two errors as rational numbers, so these
  are 225 pairs. -/
  budget_k2_all_225_pairs_admitted :
    profiles2.length = 15 ∧
    profiles2.Pairwise (fun a b => ¬(a.first ≈ b.first ∧ a.client ≈ b.client)) ∧
    ∀ p₁ ∈ profiles2, ∀ p₂ ∈ profiles2,
      (∀ e ∈ layers (aggregateLayerError machine2.layout) [strong p₁, strong p₂],
        e ≤ Q.pow2 131) ∧
      2 * total (aggregateLayerError machine2.layout) [strong p₁, strong p₂] ≤ Q.pow2 128

  /-- The largest sum of two rounds to 129.004265 bits. -/
  budget_k2_worst_case :
    let worst := Compiled.Budget.worst2
    worst ∈ profiles2 ∧
    (∀ p₁ ∈ profiles2, ∀ p₂ ∈ profiles2,
      total (aggregateLayerError machine2.layout) [strong p₁, strong p₂] ≤
        total (aggregateLayerError machine2.layout) [strong worst, strong worst]) ∧
    (total (aggregateLayerError machine2.layout) [strong worst, strong worst]).RoundsTo 129 4265

  /-- Any four of the 17 profiles, in any order: 83521 batches, because these
  profiles differ in the same sense. -/
  budget_k4_all_83521_quads_admitted :
    profiles4.length = 17 ∧
    profiles4.Pairwise (fun a b => ¬(a.first ≈ b.first ∧ a.client ≈ b.client)) ∧
    ∀ p₁ ∈ profiles4, ∀ p₂ ∈ profiles4, ∀ p₃ ∈ profiles4, ∀ p₄ ∈ profiles4,
      (∀ e ∈ layers (aggregateLayerError machine4.layout)
        [strong p₁, strong p₂, strong p₃, strong p₄], e ≤ Q.pow2 131) ∧
      2 * total (aggregateLayerError machine4.layout)
        [strong p₁, strong p₂, strong p₃, strong p₄] ≤ Q.pow2 128

  /-- The largest sum of four rounds to 129.004061 bits. -/
  budget_k4_worst_case :
    let worst := Compiled.Budget.worst4
    worst ∈ profiles4 ∧
    (∀ p₁ ∈ profiles4, ∀ p₂ ∈ profiles4, ∀ p₃ ∈ profiles4, ∀ p₄ ∈ profiles4,
      total (aggregateLayerError machine4.layout) [strong p₁, strong p₂, strong p₃, strong p₄] ≤
        total (aggregateLayerError machine4.layout)
          [strong worst, strong worst, strong worst, strong worst]) ∧
    (total (aggregateLayerError machine4.layout)
      [strong worst, strong worst, strong worst, strong worst]).RoundsTo 129 4061

  /-- Batches above the limit, so the restrictions on children are needed.
  - `single_chain_bridge`: a `BRIDGE_N22` bridge (`single`) below one child of the
    worst batch, below both of any two from `refusedWeak4`, or below all of any
    four admitted ones.
  - `weak_first_proofs`: any four from `refusedWeak4`, the profiles that are
    admitted for two and need more work for four.
  - `leanpcs_end_to_end`: any four leanPCS children with their clients, and one next
    to three of the worst.
  - `leanpcs_client`: any four with such clients, whatever their first proofs are. -/
  budget_refusals_k2_and_k4 :
    let two := total (aggregateLayerError machine2.layout)
    let four := total (aggregateLayerError machine4.layout)
    let refused := fun error : Q => Q.pow2 128 < 2 * error
    let weak := Compiled.Budget.refusedWeak4
    let clients := Compiled.Budget.leanpcsClient ++ Compiled.Budget.leanpcsClientMoreWork
    let worst2 := Compiled.Budget.worst2
    let worst4 := Compiled.Budget.worst4
    (refused (two [single worst2, strong worst2]) ∧
      (∀ p₁ ∈ weak, ∀ p₂ ∈ weak, refused (two [single p₁, single p₂])) ∧
      (∀ p₁ ∈ profiles4, ∀ p₂ ∈ profiles4, ∀ p₃ ∈ profiles4, ∀ p₄ ∈ profiles4,
        refused (four [single p₁, single p₂, single p₃, single p₄])) ∧
      refused (four [single worst4, strong worst4, strong worst4, strong worst4])) ∧
    (∀ p₁ ∈ weak, ∀ p₂ ∈ weak, ∀ p₃ ∈ weak, ∀ p₄ ∈ weak,
      refused (four [strong p₁, strong p₂, strong p₃, strong p₄])) ∧
    ((∀ p₁ ∈ clients, ∀ p₂ ∈ clients, ∀ p₃ ∈ clients, ∀ p₄ ∈ clients,
        refused (four [strong p₁, strong p₂, strong p₃, strong p₄])) ∧
      ∀ p ∈ Compiled.Budget.leanpcsClientMoreWork,
        refused (four [strong p, strong worst4, strong worst4, strong worst4])) ∧
    ∀ ps : List BudgetProfile, ps.length = 4 →
      (∀ p ∈ ps, ∃ q ∈ Compiled.Budget.leanpcsClientMoreWork, q.client = p.client) →
      refused (four (ps.map strong))

  /-- Where the limit alone does not refuse a `BRIDGE_N22` bridge. `profiles2` is the
  union of `admittedBoth`, three profiles, and `refusedWeak4`. Any two from
  `admittedBoth` fit with such a bridge below both. A policy that refuses the bridge
  for them is stricter than the limit. -/
  budget_k2_single_chain_bridge_fits :
    (∀ p, p ∈ profiles2 ↔
      p ∈ Compiled.Budget.admittedBoth ∨ p ∈ Compiled.Budget.refusedWeak4) ∧
    ∀ p₁ ∈ Compiled.Budget.admittedBoth, ∀ p₂ ∈ Compiled.Budget.admittedBoth,
      2 * total (aggregateLayerError machine2.layout) [single p₁, single p₂] ≤ Q.pow2 128

  /-- At the one exported sample, the models take the values of the Rust
  constraints: all 47 digit equations, the capacity equation, `hash_end` and all 24
  selectors of both keys, which are 48 values. -/
  rust_lean_drift_sample_matches :
    (Compiled.Drift.digits.length = 47 ∧ ∀ i < 47,
      Digits.equation (elements Compiled.Drift.main) i = elements Compiled.Drift.digits i) ∧
    (∀ value ∈ [Compiled.Drift.Two.capacity, Compiled.Drift.Four.capacity],
      capacity (elements Compiled.Drift.selectors) driftRow (element Compiled.Drift.alpha) =
        element value) ∧
    (hashEnd machine2.layout machine2.restarts (elements Compiled.Drift.selectors) =
        element Compiled.Drift.Two.hashEnd ∧
      hashEnd machine4.layout machine4.restarts (elements Compiled.Drift.selectors) =
        element Compiled.Drift.Four.hashEnd) ∧
    ∀ i < 24,
      markedAtPoint machine2.layout machine2.restarts (elements Compiled.Drift.point) i =
        elements Compiled.Drift.Two.selectors i ∧
      markedAtPoint machine4.layout machine4.restarts (elements Compiled.Drift.point) i =
        elements Compiled.Drift.Four.selectors i

/-! ## Outcomes of a commitment circuit

`R C F words a` says that the assignment `a` satisfies all rows of a program or
slice for the nine public words, with `C` as the compression and `F` as the fold. -/

abbrev Rel := Compression → Folding → (Nat → Fp) → Assignment → Prop

/-- Every satisfying assignment has eligible children in the cells `ports`, whose
leaves are computed correctly, and the public words are `4`, `AGGREGATE_VKEY_V1` and
`aggregate_public_hash` of the leaves in this order. -/
def CommitSound (R : Rel) (ports : List LeafPorts) : Prop :=
  ∀ C F words a, R C F words a → CommitSpec C a words ports

/-- For any eligible statements, one for each child, some assignment satisfies all
rows, has exactly these statements in the cells `ports`, and has their public words. -/
def CommitComplete (R : Rel) (ports : List LeafPorts) : Prop :=
  ∀ C F (ss : List Statement), ss.length = ports.length →
    (∀ s ∈ ss, StatementIdEligible s.zkvm) →
    ∃ d a, aggregatePublicHash C (ss.map (·.leaf C)) = some d ∧
      R C F (statementWords d) a ∧ ports.map (·.statement a) = ss

/-- Assignments to two programs with the same public words give a collision. -/
def CommitsSeparated (R : Rel) (ports : List LeafPorts) (R' : Rel) (ports' : List LeafPorts) :
    Prop :=
  ∀ C F words a b, R C F words a → R' C F words b →
    ∃ w, extractBatchCollision C (ports.map fun p => (p.statement a).leaf C)
      (ports'.map fun p => (p.statement b).leaf C) = some w ∧ IsCollision C w

/-! ## Claims whose proofs use `Classical.choice`

The certificates of the ring solver `grobner` depend on it. -/

structure AlgebraicClaims : Prop where
  /-- `P` is prime, `u³ - u - 1` has no root in `Fp`, and `Fp` and `Ef` have
  inverses. A packed cell determines its lanes, and the digit constraint has the
  roots 0, 1, 2 and 3. -/
  goldilocks_and_cubic_field_sound :
    IsPrime P ∧ (∀ x : Fp, x ≠ 0 → x * x.inv = 1) ∧
    Ef.U * Ef.U * Ef.U = Ef.U + 1 ∧ (∀ r : Fp, r * r * r ≠ r + 1) ∧
    (∀ x : Ef, x ≠ 0 → x * x.inv = 1) ∧ (∀ x y : Ef, x * y = 0 ↔ x = 0 ∨ y = 0) ∧
    (∀ a b c a' b' c' : Fp, Ef.ofBase a + Ef.U * Ef.ofBase b + Ef.U2 * Ef.ofBase c =
      Ef.ofBase a' + Ef.U * Ef.ofBase b' + Ef.U2 * Ef.ofBase c' ↔ a = a' ∧ b = b' ∧ c = c') ∧
    ∀ d : Ef, d * (d - 3) * (d * (d - 3) + 2) = 0 ↔ d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3

  /-- A row that satisfies the 47 equations has 32 base-four digits of the canonical
  value of its first cell, which is not `-1`. The high 16 digits are not all three,
  which excludes the second representation. With the flags of width `w` the output is
  the low `w` digits. The gadgets built from such rows mean the stated ranges. -/
  digits_and_base_element_sound :
    (∀ m, Digits.Satisfied m →
      (∀ i < 32, Digits.digit m i < 4 ∧ m (Digits.DIGITS + i) = (Digits.digit m i : Nat)) ∧
      Digits.value (Digits.digit m) 16 16 < 2 ^ 32 - 1 ∧
      Digits.raw m < P - 1 ∧ m 0 = (Digits.raw m : Nat) ∧ (m 0).c0.val = Digits.raw m ∧
      (∀ w, 8 ≤ w → w ≤ 14 → Digits.Selects m w → m 3 = (Digits.raw m % 4 ^ w : Nat)) ∧
      m 4 = 0 ∧ m 5 = 0) ∧
    (∀ x, Digits.Short x → x.isBase ∧ x.c0.val < 2 ^ 16) ∧
    (∀ x w, 8 ≤ w → w ≤ 14 → Digits.Work x w →
      x.c0.val < P - 1 ∧ 4 ^ w ∣ x.c0.val ∧ x.c0.val % 2 ^ (2 * w) = 0) ∧
    (∀ x, Digits.BaseElement x ↔ x.isBase) ∧
    ∀ x out w, w < 8 → Digits.Narrow x out w →
      x.c0.val < P - 1 ∧ out = (x.c0.val % 2 ^ (2 * w) : Nat)

  /-- For every valid layout and list of restarts:
  - the selectors of the verifier are the row selectors at a row, and their
    multilinear extension at any point,
  - `hash_end` is one at the end of the program hash and zero at every other row, and
    each scale `3 block` that it inverts is not zero,
  - at block zero and at each restart, the row has the selectors of a start, and the
    capacity equation is the difference between the next capacity and an empty
    transcript, batched by `alpha`. It holds at every `alpha` exactly if they agree,
  - at every other transcript block, the same with the capacity of the row before.
  A verifier checks one random `alpha`. That error is not part of this claim. The
  last claim is about the identifier and tag, not about the whole description that
  the transcript absorbs. -/
  restarts_and_capacity_sound :
    (∀ (l : Layout) (restarts : List Nat), l.Valid → RestartsValid l restarts →
      (∀ row < 2 ^ l.rowLog, ∀ i < 24,
        markedAtPoint l restarts (bits row) i = markedAtRow l restarts row i) ∧
      (∀ r, ∀ i < 24, markedAtPoint l restarts r i =
        mle r l.rowLog fun row => markedAtRow l restarts row i) ∧
      (∀ block ∈ restarts, Fp.ofNat (3 * block) ≠ 0 ∧
        Fp.ofNat (3 * block) * (Fp.ofNat (3 * block)).inv = 1) ∧
      (∀ row < 2 ^ l.rowLog,
        hashEnd l restarts (markedAtRow l restarts row) = if row = turn l 0 then 1 else 0) ∧
      (∀ block ∈ 0 :: restarts, ∀ row : ThirdRow,
        let s := markedAtRow l restarts (turn l block)
        (s Sel.HASH_LAST = 1 ∧ s Sel.TRANSCRIPT = 1 ∧ s Sel.HASH = 0 ∧ s Sel.HASH_FIRST = 0 ∧
          s Sel.TO_CHAIN = 0) ∧
        (∀ alpha, capacity s row alpha =
          batch4 alpha (fun i => row.next (12 + i)) - batch4 alpha emptyCapacity) ∧
        ((∀ alpha, capacity s row alpha = 0) ↔
          row.next 12 = Ef.ofBase TRANSCRIPT_TAG ∧ row.next 13 = 0 ∧ row.next 14 = 0 ∧
            row.next 15 = 0)) ∧
      ∀ block, 0 < block → block < l.transcript → block ∉ restarts → ∀ row : ThirdRow,
        let s := markedAtRow l restarts (turn l block)
        (s Sel.HASH_LAST = 0 ∧ s Sel.TRANSCRIPT = 1 ∧ s Sel.HASH = 0 ∧ s Sel.HASH_FIRST = 0 ∧
          s Sel.TO_CHAIN = 0) ∧
        (∀ alpha, capacity s row alpha =
          batch4 alpha (fun i => row.next (12 + i)) - batch4 alpha (fun i => row.out (12 + i))) ∧
        ((∀ alpha, capacity s row alpha = 0) ↔
          row.next 12 = row.out 12 ∧ row.next 13 = row.out 13 ∧ row.next 14 = row.out 14 ∧
            row.next 15 = row.out 15)) ∧
    ∀ m n : Machine, m.Valid → n.Valid → m.serialized = n.serialized → m = n

  /-- The layouts and restarts of both keys satisfy the claims above and the size
  limits, the digests are canonical, and the identifiers and tags are the exported
  bytes. This is about the metadata of a key and not about its program. -/
  compiled_machines_metadata_valid :
    (machine2.Valid ∧ MachineSound machine2.layout machine2.restarts) ∧
    (machine4.Valid ∧ MachineSound machine4.layout machine4.restarts) ∧
    (∀ w ∈ programHash2 ++ Compiled.Two.shrinkProgram ++ programHash4 ++
      Compiled.Four.shrinkProgram, w < P) ∧
    (Machine.two machine2).serialized = (Compiled.Two.id, Compiled.Two.tag) ∧
    (Machine.four machine4).serialized = (Compiled.Four.id, Compiled.Four.tag)

  /-- The commitments inside the two production programs, on all lanes of the
  exported chunks. The assignment of completeness sets the other cells of the child
  verifiers to zero, so it does not show that a verifier accepts. Every fold is a
  compression, so no fold row holds for want of its preconditions. -/
  production_k2_k4_commit_sound_complete_and_separated :
    (productionPorts2.length = 2 ∧ CommitSound production2.Satisfies productionPorts2 ∧
      CommitComplete production2.Satisfies productionPorts2) ∧
    (productionPorts4.length = 4 ∧ CommitSound production4.Satisfies productionPorts4 ∧
      CommitComplete production4.Satisfies productionPorts4) ∧
    CommitsSeparated production2.Satisfies productionPorts2 production4.Satisfies
      productionPorts4 ∧
    ∀ s ∈ [production2, production4], ∀ C F words a, s.Satisfies C F words a →
      ∀ r ∈ s.foldRows, ∃ f, r = some f ∧ f.Compresses a

  /-- The same for the commitments compiled alone. -/
  standalone_k2_k4_commit_sound_complete_and_separated :
    (standalonePorts2.length = 2 ∧ CommitSound standalone2.Satisfies standalonePorts2 ∧
      CommitComplete standalone2.Satisfies standalonePorts2) ∧
    (standalonePorts4.length = 4 ∧ CommitSound standalone4.Satisfies standalonePorts4 ∧
      CommitComplete standalone4.Satisfies standalonePorts4) ∧
    CommitsSeparated standalone2.Satisfies standalonePorts2 standalone4.Satisfies
      standalonePorts4 ∧
    ∀ p ∈ [standalone2, standalone4], ∀ C F words a, p.Satisfies C F words a →
      ∀ f ∈ p.folds, f.Compresses a

end Rvm.Spec
