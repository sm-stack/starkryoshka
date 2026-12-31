import Rvm.Spec.Types
import Rvm.Spec.Inputs
import Rvm.Commitment
import Rvm.Circuit
import Rvm.Restart
import Rvm.Digits
import Rvm.Soundness
import Rvm.Production
import Rvm.Batch
import Rvm.Chips
import Rvm.Poseidon2
import Rvm.Memory
import Rvm.Trace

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
  and the cells of the public words in both commitment slices. -/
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
    ∀ cells ∈ [aggregate2CommitSlice.publicCells, aggregate4CommitSlice.publicCells],
      cells = (List.range 9).map (Compiled.Constants.publicCell + ·)

  /-- What Lean checks about the commitment slices of `Aggregate::KEY` and
  `Aggregate4::KEY`: their words and control entries are canonical, their positions
  lie in the blocks of their chips, the named cells hold the constants of the
  commitment, and the digest that was exported with the slice equals the exported
  digest of the key.

  Lean does not hash the chunks. That they are chunks of the program with this
  digest is checked by the Rust test alone, in `slice` of `lean_export.rs`. -/
  aggregate_commit_slices_canonical :
    (aggregate2CommitSlice.Canonical machine2.layout ∧
      aggregate2CommitSlice.program = programHash2 ∧
      aggregate2CommitSlice.Names aggregate2CommitCells 2) ∧
    (aggregate4CommitSlice.Canonical machine4.layout ∧
      aggregate4CommitSlice.program = programHash4 ∧
      aggregate4CommitSlice.Names aggregate4CommitCells 4)

  /-- Both slices name exactly the fixed cells `0`, `1`, `u` and `u²` and the nine public
  cells that the constraints of every machine pin. So this part of a slice is no hypothesis
  about a trace. -/
  aggregate_commit_slices_pin_cells :
    aggregate2CommitSlice.PinsFixedPublic ∧ aggregate4CommitSlice.PinsFixedPublic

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

  /-- At the same sample, each equation of every other chip: a gate, a dot, a seventh
  power, an equality, the fixed and the constant cells, both rows of both folds, and of
  a third permutation row the digest of a tree node and its flags. -/
  rust_lean_chips_match :
    (∀ i < 4, Chips.gate (elements Compiled.Drift.main) i = elements Compiled.Drift.gate i) ∧
    (∀ i < 2, Chips.dot (elements Compiled.Drift.main) i = elements Compiled.Drift.dot i) ∧
    (∀ i < 8, Chips.sbox (elements Compiled.Drift.main) i = elements Compiled.Drift.sbox i) ∧
    (∀ i < 8, Chips.equality (elements Compiled.Drift.main) i =
      elements Compiled.Drift.equality i) ∧
    (∀ i < 4, Chips.fixed (elements Compiled.Drift.main) i = elements Compiled.Drift.fixed i) ∧
    (∀ i < 16, Chips.constant (elements Compiled.Drift.main) i =
      elements Compiled.Drift.constant i) ∧
    (∀ i < 11, Chips.folds driftSelectors (elements Compiled.Drift.main)
      (elements Compiled.Drift.next) i = elements Compiled.Drift.folds i) ∧
    (∀ i < 4, Chips.placed (elements Compiled.Drift.main) (elements Compiled.Drift.next) i =
      elements Compiled.Drift.placed i) ∧
    ∀ i < 12, Chips.flags driftSelectors (elements Compiled.Drift.main) i =
      elements Compiled.Drift.flags i

  /-- The batched constraints of the three permutation rows, and all sixteen lanes of one
  permutation of base elements. -/
  rust_lean_poseidon2_matches :
    (Poseidon2.first (element Compiled.Drift.alpha) (elements Compiled.Drift.main)
        (elements Compiled.Drift.next) = elements Compiled.Drift.permutationRows 0 ∧
      Poseidon2.second (element Compiled.Drift.alpha) (elements Compiled.Drift.main)
        (elements Compiled.Drift.next) = elements Compiled.Drift.permutationRows 1 ∧
      Poseidon2.third (element Compiled.Drift.alpha) (elements Compiled.Drift.main) =
        elements Compiled.Drift.permutationRows 2) ∧
    (List.range 16).map (Poseidon2.get (Poseidon2.permute driftState)) =
      Compiled.Drift.permuted.map fun x => Ef.ofBase (Fp.ofNat x)

  /-- The lookup argument of both keys with every selector on: the public sum, the
  numerator and denominator of all 24 terms, and the equations of the twelve pairs, of the
  running sum and of its start. -/
  rust_lean_lookups_match :
    Bus.publicSum (element Compiled.Drift.Bus.beta) (element Compiled.Drift.Bus.gamma)
      (elements Compiled.Drift.Bus.words) = element Compiled.Drift.Bus.publicSum ∧
    (∀ k < Bus.TERMS, (driftTerm machine2.layout k).num = elements Compiled.Drift.Bus.Two.nums k ∧
      (driftTerm machine2.layout k).den (element Compiled.Drift.Bus.beta)
        (element Compiled.Drift.Bus.gamma) = elements Compiled.Drift.Bus.Two.dens k) ∧
    (∀ k < Bus.TERMS, (driftTerm machine4.layout k).num = elements Compiled.Drift.Bus.Four.nums k ∧
      (driftTerm machine4.layout k).den (element Compiled.Drift.Bus.beta)
        (element Compiled.Drift.Bus.gamma) = elements Compiled.Drift.Bus.Four.dens k) ∧
    ∀ i < Bus.LOOKUPS,
      driftLookup (elements Compiled.Drift.Bus.Two.nums) (elements Compiled.Drift.Bus.Two.dens) i =
        elements Compiled.Drift.Bus.Two.lookups i ∧
      driftLookup (elements Compiled.Drift.Bus.Four.nums) (elements Compiled.Drift.Bus.Four.dens) i =
        elements Compiled.Drift.Bus.Four.lookups i

  /-- The whole constraint of a row, which adds all chips and the lookups with powers of
  one `alpha`, for both keys. `driftConstraint` is `Bus.rowConstraint` at the sample. So is
  `Trace.constraint` at a row of a trace, and `row_constraint_batches_82_equations` says
  what this function is. -/
  rust_lean_constraint_matches :
    driftConstraint machine2.layout machine2.restarts (elements Compiled.Drift.Bus.Two.lookups) =
      element Compiled.Drift.Bus.Two.constraint ∧
    driftConstraint machine4.layout machine4.restarts (elements Compiled.Drift.Bus.Four.lookups) =
      element Compiled.Drift.Bus.Four.constraint

/-! ## Outcomes of a commitment circuit

`R C F words a` says that the assignment `a` satisfies all rows of a slice for
the nine public words, with `C` as the compression and `F` as the fold. -/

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

/-- Assignments to two slices with the same public words give a collision. -/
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

  /-- The commitments inside the programs of `Aggregate::KEY` and `Aggregate4::KEY`, on
  all lanes of the exported chunks. The assignment of completeness sets the other cells
  of the child verifiers to zero, so it does not show that a verifier accepts. Every
  fold is a compression, so no fold row holds for want of its preconditions. -/
  aggregate_k2_k4_commit_sound_complete_and_separated :
    (aggregate2ChildPorts.length = 2 ∧
      CommitSound aggregate2CommitSlice.Satisfies aggregate2ChildPorts ∧
      CommitComplete aggregate2CommitSlice.Satisfies aggregate2ChildPorts) ∧
    (aggregate4ChildPorts.length = 4 ∧
      CommitSound aggregate4CommitSlice.Satisfies aggregate4ChildPorts ∧
      CommitComplete aggregate4CommitSlice.Satisfies aggregate4ChildPorts) ∧
    CommitsSeparated aggregate2CommitSlice.Satisfies aggregate2ChildPorts
      aggregate4CommitSlice.Satisfies aggregate4ChildPorts ∧
    ∀ s ∈ [aggregate2CommitSlice, aggregate4CommitSlice], ∀ C F words a, s.Satisfies C F words a →
      ∀ r ∈ s.foldRows, ∃ f, r = some f ∧ f.Compresses a

  /-- What a row of each chip enforces. A chip batches its equations with powers of
  `alpha`. If the batch vanishes at as many distinct `alpha` as it has equations, the
  row has the meaning on the right, and with that meaning the batch vanishes at every
  `alpha`. A verifier checks one random `alpha`, and that error is not part of a claim.
  - Gate and dot rows, whose ports have the values of the cells `c k` (`Reads`), are
    exactly the `Holds` that `ProductionSlice.Satisfies` asks for.
  - A seventh power row also has the cubes of its inputs in the ports 12 to 15.
  - A row of constants has base elements in its columns, as every row has. -/
  chips_iff_contracts : ∀ points : List Ef, points.Nodup →
    (∀ (a : Assignment) (m : Nat → Ef) (c : Nat → Nat), Chips.Reads a m c →
      (4 ≤ points.length → ((∀ alpha ∈ points, batch alpha 4 (Chips.gate m) = 0) ↔
        ∀ i < 4, (Chips.gateLane c i).Holds a)) ∧
      (2 ≤ points.length → ((∀ alpha ∈ points, batch alpha 2 (Chips.dot m) = 0) ↔
        ∀ i < 2, (Chips.dotLane c i).Holds a))) ∧
    (∀ m : Nat → Ef,
      (8 ≤ points.length → ((∀ alpha ∈ points, batch alpha 8 (Chips.sbox m) = 0) ↔
        ∀ i < 4, port m (12 + i) = (port m i + port m (4 + i)) ^ 3 ∧
          port m (8 + i) = (port m i + port m (4 + i)) ^ 7)) ∧
      (4 ≤ points.length → ((∀ alpha ∈ points, batch alpha 4 (Chips.fixed m) = 0) ↔
        port m 0 = 0 ∧ port m 1 = 1 ∧ port m 2 = Ef.U ∧ port m 3 = Ef.U2)) ∧
      (47 ≤ points.length → ((∀ alpha ∈ points, batch alpha 47 (Digits.equation m) = 0) ↔
        Digits.Satisfied m))) ∧
    ∀ f : Nat → Fp, 16 ≤ points.length →
      ((∀ alpha ∈ points, batch alpha 16 (Chips.constant fun i => Ef.ofBase (f i)) = 0) ↔
        ∀ k < 16, (port (fun i => Ef.ofBase (f i)) k).isBase)

  /-- The function that `Drift` compares with Rust and that `Trace.constraint` applies to
  the rows of a trace is one batch of 82 equations: the 68 of the chips, and then the 14
  lookup equations. -/
  row_constraint_batches_82_equations :
    ∀ (s m next program : Nat → Ef) (hashEnd : Ef) (lookups : Nat → Ef) (alpha : Ef),
      Bus.rowConstraint s m next program hashEnd lookups alpha = batch alpha 82 fun i =>
        if i < 68 then Chips.equation s m next program hashEnd i else lookups (i - 68)

  /-- The two rows of an extension fold in the mode of a compression, with zero coins, on
  the cells of a fold row `f`. Its value is the mean of the sixteen leaf cells and its
  point is `7^16`, so the arbitrary fold of `FoldRow.Holds` is `compressionFolding`. That
  the Merkle chain of the leaf ends in the point `7` is a hypothesis, and nothing here
  says that the digest cells have the compression of the leaf. `accepted_trace_sound`
  derives all other hypotheses from an accepted trace. -/
  compression_fold_rows_sound :
    ∀ (s s' m m' next : Nat → Ef) (a : Assignment) (f : FoldRow),
      (s Sel.EXT = 1 ∧ s Sel.BASE = 0 ∧ s (Sel.BASE + 1) = 0 ∧ s (Sel.EXT + 1) = 0) →
      (s' (Sel.EXT + 1) = 1 ∧ s' Sel.BASE = 0 ∧ s' (Sel.BASE + 1) = 0 ∧ s' Sel.EXT = 0) →
      (∀ i < Chips.COUNT, Chips.folds s m m' i = 0) →
      (∀ i < Chips.COUNT, Chips.folds s' m' next i = 0) →
      (∀ k < 16, port m k = a (f.leaf + k)) → (∀ i < 4, port m' (1 + i) = a (f.coins + i)) →
      port m' 5 = a f.value → port m' 13 = a (f.value + 1) → m' 19 = 7 → f.Compresses a →
      a f.value = (Chips.compressionFolding fun i => a (f.leaf + i)).1 ∧
        a (f.value + 1) = (Chips.compressionFolding fun i => a (f.leaf + i)).2

  /-- Three permutation rows whose constraints vanish at 68 distinct `alpha`.
  - They vanish there exactly if the columns are a trace: every full round, every
    seventh power of a partial round and the four repeated lanes are right.
  - Columns 36 to 51 of the third row are then `permute` of columns 0 to 15 of the first.
  - For an input `s`, an output and four lanes, such rows exist exactly if the output is
    `permute s` and the lanes are the first four of `s`. The other columns are
    witnesses, so for given rows the output alone is not enough. -/
  poseidon2_three_rows_iff : ∀ points : List Ef, points.Nodup → 68 ≤ points.length →
    (∀ m₀ m₁ m₂ : Nat → Ef,
      ((∀ alpha ∈ points, Poseidon2.first alpha m₀ m₁ = 0 ∧ Poseidon2.second alpha m₁ m₂ = 0 ∧
        Poseidon2.third alpha m₂ = 0) ↔ Poseidon2.IsTrace m₀ m₁ m₂) ∧
      (Poseidon2.IsTrace m₀ m₁ m₂ →
        Poseidon2.columns m₂ 36 = Poseidon2.permute (Poseidon2.columns m₀ 0))) ∧
    ∀ (s out : Poseidon2.State) (lanes : Nat → Ef),
      (∃ m₀ m₁ m₂ : Nat → Ef, Poseidon2.columns m₀ 0 = s ∧ Poseidon2.columns m₂ 36 = out ∧
        (∀ i < 4, m₂ (16 + i) = lanes i) ∧
        ∀ alpha ∈ points, Poseidon2.first alpha m₀ m₁ = 0 ∧ Poseidon2.second alpha m₁ m₂ = 0 ∧
          Poseidon2.third alpha m₂ = 0) ↔
      out = Poseidon2.permute s ∧ ∀ i < 4, lanes i = Poseidon2.get s i

  /-- The lookup argument makes the memory a function of the cell. For any valid layout,
  restarts and trace `T`:
  - Two distinct tuples (`¬Bus.Same`) have one fingerprint for at most seven values of
    `beta`.
  - `Accepted` follows from the batched constraints if they vanish in every row at 82
    values of `alpha`, for each of `9 + 24 rows` values of `gamma`. The pair and sum columns
    `x` and `sum` may depend on `gamma`. No `gamma` is a pole, and `beta` separates the
    tuples of the trace. These are hypotheses, and their probability is no claim.
  - In an accepted trace, every term with multiplicity one and the tag of memory names
    a cell of the memory rows and has the value of `T.memory` there. No other place
    holds this cell.
  - The first cells are `0`, `1`, `u` and `u²`, the next nine are the public words, and
    all cells of the constants are base elements. -/
  logup_memory_coherent :
    (∀ t u : Nat → Ef, ¬Bus.Same t u → ∀ betas : List Ef, betas.Nodup →
      (∀ beta ∈ betas, Bus.fingerprint beta t = Bus.fingerprint beta u) → betas.length ≤ 7) ∧
    ∀ (l : Layout) (restarts : List Nat), l.Valid → RestartsValid l restarts →
      (∀ row row' k k', l.memoryStart ≤ row → l.memoryStart ≤ row' → row < l.rows →
        row' < l.rows → k < 16 → k' < 16 →
        Bus.cellAddress l row k = Bus.cellAddress l row' k' → row = row' ∧ k = k') ∧
      ∀ (T : Trace) (program words : Nat → Fp),
        (∀ (beta : Ef) (gammas : List Ef), gammas.Nodup →
          9 + l.rows * Bus.TERMS ≤ gammas.length →
          (∀ gamma ∈ gammas, ∀ t ∈ T.terms l restarts words, t.den beta gamma ≠ 0) →
          Bus.Separates beta (T.terms l restarts words) →
          (∀ gamma ∈ gammas, ∃ x sum, ∃ alphas : List Ef, alphas.Nodup ∧ 82 ≤ alphas.length ∧
            ∀ alpha ∈ alphas, ∀ r < l.rows,
              Trace.constraint l restarts T program words beta gamma x sum alpha r = 0) →
          T.Accepted l restarts program words) ∧
        (T.Accepted l restarts program words →
          (∀ t ∈ T.terms l restarts words, t.num = 1 → t.entry 0 = 1 →
            ∃ c < 16 * l.memory, t.entry 1 = (c : Ef) ∧
              t.entry 2 + Ef.U * t.entry 3 + Ef.U2 * t.entry 4 = T.memory l c) ∧
          (T.memory l 0 = 0 ∧ T.memory l 1 = 1 ∧ T.memory l 2 = Ef.U ∧ T.memory l 3 = Ef.U2) ∧
          (∀ i < 9, T.memory l (Bus.PUBLIC_CELL + i) = Ef.ofBase (words i)) ∧
          ∀ i < 16 * l.constants, (T.memory l (16 + i)).isBase)

  /-- The rows of an accepted trace, on its memory. `T.absorbed i` is chunk `i` that the
  permutations of the program hash absorb.
  - Rows of gates, dots and digits satisfy the instructions of their chunk.
  - Rows `3 p` to `3 p + 2` prove permutation `p`.
  - The claimed program digest is the sponge hash of the absorbed chunks. Two programs
    with one digest are a collision of this hash, which no claim excludes.
  - The two rows of an extension fold satisfy the fold row in their chunks, with
    `compressionFolding` for the fold, if `ChainEnds` holds for the second row `r + 1`. That
    is: if the fold is a compression, column 19 of this row is `7`, columns 24 to 26 are the
    first cell of the digest `C` of the first eight leaf cells, and column 27 is the lane
    after it. The Merkle chain of the leaf delivers these five columns on the bus. The leaf,
    coins, value, point, index, generator and digest cells are read from the memory, and
    the value and the point follow from the equations.
  - The trace satisfies a slice whose chunks it absorbs, if `ChainsEnd`, which is
    `ChainEnds` for each fold of the slice. `Canonical` and `PinsFixedPublic` are facts
    about the slice alone. -/
  accepted_trace_sound :
    ∀ (l : Layout) (restarts : List Nat) (T : Trace) (program words : Nat → Fp),
      T.Accepted l restarts program words →
      (∀ r, l.gatesStart ≤ r → r < l.memoryStart →
        ∀ g ∈ decodeGateRow (T.absorbed (r - l.programStart)), g.Holds (T.memory l)) ∧
      (∀ r, l.dotsStart ≤ r → r < l.sboxesStart →
        ∀ g ∈ decodeDotRow (T.absorbed (r - l.programStart)), g.Holds (T.memory l)) ∧
      (∀ r, l.digitsStart ≤ r → r < l.equalityStart → ∀ d,
        decodeDigitRow (T.absorbed (r - l.programStart)) = some d → d.Holds (T.memory l)) ∧
      (∀ p < l.permutations,
        Poseidon2.IsTrace (T.row (3 * p)) (T.row (3 * p + 1)) (T.row (3 * p + 2))) ∧
      (∀ i : Fin 4, Ef.ofBase (program i) = Trace.sponge T.absorbed l.hash i) ∧
      ∀ C : Compression,
        (∀ r, r % 2 = 0 → l.extStart ≤ r → r + 1 < l.digitsStart → ∀ f,
          decodeFoldRow (T.absorbed (r - l.programStart))
            (T.absorbed (r + 1 - l.programStart)) = some f →
          T.ChainEnds l C (r + 1) f → f.Holds C Chips.compressionFolding (T.memory l)) ∧
        ∀ s : ProductionSlice, s.Canonical l → s.PinsFixedPublic → T.Absorbs s →
          T.ChainsEnd l C s → s.Satisfies C Chips.compressionFolding words (T.memory l)

  /-- An accepted trace of either key, with the program digest of the key as the claimed
  digest. This digest is the sponge hash of the chunks that the trace absorbs. The trace
  commits to the statements in the cells of its children under two hypotheses.
  - `Absorbs`: the program hash absorbs the exported constants, folds, digits, dots and
    gates at their positions. The program of the key has these chunks and the same digest,
    which the Rust test checks. So a trace that absorbs other chunks than this program
    gives a collision of the sponge. Its collision resistance is what connects the digest
    to `Absorbs`, and it is assumed.
  - `ChainsEnd`: the Merkle chain of each exported fold delivers the point `7` and the
    digest `C` of its leaf, as in `accepted_trace_sound`. `C` is any function, so this also
    says which one the chains compute. -/
  accepted_trace_commits : ∀ (C : Compression) (T : Trace) (words : Nat → Fp),
    let key2 := fun i => Fp.ofNat (programHash2.getD i 0)
    let key4 := fun i => Fp.ofNat (programHash4.getD i 0)
    (T.Accepted machine2.layout machine2.restarts key2 words →
      (∀ i : Fin 4, Ef.ofBase (key2 i) = Trace.sponge T.absorbed machine2.layout.hash i) ∧
      (T.Absorbs aggregate2CommitSlice → T.ChainsEnd machine2.layout C aggregate2CommitSlice →
        CommitSpec C (T.memory machine2.layout) words aggregate2ChildPorts)) ∧
    (T.Accepted machine4.layout machine4.restarts key4 words →
      (∀ i : Fin 4, Ef.ofBase (key4 i) = Trace.sponge T.absorbed machine4.layout.hash i) ∧
      (T.Absorbs aggregate4CommitSlice → T.ChainsEnd machine4.layout C aggregate4CommitSlice →
        CommitSpec C (T.memory machine4.layout) words aggregate4ChildPorts))

end Rvm.Spec
