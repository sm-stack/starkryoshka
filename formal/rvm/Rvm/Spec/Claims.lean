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
import Rvm.AirSkip
import Rvm.Chain
import Rvm.Trace
import Rvm.ProgramTrace
import Rvm.Transcript
import Rvm.Frobenius
import Rvm.Schedule
import Rvm.Verifier
import Rvm.Children
import Rvm.Soundcalc.Jbr
import Rvm.Soundcalc.Whir
import Rvm.Soundcalc.RvmLayer
import Rvm.Soundcalc.BinaryWhir
import Rvm.Soundcalc.Profiles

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
  half, the tags of the program hash, the transcript, both kinds of tree leaves, tree
  nodes and batches, the fold generator, the aggregate ID and key, and the cells of the
  public words in both commitment slices. -/
  model_constants_match_rust :
    Compiled.Constants.modulus = P ∧
    Fp.ofNat Compiled.Constants.half = Digits.HALF ∧
    Fp.ofNat Compiled.Constants.hashTag = HASH_TAG ∧
    Fp.ofNat Compiled.Constants.transcriptTag = TRANSCRIPT_TAG ∧
    Fp.ofNat Compiled.Constants.leafTag = LEAF_TAG ∧
    Fp.ofNat Compiled.Constants.leaf16Tag = Bus.LEAF16 ∧
    Fp.ofNat Compiled.Constants.nodeTag = Chips.NODE_TAG ∧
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
  digest of the key. The slice has the second row of every fold of the program, also of
  the child verifiers. These rows agree with the folds of the commitment, and the Merkle
  chains that they name are pairwise disjoint ranges of the chain permutations.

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

  /-- The formulas of `soundcalc` for an opening are rounded outward, for all parameters. They
  have the root `1 / √ρ = √(2^b)` for the rate `ρ = 2^(-b)`, and take `invRoot b` for it. The
  root is an integer for an even `b` and irrational for an odd one. All numbers here are
  rational, so what follows compares squares with `2^b` and never names an irrational root.
  - The square of `invRoot b` is at least `2^b`. It is equal for an even `b`. For an odd one,
    `2^(-96)` less would be too small.
  - The miss probability `1 - γ`, the list size and the errors of a proximity gap grow with the
    number in place of the root, and so does the union over a whole opening. So no rational number
    whose square is at most `2^b` gives a larger union than `invRoot`. This needs no condition on
    the numbers. The difference in `errorLinear` stops at zero, and the next part says that it
    does not get there.
  - In the strict regime, `(1 - ρ) / 2 < γ`, any number from the root on is above `factor m`, the
    radius is positive, and it is below the Johnson radius: `ρ < (1 - γ)^2`.
  - `errorLinear` is at least the formula of the paper, which `errorLinearGamma` restates with `γ`.
  - The square of the list size is at least the exact one, by which a union over the points out of
    the domain multiplies. Without the excluded points, `n / (F - n - D)` is at least `n / F`. So
    a term of `conservative_oods` is at least the term `L^2 (n / 2F)^s` that it replaces, if `L` is
    the exact list size.
  - Exactly `grindingCount w` base elements are divisible by `2^w`. Their share is `2^(-w)` times
    `1 + (2^w - 1) / P`, the factor by which `w` bits of work inflate an error.

  That the formulas bound the error of a protocol is not claimed. -/
  soundcalc_outward_rounding_and_work :
    (∀ b : Nat, ((2 ^ b : Nat) : Q) ≤ Soundcalc.invRoot b ^ 2 ∧
      (b % 2 = 0 → Soundcalc.invRoot b ^ 2 ≈ ((2 ^ b : Nat) : Q)) ∧
      (b % 2 = 1 → (Soundcalc.invRoot b - Q.pow2 96) ^ 2 < ((2 ^ b : Nat) : Q))) ∧
    (∀ (m b n F k : Nat) (r₁ r₂ : Q), r₁ ≤ r₂ →
      Soundcalc.miss m b r₁ ≤ Soundcalc.miss m b r₂ ∧
      Soundcalc.listSize m r₁ ≤ Soundcalc.listSize m r₂ ∧
      Soundcalc.errorLinear m b n F r₁ ≤ Soundcalc.errorLinear m b n F r₂ ∧
      Soundcalc.errorPowers m b n F k r₁ ≤ Soundcalc.errorPowers m b n F k r₂) ∧
    (∀ c : Soundcalc.WhirConfig, 0 < c.rounds →
      (∀ r₁ r₂ : Nat → Q, (∀ i < c.rounds, r₁ i ≤ r₂ i) → c.whirUnionAt r₁ ≤ c.whirUnionAt r₂) ∧
      ∀ r : Nat → Q, (∀ i < c.rounds, r i ^ 2 ≤ ((2 ^ c.logInvRates i : Nat) : Q)) →
        c.whirUnionAt r ≤ c.whirUnion) ∧
    (∀ (m b : Nat) (r : Q), 0 < m → ((2 ^ b : Nat) : Q) ≤ r ^ 2 → Soundcalc.StrictJbr m b r →
      Soundcalc.factor m < r ∧ Soundcalc.miss m b r < 1 ∧
        Soundcalc.rho b < Soundcalc.miss m b r ^ 2) ∧
    (∀ (m b n F : Nat) (r : Q), ((2 ^ b : Nat) : Q) ≤ r ^ 2 →
      Soundcalc.errorLinearGamma m b n F r ≤ Soundcalc.errorLinear m b n F r) ∧
    (∀ m b : Nat, Soundcalc.WhirConfig.exactListSizeSq m b ≤
      Soundcalc.listSize m (Soundcalc.invRoot b) ^ 2) ∧
    (∀ n D F : Nat, n + D < F → Q.over n F ≤ Q.over n (F - n - D)) ∧
    (∀ m b n D F s : Nat, n + D < F → 1 ≤ s →
      Soundcalc.WhirConfig.exactListSizeSq m b * Q.over n (2 * F) ^ s ≤
        Soundcalc.WhirConfig.exactListSizeSq m b * Q.pow2 1 * Q.over n (F - n - D) ^ s) ∧
    ∀ w ≤ 32, (List.range P).countP (fun x => x % 2 ^ w = 0) = Soundcalc.grindingCount w ∧
      Soundcalc.grindingProb w ≈ Q.pow2 w * inflation w

  /-- The errors of every proof of the recursion machine with two tables, from the schedules that
  Rust exports. `rvmSpecs` are these schedules with the multiplicity `m` of their analysis, the
  height `2^rowLog` and two trees.
  - Each passes all checks of `soundcalc` (`RvmLayerSpec.Valid`): the shape of the schedule, the
    strict regime in every round with queries, and at most `2^-128`. The rates of these rounds are
    even powers of 1/2, so `invRoot` is exact and nothing is rounded.
  - The error of each is the fraction in `Budget`, and so is the commitment part of the bridge.
  - The layer of the aggregate follows from the same schedule and the layout of its key. So the
    imported part in `aggregateLayerError` is not an assumption. It is at most `2^-131`.
  - Every other `m` up to 32 gives a larger error for the two schedules of an aggregate.
  - A verifier of a child costs 201 transcript blocks and 1434 permutations for Merkle paths, and
    the exported machines of both aggregates have exactly these numbers for their children.
  - The sizes of the relation are those of the models in `Chips`, `Memory` and `Verifier`. -/
  soundcalc_rvm_layers_derived :
    Soundcalc.rvmSpecs = [⟨aggregateSchedule, 11, 16, 2⟩, ⟨childSchedule, 4, 14, 2⟩,
      ⟨singleBridgeSchedule, 17, 16, 2⟩, ⟨shrinkSchedule, 6, 14, 2⟩] ∧
    (∀ s ∈ Soundcalc.rvmSpecs, s.Valid ∧ ∀ i < s.config.rounds,
      Soundcalc.StrictJbr s.johnsonM (s.config.logInvRates i) (s.config.roots i) ∧
      s.config.roots i ^ 2 ≈ ((2 ^ s.config.logInvRates i : Nat) : Q)) ∧
    (Soundcalc.rvmLayerError ⟨aggregateSchedule, 11, 16, 2⟩ ≈ Compiled.Budget.aggBridgeN22 ∧
      Soundcalc.rvmLayerError ⟨childSchedule, 4, 14, 2⟩ ≈ Compiled.Budget.aggShrinkN20 ∧
      Soundcalc.rvmLayerError ⟨singleBridgeSchedule, 17, 16, 2⟩ ≈
        Compiled.Budget.singleBridgeN22 ∧
      Soundcalc.rvmLayerError ⟨shrinkSchedule, 6, 14, 2⟩ ≈ Compiled.Budget.shrinkN20 ∧
      Soundcalc.rvmPcsError ⟨aggregateSchedule, 11, 16, 2⟩ ≈ Compiled.Budget.aggBridgePcs) ∧
    (let aggregate := Soundcalc.aggregateLayerFromSpec ⟨aggregateSchedule, 11, 16, 2⟩
     aggregate machine2.layout ≈ aggregateLayer2 ∧ aggregate machine2.layout ≤ Q.pow2 131 ∧
     aggregate machine4.layout ≈ aggregateLayer4 ∧ aggregate machine4.layout ≤ Q.pow2 131) ∧
    ((∀ m < 32, m + 1 ≠ 11 → Soundcalc.rvmLayerError ⟨aggregateSchedule, 11, 16, 2⟩ <
        Soundcalc.rvmLayerError ⟨aggregateSchedule, m + 1, 16, 2⟩) ∧
      ∀ m < 32, m + 1 ≠ 4 → Soundcalc.rvmLayerError ⟨childSchedule, 4, 14, 2⟩ <
        Soundcalc.rvmLayerError ⟨childSchedule, m + 1, 14, 2⟩) ∧
    (Soundcalc.transcriptPermutations ⟨childSchedule, 4, 14, 2⟩ = 201 ∧
      Soundcalc.merklePermutations ⟨childSchedule, 4, 14, 2⟩ = 1434 ∧
      (machine2.restarts = [201] ∧ machine2.layout.transcript = 2 * 201 + 1 ∧
        machine2.layout.chain = 2 * 1434 + 2 * (2 + 1)) ∧
      machine4.restarts = [201, 2 * 201, 3 * 201] ∧ machine4.layout.transcript = 4 * 201 + 1 ∧
        machine4.layout.chain = 4 * 1434 + 2 * (4 + 2)) ∧
    constraints = Chips.COUNT + Bus.LOOKUPS ∧ degree = Verifier.DEGREE ∧
      termsPerRow = Bus.TERMS ∧ Soundcalc.RvmLayerSpec.OPENINGS = Verifier.MAIN_OPENINGS ∧
      Soundcalc.RvmLayerSpec.AUX_OPENINGS = Verifier.AUX_OPENINGS

  /-- The openings over `GF(2^192)` of the guest bytecode of leanVM, of leanPCS and of gkr-keccak.
  - Their errors are rounded outward like those above: no rational numbers whose squares are at
    most `2^b` give a larger one. For leanPCS and gkr-keccak every root is exact.
  - Unique decoding in level zero has a miss probability `(1 + ρ) / 2` with the radius
    `(1 - ρ) / 2`. The strict regime is where a query misses less often than that.
  - All levels of the bytecode opening are in the strict regime. Its formula charges a list of 4096
    and a batch of 128 claims in each level, and the lists and batches are within these two caps.
  - All levels but the first of an opening of leanPCS or gkr-keccak are in the strict regime too,
    for all sizes in use, which are 16 to 28 variables. Their shape is valid as well
    (`ValidOpening`, which refuses every other size). Their formula has no caps: each level
    charges its own list and the number of its claims, which can be above 128.
  - In each level in the strict regime the radius is positive and below the Johnson radius.
  - `BinaryLevel.Johnson` also has a multiplicity of at least three, so all these levels have one.

  That the formulas bound the error of an opening is not claimed. It needs the theorems of the
  papers for additive domains in characteristic two. -/
  soundcalc_binary_openings :
    (∀ root : Nat → Q, (∀ b, root b ^ 2 ≤ ((2 ^ b : Nat) : Q)) →
      Soundcalc.bytecodeErrorAt root ≤ Soundcalc.bytecodeError ∧
      ∀ rate n, Soundcalc.openingErrorAt root rate n ≤ Soundcalc.openingError rate n ∧
        Soundcalc.pairedErrorAt root rate n ≤ Soundcalc.pairedError rate n) ∧
    (∀ rate n, ∀ l ∈ Soundcalc.levels rate n,
      Soundcalc.invRoot l.logInvRate ^ 2 ≈ ((2 ^ l.logInvRate : Nat) : Q)) ∧
    (∀ b : Nat, 1 - Soundcalc.uniqueMiss b ≈ (1 - Soundcalc.rho b) * Q.pow2 1 ∧
      ∀ (m : Nat) (r : Q),
        Soundcalc.StrictJbr m b r ↔ Soundcalc.miss m b r < Soundcalc.uniqueMiss b) ∧
    (∀ l ∈ Soundcalc.bytecodeLevels, l.Johnson ∧
      Soundcalc.listSize l.johnsonM (Soundcalc.invRoot l.logInvRate) ≤ (4096 : Nat) ∧
      l.queries + 1 ≤ 128) ∧
    (∀ n < 13, Soundcalc.ValidOpening .rate16 (16 + n) ∧ Soundcalc.ValidOpening .rate4 (16 + n)) ∧
    ∀ l : Soundcalc.BinaryLevel, l.Johnson →
      let missed := Soundcalc.miss l.johnsonM l.logInvRate (Soundcalc.invRoot l.logInvRate)
      missed < 1 ∧ Soundcalc.rho l.logInvRate < missed ^ 2

  /-- Every fraction of `Budget` follows from schedules and the formulas of `soundcalc`. So none is
  an input of the budget claims above. The schedules over `Ef` are those that Rust exports. These
  are written by hand: the ladders of leanPCS and gkr-keccak (`ladders16` and `ladders4`), the
  levels of the guest bytecode (`bytecodeLevels`), and the parameters of both BEEP games
  (`Beep.first`, `Beep.second`, `Beep.fixedCost` and the degrees in `Beep.coreError` and
  `Beep.outerError`).
  - `dualSpecs` are the five schedules of first proofs with the multiplicity of their analysis, the
    height and the tables of one pair. Each passes the checks of `soundcalc`.
  - Every admitted profile has the derived errors of its name, in both lists. leanPCS with its
    client has the same name as without it, where the client error is zero, so its client error is
    another function.
  - So do all seven fractions of the recursion layers and the two of the frozen tail. Those of n19
    and n17 only evaluate sums. That these bound two BEEP games is proved in
    `tarn/l1-verifier/soundness`, by `sound`, `core_n19` and `outer_n17`, and not here. The sum for
    n19 also has `Beep.fixedCost / |Ef|`, where `Beep.fixedCost` is the summed degree budget of 83
    root events of GKR and LogUp. They are outside of its game.
  - The client of gkr-keccak at full height has the largest error of all 121 supported shapes,
    batches of `2^6` to `2^16` and public tables of `2^16` to `2^26`, and is one of them. Its first
    proof has at least the error of one with fewer rows or equality checks.
  - With more work, no other multiplicity up to 32 gives a smaller error of the commitment.

  The sizes and degrees of each relation are literals in `Rvm.Soundcalc.Profiles`. That a real
  proof has them is not claimed. -/
  soundcalc_budget_derived :
    (Soundcalc.dualSpecs = [⟨dualN25Schedule, 15, 19, 2⟩, ⟨dualN26Schedule, 15, 20, 2⟩,
        ⟨dualN22Schedule, 24, 16, 2⟩, ⟨dualN25Work18Schedule, 8, 19, 2⟩,
        ⟨dualN26Work22Schedule, 10, 20, 2⟩] ∧
      ∀ s ∈ Soundcalc.dualSpecs, Soundcalc.DualValid s) ∧
    (∀ p ∈ profiles2 ++ profiles4, p.first ≈ Soundcalc.derivedFirst p.name ∧
      p.client ≈ Soundcalc.derivedClient p.name) ∧
    (∀ p ∈ Compiled.Budget.leanpcsClient ++ Compiled.Budget.leanpcsClientMoreWork,
      p.first ≈ Soundcalc.derivedFirst p.name ∧ p.client ≈ Soundcalc.derivedEndToEnd p.name) ∧
    ((Soundcalc.rvmLayerError Soundcalc.aggBridgeN22Spec ≈ Compiled.Budget.aggBridgeN22 ∧
        Soundcalc.rvmLayerError Soundcalc.aggShrinkN20Spec ≈ Compiled.Budget.aggShrinkN20 ∧
        Soundcalc.rvmLayerError Soundcalc.singleBridgeN22Spec ≈ Compiled.Budget.singleBridgeN22 ∧
        Soundcalc.rvmLayerError Soundcalc.shrinkN20Spec ≈ Compiled.Budget.shrinkN20 ∧
        Soundcalc.rvmPcsError Soundcalc.aggBridgeN22Spec ≈ Compiled.Budget.aggBridgePcs) ∧
      (Soundcalc.aggregateLayerFromSpec Soundcalc.aggBridgeN22Spec machine2.layout ≈
          aggregateLayer2 ∧
        Soundcalc.aggregateLayerFromSpec Soundcalc.aggBridgeN22Spec machine4.layout ≈
          aggregateLayer4) ∧
      Soundcalc.Beep.coreError ≈ Compiled.Budget.fixedN19 ∧
      Soundcalc.Beep.outerError ≈ Compiled.Budget.stageBN17) ∧
    (∀ rate : Soundcalc.Rate,
      (∀ b index, 6 ≤ b → b ≤ 16 → 16 ≤ index → index ≤ 26 →
        Soundcalc.indexedClient rate b index ≤ Soundcalc.fullHeightClient rate) ∧
      ∃ b index, (6 ≤ b ∧ b ≤ 16) ∧ (16 ≤ index ∧ index ≤ 26) ∧
        Soundcalc.indexedClient rate b index = Soundcalc.fullHeightClient rate) ∧
    (∀ (s : Soundcalc.RvmLayerSpec) (rows equalities : Nat),
      rows ≤ Soundcalc.height s → equalities ≤ Soundcalc.EQUALITY_CAP →
      Soundcalc.dedicatedError s rows equalities ≤ Soundcalc.fullHeightFirst s) ∧
    (∀ m < 32, m + 1 ≠ 8 → Soundcalc.dualN25Work18.config.whirUnion <
      (Soundcalc.dualN25Work18.withM (m + 1)).config.whirUnion) ∧
    ∀ m < 32, m + 1 ≠ 10 → Soundcalc.dualN26Work22.config.whirUnion <
      (Soundcalc.dualN26Work22.withM (m + 1)).config.whirUnion

  /-- At the one exported sample, the models take the values of the Rust crate:
  - all 47 digit equations, the capacity equation, `hash_end` and all 24 selectors of both
    keys, which are 48 values,
  - `quaternary::leaf` of eight cells and of sixteen base elements, and `quaternary::node`,
  - the root and the index of a path of two levels that `Tree::verify` accepts, from the
    same leaf of eight cells,
  - `aggregate_public_hash` of two and of four leaves, with `quaternaryLeaf8` as the
    compression. Chain keys, hashes of public values and results are compared as the bytes
    of `encode`, which are big-endian words. -/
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
    (∀ i < 24,
      markedAtPoint machine2.layout machine2.restarts (elements Compiled.Drift.point) i =
        elements Compiled.Drift.Two.selectors i ∧
      markedAtPoint machine4.layout machine4.restarts (elements Compiled.Drift.point) i =
        elements Compiled.Drift.Four.selectors i) ∧
    (quaternaryLeaf8 (fun i => elements Compiled.Drift.Tree.cells i) =
        driftDigest Compiled.Drift.Tree.leaf8 ∧
      quaternaryLeaf16 (fun i => Fp.ofNat (Compiled.Drift.Tree.values.getD i 0)) =
        driftDigest Compiled.Drift.Tree.leaf16 ∧
      quaternaryNode (fun i => driftDigest (Compiled.Drift.Tree.children.drop (4 * i))) =
        driftDigest Compiled.Drift.Tree.node) ∧
    (driftPath.length = 2 ∧
      merkleRoot (driftDigest Compiled.Drift.Tree.leaf8) driftPath =
        driftDigest Compiled.Drift.Tree.root ∧
      pathIndex driftPath = Compiled.Drift.Tree.index) ∧
    (aggregatePublicHash quaternaryLeaf8 (driftLeaves 2)).map digestBytes =
      some Compiled.Drift.Tree.hash2 ∧
    (aggregatePublicHash quaternaryLeaf8 (driftLeaves 4)).map digestBytes =
      some Compiled.Drift.Tree.hash4 ∧
    Compiled.Drift.Tree.batch.length = 4 ∧
    ∀ x ∈ Compiled.Drift.Tree.batch, digestBytes (digestOfBytes x.2.1) = x.2.1 ∧
      digestBytes (digestOfBytes x.2.2) = x.2.2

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
      driftLookup (elements Compiled.Drift.Bus.Four.nums)
          (elements Compiled.Drift.Bus.Four.dens) i =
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

  /-- The key of every child of an aggregate. Its layout is valid, and its schedule is one
  that the recursive verifier can run: three rounds with domains of `2^28`, `2^26` and
  `2^24`, trees of 12, 11 and 10 levels, and a last polynomial in eight variables. The
  verifier of such a child has 201 transcript blocks, for any proof. That is the distance
  between the restarts of both aggregates, which come from the compiled programs. -/
  child_key_and_schedule_fit :
    Verifier.Fits childLayout [] childSchedule ∧
    (childSchedule.rounds = 3 ∧
      (List.range 3).map childSchedule.domain = [28, 26, 24] ∧
      (List.range 3).map childSchedule.levels = [12, 11, 10] ∧
      (List.range 3).map childSchedule.queryCount = [30, 24, 21] ∧
      (List.range 3).map childSchedule.work = [24, 24, 20] ∧
      (List.range 3).map childSchedule.claims = [31, 25, 21] ∧ childSchedule.closing = 8) ∧
    (∀ (description : Digest) (program words : Nat → Ef) (π : VerifierProof) (run : Run),
      Tape.blocksAfter 0 4 (RecursiveVerifier.steps childLayout childSchedule description program
        words π run) = 201) ∧
    machine2.restarts = [201] ∧ machine4.restarts = [201, 402, 603]

  /-- The machines of both aggregates, with their restarts, and the schedule of their own
  proofs. So `recursive_verifier_sound` and `shrink_wrapper_sound` also apply to a program
  that verifies a proof of an aggregate: `restarts` is `[201]` for two children and
  `[201, 402, 603]` for four. A child has no restarts. -/
  aggregate_keys_fit :
    Verifier.Fits machine2.layout machine2.restarts aggregateSchedule ∧
    Verifier.Fits machine4.layout machine4.restarts aggregateSchedule

  /-- The filter of every point `x` out of the domain in both schedules. A pair `(d, D)` stands
  for the two conditions `x^(2^d) ≠ 1` and `x^(2^D) ≠ 7^(2^D)`: `d` is the number of variables
  that are left, and `2^D` the size of the next domain. The rows of `Checks::outside` need
  `d ≤ D`. -/
  ood_filter_exponents :
    let exponents := fun s : WhirSchedule => (List.range (s.rounds - 1)).map fun i =>
      (s.logDegree - WhirSchedule.FOLD_LOG * (i + 1), s.domain (i + 1))
    exponents childSchedule = [(16, 26), (12, 24)] ∧
    exponents aggregateSchedule = [(18, 24), (14, 22), (10, 20)] ∧
    ∀ s ∈ [childSchedule, aggregateSchedule], ∀ i, i + 1 < s.rounds →
      s.logDegree - WhirSchedule.FOLD_LOG * (i + 1) ≤ s.domain (i + 1)

  /-- The cells that the commitment reads as the statement of child `k` are those of the
  first message of verifier `k`: after the four cells of the description, the program digest
  and the nine public words. -/
  child_ports_are_transcript_cells :
    (∀ k (h : k < aggregate2ChildPorts.length),
      let first := childCell machine2.layout machine2.restarts k
      (∀ i < 4, aggregate2ChildPorts[k].program.getD i 0 = first + 4 + i) ∧
        ∀ i < 9, aggregate2ChildPorts[k].words.getD i 0 = first + 8 + i) ∧
    ∀ k (h : k < aggregate4ChildPorts.length),
      let first := childCell machine4.layout machine4.restarts k
      (∀ i < 4, aggregate4ChildPorts[k].program.getD i 0 = first + 4 + i) ∧
        ∀ i < 9, aggregate4ChildPorts[k].words.getD i 0 = first + 8 + i

  /-- The model of the native verifier on parts of one proof of a small machine that Rust
  accepts:
  - both kernels, the functional, `aux_value`, the batch of `main` with `horner`, and the
    public side of the bus, at the opened values and challenges of the proof,
  - `outer_statement` of its key and statement,
  - `quaternary::leaf` of sixteen extension elements,
  - two parts of the transcript: the first ten steps, which absorb the description, and the
    first four of WHIR, which start a new session,
  - the selectors at the point of the zerocheck and the lookup equations at the opened row,
    which with the exported value of the chips give the last claim of the zerocheck,
  - the indices of all seven queries, the path of eight levels and the fold of the first query
    of round one, and the fold of the first query of round zero,
  - the work of both rounds, and the last equation of the opening with all claims,
  - the two checks that a legacy recursive verifier does not make (`Verifier.Regular`).

  `sampleProof` is a partial projection of that proof. It has the leaves of two queries and
  the path of one. So this is no witness of `Verifier.Accepts`, and no claim says that one
  exists. The rest of the transcript, the other paths and the value of the chips are not
  evaluated here. The value of `aux_value` comes from the tape of the recursive verifier.
  The native function takes part only through the acceptance of the proof. -/
  rust_lean_verifier_matches :
    let l := Compiled.Verifier.Sample.layout
    let s := Compiled.Verifier.Sample.schedule
    let π := sampleProof
    let run := sampleRun
    let auxValue := element Compiled.Verifier.Sample.auxValue
    let mainValue := element Compiled.Verifier.Sample.mainValue
    let publicSum := element Compiled.Verifier.Sample.publicSum
    (((Verifier.kernels run.point run.coin l.rowLog).equal =
          elements Compiled.Verifier.Sample.kernels 0 ∧
        (Verifier.kernels run.point run.coin l.rowLog).shifted =
          elements Compiled.Verifier.Sample.kernels 1) ∧
      Verifier.functional l.rowLog run.point run.eta run.coin =
        element Compiled.Verifier.Sample.functional ∧
      Verifier.auxValue π.aux run.eta = auxValue ∧
      batch run.eta Verifier.MAIN_OPENINGS π.main = mainValue ∧
      Bus.publicSum run.beta run.gamma (fun i => Ef.ofBase (sampleWords i)) = publicSum) ∧
    (∀ i < 9, outerStatement sampleProgram sampleWords i =
      Fp.ofNat (Compiled.Verifier.Sample.outer.getD i 0)) ∧
    quaternaryLeaf (elements Compiled.Verifier.Sample.leaf) 4 =
      driftDigest Compiled.Verifier.Sample.leafDigest ∧
    ((Sponge.new emptyCapacity).Runs (sampleScript.take 10) ∧
      (Sponge.new fun i => Ef.ofBase (Fp.ofNat (Compiled.Verifier.Sample.capacity.getD i 0))).Runs
        ((sampleScript.drop 33).take 4)) ∧
    ((∀ i < Sel.COUNT, markedAtPoint l [] run.point i =
        elements Compiled.Verifier.Sample.selectors i) ∧
      batch run.alpha Bus.LOOKUPS (Verifier.openedLookups l [] π run publicSum) =
        element Compiled.Verifier.Sample.rowLookups ∧
      element Compiled.Verifier.Sample.rowChips +
          run.alpha ^ Chips.COUNT * element Compiled.Verifier.Sample.rowLookups =
        Verifier.zerocheck run.rho run.point π.zerocheck l.rowLog) ∧
    (((List.range s.rounds).flatMap fun i =>
        (List.range (s.queryCount i)).map (Verifier.queryIndex s run i)) =
          Compiled.Verifier.Sample.indices ∧
      Verifier.Authentic (π.opening 1 0) (quaternaryLeaf (π.opening 1 0).leaf 4) (π.root 1)
        (s.levels 1) (Verifier.queryIndex s run 1 0) ∧
      run.value 1 0 = Verifier.readFold (π.opening 1 0).leaf (Verifier.queryPoint s run 1 0).inv
        (fun k => run.coin (WhirSchedule.FOLD_LOG + k)) ∧
      run.value 0 0 = Verifier.readFold (fun k => Ef.ofBase ((π.auxOpening 0).leaf k) +
        run.batch * Ef.ofBase ((π.mainOpening 0).leaf k)) (Verifier.queryPoint s run 0 0).inv
          run.coin) ∧
    (∀ i < s.rounds, (run.work i).c0.val % 2 ^ s.work i = 0) ∧
    Verifier.terminal l s π run = Verifier.lastClaim s π run auxValue mainValue ∧
    Verifier.Regular s π run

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
  all lanes of their chunks. The assignment of completeness sets the other cells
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

  /-- The functions of `core/rvm/src/air.rs` compute these formulas for all inputs, and not only
  at the sample of `Drift`. `recordedRelation`, `recordedSelectors` and `recordedEvaluate` have the
  operations of `Relation::new`, `Air::selectors_at_point` and `evaluate` of the crate, and `airValue`
  is the value of a result for the inputs `x`.
  - `Relation::new` has the powers of `beta` and `alpha` and the public sum. This is an equality in
    total arithmetic, where the inverse of zero is zero. Rust has no such inverse. It returns `None`
    if one of the nine public denominators is zero, and `verify` then rejects. So this is the result
    of `Relation::new` in Rust whenever all nine are nonzero, which `Verifier.Checks` requires too
    (`poles`).
  - For both aggregates and the machine of their children, `selectors_at_point` has the selectors
    at any point.
  - For the same three machines, `evaluate` has the constraint of a row with its lookups, for any
    columns and any selectors, also those that no row has. The only hypotheses are that it gets the
    powers of `alpha` and `beta`, which `Relation::new` computes by the first part.

  That the lists are what Rust runs is checked by `lean_export_in_sync`. The recorder never skips a
  block, like the recursive verifier. The native evaluation does (`native_skips_exact`). -/
  rust_air_symbolic_equiv : ∀ x : AirInputs,
    ((∀ i < 8, airValue recordedRelation x (relationResults.getD i 0) = x.beta ^ i) ∧
      (∀ i < 82, airValue recordedRelation x (relationResults.getD (8 + i) 0) = x.alpha ^ i) ∧
      airValue recordedRelation x (relationResults.getD 90 0) =
        Bus.publicSum x.beta x.gamma x.words) ∧
    ∀ r ∈ recordedMachines,
      (∀ i < Sel.COUNT, airValue recordedSelectors x (r.selected.getD i 0) =
        markedAtPoint r.layout r.restarts x.point i) ∧
      ((∀ i < 82, x.alphas i = x.alpha ^ i) → (∀ i < 8, x.betas i = x.beta ^ i) →
        airValue recordedEvaluate x (r.result.getD 0 0) =
          Bus.rowConstraint x.selectors x.main x.next x.program
            (hashEnd r.layout r.restarts x.selectors)
            (Bus.lookup (fun k => (Bus.term r.layout x.selectors x.main x.next k).num)
              (fun k => (Bus.term r.layout x.selectors x.main x.next k).den x.beta x.gamma)
              (fun k => triple x.aux (3 + 3 * k)) (triple x.aux 0) (triple x.aux 39) x.publicSum
              (x.selectors Sel.FIRST) (x.selectors Sel.LAST)) x.alpha)

  /-- `Native::absent` leaves out a block if its selector, or a sum of selectors, is zero.
  `rowValue` is the constraint of `rust_air_symbolic_equiv`, and `nativeRowValue` is the same with
  these guards. The guards are written by hand after `air.rs`.
  - Both are equal for any columns and challenges if the selectors have `SkipExact`, which is four
    conditions, one for each block that is no multiple of its own guard.
  - Every row of a valid machine has `SkipExact`.
  - Other selectors need not have it. None of the four conditions can be dropped, and selectors
    that are zero or one are not enough: with `TRANSCRIPT` alone the values differ.

  The native verifier evaluates at a random point, where selectors are arbitrary elements. This
  claim says nothing about the probability that a guard is zero there without its block. -/
  native_skips_exact :
    (∀ (l : Layout) (restarts : List Nat) (x : AirInputs), SkipExact x.selectors →
      nativeRowValue l restarts x = rowValue l restarts x) ∧
    (∀ (l : Layout) (restarts : List Nat), l.Valid → RestartsValid l restarts →
      ∀ row, SkipExact (markedAtRow l restarts row)) ∧
    (∀ i < 4, ∃ x : AirInputs, (∀ j < 4, j ≠ i → SkipCondition x.selectors j) ∧
      nativeRowValue childLayout [] x ≠ rowValue childLayout [] x) ∧
    ∃ x : AirInputs, (∀ i, x.selectors i = if i = Sel.TRANSCRIPT then 1 else 0) ∧
      nativeRowValue childLayout [] x ≠ rowValue childLayout [] x

  /-- The two rows of a fold, by their equations alone. The value in port 5 of the second row
  is the fold of the sixteen values of the first row over the coset of the point in column
  19, with the four coins in the ports 1 to 4. The point of the value is the sixteenth power.
  The values of an extension fold are its ports. A base fold batches two leaves with the coin
  in port 12. The Merkle chain provides the point (`merkle_chain_sound`). -/
  fold_rows_sound :
    ∀ (base : Bool) (s s' m m' next : Nat → Ef),
      (s Sel.BASE = (if base then 1 else 0) ∧ s Sel.EXT = (if base then 0 else 1) ∧
        s (Sel.BASE + 1) = 0 ∧ s (Sel.EXT + 1) = 0) →
      (s' Sel.BASE = 0 ∧ s' Sel.EXT = 0 ∧ s' (Sel.BASE + 1) = (if base then 1 else 0) ∧
        s' (Sel.EXT + 1) = (if base then 0 else 1)) →
      (∀ i < Chips.COUNT, Chips.folds s m m' i = 0) →
      (∀ i < Chips.COUNT, Chips.folds s' m' next i = 0) →
      port m' 5 = Chips.cosetFold (Chips.foldValues base m) (m' 19) (fun j => port m' (1 + j)) ∧
        port m' 13 = m' 19 ^ 16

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
    `logup_sound_without_separation` has no such `beta`.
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

  /-- The lookup argument without a `beta` that separates the tuples of the trace. It takes several
  values of `beta`, each with its own values of `gamma`. With `N` terms:
  - If the fractions of all terms cancel for more than `7 (N - 1)` values of `beta`, each at `N`
    values of `gamma` that are no poles (`Bus.Balanced`), then the multiplicities of every tuple
    cancel. To show this for one tuple, some `beta` has to tell it from the `N - 1` others, and each
    of these excludes at most seven values (`logup_memory_coherent`).
  - `Accepted` follows from the batched constraints if they vanish in every row at 82 values of
    `alpha`, for each of `7 N` values of `beta` and for each of `N` values of `gamma`, which can
    depend on `beta` and are no poles. Here `N = 9 + 24 rows`, and the columns `x` and `sum` can
    depend on `beta` and `gamma`. No hypothesis is about fingerprints.

  So for a trace that is not accepted, all but fewer than `7 N` values of `beta` leave fewer than
  `N` values of `gamma`, besides at most `N` poles, for which some columns satisfy the constraints
  at 82 values of `alpha`. That is linear in `N`, as is the term `2 * 7 * N / |Ef|` of `soundcalc`
  (`Soundness.logup`). The probability itself is no claim. -/
  logup_sound_without_separation :
    (∀ (terms : List Bus.Term) (betas : List Ef), betas.Nodup →
      7 * (terms.length - 1) < betas.length →
      (∀ beta ∈ betas, ∃ points, Bus.Balanced beta points terms) → Bus.AllBalanced terms) ∧
    ∀ (l : Layout) (restarts : List Nat), l.Valid → RestartsValid l restarts →
      ∀ (T : Trace) (program words : Nat → Fp) (betas : List Ef), betas.Nodup →
        7 * (9 + l.rows * Bus.TERMS) ≤ betas.length →
        (∀ beta ∈ betas, ∃ gammas : List Ef, gammas.Nodup ∧
          9 + l.rows * Bus.TERMS ≤ gammas.length ∧
          (∀ gamma ∈ gammas, ∀ t ∈ T.terms l restarts words, t.den beta gamma ≠ 0) ∧
          ∀ gamma ∈ gammas, ∃ x sum, ∃ alphas : List Ef, alphas.Nodup ∧ 82 ≤ alphas.length ∧
            ∀ alpha ∈ alphas, ∀ r < l.rows,
              Trace.constraint l restarts T program words beta gamma x sum alpha r = 0) →
        T.Accepted l restarts program words

  /-- The Merkle chains of an accepted trace. Row `r` is the second row of a fold, and
  `Requests` says that it has a chain `i`: both `0` and `1` for a base fold, `0` for an
  extension fold. It asks for the permutations `chainFirst` to `chainLast`, on the leaf from
  the cell `chainCell`. Then the chain has absorbed some number of blocks and climbed some
  path, one permutation each, for any number of levels:
  - the four digest lanes of row `r` are the root of this path from this leaf,
  - the index lane of row `r` is the position of the path, and column 19 is the point `7 g^index`
    of the coset, for the generator `g` of the row,
  - `g` to the power `4^levels` is `ROOT16`. This fixes the number of levels, and so also the
    number of blocks.
  `Alone` says that no chain of a fold starts in the half-open interval
  `(chainFirst, chainLast]`. It is a fact about the program and not about the trace: without
  it, a program could let the first chain end in the digest of the second. In a program with
  a `Canonical` slice that the trace absorbs, it holds for every fold, also of the child
  verifiers. `Canonical` says more than `Alone`: the ranges of all chains are pairwise
  disjoint.

  In particular, an extension fold with two permutations and the generator `ROOT16` has the
  point `7`, and its digest is `quaternaryLeaf8` of the first eight cells. -/
  merkle_chain_sound :
    (∀ (g : Fp) (m n : Nat), g ^ 4 ^ m = ROOT16 → g ^ 4 ^ n = ROOT16 → m ≤ 14 ∧ n = m) ∧
    ∀ (l : Layout) (restarts : List Nat) (T : Trace) (program words : Nat → Fp),
      T.Accepted l restarts program words →
      (∀ base r i, Trace.Requests l base r i → T.chainFirst r i ≤ T.chainLast r i →
        T.Alone l r i → ∃ blocks path, T.Opens l base r i blocks path) ∧
      (∀ s : ProductionSlice, s.Canonical l → T.Absorbs s → ∀ base r i,
        Trace.Requests l base r i → T.chainFirst r i ≤ T.chainLast r i ∧ T.Alone l r i) ∧
      ∀ r, Trace.Requests l false r 0 → T.Alone l r 0 →
        T.chainLast r 0 + 1 = T.chainFirst r 0 + 2 → T.main r 36 = ROOT16 →
        T.row r 19 = 7 ∧
          triple (T.row r) 24 = (quaternaryLeaf8 fun i => T.memory l (T.chainCell r 0 + i)).1 ∧
          T.main r 27 = (quaternaryLeaf8 fun i => T.memory l (T.chainCell r 0 + i)).2

  /-- The rows of an accepted trace, on its memory. `T.absorbed i` is chunk `i` that the
  permutations of the program hash absorb.
  - Rows of gates, dots, digits, seventh powers and equalities satisfy the instructions of
    their chunk. A seventh power row has `out = (x + y)^7` in each of four lanes, and the
    cubes in its four ports without wires. An equality
    row does not compare two cells: it multiplies a weight by eight factors
    `c_i (x^(2^i) - 1) + 1` of an equality polynomial, and squares the point eight times.
  - Rows `3 p` to `3 p + 2` prove permutation `p`.
  - The claimed program digest is the sponge hash of the absorbed chunks. Two programs
    with one digest are a collision of this hash, which no claim excludes.
  - The two rows of a fold, if their chunks decode and its chains are ordered and `Alone`,
    as in `merkle_chain_sound`. Chunks that decode have ordered chains.
    - An extension fold (`FoldRow.Opens`) does two things from the same leaf cell on. The
      digest cells are the root of a path from the `4 * blocks` consecutive cells of the
      leaf, at the position in the index cell, with `0 < blocks` and
      `blocks + path.length = f.permutations`. The value cell is `Chips.cosetFold` of
      sixteen cells: it folds them over the coset of the point of this position. The two
      are about the same cells if `blocks = 4`. A compression of the commitment has
      `blocks = 2`, so only the first eight of its sixteen cells are authenticated.
    - A base fold (`BaseFoldRow.Opens`) authenticates all sixteen elements of both of its
      leaves, at one position, and folds their combination with the batching coin over the
      coset of the point.
  - An extension fold that opens is a compression with `quaternaryLeaf8`, if it has the
    preconditions of one (`FoldRow.Holds`).
  - The trace satisfies a slice whose chunks it absorbs. `Canonical` and `PinsFixedPublic`
    are facts about the slice alone. -/
  accepted_trace_sound :
    ∀ (l : Layout) (restarts : List Nat) (T : Trace) (program words : Nat → Fp),
      T.Accepted l restarts program words →
      (∀ r, l.gatesStart ≤ r → r < l.memoryStart →
        ∀ g ∈ decodeGateRow (T.absorbed (r - l.programStart)), g.Holds (T.memory l)) ∧
      (∀ r, l.dotsStart ≤ r → r < l.sboxesStart →
        ∀ g ∈ decodeDotRow (T.absorbed (r - l.programStart)), g.Holds (T.memory l)) ∧
      (∀ r, l.digitsStart ≤ r → r < l.equalityStart → ∀ d,
        decodeDigitRow (T.absorbed (r - l.programStart)) = some d → d.Holds (T.memory l)) ∧
      (∀ r, l.sboxesStart ≤ r → r < l.gatesStart →
        (∀ g ∈ decodeSboxRow (T.absorbed (r - l.programStart)), g.Holds (T.memory l)) ∧
          ∀ i < 4, port (T.row r) (12 + i) = (port (T.row r) i + port (T.row r) (4 + i)) ^ 3) ∧
      (∀ r, l.equalityStart ≤ r → r < l.dotsStart →
        (decodeEqualityRow (T.absorbed (r - l.programStart))).Holds (T.memory l)) ∧
      (∀ p < l.permutations,
        Poseidon2.IsTrace (T.row (3 * p)) (T.row (3 * p + 1)) (T.row (3 * p + 2))) ∧
      (∀ i : Fin 4, Ef.ofBase (program i) = Trace.sponge T.absorbed l.hash i) ∧
      (∀ r, l.programStart ≤ r → l.block r = some Sel.EXT → ∀ f,
        decodeFoldRow (T.absorbed (r - l.programStart))
          (T.absorbed (r + 1 - l.programStart)) = some f →
        T.Alone l (r + 1) 0 → ∃ blocks path, f.Opens (T.memory l) blocks path) ∧
      (∀ r, l.programStart ≤ r → l.block r = some Sel.BASE → ∀ f,
        decodeBaseFoldRow (T.absorbed (r - l.programStart))
          (T.absorbed (r + 1 - l.programStart)) = some f →
        (∀ i ≤ 1, T.Alone l (r + 1) i) → ∃ path₀ path₁, f.Opens (T.memory l) path₀ path₁) ∧
      (∀ (f : FoldRow) (blocks : Nat) (path : List Level), f.Opens (T.memory l) blocks path →
        f.Holds quaternaryLeaf8 Chips.compressionFolding (T.memory l)) ∧
      ∀ s : ProductionSlice, s.Canonical l → s.PinsFixedPublic → T.Absorbs s →
        s.Satisfies quaternaryLeaf8 Chips.compressionFolding words (T.memory l)

  /-- The transcript of an accepted trace, on its two tapes. The input of the permutation of
  block `b` is that of an overwrite sponge over the first tape: four cells in the rate, and
  in the capacity what the last permutation left, or the empty transcript at block zero and
  at every restart (`transcriptInput`). Block `b + 1` of the second tape has the four
  challenges of its output, if there is such a block. The output of the last block is not
  written. From a restart to the next one this is a transcript of its own, which depends on
  no cell before the restart. That these challenges are as good as random is no claim. -/
  transcript_tape_sound :
    (∀ (l : Layout) (restarts : List Nat) (T : Trace) (program words : Nat → Fp),
      T.Accepted l restarts program words → ∀ b < l.transcript,
        let input := transcriptInput (fun c => T.memory l (l.tapeIn + c)) restarts b
        T.input (l.hash + 1 + b) = input ∧
        (b + 1 < l.transcript → ∀ j < 4, T.memory l (l.tapeOut + 4 * (b + 1) + j) =
          challenge (Poseidon2.permute input) j)) ∧
    ∀ (tape : Nat → Ef) (restarts : List Nat) (s k : Nat), (s = 0 ∨ s ∈ restarts) →
      (∀ b, s < b → b ≤ s + k → b ∉ restarts) →
      transcriptInput tape restarts (s + k) = transcriptInput (fun c => tape (4 * s + c)) [] k

  /-- An accepted trace of either key, with the program digest of the key as the claimed
  digest. This digest is the sponge hash of the chunks that the trace absorbs. The trace
  commits to the statements in the cells of its children: its nine public words are `4`,
  `AGGREGATE_VKEY_V1` and `aggregate_public_hash` of their leaves, for the quaternary tree
  hash over Poseidon2.

  The one other hypothesis about the trace is `Absorbs`: the program hash absorbs the
  exported chunks at their positions. These are the constants, folds, digits, dots and gates
  of the commitment, and the second row of every fold of the whole program, also of the
  child verifiers, because those rows show that all Merkle chains are disjoint. The program
  of the key has these chunks and the same digest, which the Rust test checks. So a trace
  that absorbs other chunks than this program gives a collision of the sponge. Its collision
  resistance is what connects the digest to `Absorbs`, and it is assumed. -/
  accepted_trace_commits : ∀ (T : Trace) (words : Nat → Fp),
    let key2 := fun i => Fp.ofNat (programHash2.getD i 0)
    let key4 := fun i => Fp.ofNat (programHash4.getD i 0)
    (T.Accepted machine2.layout machine2.restarts key2 words →
      (∀ i : Fin 4, Ef.ofBase (key2 i) = Trace.sponge T.absorbed machine2.layout.hash i) ∧
      (T.Absorbs aggregate2CommitSlice →
        CommitSpec quaternaryLeaf8 (T.memory machine2.layout) words aggregate2ChildPorts)) ∧
    (T.Accepted machine4.layout machine4.restarts key4 words →
      (∀ i : Fin 4, Ef.ofBase (key4 i) = Trace.sponge T.absorbed machine4.layout.hash i) ∧
      (T.Absorbs aggregate4CommitSlice →
        CommitSpec quaternaryLeaf8 (T.memory machine4.layout) words aggregate4ChildPorts))

  /-- The arithmetic of the recursive verifier in `recursion.rs` computes the values of the
  native one in `proof.rs` and `core/whir`, for all inputs:
  - `horner` from the last coefficient down, and `aux_value` with two products of squares,
  - the claim of the zerocheck before every round,
  - `eq_table`, `multilinear`, and `functional` with its kernels, which do not wrap around,
  - one round of the sumcheck, and the fold of sixteen values in the fold chip.

  With witnesses for the inverses of the nine public denominators, the last equation of the
  zerocheck is the native one, and no denominator is zero. This is an equivalence. The
  constraint of the opened row is the same function `rowValue` on both sides, as Rust has one
  generic `evaluate` for both verifiers. -/
  recursive_arithmetic_matches_native :
    (∀ (x : Ef) (n : Nat) (c : Nat → Ef), RecursiveVerifier.horner x n c = batch x n c) ∧
    (∀ (aux : Nat → Ef) (eta : Ef),
      RecursiveVerifier.auxValue aux eta = Verifier.auxValue aux eta) ∧
    (∀ (rho point : Nat → Ef) (m : Nat → Nat → Ef) (n : Nat),
      RecursiveVerifier.zerocheck rho point m n = Verifier.zerocheck rho point m n) ∧
    ((∀ (point : Nat → Ef) (n i : Nat), i < 2 ^ n →
        RecursiveVerifier.eqTable point n i = rowAtPoint point i n) ∧
      (∀ (n : Nat) (table point : Nat → Ef),
        RecursiveVerifier.multilinear n table point = mle point n table) ∧
      ∀ (rowLog : Nat) (point : Nat → Ef) (eta : Ef) (coins : Nat → Ef),
        RecursiveVerifier.functional rowLog point (pow2 eta) coins =
          Verifier.functional rowLog point eta coins) ∧
    (∀ (claim : Ef) (m : Nat → Ef) (r : Ef),
      RecursiveVerifier.sumcheck claim m r = Verifier.sumcheck claim m r) ∧
    (∀ (v : Nat → Ef) (point : Ef) (coins : Nat → Ef),
      Chips.cosetFold v point coins = Verifier.readFold v point.inv coins) ∧
    ∀ (l : Layout) (restarts : List Nat) (program words : Nat → Ef) (π : VerifierProof)
      (run : Run),
      (∃ inverse : Nat → Ef,
        (∀ i < 9, (Bus.publicTerm words i).den run.beta run.gamma * inverse i = 1) ∧
        Verifier.rowValue l restarts program π run (sumTo inverse 9) =
          RecursiveVerifier.zerocheck run.rho run.point π.zerocheck l.rowLog) ↔
      (∀ i < 9, (Bus.publicTerm words i).den run.beta run.gamma ≠ 0) ∧
        Verifier.rowValue l restarts program π run (Bus.publicSum run.beta run.gamma words) =
          Verifier.zerocheck run.rho run.point π.zerocheck l.rowLog

  /-- WHIR in the recursive verifier. The claims before each round and after all folds are the
  native ones. The rows of `whir` (`RecursiveVerifier.Rows`) imply the native checks: the
  work of each round, that no query has the lane `-1`, the authentic leaves at the index of
  each query with their folds, and the last equation. The digit rows give the index and the
  work, base folds the leaves of both tables, extension folds with four blocks the later
  leaves, and equality rows the weights of the claims. The converse is not claimed: a digit
  row refuses the lane `-1` as work, which the native verifier accepts. -/
  recursive_whir_matches_native :
    ∀ (l : Layout) (restarts : List Nat) (s : WhirSchedule) (π : VerifierProof) (run : Run),
      (∀ x y i, RecursiveVerifier.claimBefore s π run x y i = Verifier.claimBefore s π run x y i) ∧
      (∀ x y, RecursiveVerifier.lastClaim s π run x y = Verifier.lastClaim s π run x y) ∧
      ∀ (description : Digest) (a : Assignment) (c : VerifierCells) (program words : Nat → Ef),
        RecursiveVerifier.Rows l restarts s description a c program words π run →
        (∀ i < s.rounds, (run.work i).c0.val % 2 ^ s.work i = 0) ∧
        (∀ i < s.rounds, ∀ j < s.queryCount i, (run.query i j).c0 ≠ -1) ∧
        (∀ j < s.queryCount 0,
          Verifier.Authentic (π.auxOpening j) (quaternaryLeaf16 fun k => (π.auxOpening j).leaf k)
            π.auxRoot (s.levels 0) (Verifier.queryIndex s run 0 j) ∧
          Verifier.Authentic (π.mainOpening j)
            (quaternaryLeaf16 fun k => (π.mainOpening j).leaf k)
            π.mainRoot (s.levels 0) (Verifier.queryIndex s run 0 j) ∧
          run.value 0 j = Verifier.readFold (fun k => Ef.ofBase ((π.auxOpening j).leaf k) +
            run.batch * Ef.ofBase ((π.mainOpening j).leaf k))
              (Verifier.queryPoint s run 0 j).inv run.coin) ∧
        (∀ i < s.rounds, 0 < i → ∀ j < s.queryCount i,
          Verifier.Authentic (π.opening i j) (quaternaryLeaf (π.opening i j).leaf 4) (π.root i)
            (s.levels i) (Verifier.queryIndex s run i j) ∧
          run.value i j = Verifier.readFold (π.opening i j).leaf
            (Verifier.queryPoint s run i j).inv
              fun k => run.coin (WhirSchedule.FOLD_LOG * i + k)) ∧
        Verifier.terminal l s π run =
          Verifier.lastClaim s π run (Verifier.auxValue π.aux run.eta)
            (batch run.eta Verifier.MAIN_OPENINGS π.main)

  /-- The model has its own leaf and path for every query. Rust removes duplicate indices
  (`Queries::sample`) and hashes one shared tree (`quaternary::Tree::authenticate`). For any
  two openings of one tree in a proof that passes the checks, one of these holds:
  - `Consistent`: the leaves are equal if the indices are, and each node on both paths has the
    same four children, so both are parts of one tree,
  - `Collide`: the two leaves are a collision of the leaf hash, or the nodes of both paths at
    one level are one of the node hash. -/
  openings_form_one_tree_or_collide :
    ∀ (strict : Bool) (l : Layout) (restarts : List Nat) (s : WhirSchedule)
      (description program : Digest) (words : Nat → Fp) (π : VerifierProof) (run : Run),
      Verifier.Checks strict l restarts s description program words π run →
      (∀ j < s.queryCount 0, ∀ j' < s.queryCount 0, ∀ opening ∈ [π.auxOpening, π.mainOpening],
        Verifier.Consistent (opening j) (opening j')
          (quaternaryLeaf16 fun k => (opening j).leaf k)
          (quaternaryLeaf16 fun k => (opening j').leaf k) (s.levels 0)
          (Verifier.queryIndex s run 0 j) (Verifier.queryIndex s run 0 j') ∨
        Verifier.Collide quaternaryLeaf16 (opening j) (opening j') (s.levels 0)) ∧
      ∀ i < s.rounds, 0 < i → ∀ j < s.queryCount i, ∀ j' < s.queryCount i,
        Verifier.Consistent (π.opening i j) (π.opening i j')
          (Verifier.extensionLeaf fun k => (π.opening i j).leaf k)
          (Verifier.extensionLeaf fun k => (π.opening i j').leaf k) (s.levels i)
          (Verifier.queryIndex s run i j) (Verifier.queryIndex s run i j') ∨
        Verifier.Collide Verifier.extensionLeaf (π.opening i j) (π.opening i j') (s.levels i)

  /-- The rows that a program has only for a proof with a policy `AGG_*`, which are the modes
  `Checks::Digits` and `Checks::Powers` of `recursion.rs`.
  - `Circuit::base_power`: the 64th squaring of an element is equal to the 32nd exactly for the
    base elements. This is for every element of the cubic field. The digit rows of
    `Circuit::base_element` say the same (`digits_and_base_element_sound`).
  - `Checks::outside`: the witnesses for two inverses exist exactly for the points that the
    native filter accepts.
  - All these rows together hold exactly if the proof is `Verifier.Regular`: the cells that
    Rust decodes as base elements are such, and every point out of the domain passes the
    filter. The order of the exponents is a fact about the schedule (`ood_filter_exponents`). -/
  aggregation_rows_enforce_regular :
    (∀ x : Ef, pow2 x 64 = pow2 x 32 ↔ x.isBase) ∧
    (∀ (degree domain : Nat) (x : Ef), degree ≤ domain →
      (RecursiveVerifier.Outside degree domain x ↔ Verifier.outside true degree domain x)) ∧
    ∀ (check : BaseCheck) (s : WhirSchedule) (π : VerifierProof) (run : Run),
      (∀ i, i + 1 < s.rounds →
        s.logDegree - WhirSchedule.FOLD_LOG * (i + 1) ≤ s.domain (i + 1)) →
      (RecursiveVerifier.CheckRows check s π run ↔ Verifier.Regular s π run)

  /-- The recursive verifier for the statement in its cells, in a machine whose transcript is
  a sponge, with the rows `CheckRows` of a program for a proof with a policy `AGG_*`. The values
  of any such assignment pass every check of the native verifier, so `Verifier.Accepts` holds
  for this statement. There is no further hypothesis about the proof. `Accepts` is acceptance
  in the model with one whole path for each query and with the constraint without skips. The native
  Rust verifier accepts such a proof under two conditions:
  - no two of its openings yield a collision of the Merkle leaf or node hash
    (`openings_form_one_tree_or_collide`),
  - the selectors at its point, `markedAtPoint l restarts run.point`, have `SkipExact`. The value with
    `Native::absent` is then the one of the model (`native_skips_exact`). At a uniform point this
    fails with a probability below `2^-185`, which no claim states.

  Lean proves what the two named claims say. That Rust then accepts is read off its code, which is
  not modelled.

  `restarts` belongs to the machine of the verified proof, and `Verifier.Fits` checks it as
  `Key::description` does. It is empty for the generic machine. Both sides are more general
  than Rust. `s` is any schedule that is `WellFormed`, `description` is any digest, and the
  public words are any field elements. Rust derives the description from the `Key` and
  checks a typed `ZkVmId`. For the children the schedule and the description are those of
  `Child::key`.

  The converse is not claimed. The native verifier draws again after a point that its filter
  refuses, and this verifier has no witness for such a proof. -/
  recursive_verifier_sound :
    ∀ (check : BaseCheck) (l : Layout) (restarts : List Nat) (s : WhirSchedule)
      (description program : Digest) (words : Nat → Fp) (a : Assignment) (c : VerifierCells)
      (π : VerifierProof) (run : Run),
      RecursiveVerifier.Satisfies l restarts s description a c (fun i => Ef.ofBase (program.lane i))
        (fun i => Ef.ofBase (words i)) π run →
      RecursiveVerifier.CheckRows check s π run →
      Verifier.Checks true l restarts s description program words π run ∧
        Verifier.Accepts l restarts s description program words π

  /-- **Legacy programs only.** A program for a proof without a policy `AGG_*` does not have the
  rows `CheckRows`. These are the shrink programs in the chain of a single proof, and the fixed
  core that the L1 verifier pins. The core also verifies the last shrink proof of an aggregate.
  The bridge over a first proof lacks these rows too, but it is another verifier, and no claim
  is about it. The values of a legacy program pass every check of the native verifier but two
  (`Verifier.Checks` without `strict`): it takes the first point out of the domain without a
  filter, and some cells need not be base elements. Only if they pass these two as well
  (`Verifier.Regular`) does this claim give `Verifier.Accepts`. -/
  legacy_recursive_verifier_sound :
    ∀ (l : Layout) (restarts : List Nat) (s : WhirSchedule) (description program : Digest)
      (words : Nat → Fp) (a : Assignment) (c : VerifierCells) (π : VerifierProof) (run : Run),
      RecursiveVerifier.Satisfies l restarts s description a c (fun i => Ef.ofBase (program.lane i))
        (fun i => Ef.ofBase (words i)) π run →
      Verifier.Checks false l restarts s description program words π run ∧
        (Verifier.Regular s π run → Verifier.Accepts l restarts s description program words π)

  /-- The program that proves one verification again, for a proof with a policy `AGG_*`: the
  shrink proof of a leaf bridge and that of an aggregate. The leaf of a child in a batch is the
  outer statement of its proof.

  The cells of such a wrapper always have an inner statement in the base field: a program
  digest and nine public words. The outer statement is `outerStatement` of it, and the inner
  proof passes every check of the native verifier for it, as above.

  An outer statement does not determine the inner one by itself, because the outer key is a
  digest. If another inner statement has the same outer one, then its eight cells and those of
  the statement in the wrapper are a collision of `quaternaryLeaf8`. That nobody finds one is
  assumed.

  Three hypotheses are about the shrink program: the assignment satisfies the rows of the
  recursive verifier on a sponge (`RecursiveVerifier.Satisfies`), those of the compression
  (`ShrinkWrapper`), and those of the mode `Checks::Powers` (`ShrinkChecks`). They are assumed
  here, because this claim is about any machine. `restarts` belongs to the machine of the inner
  proof. It is empty for the generic machine. For the shrink programs of both aggregates
  `accepted_shrink_verifies_aggregate` has none of these hypotheses. -/
  shrink_wrapper_sound :
    (∀ s : Statement,
      let outer := outerStatement s.digest s.words
      let leaf := s.leaf quaternaryLeaf8
      outer 0 = leaf.zkvm ∧ (∀ i < 4, outer (1 + i) = leaf.key.lane i) ∧
        ∀ i : Fin 4, outer (5 + i) = leaf.hash i) ∧
    ∀ (l : Layout) (restarts : List Nat) (s : WhirSchedule) (description : Digest)
      (a : Assignment) (c : VerifierCells) (f : FoldRow) (π : VerifierProof) (run : Run)
      (outer : Nat → Fp),
      RecursiveVerifier.Satisfies l restarts s description a c (c.program a) (c.words a) π run →
      ShrinkWrapper a c f outer → ShrinkChecks s a f π run →
      ∃ (program : Digest) (words : Nat → Fp),
        ((∀ i < 4, c.program a i = Ef.ofBase (program.lane i)) ∧
          ∀ i < 9, c.words a i = Ef.ofBase (words i)) ∧
        (∀ i < 9, outer i = outerStatement program words i) ∧
        (Verifier.Checks true l restarts s description program words π run ∧
          Verifier.Accepts l restarts s description program words π) ∧
        ∀ (program' : Digest) (words' : Nat → Fp),
          (∀ i < 9, outer i = outerStatement program' words' i) →
          (program' = program ∧ ∀ i < 9, words' i = words i) ∨
          IsCollision quaternaryLeaf8
            (stepCells program fun k => words (1 + k), stepCells program' fun k => words' (1 + k))

  /-- **Legacy programs only.** The same for a proof without a policy `AGG_*`, such as the last
  shrink proof below the fixed core. The identifier and the hash of the public values are those
  of the inner statement. For every inner statement with the outer public words, either the
  inner proof passes the checks for it as in `legacy_recursive_verifier_sound`, or the eight
  cells of the wrapper and those of this statement are a collision of `quaternaryLeaf8`. Such a
  wrapper does not constrain the inner program and key to base elements, so nothing here says
  that such a statement exists. -/
  legacy_shrink_wrapper_sound :
    ∀ (l : Layout) (restarts : List Nat) (s : WhirSchedule) (description : Digest)
      (a : Assignment) (c : VerifierCells) (f : FoldRow) (π : VerifierProof) (run : Run)
      (outer : Nat → Fp),
      RecursiveVerifier.Satisfies l restarts s description a c (c.program a) (c.words a) π run →
      ShrinkWrapper a c f outer →
      (∀ i ∈ [0, 5, 6, 7, 8], c.words a i = Ef.ofBase (outer i)) ∧
      ∀ (program : Digest) (words : Nat → Fp),
        (∀ i < 9, outer i = outerStatement program words i) →
        (Verifier.Checks false l restarts s description program words π run ∧
          (Verifier.Regular s π run → Verifier.Accepts l restarts s description program words π)) ∨
        IsCollision quaternaryLeaf8
          (fun i => a (f.leaf + i), stepCells program fun k => words (1 + k))

  /-- An accepted trace of either key that absorbs the program of this key. For each child,
  with its statement `s` in the ports:
  - the identifier of `s` is eligible,
  - a proof `π k` with the run `run k` passes every check of the native verifier for `s`, under
    the key of the children, which has no restarts. So `Verifier.Accepts` holds. The native Rust
    verifier accepts such a proof under the two conditions of `recursive_verifier_sound`: no two of
    its openings yield a collision of the Merkle leaf or node hash, and the selectors at its point
    have `SkipExact`, because Rust skips blocks and the model does not.

  The nine public words are `4`, `AGGREGATE_VKEY_V1` and `aggregate_public_hash` of the leaves
  of exactly these statements.

  The one other hypothesis about the trace is `AbsorbsFull`: the program hash absorbs every chunk
  of the exported program at its position. As in `accepted_trace_commits`, the collision
  resistance of the sponge is what connects the digest of the key to it. There is no hypothesis
  about the rows of the program. That they are those of `verify` and `whir` with the mode
  `Checks::Digits`, at the transcript of each child, is proved from the chunks, and so is that
  each verifier reads the statement that the commitment reads. That the challenges are those of
  the sponge follows from the trace. -/
  accepted_aggregate_verifies_children : ∀ (T : Trace) (words : Nat → Fp),
    (T.Accepted machine2.layout machine2.restarts (fun i => Fp.ofNat (programHash2.getD i 0))
        words → T.AbsorbsFull machine2.layout aggregate2Program →
      ∃ (π : Nat → VerifierProof) (run : Nat → Run),
        VerifiesChildren (T.memory machine2.layout) words aggregate2ChildPorts π run) ∧
    (T.Accepted machine4.layout machine4.restarts (fun i => Fp.ofNat (programHash4.getD i 0))
        words → T.AbsorbsFull machine4.layout aggregate4Program →
      ∃ (π : Nat → VerifierProof) (run : Nat → Run),
        VerifiesChildren (T.memory machine4.layout) words aggregate4ChildPorts π run)

  /-- An accepted trace of `Layout::SHRINK_N20` that absorbs `Aggregate::SHRINK_PROGRAM` or
  `Aggregate4::SHRINK_PROGRAM`. Its public words are `outer`. There is an inner statement of a
  program digest and nine public words, and a proof `π` of it with the run `run`
  (`VerifiesProof`):
  - the first message of the verifier has this statement, in cells of the base field,
  - `outer` is its outer statement,
  - the proof passes every check of the native verifier for it, under the machine with its
    restarts, the schedule and the description of `Aggregate::KEY` or `Aggregate4::KEY`. So
    `Verifier.Accepts` holds, and the native Rust verifier accepts under the same two conditions as
    above: no collision between two openings, and `SkipExact` at the point of the proof,
  - any other inner statement with the same outer one gives a collision of `quaternaryLeaf8`.

  The inner program digest is part of the statement, and nothing here says that it is
  `KEY.program`. This follows from the last point if `outer` is the outer statement for
  `KEY.program`, unless there is a collision.

  As above, `AbsorbsFull` is the one other hypothesis about the trace. That the program has the
  rows of the verifier with the restarts of the key, those of the compression and the squarings
  of the mode `Checks::Powers` is proved from its chunks. -/
  accepted_shrink_verifies_aggregate : ∀ (T : Trace) (outer : Nat → Fp),
    (T.Accepted childLayout [] (fun i => Fp.ofNat (shrinkHash2.getD i 0)) outer →
        T.AbsorbsFull childLayout aggregate2ShrinkProgram →
      ∃ (program : Digest) (words : Nat → Fp) (π : VerifierProof) (run : Run),
        VerifiesProof machine2.layout machine2.restarts aggregateSchedule aggregate2Description
          (T.memory childLayout) childLayout.tapeIn outer program words π run) ∧
    (T.Accepted childLayout [] (fun i => Fp.ofNat (shrinkHash4.getD i 0)) outer →
        T.AbsorbsFull childLayout aggregate4ShrinkProgram →
      ∃ (program : Digest) (words : Nat → Fp) (π : VerifierProof) (run : Run),
        VerifiesProof machine4.layout machine4.restarts aggregateSchedule aggregate4Description
          (T.memory childLayout) childLayout.tapeIn outer program words π run)

end Rvm.Spec
