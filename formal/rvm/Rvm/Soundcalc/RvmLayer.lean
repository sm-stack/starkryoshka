import Rvm.Compiled.Verifier
import Rvm.Soundcalc.Whir
import Rvm.Verifier

/-! The error of one proof of the recursion machine, as in `soundcalc_wrapper/rvm.py` and
`aggregate_layer` of `aggregate.py`.

The schedules come from Rust, in `Compiled/Verifier`. The multiplicities `johnsonM` are choices
of `soundcalc` and literals here. A proof does not depend on them, and the bound holds for each
one in the strict regime.
From these this module computes the errors of the four schedules with two tables, and the kernel
checks that they are the fractions in `Compiled/Budget`. So these fractions are no longer inputs
of the argument. This module is constructive. -/
namespace Rvm.Soundcalc

open Soundness

/-- `RvmLayerSpec`: a schedule, the multiplicity of its analysis, the height and the number of
trees of round zero. Only machines with two trees are modelled. -/
structure RvmLayerSpec where
  schedule : WhirSchedule
  johnsonM : Nat
  rowLog : Nat
  treesR0 : Nat

/-- `AGG_BRIDGE_N22`: the bridge below a child, and the aggregate itself. -/
def aggBridgeN22Spec : RvmLayerSpec := ⟨Compiled.Verifier.Bridge.schedule, 11, 16, 2⟩
/-- `AGG_SHRINK_N20`: a child of an aggregate. -/
def aggShrinkN20Spec : RvmLayerSpec := ⟨Compiled.Verifier.Child.schedule, 4, 14, 2⟩
/-- `BRIDGE_N22`: the bridge of a single chain. -/
def singleBridgeN22Spec : RvmLayerSpec := ⟨Compiled.Verifier.SingleBridge.schedule, 17, 16, 2⟩
/-- `SHRINK_N20`: the frozen layer above a single bridge or an aggregate. -/
def shrinkN20Spec : RvmLayerSpec := ⟨Compiled.Verifier.Shrink.schedule, 6, 14, 2⟩

/-- All of them. -/
def rvmSpecs : List RvmLayerSpec :=
  [aggBridgeN22Spec, aggShrinkN20Spec, singleBridgeN22Spec, shrinkN20Spec]

namespace RvmLayerSpec

/-- `RVM_COL_LOG`: a table has `2^6` columns. -/
def COL_LOG : Nat := 6
/-- `RVM_STATEMENT`: elements of the first message. -/
def STATEMENT : Nat := 17
/-- `RVM_OPENINGS` and `RVM_AUX_OPENINGS`. -/
def OPENINGS : Nat := 84
def AUX_OPENINGS : Nat := 42
/-- `2^32` divides `P - 1`. -/
def TWO_ADICITY : Nat := 32

variable (s : RvmLayerSpec)

/-- The opening over `Ef`, with quaternary trees. -/
def config : WhirConfig := s.schedule.toSoundcalc s.johnsonM extSize TWO_ADICITY true

/-- The most bits of work of a round. -/
def maxWork : Nat := s.schedule.workBits.foldl max 0

/-- The same schedule with another multiplicity. -/
def withM (m : Nat) : RvmLayerSpec := { s with johnsonM := m }

end RvmLayerSpec

open RvmLayerSpec

/-! ## Errors -/

/-- `Terminal`: the last claims are batched with the powers of one challenge, the last polynomial
is opened at a random point, and so are the columns. -/
def terminalError (s : RvmLayerSpec) : Q :=
  overExt (s.config.queryCount (s.config.rounds - 1) + 2 * s.config.logDegrees s.config.rounds +
    OPENINGS)

/-- The error of the commitment: `aggregate_layer` calls it `pcs`. -/
def rvmPcsError (s : RvmLayerSpec) : Q := s.config.whirUnion + terminalError s

/-- `RVM-Zerocheck`: the batch of the constraints, the random row and the rounds. -/
def zerocheckError (rowLog : Nat) : Q := overExt (constraints - 1 + rowLog * (1 + degree))
/-- `RVM-LogUp`: the poles and the zeros of the cleared equation. -/
def logupError (rowLog : Nat) : Q :=
  overExt (2 * tupleDegree * (termsPerRow * 2 ^ rowLog + publicTerms))

/-- `analyze_rvm_layer(spec).union`. The most work of a round inflates every term. -/
def rvmLayerError (s : RvmLayerSpec) : Q :=
  (rvmPcsError s + zerocheckError s.rowLog + logupError s.rowLog) * inflation s.maxWork

/-- `rvmLayerError` for the multiplicity `m`. The kernel evaluates what does not depend on `m` once
for several of them. -/
def rvmLayerWith (s : RvmLayerSpec) (m : Nat) : Q :=
  (s.config.whirUnionWith m + terminalError s + zerocheckError s.rowLog + logupError s.rowLog) *
    inflation s.maxWork

theorem rvmLayerError_with (s : RvmLayerSpec) (m : Nat) :
    rvmLayerError (s.withM m) = rvmLayerWith s m := by
  rw [rvmLayerWith, ← WhirConfig.whirUnion_with]
  rfl

/-- `aggregate_layer`, without the imported error of the commitment in
`Soundness.aggregateLayerError`. -/
def aggregateLayerFromSpec (s : RvmLayerSpec) (l : Layout) : Q :=
  (rvmPcsError s + zerocheck l + logup l) * inflation s.maxWork

/-- An aggregate is a proof like any other of its height. -/
theorem aggregateLayerFromSpec_eq {s : RvmLayerSpec} {l : Layout} (h : l.rowLog = s.rowLog) :
    aggregateLayerFromSpec s l = rvmLayerError s := by
  unfold aggregateLayerFromSpec rvmLayerError zerocheck logup Layout.rows
  rw [h]
  rfl

/-- What `analyze_rvm_layer` checks. -/
def RvmLayerSpec.Valid (s : RvmLayerSpec) : Prop :=
  s.config.Valid ∧ s.treesR0 = 2 ∧ s.schedule.batchSize = s.treesR0 ∧
  1 ≤ s.rowLog ∧ s.schedule.logDegree = s.rowLog + COL_LOG ∧
  s.schedule.logDegree + s.schedule.logInvRate ≤ 32 ∧
  (∀ k ∈ s.schedule.foldingFactors, k ≤ 5) ∧
  (∀ w ∈ s.schedule.workBits, 0 < w ∧ w % 2 = 0 ∧ w ≤ 26) ∧
  rvmLayerError s ≤ limit

instance (s : RvmLayerSpec) : Decidable s.Valid := by unfold RvmLayerSpec.Valid; infer_instance

/-! ## Permutations of a recursive verifier -/

/-- Transcript blocks for a message of some elements of `Ef`, with twelve lanes each. -/
def blocks (elements : Nat) : Nat := (3 * elements + 11) / 12
/-- Empty blocks for the draws past the four that follow every message. -/
def extraBlocks (draws : Nat) : Nat := (draws + 3) / 4 - 1

/-- `transcript_permutations` with two trees. -/
def transcriptPermutations (s : RvmLayerSpec) : Nat :=
  let c := s.config
  -- Statement, roots, zerocheck and openings.
  blocks STATEMENT + s.treesR0 + s.rowLog * blocks degree + blocks OPENINGS +
    extraBlocks (1 + s.rowLog) + blocks AUX_OPENINGS +
  -- Claimed values, folds, roots with their samples and the last polynomial.
    (s.treesR0 + c.logDegree + 2 * (c.rounds - 1) + blocks (2 ^ c.logDegrees c.rounds)) +
  -- Work, positions and answers.
    (c.queries.map fun q => 1 + extraBlocks (1 + q) + blocks q).sum

/-- `merkle_permutations`: every query hashes its leaf and its path. A leaf of sixteen base
elements takes one permutation. Later leaves have extension elements. -/
def merklePermutations (s : RvmLayerSpec) : Nat :=
  let c := s.config
  ((List.range c.rounds).map fun i =>
    let lanes := if i = 0 then 2 ^ c.folding i else 3 * 2 ^ c.folding i
    let leaf := if i = 0 ∧ lanes = 16 then 1 else (lanes + 11) / 12
    (if i = 0 then s.treesR0 else 1) * c.queryCount i *
      (leaf + (c.logDomainSizes i - c.folding i) / 2)).sum

/-! ## The four schedules -/

/-- The sizes of the relation that enter these errors are those of its model: the constraints of
all chips and lookups, the degree of a round of the zerocheck, the lookup terms of a row and the
opened values of both tables. -/
theorem rvm_sizes_agree :
    constraints = Chips.COUNT + Bus.LOOKUPS ∧ degree = Verifier.DEGREE ∧
    termsPerRow = Bus.TERMS ∧ OPENINGS = Verifier.MAIN_OPENINGS ∧
    AUX_OPENINGS = Verifier.AUX_OPENINGS :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The codes of both heights: variables, inverse rates and domains of each round, and of the last
polynomial. -/
theorem rvm_rounds :
    (∀ s ∈ [aggBridgeN22Spec, singleBridgeN22Spec],
      (List.range 5).map s.config.logDegrees = [22, 18, 14, 10, 6] ∧
      (List.range 5).map s.config.logInvRates = [4, 6, 8, 10, 13] ∧
      (List.range 5).map s.config.logDomainSizes = [26, 24, 22, 20, 19]) ∧
    ∀ s ∈ [aggShrinkN20Spec, shrinkN20Spec],
      (List.range 4).map s.config.logDegrees = [20, 16, 12, 8] ∧
      (List.range 4).map s.config.logInvRates = [8, 10, 12, 15] ∧
      (List.range 4).map s.config.logDomainSizes = [28, 26, 24, 23] := by
  decide +kernel

theorem all_rvm_schedules_valid : ∀ s ∈ rvmSpecs, s.Valid := by decide +kernel

/-- Every round with queries has an even `log_inv_rate`. So `invRoot` is exact, and nothing in
these four errors is rounded. -/
theorem rvm_roots_exact : ∀ s ∈ rvmSpecs, ∀ i < s.config.rounds,
    s.config.roots i ^ 2 ≈ ((2 ^ s.config.logInvRates i : Nat) : Q) := by
  have even : ∀ s ∈ rvmSpecs, ∀ i < s.config.rounds, s.config.logInvRates i % 2 = 0 := by
    decide +kernel
  exact fun s hs i hi => (invRoot_tight _).1 (even s hs i hi)

theorem aggBridgeN22_derived : rvmLayerError aggBridgeN22Spec ≈ Compiled.Budget.aggBridgeN22 := by
  decide +kernel
theorem aggShrinkN20_derived : rvmLayerError aggShrinkN20Spec ≈ Compiled.Budget.aggShrinkN20 := by
  decide +kernel
theorem singleBridgeN22_derived :
    rvmLayerError singleBridgeN22Spec ≈ Compiled.Budget.singleBridgeN22 := by decide +kernel
theorem shrinkN20_derived : rvmLayerError shrinkN20Spec ≈ Compiled.Budget.shrinkN20 := by
  decide +kernel
theorem aggBridgePcs_derived : rvmPcsError aggBridgeN22Spec ≈ Compiled.Budget.aggBridgePcs := by
  decide +kernel
theorem maxWork_derived : aggBridgeN22Spec.maxWork = Compiled.Budget.work := by decide +kernel

/-- `aggregateLayerFromSpec` and `Soundness.aggregateLayerError` are the same number. -/
theorem aggregateLayerFromSpec_eqv (l : Layout) :
    aggregateLayerFromSpec aggBridgeN22Spec l ≈ aggregateLayerError l := by
  unfold aggregateLayerFromSpec aggregateLayerError
  rw [maxWork_derived]
  exact Q.mul_congr (Q.add_congr (Q.add_congr aggBridgePcs_derived (Q.eqv_refl _))
    (Q.eqv_refl _)) (Q.eqv_refl _)

/-- The aggregate layer of two children, from the schedule and the layout of `Aggregate::KEY`. -/
theorem aggregateLayer2_derived :
    aggregateLayerFromSpec aggBridgeN22Spec Compiled.Two.machine.layout ≈
      Compiled.Budget.aggregateLayer2 ∧
    aggregateLayerFromSpec aggBridgeN22Spec Compiled.Two.machine.layout ≤ layerLimit :=
  ⟨Q.eqv_trans (aggregateLayerFromSpec_eqv _) aggregate2_layer_exact.2.1,
    (Q.eqv_le_iff (aggregateLayerFromSpec_eqv _)).2 aggregate2_layer_exact.2.2.1⟩

/-- The aggregate layer of four children, in the same way. -/
theorem aggregateLayer4_derived :
    aggregateLayerFromSpec aggBridgeN22Spec Compiled.Four.machine.layout ≈
      Compiled.Budget.aggregateLayer4 ∧
    aggregateLayerFromSpec aggBridgeN22Spec Compiled.Four.machine.layout ≤ layerLimit :=
  ⟨Q.eqv_trans (aggregateLayerFromSpec_eqv _) aggregate4_layer_exact.2.1,
    (Q.eqv_le_iff (aggregateLayerFromSpec_eqv _)).2 aggregate4_layer_exact.2.2.1⟩

/-- The multiplicity of both schedules of an aggregate gives a smaller error than every other one
up to 32. -/
theorem agg_johnson_m_optimal :
    (∀ m < 32, m + 1 ≠ 11 →
      rvmLayerError aggBridgeN22Spec < rvmLayerError (aggBridgeN22Spec.withM (m + 1))) ∧
    ∀ m < 32, m + 1 ≠ 4 →
      rvmLayerError aggShrinkN20Spec < rvmLayerError (aggShrinkN20Spec.withM (m + 1)) := by
  have first : ∀ m < 32, m + 1 ≠ 11 →
      rvmLayerWith aggBridgeN22Spec 11 < rvmLayerWith aggBridgeN22Spec (m + 1) := by decide +kernel
  have second : ∀ m < 32, m + 1 ≠ 4 →
      rvmLayerWith aggShrinkN20Spec 4 < rvmLayerWith aggShrinkN20Spec (m + 1) := by decide +kernel
  simp only [← rvmLayerError_with] at first second
  exact ⟨first, second⟩

/-- A child costs 201 transcript blocks and 1434 permutations for its paths. The machines of both
aggregates have the blocks of their children and one more, a restart at the start of each child
but the first, and the paths of their children with two permutations for each chain key and each
step of the commitment: one step for two children and two for four. -/
theorem aggregate_permutations_exact :
    let blocks := transcriptPermutations aggShrinkN20Spec
    let paths := merklePermutations aggShrinkN20Spec
    (blocks = 201 ∧ paths = 1434) ∧
    (Compiled.Two.machine.restarts = [blocks] ∧
      Compiled.Two.machine.layout.transcript = 2 * blocks + 1 ∧
      Compiled.Two.machine.layout.chain = 2 * paths + 2 * (2 + 1)) ∧
    Compiled.Four.machine.restarts = [blocks, 2 * blocks, 3 * blocks] ∧
      Compiled.Four.machine.layout.transcript = 4 * blocks + 1 ∧
      Compiled.Four.machine.layout.chain = 4 * paths + 2 * (4 + 2) := by
  decide +kernel

/-- The same numbers for all four schedules. Work does not change them. -/
theorem rvm_permutations :
    rvmSpecs.map transcriptPermutations = [202, 201, 202, 201] ∧
    rvmSpecs.map merklePermutations = [2678, 1434, 2678, 1434] := by
  decide +kernel

end Rvm.Soundcalc
