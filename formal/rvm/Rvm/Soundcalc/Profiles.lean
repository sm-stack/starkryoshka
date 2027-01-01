import Rvm.Soundcalc.BinaryWhir
import Rvm.Soundcalc.RvmLayer

/-! Every other fraction of `Compiled/Budget`: first proofs, clients and the last two layers.

- First proofs follow `link_terms` of `track2.py`, `air_terms` of `track3.py` and `track4.py`, and
  `dedicated` of `leanpcs.py`, all in `soundcalc/soundcalc_wrapper`. Their schedules come from
  Rust, in `Compiled/Verifier`.
- Clients follow `gkr_keccak.py` and `compose` of `leanpcs.py`.
- The fixed circuit n19 and the verifier n17 follow `beep.py` and `vmless_core.py`. The theorems
  behind these two are in `tarn/l1-verifier/soundness`: `sound` in `BeepVmless/Schedules.lean`,
  and `core_n19` and `outer_n17` in `BeepVmlessSoundness.lean`.

With `Rvm.Soundcalc.RvmLayer` no fraction of `Budget` is an input any more. The sizes of each
relation, its degrees and the multiplicities are literals. That they describe the proof of a
profile is not proved, and neither are the theorems of the papers. This module is constructive. -/
namespace Rvm.Soundcalc

open Soundness RvmLayerSpec

/-! ## First proofs

A first proof opens two pairs of tables with the same schedule. `RvmLayerSpec` has what the
analysis of one pair needs. -/

/-- `track2.N25`, `track2.N26` and `track3.N22`, with the work of a single chain. -/
def dualN25 : RvmLayerSpec := ⟨Compiled.Verifier.DualN25.schedule, 15, 19, 2⟩
def dualN26 : RvmLayerSpec := ⟨Compiled.Verifier.DualN26.schedule, 15, 20, 2⟩
def dualN22 : RvmLayerSpec := ⟨Compiled.Verifier.DualN22.schedule, 24, 16, 2⟩
/-- `track2.AGG4_N25` and `track2.AGG4_N26`, with the work below an aggregate of four. -/
def dualN25Work18 : RvmLayerSpec := ⟨Compiled.Verifier.DualN25Work18.schedule, 8, 19, 2⟩
def dualN26Work22 : RvmLayerSpec := ⟨Compiled.Verifier.DualN26Work22.schedule, 10, 20, 2⟩

/-- All of them. -/
def dualSpecs : List RvmLayerSpec := [dualN25, dualN26, dualN22, dualN25Work18, dualN26Work22]

/-- The checks of one pair: those of `WHIR` and `profiles.analyze`, among them an even height of
every quaternary tree, and two tables of `2^rowLog` rows. -/
def DualValid (s : RvmLayerSpec) : Prop :=
  s.config.Valid ∧ s.treesR0 = 2 ∧ s.schedule.batchSize = s.treesR0 ∧
    s.schedule.logDegree = s.rowLog + COL_LOG

instance (s : RvmLayerSpec) : Decidable (DualValid s) := by unfold DualValid; infer_instance

theorem dual_schedules_valid : ∀ s ∈ dualSpecs, DualValid s := by decide +kernel

/-- Both pairs, and events of `n` elements of `Ef`, with the most work of a round on all terms. -/
def dualError (s : RvmLayerSpec) (n : Nat) : Q :=
  (2 * s.config.whirUnion + overExt n) * inflation s.maxWork

/-- `terminal`: the last batch and polynomial of one pair, and the opened values. -/
def dualTerminal (s : RvmLayerSpec) : Nat :=
  s.config.queryCount (s.config.rounds - 1) + 2 * s.config.logDegrees s.config.rounds + 128

/-- The events of `leanpcs.dedicated`, for `rows` rows with lookups and some equality checks. -/
def dedicatedEvents (s : RvmLayerSpec) (rows equalities : Nat) : Nat :=
  -- Two lookup arguments with tuples of degree 192.
  4 * 192 * (termsPerRow * rows + publicTerms) +
  -- The batch of the nodes, their evaluation and the equalities.
    (rows - 1) + (126 + 4) + equalities * (63 + 2) +
  -- Zerocheck, opening batch and the last equations of both pairs.
    (4096 + s.rowLog * (1 + degree)) + 512 + 2 * dualTerminal s

/-- `leanpcs.dedicated`. -/
def dedicatedError (s : RvmLayerSpec) (rows equalities : Nat) : Q :=
  dualError s (dedicatedEvents s rows equalities)

/-- All rows of a table. -/
def height (s : RvmLayerSpec) : Nat := 2 ^ s.rowLog

/-- `link_terms`: the events of `dedicated` with 79 equality checks (`EQUALITY_CHECKS`), and the
opening of the guest bytecode. -/
def leanVmError (s : RvmLayerSpec) : Q := dedicatedError s (height s) 79 + bytecodeError

/-- `air_terms` of ZisK and SP1: one bus with `ports` ports in each row, and a zerocheck with some
constraints. -/
def busError (s : RvmLayerSpec) (ports checks : Nat) : Q :=
  dualError s (2 * 2 * (ports * height s) + (checks - 1 + s.rowLog * (1 + degree)) + 4 * OPENINGS +
    2 * dualTerminal s)

/-- `track3.air_terms`: 24 ports, and 64 checks with 14 of the bus. -/
def ziskError : Q := busError dualN22 24 (64 + 14)
/-- `track4.air_terms`: `TERMS` ports in groups of seven, and 82 other checks. -/
def sp1Error (s : RvmLayerSpec) : Q :=
  let terms := 24 + 16 + 16 + 43 + 13 + 12 + 1
  busError s terms (64 + 16 + 2 + (terms + 6) / 7)

/-- `dedicated(profile)` for leanPCS, with its default number of equality checks. -/
def leanPcsError (s : RvmLayerSpec) : Q :=
  dedicatedError s (height s) (3 + 1 + 3 + 24 + 26 + 28 + 3 * 21)

/-- `INDEXED_N25` and `INDEXED_N25_RATE4`: active rows and equality checks. -/
def indexedFirst (s : RvmLayerSpec) : Rate → Q
  | .rate16 => dedicatedError s 410331 103
  | .rate4 => dedicatedError s 458106 110

/-- `MATERIALIZED`: active rows and equality checks for depth 32. The rows are measured for n25
only, and an n26 table counts all of its rows. -/
def depth32First (s : RvmLayerSpec) (rate : Rate) : Q :=
  let (active, equalities) := match rate with
    | .rate16 => (306810, 91)
    | .rate4 => (334014, 112)
  dedicatedError s (if s.rowLog = 19 then active else height s) equalities

/-- `EQUALITY_CAP`, the most equality checks of a gkr-keccak verifier at full height. -/
def EQUALITY_CAP : Nat := 160

def fullHeightFirst (s : RvmLayerSpec) : Q := dedicatedError s (height s) EQUALITY_CAP

private theorem overExt_le {n n' : Nat} (h : n ≤ n') : overExt n ≤ overExt n' :=
  Nat.mul_le_mul_right _ h

/-- Fewer rows and fewer equality checks have a smaller error. So `fullHeightFirst` covers every
verifier that fits the table and has at most `EQUALITY_CAP` checks. -/
theorem dedicatedError_mono (s : RvmLayerSpec) {rows rows' equalities equalities' : Nat}
    (hr : rows ≤ rows') (he : equalities ≤ equalities') :
    dedicatedError s rows equalities ≤ dedicatedError s rows' equalities' := by
  refine Q.mul_le_mul_right (Q.add_le_add (Q.le_refl _) (overExt_le ?_)) _
  have := Nat.mul_le_mul_left termsPerRow hr
  unfold dedicatedEvents
  omega

/-- The multiplicity enters a first proof only with `whirUnion`. With more work, 8 and 10 give a
smaller union than every other one up to 32. -/
theorem dual_johnson_m_optimal :
    (∀ m < 32, m + 1 ≠ 8 →
      dualN25Work18.config.whirUnion < (dualN25Work18.withM (m + 1)).config.whirUnion) ∧
    ∀ m < 32, m + 1 ≠ 10 →
      dualN26Work22.config.whirUnion < (dualN26Work22.withM (m + 1)).config.whirUnion := by
  have first : ∀ m < 32, m + 1 ≠ 8 → dualN25Work18.config.whirUnionWith 8 <
      dualN25Work18.config.whirUnionWith (m + 1) := by decide +kernel
  have second : ∀ m < 32, m + 1 ≠ 10 → dualN26Work22.config.whirUnionWith 10 <
      dualN26Work22.config.whirUnionWith (m + 1) := by decide +kernel
  simp only [← WhirConfig.whirUnion_with] at first second
  exact ⟨first, second⟩

/-! ## Clients of gkr-keccak

An event of a sumcheck or of a batch has a degree, and its error is this degree over `2^192`. -/

/-- The degrees that depend on the circuit. The others are in `degrees`. -/
structure KeccakShape where
  /-- Variables of a layer of the circuit. -/
  vars : Nat
  /-- `digest identity`. -/
  digest : Nat
  /-- `wiring identity`. -/
  wiring : Nat
  /-- `constraint powers`. -/
  powers : Nat
  /-- `wiring lane powers`. -/
  lanes : Nat
  /-- `witness sumcheck`. -/
  witness : Nat
  /-- `combined sumcheck`. -/
  combined : Nat

/-- The terms of `piop_terms`, in its order. -/
def KeccakShape.degrees (s : KeccakShape) : List Nat :=
  [s.digest, 24 * 3 * (s.vars + 3), 2 * 6, 24 * 4, 5, s.wiring, s.powers, 3 * s.vars, s.lanes, 2,
    s.witness, 8, 3 * 8, 31 - 1, 2, 1, s.combined]

/-- `piop_terms(32)`, with 12 variables. -/
def piopTerms : List Nat := KeccakShape.degrees ⟨12, 12 + 2, 12, 72, 29, 2 * 12, 2 * 14⟩

/-- `blueprint_dimensions(2^b)`: the variables of a word and of the commitment. -/
def wordVars (b : Nat) : Nat := b + if b < 8 then 6 else 5
def committedVars (b : Nat) : Nat := wordVars b + if wordVars b < 15 then 4 else 3

/-- `blueprint_terms(2^b)` with `perRow` equations in each row. The last term batches outputs. -/
def blueprintTerms (perRow b : Nat) : List Nat :=
  KeccakShape.degrees ⟨b + 6, b + 6 + 5, 6, perRow * 2 ^ b - 1, 31, 2 * wordVars b,
    2 * (committedVars b - 2)⟩ ++ [1]

/-- `indexed_terms(2^b, index)`. It has twelve more equations in each row than `blueprint_terms`
and the terms of the public incidence reduction. -/
def indexedTerms (b index : Nat) : List Nat :=
  let factored := if 12 < b then 1 else 0
  blueprintTerms (32 + 32 + 64 + 12 + 3) b ++
    [1, b, 79 - 1, 1, (11 + factored) * index, 23 - 1, (8 + factored) * index, 2, 2 * index]

/-- The variables of the paired opening in `indexed_client`. -/
def indexedVars (b index : Nat) : Nat := max (committedVars b) (index + 1)

/-- `indexed_client(2^b, index, rate)`: a batch of `2^b` and a public table of `2^index`. -/
def indexedClient (rate : Rate) (b index : Nat) : Q :=
  overBinary (indexedTerms b index).sum + pairedError rate (indexedVars b index)

/-- The client of `compose` for depth 32, with one opening of 16 variables. -/
def depth32Client (rate : Rate) : Q := overBinary piopTerms.sum + openingError rate 16

/-- The supported shape with the largest error, a batch of `2^13` with a table of `2^20` for
`RATE16`, and the largest shape for `RATE4`. -/
def worstShape : Rate → Nat × Nat
  | .rate16 => (13, 20)
  | .rate4 => (16, 26)

/-- The client at full height: the largest error of all supported shapes. -/
def fullHeightClient (rate : Rate) : Q := indexedClient rate (worstShape rate).1 (worstShape rate).2

/-- The largest batch whose commitment has at most `n` variables. -/
private def largestBatch (n : Nat) : Nat :=
  ((List.range 11).map (6 + ·)).foldl (fun top b => if committedVars b ≤ n then b else top) 6

/-- The error of the opening depends only on its size, so one shape decides each size. -/
private theorem shape_le : ∀ i < 11, ∀ j < 11,
    let n := indexedVars (6 + i) (16 + j)
    (17 ≤ n ∧ n < 17 + 11) ∧
      (indexedTerms (6 + i) (16 + j)).sum ≤ (indexedTerms (largestBatch n) (n - 1)).sum := by
  decide +kernel

private theorem sizes_le : ∀ i < 11, ∀ rate ∈ [Rate.rate16, Rate.rate4],
    overBinary (indexedTerms (largestBatch (17 + i)) (17 + i - 1)).sum + pairedError rate (17 + i) ≤
      fullHeightClient rate := by
  decide +kernel

/-- All 121 supported shapes: batches from `2^6` to `2^16` and public tables from `2^16` to
`2^26`. The client at full height has at least the error of each one, and it is one of them. -/
theorem fullHeightClient_is_max (rate : Rate) :
    (∀ b index, 6 ≤ b → b ≤ 16 → 16 ≤ index → index ≤ 26 →
      indexedClient rate b index ≤ fullHeightClient rate) ∧
    ∃ b index, (6 ≤ b ∧ b ≤ 16) ∧ (16 ≤ index ∧ index ≤ 26) ∧
      indexedClient rate b index = fullHeightClient rate := by
  constructor
  · intro b index hb hb' hi hi'
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hb
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    obtain ⟨⟨low, high⟩, le⟩ := shape_le i (by omega) j (by omega)
    unfold indexedClient
    generalize indexedVars (6 + i) (16 + j) = n at low high le ⊢
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le low
    exact Q.le_trans (Q.add_le_add_right (overBinary_le le) _)
      (sizes_le k (by omega) rate (by cases rate <;> simp only [List.mem_cons, true_or, or_true]))
  · refine ⟨_, _, ?_, ?_, rfl⟩ <;> cases rate <;> decide

/-! ## Clients of leanPCS -/

/-- The client of `leanpcs.compose` with `2^22` rows: two readings of `W` at `alpha`, two of `W` and
of `T` at each of `s`, `t` and `r`, and three openings. -/
def leanPcsClient (rate : Rate) : Q :=
  overBinary (2 * (3 * 2 ^ 24 + 4) + 4 * (2 ^ 25 + 2 + 1)) +
    Q.sum ([22 + 4, 22 + 2, 22 + 6].map (openingError rate))

/-! ## The fixed circuit n19 and the verifier n17

`tarn/l1-verifier/soundness` bounds two BEEP games with Mathlib. `sound` in
`BeepVmless/Schedules.lean` bounds the game of either schedule, and `core_n19` and `outer_n17` in
`BeepVmlessSoundness.lean` give the fractions in `Pins.lean`. `exact_core` and `exact_outer` in
`Budget.lean` there only evaluate these fractions, and so does this section. The names are those of
`Params.lean`. -/

namespace Beep

/-- `2^listLog`, the proved size of a list. -/
def LIST : Nat := 2 ^ 96
/-- `deep`, the points out of the domain of a round. -/
def DEEP : Nat := 4

/-- One of the two rounds of a game. -/
structure Round where
  /-- `width`, the dimension of the code. -/
  width : Nat
  folds : Nat
  /-- `domainLog`. -/
  domainLog : Nat
  /-- `agree`, the agreement of a word with a codeword in the list. -/
  agree : Nat
  queries : Nat
  /-- Bits of work before the queries. -/
  work : Nat
  /-- `e0` and `e1` of `Domains.lean`, the constant of the chain of folds. -/
  chain : Nat

namespace Round

variable (r : Round)

/-- Two codewords of the list agree at all points out of the domain. -/
def pretend : Q :=
  ⟨LIST * (LIST * (r.width - 1 + r.folds) ^ DEEP), extSize ^ DEEP, by decide +kernel⟩

/-- `round_term`. -/
def fold : Q :=
  (r.folds : Q) * (2 * r.pretend + overExt (2 + (2 ^ r.domainLog - r.agree + 1) + r.chain))

/-- All queries hit the agreement. -/
def query : Q := ⟨(r.agree - 1) ^ r.queries, 2 ^ r.work * (2 ^ r.domainLog) ^ r.queries,
  Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (Nat.two_pow_pos _))⟩

/-- `domain_err`: the random domain is bad. It has 63 bits for each point, and at most eight
collisions. -/
def domain : Q :=
  Q.pow2 258 + ⟨(2 ^ r.domainLog) ^ (2 * (8 + 1)), 2 ^ (63 * (8 + 1)), Nat.two_pow_pos _⟩

def error : Q := r.pretend + r.fold + r.query + r.domain

/-- The condition on `chain`. -/
def ChainCovers : Prop :=
  extSize ^ 3 * (LIST ^ 3 * (r.width - 1 + r.folds) ^ DEEP) ≤ r.chain ^ 3 * extSize ^ DEEP

instance : Decidable r.ChainCovers := by unfold ChainCovers; infer_instance

end Round

/-- The first round of both games, for some folds and some work. -/
def first (folds work : Nat) : Round := ⟨2 ^ 12, folds, 22, 20000, 14, work, 2 ^ 49⟩
/-- The second round of both games. -/
def second : Round := ⟨2 ^ 7, 5, 21, 942, 10, 21, 2 ^ 42⟩

/-- `beep_terms` and `terminal_terms`, for a PIOP with `piop` events. -/
def error (r : Round) (piop : Nat) : Q :=
  r.error + second.error +
    overExt (piop + (1 + DEEP + r.queries - 1) + ((DEEP + second.queries) + 2 * 7))

/-- `fixedCost` of `Budget.lean`, which is 11,796,795. That is no number of events but the summed
degree budget of 83 root events: 72 rounds of degree four and nine last steps of degree three in the
eight layers of GKR, and two events of LogUp, for a bus with 40 terms of degree 18 in each of `2^13`
rows. They are not in the BEEP game. `core_n19` adds `fixedCost / |Ef|` to the bound of the game,
and `composed` takes the 83 events as hypotheses. -/
def fixedCost : Nat := 72 * 4 + 9 * 3 + 2 * 18 * (40 * 2 ^ 13)

/-- `core_terms`: the game with 69 constraints, 13 rounds of degree nine and 84 openings, and
`fixedCost`. -/
def coreError : Q := error (first 7 24) (69 - 1 + 9 * 13 + 84 + fixedCost)

/-- `outer_terms`: 200 constraints, 11 rounds of degree eight with their points, and a functional
of degree 320 with two more coins. -/
def outerError : Q := error (first 5 22) (200 - 1 + 11 + 11 * 8 + (320 + 1 + 1))

theorem chains_cover : ∀ r ∈ [first 7 24, first 5 22, second], r.ChainCovers := by decide +kernel

end Beep

theorem fixedN19_derived : Beep.coreError ≈ Compiled.Budget.fixedN19 := by decide +kernel
theorem stageBN17_derived : Beep.outerError ≈ Compiled.Budget.stageBN17 := by decide +kernel

/-! ## All of `Budget` -/

/-- The errors of every admitted profile, in the order of `_profiles` in `aggregate.py`. Python
makes the same lists for two pairs of schedules. Here the names are literals, because the kernel
is slow at joining strings. -/
def derivedProfiles : List Spec.BudgetProfile := [
  ⟨"leanVM", leanVmError dualN25, 0⟩,
  ⟨"ZisK", ziskError, 0⟩,
  ⟨"SP1 v2", sp1Error dualN26, 0⟩,
  ⟨"leanPCS Rate16", leanPcsError dualN25, 0⟩,
  ⟨"leanPCS Rate4", leanPcsError dualN26, 0⟩,
  ⟨"gkr-keccak indexed Rate16 N25", indexedFirst dualN25 .rate16, indexedClient .rate16 12 18⟩,
  ⟨"gkr-keccak indexed Rate4 N25", indexedFirst dualN25 .rate4, indexedClient .rate4 12 18⟩,
  ⟨"gkr-keccak depth 32 Rate16 N25", depth32First dualN25 .rate16, depth32Client .rate16⟩,
  ⟨"gkr-keccak full height Rate16 N25", fullHeightFirst dualN25, fullHeightClient .rate16⟩,
  ⟨"gkr-keccak depth 32 Rate16 N26", depth32First dualN26 .rate16, depth32Client .rate16⟩,
  ⟨"gkr-keccak full height Rate16 N26", fullHeightFirst dualN26, fullHeightClient .rate16⟩,
  ⟨"gkr-keccak depth 32 Rate4 N25", depth32First dualN25 .rate4, depth32Client .rate4⟩,
  ⟨"gkr-keccak full height Rate4 N25", fullHeightFirst dualN25, fullHeightClient .rate4⟩,
  ⟨"gkr-keccak depth 32 Rate4 N26", depth32First dualN26 .rate4, depth32Client .rate4⟩,
  ⟨"gkr-keccak full height Rate4 N26", fullHeightFirst dualN26, fullHeightClient .rate4⟩,
  ⟨"leanVM, more work", leanVmError dualN25Work18, 0⟩,
  ⟨"SP1 v2, more work", sp1Error dualN26Work22, 0⟩,
  ⟨"leanPCS Rate16, more work", leanPcsError dualN25Work18, 0⟩,
  ⟨"leanPCS Rate4, more work", leanPcsError dualN26Work22, 0⟩,
  ⟨"gkr-keccak indexed Rate16 N25, more work", indexedFirst dualN25Work18 .rate16,
    indexedClient .rate16 12 18⟩,
  ⟨"gkr-keccak indexed Rate4 N25, more work", indexedFirst dualN25Work18 .rate4,
    indexedClient .rate4 12 18⟩,
  ⟨"gkr-keccak depth 32 Rate16 N25, more work", depth32First dualN25Work18 .rate16,
    depth32Client .rate16⟩,
  ⟨"gkr-keccak full height Rate16 N25, more work", fullHeightFirst dualN25Work18,
    fullHeightClient .rate16⟩,
  ⟨"gkr-keccak depth 32 Rate16 N26, more work", depth32First dualN26Work22 .rate16,
    depth32Client .rate16⟩,
  ⟨"gkr-keccak full height Rate16 N26, more work", fullHeightFirst dualN26Work22,
    fullHeightClient .rate16⟩,
  ⟨"gkr-keccak depth 32 Rate4 N25, more work", depth32First dualN25Work18 .rate4,
    depth32Client .rate4⟩,
  ⟨"gkr-keccak full height Rate4 N25, more work", fullHeightFirst dualN25Work18,
    fullHeightClient .rate4⟩,
  ⟨"gkr-keccak depth 32 Rate4 N26, more work", depth32First dualN26Work22 .rate4,
    depth32Client .rate4⟩,
  ⟨"gkr-keccak full height Rate4 N26, more work", fullHeightFirst dualN26Work22,
    fullHeightClient .rate4⟩]

/-- The derived errors of a name. An unknown one has an error of one. -/
def derived (name : String) : Spec.BudgetProfile :=
  (derivedProfiles.find? (·.name = name)).getD ⟨name, 1, 1⟩

def derivedFirst (name : String) : Q := (derived name).first
/-- The client error of an admitted profile. It is zero if the profile covers the wrapper alone. -/
def derivedClient (name : String) : Q := (derived name).client

/-- The client error of `leanpcs_end_to_end`. `Budget` has these profiles under the names of the
admitted ones, whose client error is zero. So no function of the name alone gives both. -/
def derivedEndToEnd (name : String) : Q :=
  if name = "leanPCS Rate16" ∨ name = "leanPCS Rate16, more work" then leanPcsClient .rate16
  else if name = "leanPCS Rate4" ∨ name = "leanPCS Rate4, more work" then leanPcsClient .rate4
  else 1

open Compiled.Budget in
/-- Every profile of `Budget` has the derived errors. -/
theorem all_profiles_derived :
    (∀ p ∈ admitted2 ++ admitted4,
      p.first ≈ derivedFirst p.name ∧ p.client ≈ derivedClient p.name) ∧
    ∀ p ∈ leanpcsClient ++ leanpcsClientMoreWork,
      p.first ≈ derivedFirst p.name ∧ p.client ≈ derivedEndToEnd p.name := by
  decide +kernel

open Compiled.Budget in
/-- Every other fraction of `Budget`. -/
theorem all_layers_derived :
    (rvmLayerError aggBridgeN22Spec ≈ aggBridgeN22 ∧ rvmLayerError aggShrinkN20Spec ≈ aggShrinkN20 ∧
      rvmLayerError singleBridgeN22Spec ≈ singleBridgeN22 ∧
      rvmLayerError shrinkN20Spec ≈ shrinkN20 ∧ rvmPcsError aggBridgeN22Spec ≈ aggBridgePcs) ∧
    (aggregateLayerFromSpec aggBridgeN22Spec Compiled.Two.machine.layout ≈ aggregateLayer2 ∧
      aggregateLayerFromSpec aggBridgeN22Spec Compiled.Four.machine.layout ≈ aggregateLayer4) ∧
    Beep.coreError ≈ fixedN19 ∧ Beep.outerError ≈ stageBN17 :=
  ⟨⟨aggBridgeN22_derived, aggShrinkN20_derived, singleBridgeN22_derived, shrinkN20_derived,
    aggBridgePcs_derived⟩, ⟨aggregateLayer2_derived.1, aggregateLayer4_derived.1⟩,
    fixedN19_derived, stageBN17_derived⟩

end Rvm.Soundcalc
