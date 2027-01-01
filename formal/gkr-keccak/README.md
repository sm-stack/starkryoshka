# GKR-Keccak proofs

This package uses Lean 4.36.0 and Std with no Lake dependencies. Run
`lake build` and `lake env lean Audit.lean` here. The root prints the
axioms of each exported theorem. The standalone audit reads the elaborated
environment rather than the sources, so it also checks cache hits. It
assigns every module a phase and runs `collectAxioms` on each of its
constants, including private helpers and generated lemmas. `sorryAx` and
custom axioms are rejected everywhere. Phases 2 and 3 allow only `propext`
and `Quot.sound`. Phase 1 also allows `Classical.choice`, except in the
constructive `Collision` and `Frontier` modules, and only the gadget and
entry proofs (`GadgetProofs`, `Layout`) may use Lean 4.36's
native LRAT checks `_native.bv_decide.ax_…`. The audit checks their name
and type (`verifyBVExpr expression certificate = true`), and that the
named theorem depends on the check. These Phase 1 checks trust Lean's
native evaluator. The `.lean` files under `GkrKeccak/` must be exactly the
imported library modules, so no unimported source escapes the audit.
Every public theorem written in the sources must appear exactly once in
the root's `#print axioms` list, read with comments removed. Outside
comments, no source may contain `axiom`, `sorry`, `admit`,
`native_decide`, `unsafe`, `implemented_by`, `debug.skipKernelTC`, a name
starting with `addDecl` or `elab`, `addAndCompile`, `modifyEnv`,
`run_cmd`, `run_elab`, `run_meta`, `#eval`, `initialize` or
`builtin_initialize`.

## Phase 1 · Compiled gadgets, frontier and layout

From the repository root, run
`cargo test --locked --release -p starkryoshka-gkr-keccak lean_export_in_sync`
to compile the EDSL fixtures and compare the constraints and cell addresses
byte for byte. Set `UPDATE_LEAN_EXPORTS=1` on that command to regenerate
`GkrKeccak/Compiled` after an intentional change. Review the diff and rerun
both Lean commands.

- `Blueprint` models all eleven word constraints. `GadgetProofs` checks
  arithmetic, comparisons, both selector layouts, the four write bits
  of a depth-four append and a three-input XOR packed with a literal into
  a public pin against the exported lists. Both `lean_export_in_sync` and
  `compiled_fixtures_cover_constraints` check that these fixtures use
  every constructor.
- `Collision` defines a pair of distinct inputs with equal output and
  `Extracted`, the guarantee of one extractor run. A constructive
  pigeonhole shows that every compressing map on bit vectors, including
  256-bit digests, has such a pair, so a bare `∨ Collision` conclusion is
  trivially true. The binding results are therefore stated as computable
  extractors.
- `Frontier` pairs adjacent leaves and pads missing subtrees with their
  level's empty digest. The induction allows stale unused slots.
  `extractFrontierCollision` compares two frontier openings. It returns the
  two committed root-count pairs if they differ, and otherwise the first
  child pair, from the root down, whose parents agree.
  `extract_frontier_collision_sound` proves that for equal count
  commitments a returned pair collides under the count hash or the node
  compression, and that no result means equal counts and leaves. The
  `∨ Collision` theorems and the earlier injective form are corollaries.
  `bound_not_injective` shows that no digest width satisfies the injective
  hypothesis.
- `Layout` checks both entry encodings, field recovery, padding exclusion,
  output addressing and the product widths used for sumcheck.
- `ZkLayout` proves address separation and equality-weight cancellation.
  At log batch 6 the rounded mask prefix is 2,080 and the limb size is
  2,048. The model follows the minimum in `binding.rs`. The raw prefix
  fits at every larger supported batch.

The exporter pins the selected compiled fixtures. The constraint semantics,
frontier algorithm and memory formulas are hand-written models.

## Phase 2 · Conditional perfect honest-verifier simulation

Fix the public statement, the honest challenges and queries for one opening,
and a nonzero arithmetic multiplier. Subtract the fixed public table's
contribution. Under the hypotheses below, the modeled joint arithmetic and
opening view has exactly the same distribution for every valid witness
and for the witness-free `idealSim`.

- `Char2Field` provides characteristic-two arithmetic, a three-limb basis
  and explicit bijections. A permutation of any complete, duplicate-free
  list of draws preserves the exact count of every Boolean event, including
  each decidable transcript equality.
  `GF2` and `GF8`, which is GF(2)[x] / (x³ + x + 1), are instances of the
  field class and of the basis (`char2_ext3_nonvacuous`, `GF8.extension`), so
  these hypotheses are not contradictory. They are not the field of the
  protocol, GF(2^192), for which no instance is proved.
- `SumcheckZk` proves the Boolean suffix sums of the mask recurrence,
  pointwise polynomial coupling, the running claims for any round count
  and the masked chi identity. Each free coefficient is translated by
  the private difference divided by the multiplier.
- `OpeningZk` models 32 even and 32 odd lanes. Low even rows interpolate
  the queried differences. Three vanishing polynomials repair the index
  contraction without changing queries. The same linear solver on every
  row then cancels the five post-parity constants and final contraction
  while preserving the earlier equations. `index_cross_zero` uses Phase 1
  directly. The view retains queries, these per-row coordinates, per-lane
  index contractions, both claims and six mixed message pairs. The masked
  claim evaluates the whole table pair. In `table_claim`, the guard's
  high-row coordinate 1 zeroes the pad half of every column and its
  even-lane coordinate 0 zeroes every pad column, so only the witness
  quadrant contributes. `row_sum_upper` uses the high-row coordinate
  again to drop the lower half of every folded row from the row
  contraction.
  `recover_fold_messages` proves backward reconstruction for any trace
  satisfying the endpoint recurrence.
- `Simulator` is scoped to the masked sumcheck stream and the modeled
  opening view (`stream_opening_perfect_hvzk`). It changes variables to
  uniform public coefficients, solves
  for dummy data with the simulated terminal claim and uses fresh pads.
  The pad permutation may depend on the first draw. The inverse recovers
  that draw before undoing the pad shift. `perfect_hvzk_counts` counts
  events on the full product space, including the incoming correction.
  `fixed_claim_simulator` restricts the bijection to zero initial correction,
  a fixed public claim and any specified set of quadratic rounds.

### Assumptions and implementation boundary

`Valid` requires the opening table's claim to equal the arithmetic terminal
claim for each allowed mask draw. `Opening.BatchGuard` includes the index
lower bound, the high-row and even-lane coordinates of the masked point,
nonzero coins and fold factors, interpolation on distinct RS query values,
the encoding of the three polynomials on those queries, and right inverses
for the rank-3 row map and rank-18 odd-lane map. Simulation additionally needs
a public `ClaimSolver` spanning the masked claim. The Lean proof constructs
the joint pad correction from these smaller maps.

Four prover messages are outside the modeled view. Rust aborts unless
their guards hold, and their simulation is not proved here:

1. the 64 ring-switch slices, guarded by `full_rank` on the mask columns
   of the opening's equality kernel;
2. the three values sent after the `product` sumcheck, blinded by dummy
   row 255 and guarded by `e[255] ≠ 0`;
3. the batched mask vector, guarded by `β ≠ 0` and a nonzero last constant
   coefficient of the first cubic sumcheck;
4. the final `Z`-blinded sumcheck, guarded by `blind_rank`.

The link to the [Rust argument](../../core/gkr-keccak/README.md#whir-coupling)
is conditional. The Rust mask ledger, product and slice reductions, RS
encoder, field representation, Gaussian elimination and `batch_guard`
must realize these hypotheses. Correspondence of the WHIR fold trace and
serialized proof to the modeled view is also external. The proof assumes
fresh independent uniform coins and single use of the layout. OS randomness
and stream expansion, the hiding Merkle hybrid and programmable Fiat–Shamir
random oracle remain outside Lean. There is no bound here on aborts,
collisions, or ROM or QROM advantage.

## Phase 3 · Soundness and binding

`PiopSoundness` proves the root count for nonzero coefficient lists by
synthetic division. Each `RootEvent` splits the same finite space into a
history and a fresh field draw. The polynomial depends only on that
history. The union bound adds the individual degrees without assuming
independent events.

The kernel checks all 33 supported depths, 11 batch logs and 121 indexed
shapes. The degrees of the address and incidence sumchecks are those
that `Layout.degrees` computes from the layout of an entry.
`python3 -m pytest -q soundcalc/tests` compares the same grid against
Python and checks the four materialized N25 wrapper and opening ceilings. The
indexed algebraic charge includes two roots from the paired opening (one
each from gamma and eta). The opening allowance excludes those two roots
and retains the line exception. Each external fraction is rounded **up**
to an integer multiple of 2^-192.

`root_events_l1_bound` composes these counts at 129 bits using the additive
interface of `BeepVmlessSoundness`. It assumes the reduction of verifier
failure to the listed events, coverage by the degree budget and the
external wrapper and opening bounds. This package neither imports the
Mathlib development nor proves those external estimates or a Fiat–Shamir
security bound.

`Sphincs` models the standard 160-bit hash graph with 17 FORS trees of
height 10 and three hypertree layers of heights 5, 5 and 20. Each layer
checks 40 base-16 digits summing to 375. Distinct equal-sum vectors must
decrease somewhere. For fixed signature inputs, including randomness
and salts, the digit schedule is unique. `condChain` is an abstract 15-step
loop that applies step `j` only when `d ≤ j`. `cond_chain_eq_chain_iter`
proves that it equals `chainIter` started at the digit, and `fixed_ends_eq`
lifts this to all 40 endpoints of a layer. Lean does not model the Rust
circuit of 11 selections that computes the `d ≤ j` bits. The Rust test
`sphincs_digit_thresholds` checks it exhaustively for all 16 digits and
15 steps. For equal layer roots,
`extractLayerCollision` compares the authentication paths from the root
down, then the leaf compression, then each chain from its last step back.
`extract_layer_collision_sound` proves that it returns a colliding pair
for a chain step, the leaf compression or a tree node at that layer's
address, or certifies equal chain nodes, endpoints and authentication
paths for those digits. `sphincs_verify_extract` applies this to every
layer of an accepted signature. The ideal `Binding` hypothesis excludes
such pairs, but `not_binding` shows that no positive-width bit-vector
node type satisfies it. This result concerns the typed
hash graph. Byte packing, concrete hash security and signature
unforgeability remain outside the theorem.

The release RVM test `blueprint_execution_binding_completeness` runs both
Poseidon2 rates. It follows raw public word addresses into the ordered
statement leaf and checks the four resulting digest rows in `PUBLIC`.
It also checks the fixed key, both opening roots, query extraction,
paired position reuse and every Merkle path in the materialized trace.
This is an executable regression test on a real circuit.
