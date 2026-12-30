# GKR-Keccak proofs

This package uses Lean 4.36.0 and Std with no Lake dependencies. Run
`lake build` and `lake env lean Audit.lean` here. The root prints the
axioms of each exported theorem. The standalone audit uses the toolchain's
elaborator API to check the dependencies even on cache hits. It rejects
incomplete declarations and custom axioms. Lean 4.36 names the standard
native LRAT checks `_native.bv_decide.ax_…`. The audit checks their type
(`verifyBVExpr expression certificate = true`) and restricts them to the
gadget and entry proofs. These Phase 1 checks trust Lean's native evaluator. For the four Phase 2
modules the audit checks every theorem, including private helpers, and
allows only `propext` and `Quot.sound`.

## Phase 1 · Compiled gadgets, frontier and layout

From the repository root, run
`cargo test --locked --release -p starkryoshka-gkr-keccak lean_export_in_sync`
to compile the EDSL fixtures and compare the constraints and cell addresses
byte for byte. Set `UPDATE_LEAN_EXPORTS=1` on that command to regenerate
`GkrKeccak/Compiled` after an intentional change. Review the diff and rerun
both Lean commands.

- `Blueprint` models all eleven word constraints. `GadgetProofs` checks
  arithmetic, comparisons, both selector layouts and the four write bits
  of a depth-four append against the exported lists.
- `Frontier` pairs adjacent leaves and pads missing subtrees with their
  level's empty digest. The induction allows stale unused slots. The
  count-binding theorem assumes an injective tagged hash.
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
  index contractions, both claims and six mixed message pairs.
  `recover_fold_messages` proves backward reconstruction for any trace
  satisfying the endpoint recurrence.
- `Simulator` changes variables to uniform public coefficients, solves
  for dummy data with the simulated terminal claim and uses fresh pads.
  The pad permutation may depend on the first draw. The inverse recovers
  that draw before undoing the pad shift. `perfect_hvzk_counts` counts
  events on the full product space, including the incoming correction.
  `fixed_claim_simulator` restricts the bijection to zero initial correction,
  a fixed public claim and any specified set of quadratic rounds.

### Assumptions and implementation boundary

`Valid` requires the opening table's claim to equal the arithmetic terminal
claim for each allowed mask draw. `Opening.BatchGuard` includes the layout
and nondegeneracy checks, interpolation on distinct RS query values, the
encoding of the three polynomials on those queries, and right inverses for
the rank-3 row map and rank-18 odd-lane map. Simulation additionally needs
a public `ClaimSolver` spanning the masked claim. The Lean proof constructs
the joint pad correction from these smaller maps.

The link to the [Rust argument](../../core/gkr-keccak/README.md#whir-coupling)
is conditional. The Rust mask ledger, product and slice reductions, RS
encoder, field representation, Gaussian elimination and `batch_guard`
must realize these hypotheses. Correspondence of the WHIR fold trace and
serialized proof to the modeled view is also external. The proof assumes
fresh independent uniform coins and single use of the layout. OS randomness
and stream expansion, the hiding Merkle hybrid and programmable Fiat–Shamir
random oracle remain outside Lean. There is no bound here on aborts,
collisions, or ROM or QROM advantage.
