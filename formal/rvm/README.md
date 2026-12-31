# RVM proofs

This package proves the field, digit, restart and commitment arguments behind
the two flat aggregates, `Aggregate` (two children) and `Aggregate4` (four). It
uses Lean 4.36.0 without Lake dependencies, and its sources import nothing
outside this package. Run `lake build` and `lake env lean Audit.lean` here.

## Export

From the repository root, run

```sh
cargo test --locked --release -p starkryoshka-rvm --lib \
  --features prover,test-vectors -- aggregate::tests::lean_export_in_sync
```

The test fails if any byte of `Rvm/Compiled` differs. After an intentional
change, set `UPDATE_LEAN_EXPORTS=1` on that command, review the diff and rerun
both Lean commands.

- `Compiled/Machines` reads the pinned constants `Aggregate::KEY` and
  `Aggregate4::KEY`: layout, restarts, identifier, tag and program, with the
  pinned shrink program. It does not compile the aggregates. The Rust tests
  `aggregate_machine_is_fixed` and `aggregate4_machine_is_fixed` do, and compare
  the result with these keys. CI runs all three tests in one step.
- `Compiled/Machines` also has the modulus, one half, the three capacity tags,
  the batch tag, the fold generator, the aggregate ID, the first public cell and
  the lanes of `AGGREGATE_VKEY_V1`. `compiled_constants_agree` compares them with
  the constants of the models.
- `Compiled/Commit` is compiled by the test. It has every row that `leaf` emits
  for one child, and that `leaf` and `commit` emit for two and four. These are
  standalone circuits with free statement cells, not the circuits of the two
  keys. The rows are read back from the control columns and constants of the
  finished programs, which are what a program digest hashes. The test refuses
  other chips, transcript blocks before the terminal one, and Merkle chains that
  do not fill the chain permutations in order.
- `Compiled/Drift` has values that the constraints of both relations take at one
  arbitrary row and point: each of the 47 digit equations, the capacity
  equation, `hash_end` and all 24 selectors.

## What is proved

- `Field`: `P` is prime, by a certificate that the kernel evaluates. `Fp` is a
  field, `u³ - u - 1` is irreducible, and `Ef` is a field with the basis
  `1, u, u²`.
- `Digits`: the 47 equations of a digit row force 32 base-four digits of the
  canonical value and exclude `-1`. `limb`, `short`, `work` and narrow indices
  mean exactly their stated ranges. `base_element` accepts all base elements
  and nothing else.
- `Layout` and `Restart`: for every valid layout, the closed forms of all 24
  selectors equal the multilinear extension of the rows, with the restart marks
  too. `hash_end` is one at the end of the program hash and zero elsewhere. The
  capacity equation starts block zero and every restart from the empty
  transcript and carries the capacity into every other transcript block. The
  equation batches four lanes with powers of `alpha`. `restart_capacity_reset`
  concludes from its vanishing for all `alpha`, and by `batch4_injective` any
  four distinct values suffice. A verifier checks one random `alpha`, and that
  error is not proved here. The identifiers and tags of the three relations
  never coincide.
- `Commitment`: `batch_binding` takes two batches with one commitment, each of
  fewer than `P` leaves. They are equal, or `extractBatchCollision` returns two
  distinct inputs of the compression with one output. `batch_domain_separation`
  gives the pair explicitly for a batch of two and a batch of four.
- `Circuit`: the meaning of the exported rows.
- `Aggregate`: theorems about the exported data.
  - `compiled_machines_valid`: both keys are valid, with at most `2^16` rows
    and `2^15` cells, and the restart theorems apply to them.
  - `leaf_compiled_sound` and `leaf_compiled_complete`: the leaf rows accept
    exactly the statements of base elements with `zkvm < 2^16` and `zkvm ≠ 4`,
    and output the three packed cells of the leaf.
  - `commit2_compiled_sound`, `commit4_compiled_sound` and their `complete`
    forms: the nine public words are `4`, the four lanes of
    `AGGREGATE_VKEY_V1` and `aggregate_public_hash` of the leaves.
  - `compiled_domain_separation`: assignments of both programs with the same
    public words yield a collision.
  - `compression_leaves_limbs_free`: the modelled fold row of `leaf`, taken
    alone, holds for any values of the last two limbs of `key.at(1)`. The
    statement leaves out all other rows. `leaf_compiled_sound` shows that the
    whole program, which has the rows of `base_element`, fixes these limbs.
- `Drift`: the models of the digit equations, the capacity equation, `hash_end`
  and the selectors take exactly the values of `Compiled/Drift`. The kernel
  evaluates them, so a formula, column or selector index that changes on one
  side only fails the build.

The compression is an arbitrary function from eight cells to four lanes. It has
collisions, so no theorem assumes that it is injective.

## What is not proved

- **Standalone circuits.** `Compiled/Commit` does not contain the circuits
  behind `Aggregate::KEY` and `Aggregate4::KEY`, which also verify the children.
  That these circuits contain the same rows for `leaf` and `commit`, on the
  statement cells of their child verifiers, follows from the Rust code and is
  not checked in Lean.
- **Hand-written models.** The formulas restate `core/rvm/src`. `Drift` compares
  the digit equations, capacity equation, `hash_end` and selectors with Rust at
  one point and two layouts. This detects drift and does not prove that the
  formulas are equal. The meaning of a gate, dot, digit or fold row, the size
  limits in `Layout.Valid` and the native commitment have no such comparison.
- **Memory.** A cell is one value. That the lookup argument enforces this is
  assumed.
- **Poseidon2.** The permutation, its rounds and its collision resistance are
  outside, and so is the claim that a fold row with zero coins computes the
  compression. Program digests are exported but not recomputed.
- **The recursive verifier.** The WHIR and sumcheck verifier circuit that
  checks each child is not modelled. These theorems do not say that a child
  proof is valid.
- **Soundness error.** The rational budget of `soundcalc` is Phase 2.

## Audit

`Rvm.lean` prints the axioms of every public theorem. `Audit.lean` reads the
elaborated environment, so it also checks cached builds. It rejects

- any axiom besides `propext` and `Quot.sound`, for every constant with its
  private helpers. `Classical.choice` is also allowed in `Field`, `Digits`,
  `Layout`, `Restart` and `Aggregate`, because the certificates of core's
  `grobner` depend on it. `Commitment`, `Circuit`, `Drift` and `Compiled` are
  constructive.
- `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `unsafe`,
  `implemented_by`, `extern`, kernel bypasses, notations, macros and
  metaprogramming outside comments, and raw strings, which its scanner does not
  parse.
- any import from outside the package besides the implicit `Init`, in the text
  and in the imports that Lean recorded for each module.
- a source that is not imported, a module without a policy, and a public
  theorem that is not printed exactly once.
