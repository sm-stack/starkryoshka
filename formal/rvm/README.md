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

The test compiles both keys and the circuits, and fails if any byte of
`Rvm/Compiled` differs. After an intentional change, set
`UPDATE_LEAN_EXPORTS=1` on that command, review the diff and rerun both Lean
commands.

- `Compiled/Machines` has the layout, restarts, identifier, tag, program and
  shrink program of `Aggregate::KEY` and `Aggregate4::KEY`, and the constants
  that the models use.
- `Compiled/Commit` has every row that `leaf` and `commit` emit for one, two
  and four children. The rows are read back from the control columns and
  constants of the finished programs, which are what a program digest hashes.
  Statement cells are free, where an aggregate uses the cells of its child
  verifiers.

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
  transcript and carries the capacity into every other transcript block. Four
  distinct challenges determine the four batched lanes. The identifiers and
  tags of the three relations never coincide.
- `Commitment`: `extractBatchCollision` returns two distinct inputs of the
  compression with one output from any two different batches with one
  commitment. `batch_domain_separation` gives the pair explicitly for a batch
  of two and a batch of four.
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
  - `compression_leaves_limbs_free`: the compression binds one lane of
    `key.at(1)` and leaves the other two open. Only `base_element` closes them.

The compression is an arbitrary function from eight cells to four lanes. It has
collisions, so no theorem assumes that it is injective.

## What is not proved

- **Hand-written models.** The digit equations, selectors, capacity equation,
  `hash_end` and the meaning of a gate, dot, digit or fold row restate
  `core/rvm/src`. The export pins the keys, constants and rows, but not these
  formulas.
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
  `grobner` depend on it. `Commitment`, `Circuit` and `Compiled` are
  constructive.
- `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `unsafe`,
  `implemented_by`, `extern`, kernel bypasses, macros and metaprogramming
  outside comments, and any import from outside the package.
- a source that is not imported, a module without a policy, and a public
  theorem that is not printed exactly once.
