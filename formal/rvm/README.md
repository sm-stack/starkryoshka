# RVM proofs

This package proves the field, digit, restart and commitment arguments behind
the two flat aggregates, `Aggregate` (two children) and `Aggregate4` (four), and
the sum of their error budgets. It uses Lean 4.36.0 without Lake dependencies,
and its sources import nothing outside this package. Run `lake build` and
`lake env lean Audit.lean` here.

## Start here: what a human has to read

Lean checks the proofs. A reviewer has to decide whether the statements say the
right thing. They are in these files. The first three have no proofs:

| File | Content |
|---|---|
| [`Rvm/Spec/Types.lean`](Rvm/Spec/Types.lean) | What an eligible child is: four checks that are easily confused |
| [`Rvm/Spec/Inputs.lean`](Rvm/Spec/Inputs.lean) | The exported data, its origin, and what remains external |
| [`Rvm/Spec/Claims.lean`](Rvm/Spec/Claims.lean) | Every claim, with all of its hypotheses |
| [`Rvm/SecurityClaimsConstructive.lean`](Rvm/SecurityClaimsConstructive.lean) | `constructive_security_claims : Spec.ConstructiveClaims`, without `Classical.choice` |
| [`Rvm/SecurityClaims.lean`](Rvm/SecurityClaims.lean) | `algebraic_security_claims : Spec.AlgebraicClaims` |
| [`Audit.lean`](Audit.lean) | What the build may depend on, for each module |

Of the two `SecurityClaims` files only the types of the two theorems matter. The
claims use definitions of other modules, about 900 lines in total, and a claim means
no more than these do. Read them where a claim names them:

| Module | Definitions |
|---|---|
| `Field`, `Rat` | `Fp`, `Ef`, `Ef.ofBase`, `Ef.isBase`, `IsPrime`, `Q` with its order, `Q.RoundsTo` |
| `Commitment` | `Statement`, `Leaf`, `aggregatePublicHash`, `statementWords`, `IsCollision`, `separatingInputs` |
| `Circuit` | `Assignment`, the `Holds` of each row, `FoldRow.Compresses`, `Program.Satisfies`, `LeafSpec`, `CommitSpec` |
| `Pack` | `packControl`, `unpackControl`, `ProductionSlice` and the four `decode` functions |
| `Production` | `ProductionSlice.Satisfies`, `Canonical` and `Names`, all in its first section |
| `Digits` | `equation`, `Satisfied`, `Selects`, `Check`, `Short`, `Work`, `BaseElement`, `Narrow` |
| `Layout`, `Restart` | `Layout.Valid`, `RestartsValid`, `turn`, `mle`, `markedAtRow`, `markedAtPoint`, `hashEnd`, `batch4`, `capacity`, `MachineSound`, `Machine.serialized` |
| `Soundness` | `relation`, `aggregateLayerError`, `strong`, `single`, `layers`, `total` |

`lake build` checks everything else. `Audit.lean` rejects a hand-written proof in
`Rvm/Spec`, an import list there that differs from its policy, and any use of
`Classical.choice` in `Rvm/Spec` or `SecurityClaimsConstructive`. Neither command checks where the data in
`Rvm/Compiled` comes from. The two tests of the next section do.

## Export

From the repository root, run

```sh
cargo test --locked --release -p starkryoshka-rvm --lib \
  --features prover,test-vectors -- aggregate::tests::lean_export_in_sync
```

and

```sh
python3 -m pytest -q soundcalc/tests/test_aggregate.py
```

The first compares `Machines`, `Production`, `Commit` and `Drift` in `Rvm/Compiled`,
the second `Budget`. They fail if any byte differs. After an intentional change, set
`UPDATE_LEAN_EXPORTS=1` on that command, review the diff and rerun both Lean
commands.

- `Compiled/Machines` reads the pinned constants `Aggregate::KEY` and
  `Aggregate4::KEY`: layout, restarts, identifier, tag and program, with the
  pinned shrink program.
- `Compiled/Machines` also has the modulus, one half, the three capacity tags,
  the batch tag, the fold generator, the aggregate ID, the first public cell and
  the lanes of `AGGREGATE_VKEY_V1`. `compiled_constants_agree` compares them with
  the constants of the models.
- `Compiled/Production` comes from the two production programs. The test compiles
  both aggregates with their child verifiers and checks that their keys under
  `Policy::AGG_BRIDGE_N22` and their program digests are `Aggregate::KEY` and
  `Aggregate4::KEY`. It exports all constants, and every packed chunk that has a row
  of `leaf` or `commit`, with its position. A chunk is exported as a whole, so some
  also have lanes of a child verifier. To find these rows and the cells of the
  children, the test builds each program a second time and records what every step
  adds. All chunks of both builds must be equal.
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
- `Compiled/Budget` has the exact fractions of `soundcalc`: the frozen tail, the
  schedules of an aggregate, the bridge of a single chain, and the first proof and
  client errors of all 15 and 17 admitted profiles and of the refused ones. The
  same tests compare the tail and the single-chain bridge with the
  [pins](../../tarn/l1-verifier/soundness/BeepVmless/Pins.lean) of the L1 package,
  and the relations of `soundcalc` with `Compiled/Machines`.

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
- `Circuit`: the meaning of the exported rows, and what a commitment enforces.
- `Pack`: `pack` of `core/rvm/src/circuit.rs` and its inverse. A packed word stays
  below the modulus (`pack_word_lt_P`), unpacking recovers every control row with
  entries below `2^15` (`unpack_pack`), and so `pack` is injective on these rows
  (`pack_injective`). The `decode` functions read the rows of `Circuit` from a chunk.
- `Production`: the commitments inside the programs of `Aggregate::KEY` and
  `Aggregate4::KEY`. `ProductionSlice.Satisfies` reads the rows from the packed
  chunks and requires every lane of them, also the lanes of a child verifier.
  - `production_chunks_canonical`: all words are below the modulus, all control
    entries below `2^15`, every position lies in the block of its chip in
    `Compiled/Machines`, and the named cells have the constants of the commitment.
  - `production_commit2_sound` and `production_commit4_sound`: an assignment that
    satisfies the slice has base elements with `zkvm < 2^16` and `zkvm ≠ 4` in the
    statement cells of each child verifier, and the nine public words are `4`, the
    four lanes of `AGGREGATE_VKEY_V1` and `aggregate_public_hash` of the leaves.
  - `production_commit2_complete` and `production_commit4_complete`: for any such
    statements an assignment satisfies the slice and has them in these cells. It is
    zero in all other cells of the child verifiers. Their exported lanes hold for
    zeros, 2 dot and 6 gate lanes for two children and 4 and 10 for four. The rest of
    a verifier is not in the slice, so this is no accepting run of it.
  - `production_domain_separation`: assignments of both slices with the same public
    words yield a collision.
  - `production_folds_compress`: every fold satisfies the preconditions of a
    compression, so `FoldRow.Holds` is never vacuous here.
- `Aggregate`: theorems about the metadata of both keys and about the standalone
  commitments. The proofs of `Production` map their cells to the production cells.
  - `compiled_machines_valid`: the layouts and restarts of both keys are valid, with
    at most `2^16` rows and `2^15` cells, and the restart theorems apply to them. The
    lanes of the program digests are below the modulus. This says nothing about the
    programs behind the digests.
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
  and the selectors take exactly the values of `Compiled/Drift` at its one sample.
  This is a regression check. A change on one side only fails the build if it
  changes a value at this sample, which is likely but not certain.
- `Rat`: exact nonnegative rationals with their order. `batch_le` is the union
  bound over `K` children: if `K` equal children fit for every cost in a set, then
  any `K` children with costs in the set fit, in every combination and order.
  `lt_batch` is the same statement for batches above the limit.
- `Soundness`: the admission of `soundcalc/soundcalc_wrapper/aggregate.py`. A
  profile is a record of two errors that `soundcalc` computed. That a real child has
  the errors of its profile is not proved.
  - `aggregate2_layer_exact` and `aggregate4_layer_exact`: the zerocheck, LogUp
    and work terms, added to the imported commitment error, equal `aggregate_layer`
    of `soundcalc` exactly. The terms use the layouts in `Compiled/Machines`, the
    imported bits of work, and the constraint count, degree and tuple counts, which
    are literals. Both layers have at least 131 bits and fit the machine.
  - `aggregate2_all_pairs_admitted` and `aggregate4_all_quads_admitted`: for all
    225 ordered pairs of the 15 exported profiles and all 83,521 ordered batches of
    four of the 17, every wrapper layer below L1 has at least 131 bits, and twice the
    sum of these layers, the L1 verifier and the clients is at most `2^-128`. The
    kernel checks one batch of equal children for each profile.
  - `aggregate2_worst_pair` and `aggregate4_worst_quad`: the largest sums, which
    round to 129.004265 and 129.004061 bits.
  - `single_chain_bridge_refused_k4`: no four admitted profiles fit above
    `BRIDGE_N22` bridges, and one such bridge refuses the worst batch.
    `single_chain_bridge_refused_k2`: one such bridge refuses the worst pair, and
    two refuse every pair of twelve profiles. By `single_chain_bridge_fits_k2`,
    pairs of the other three, leanVM, ZisK and leanPCS Rate16, still fit.
  - `weak_first_proofs_refused_k4`: any four of the twelve profiles that need more
    work do not fit without it.
  - `leanpcs_end_to_end_refused_k4` and `leanpcs_client_refused_k4`: four leanPCS
    children with their clients do not fit, whatever their first proofs are. One of
    them does not fit next to three of the worst admitted children.

The compression is an arbitrary function from eight cells to four lanes. It has
collisions, so no theorem assumes that it is injective.

## What is not proved

- **The rest of the production programs.** `Compiled/Production` has the constants
  and the chunks of the commitment. That the digest of the key is the hash of a
  program with these chunks, that no other chunk is a part of the commitment, and
  that the exported cells are the ones that each child verifier reads as its
  statement is checked by the Rust test and not in Lean.
- **Hand-written models.** The formulas restate `core/rvm/src`. `Drift` compares
  the digit equations, capacity equation, `hash_end` and selectors with Rust at
  one point and two layouts. This detects drift and does not prove that the
  formulas are equal. `Pack` is compared on the exported chunks, whose rows must be
  those of `Compiled/Commit`. The meaning of a gate, dot, digit or fold row, the size
  limits in `Layout.Valid` and the native commitment have no such comparison.
- **Memory.** A cell is one value. That the lookup argument enforces this is
  assumed.
- **Poseidon2.** The permutation, its rounds and its collision resistance are
  outside, and so is the claim that a fold row with zero coins computes the
  compression. Program digests are exported but not recomputed.
- **The recursive verifier.** The WHIR and sumcheck verifier circuit that
  checks each child is not modelled. These theorems do not say that a child
  proof is valid.
- **Errors of the other layers.** `Compiled/Budget` has inputs. That the WHIR
  analysis of each schedule, the frozen tail, the first proofs and the clients have
  these errors is computed by `soundcalc` and not proved here. The commitment part
  of the aggregate layer is such an input too. The constraint count, degree and
  LogUp terms of the relation are constants, which `soundcalc` compares with the
  measurements of the Rust tests.
- **Reduction.** `Soundness` adds errors. That a false aggregate implies one of
  the summed events is assumed, as is the scope of each profile. A client error of
  zero means that the profile covers the wrapper alone.

## Audit

`Rvm.lean` prints the axioms of every public theorem. `Audit.lean` reads the
elaborated environment, so it also checks cached builds. It rejects

- any axiom besides `propext` and `Quot.sound`, for every constant with its
  private helpers. `Classical.choice` is also allowed in `Field`, `Digits`,
  `Layout`, `Restart`, `Aggregate`, `Production` and `SecurityClaims`, because the
  certificates of core's `grobner` depend on it. `Commitment`, `Circuit`, `Pack`,
  `Drift`, `Rat`, `Soundness`, `Compiled`, `Spec` and `SecurityClaimsConstructive`
  are constructive.
- `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `unsafe`,
  `implemented_by`, `extern`, kernel bypasses, `set_option`, notations, macros and
  metaprogramming outside comments, and raw and interpolated strings, which its
  scanner does not parse. The audit first tests the scanner on such sources.
- a hand-written proof in `Rvm/Spec`: any theorem, also a private one, any instance,
  definition or opaque constant whose type is a proposition, and any `example`. Only
  what the compiler makes is exempt: projections, and helpers without a source range.
- imports in `Rvm/Spec` that differ from the list in its policy.
- any import from outside the package besides the implicit `Init`, in the text
  and in the imports that Lean recorded for each module.
- a source that is not imported, a module without a policy, and a public
  theorem that is not printed exactly once.
