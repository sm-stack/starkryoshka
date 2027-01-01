# RVM proofs

This package proves the field, digit, restart, memory, permutation, Merkle chain, fold,
transcript, child verifier and commitment arguments behind the two flat aggregates,
`Aggregate` (two children) and `Aggregate4` (four), the verifier in the shrink program of each,
every error of the budget of `soundcalc`, and the sum of these budgets. It uses
Lean 4.36.0 without Lake dependencies, and its sources import nothing outside this package. Run
`lake build` and `lake env lean Audit.lean` here.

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
claims use definitions of other modules, about 3,700 lines in total, and a claim means
no more than these do. Read them where a claim names them:

| Module | Definitions |
|---|---|
| `Field`, `Rat` | `Fp`, `Ef`, `Ef.ofBase`, `Ef.isBase`, `IsPrime`, `Q` with its order, `Q.RoundsTo` |
| `Commitment` | `Statement`, `Leaf`, `aggregatePublicHash`, `statementWords`, `IsCollision`, `separatingInputs` |
| `Circuit` | `Assignment`, the `Holds` of each row, `equalityProduct`, `FoldRow.Compresses`, `LeafSpec`, `CommitSpec` |
| `Pack` | `packControl`, `unpackControl`, `ProductionSlice` and the `decode` functions |
| `Production` | `ProductionSlice.Satisfies`, `spans`, `Canonical`, `PinsFixedPublic` and `Names`, all in its first section |
| `Digits` | `equation`, `Satisfied`, `Selects`, `Check`, `Short`, `Work`, `BaseElement`, `Narrow` |
| `Layout`, `Restart` | `Layout.Valid`, `RestartsValid`, `turn`, `mle`, `markedAtRow`, `markedAtPoint`, `hashEnd`, `batch4`, `capacity`, `MachineSound`, `Machine.serialized` |
| `Soundness` | `relation`, `aggregateLayerError`, `inflation`, `strong`, `single`, `layers`, `total` |
| `Soundcalc/Jbr` | `invRoot`, `rho`, `factor`, `miss`, `listSize`, `errorLinear`, `errorPowers`, `StrictJbr`, `errorLinearGamma`, `grindingCount`, `grindingProb` |
| `Soundcalc/Whir` | `WhirConfig` with its functions, `toSoundcalc`, `Valid`, `errorAt`, `events`, `conservativeOod`, `whirUnionAt`, `whirUnion` |
| `Soundcalc/RvmLayer` | `RvmLayerSpec`, `rvmSpecs`, `rvmPcsError`, `rvmLayerError`, `aggregateLayerFromSpec`, `RvmLayerSpec.Valid`, `transcriptPermutations`, `merklePermutations` |
| `Soundcalc/BinaryWhir` | `BinaryLevel` with its functions and `Johnson`, `uniqueMiss`, `bytecodeLevels`, `bytecodeErrorAt`, `Rate`, `levels` with its tables, `openingErrorAt`, `pairedErrorAt`, `ValidOpening` |
| `Soundcalc/Profiles` | `dualSpecs`, `DualValid`, `dedicatedEvents`, `dedicatedError` and the first proofs after it, `indexedTerms`, `indexedClient`, `fullHeightClient`, `leanPcsClient`, `Beep.fixedCost`, `Beep.coreError`, `Beep.outerError`, `derivedProfiles`, `derivedFirst`, `derivedClient`, `derivedEndToEnd` |
| `Batch` | `batch`, `piece` |
| `Chips` | `port`, the equations of each chip, `equation`, `evaluate`, `cosetFold`, `foldValues`, `Reads`, `gateLane`, `dotLane`, `compressionFolding` |
| `Poseidon2` | `permute`, `first`, `second`, `third`, `IsTrace` |
| `Memory` | `Bus.term`, `Bus.publicTerm`, `Bus.lookup`, `Bus.rowConstraint`, `Bus.balance`, `Bus.Balanced`, `Bus.AllBalanced`, `Bus.Separates`, `Trace`, `Trace.next`, `Trace.constraint`, `Trace.Accepted`, `Trace.memory` |
| `AirSkip` | `skip`, `Bus.nativeTerm`, `Bus.nativeConstraint`, `rowValue`, `nativeRowValue`, `SkipCondition`, `SkipExact` |
| `Chain` | `Ef.limb`, `Digest.lane`, `Digest.ofLanes`, `Digest.ofState`, `leafState`, `quaternaryLeaf`, `quaternaryLeaf8`, `leaf16State`, `quaternaryLeaf16`, `nodeState`, `quaternaryNode`, `Level`, `Level.parent`, `merkleRoot`, `pathIndex`, `chainLeaf`, `baseLeaf`, `Authenticates`, `Folds`, `FoldRow.Opens`, `BaseFoldRow.Opens`, `Trace.Requests`, `Trace.chainFirst`, `Trace.chainLast`, `Trace.chainCell`, `Trace.Alone`, `Trace.input`, `Trace.Opens` |
| `Trace` | `Trace.absorbed`, `Trace.Absorbs`, `Trace.sponge` |
| `FullProgram`, `ProgramTrace` | `FullProgram`, `FullProgram.chunkAt`, `Packed.chunk` and `Trace.AbsorbsFull` |
| `Reflect/Table` | `Table`, `Table.get` with `bits`, `cut` and `split`, and `force`, by which a program is read at a position |
| `Transcript` | `transcriptInput`, `challenge` |
| `Frobenius` | `pow2`, `BaseCheck` |
| `Schedule` | `WhirSchedule` with its functions, `WellFormed` |
| `Verifier` | `Sponge`, `Step`, `Sponge.Runs`, `Tape`, `VerifierProof`, `Opening`, `Run`, and the namespaces `Verifier` (up to `Checks`, `Regular` and `Accepts`) and `RecursiveVerifier` (up to `Rows`, `Satisfies` and `CheckRows`) |
| `Children` | `Statement.digest`, `Statement.words`, `outerStatement`, `stepCells`, `VerifiesChildren`, `aggregate2Description`, `aggregate4Description`, `VerifiesProof`, `ShrinkWrapper`, `ShrinkChecks` |

`lake build` checks everything else. `Audit.lean` rejects a hand-written proof in
`Rvm/Spec`, an import list there that differs from its policy, and any use of
`Classical.choice` in `Rvm/Spec` or `SecurityClaimsConstructive`. Neither command checks
where the data in `Rvm/Compiled` comes from. The two tests of the next section do.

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

The first compares `Machines`, `Production`, `Aggregate2`, `Aggregate4`, `Shrink2`, `Shrink4`,
`Air`, their certificates (`Aggregate2Cert` and so on), `Commit`, `Verifier`, `Poseidon2Keys` and
`Drift` in `Rvm/Compiled`, the second `Budget`. They fail if any byte differs. After an
intentional change, set `UPDATE_LEAN_EXPORTS=1` on that command, review the diff and rerun both
Lean commands.

- `Compiled/Machines` reads the pinned constants `Aggregate::KEY` and
  `Aggregate4::KEY`: layout, restarts, identifier, tag and program, with the
  pinned shrink program.
- `Compiled/Machines` also has the modulus, one half, the capacity tags of the program
  hash and the transcript, the tags of tree leaves and nodes, the batch tag, the fold
  generator, the aggregate ID, the first public cell and the lanes of `AGGREGATE_VKEY_V1`.
  `compiled_constants_agree` compares them with the constants of the models.
- `Compiled/Production` comes from the programs of both keys. The test compiles
  both aggregates with their child verifiers and checks that their keys under
  `Policy::AGG_BRIDGE_N22` and their program digests are `Aggregate::KEY` and
  `Aggregate4::KEY`. It exports all constants, and every packed chunk that has a row
  of `leaf` or `commit`, with its position. A chunk is exported as a whole, so some
  also have lanes of a child verifier. To find these rows and the cells of the
  children, the test builds each program a second time and records what every step
  adds. All chunks of both builds must be equal. The list `chains` has one more chunk
  for every fold of the whole program, the one that names its Merkle chains.
- `Compiled/Aggregate2` and `Compiled/Aggregate4` have every chunk of these two programs, 3,036
  and 6,000. The test compares all chunks and the digest with the keys, and the number of folds,
  digit rows, equality rows, dots, seventh powers, gates, constants, transcript blocks and chain
  permutations with literals.
- `Compiled/Shrink2` and `Compiled/Shrink4` have every chunk of the programs behind
  `Aggregate::SHRINK_PROGRAM` and `Aggregate4::SHRINK_PROGRAM`, 2,793 each. The test compiles them
  with `shrink` for both keys and pads them to `Layout::SHRINK_N20`, as `shrink_key` does. It
  compares the digest with the pinned one, and the same ten numbers before the padding with
  literals. The padding adds one fold, which is in the program like all others.
- `Compiled/Aggregate2Cert`, `Aggregate4Cert`, `Shrink2Cert` and `Shrink4Cert` have the
  certificates: one for each child of an aggregate, and one for the verifier and the wrapper of
  each shrink program. A certificate says where a verifier keeps its cells and which row each step
  uses. Test hooks in `circuit.rs` record the operations of the compiler in order, and
  `lean_certificate.rs` sorts them into the parts of the verifier. The certificates are not
  trusted: a wrong one makes the build fail. `Rvm/Spec` does not import them.
- `Compiled/Air` has recorded runs of `core/rvm/src/air.rs`. Its functions are written once over the
  trait `Arith`, and the test runs `Relation::new`, `Air::selectors_at_point` and `evaluate` of the
  crate on a recorder that writes down every operation with the names of its operands. It computes
  nothing and drops nothing. An operation that is called again with the same operands is exported
  once. `Relation::new` has 137 operations, and the test finds the same calls for all machines.
  The selectors and the constraint have one list each for `Aggregate::KEY`, `Aggregate4::KEY` and the
  children, with 1,131 and 1,539 operations for 2,760 and 8,747 calls, and the results of each
  machine.
- `Compiled/AirCert` has one circuit for each of these lists, from the circuit builder of the
  recursive verifier, and the rows that each machine uses. It is a certificate like those above, and
  a wrong one makes the build fail.
- `Compiled/Commit` is compiled by the test. It has every row that `leaf` emits
  for one child, and that `leaf` and `commit` emit for two and four. These are
  standalone circuits with free statement cells, not the circuits of the two
  keys. The rows are read back from the control columns and constants of the
  finished programs, which are what a program digest hashes. The test refuses
  other chips, transcript blocks before the terminal one, and Merkle chains that
  do not fill the chain permutations in order. Only proofs use this file, and no
  claim in `Rvm/Spec` is about it.
- `Compiled/Poseidon2Keys` has the round keys and the diagonal of the permutation of
  width 16.
- `Compiled/Drift` has values that the constraints of both relations take at one
  arbitrary row and point: each equation of every chip, the capacity equation,
  `hash_end`, all 24 selectors, the three permutation rows, the numerators and
  denominators of all 24 lookup terms, the 14 lookup equations, the public sum and the
  whole constraint. It also has the output of `Poseidon2::permute` on 16 lanes, of
  `quaternary::leaf` on eight cells and on sixteen base elements, of `quaternary::node`,
  and of `aggregate_public_hash` on two and on four leaves, as bytes. One opening is in a
  tree with two levels. `Tree::verify` accepts it at its index and at no other.
- `Compiled/Verifier` has six parts.
  - `Child` is the key of every child: `Layout::SHRINK_N20`, the schedule of
    `Policy::AGG_SHRINK_N20`, and `Key::description`. The test checks for three programs
    that the description does not depend on the program.
  - `Bridge` is the schedule of `Policy::AGG_BRIDGE_N22`, for the proofs of both aggregates.
  - `SingleBridge` and `Shrink` are the schedules of `Policy::BRIDGE_N22` and
    `Policy::SHRINK_N20`, for the error budget alone.
  - `DualN25`, `DualN26`, `DualN22`, `DualN25Work18` and `DualN26Work22` are the schedules
    `DUAL_*` of first proofs in `core/whir`, also for the error budget alone.
  - `Two` and `Four` have `Key::description` of `Aggregate::KEY` and `Aggregate4::KEY`, with the
    same test of their programs.
  - `Sample` is one proof of a small machine with 256 rows, under a test policy, that the
    native verifier accepts, without most of its leaves and paths. The test reads its
    messages and challenges from the cells of the recursive verifier, and compares them with
    a native transcript. It writes their order itself. The native verifier is not
    instrumented, and takes part because it accepts the proof. `Sample` also has the values
    of `kernels`, `functional`, `horner`, `public_sum` and `outer_statement`, and
    `quaternary::leaf` of sixteen extension elements. The value of `aux_value` is that of the
    recursive verifier, because the native function is private.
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
  `Aggregate4::KEY`. `ProductionSlice.Satisfies` reads the rows of the commitment from
  the packed chunks and requires every lane of them, also the lanes of a child verifier
  that share a row with the commitment. It says nothing about the field `chains`, the
  second row of every fold of the program. This is metadata for `Canonical` and
  `Trace.Absorbs`.
  `Spec/Inputs` calls the two slices `aggregate2CommitSlice` and `aggregate4CommitSlice`,
  and the statement cells of the children `aggregate2ChildPorts` and
  `aggregate4ChildPorts`. The claim about them is
  `aggregate_k2_k4_commit_sound_complete_and_separated`.
  - `aggregate_commit_slices_canonical`: all words are below the modulus, all control
    entries below `2^15`, every position lies in the block of its chip in
    `Compiled/Machines`, and the named cells have the constants of the commitment. This
    includes the control entries of `chains`. There is one entry for each fold of the
    layout, and the entries of the folds of the commitment are the second rows of these
    folds. The Merkle chains of all folds of the program, also of the child verifiers, are
    pairwise disjoint ranges of the chain permutations.
  - `aggregate_commit_slices_pin_cells`: both slices name exactly the fixed and public
    cells that the constraints of every machine pin.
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
- `Aggregate`: theorems about the metadata of both keys, and lemmas about the
  standalone commitments in `Compiled/Commit`. The proofs of `Production` map the cells
  of these to the cells of the slices.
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
- `Batch`: a batch of `n` equations with powers of a challenge that vanishes at `n`
  distinct challenges has only zero equations. A sum of fractions with distinct poles
  that vanishes at as many distinct points as it has terms, none of them a pole, has only
  zero numerators. If poles are equal, the numerators at each pole add up to zero.
- `Chips`: the equations of every chip. `gate_chip_iff_row` and `dot_chip_iff_row` say
  that a row is accepted exactly if the `Holds` of its lanes in `Circuit` do. The
  others say it for seventh powers with the cubes in their witness ports, for fixed
  cells, for constants and for the 47 digit equations. `equality_row_sound` gives the
  product of eight factors that an equality row computes. `fold_rows` says that the two
  rows of an extension or a base fold output `cosetFold` of their sixteen values at the
  point of the row. With zero coins this is the mean of the leaf (`cosetFold_zero_coins`).
  `evaluate_eq_batch` says that the chips together are one batch of 68 equations.
- `Poseidon2`: the reference permutation and the three rows of its proof.
  `external_transposed_correct` moves the external layer from the state to the challenge.
  `second_partial_step_correct` and `second_partial_22_correct` say that the second row
  computes the 22 partial rounds in steps of three. By `three_rows_trace`, rows are
  accepted exactly if all permutation witness columns and carry lanes satisfy their
  equations. By `poseidon2_three_rows_iff`, rows with a given input and output exist
  exactly if the output is the permutation. For fixed rows the output alone is not enough,
  because the other columns are witnesses.
- `Memory`: the 24 lookup terms of a row, the twelve pair columns and the running sum.
  - `row_constraint_eq_batch`: `Bus.rowConstraint`, the chips plus `alpha^68` times the
    lookups, is one batch of 82 equations. `Trace.constraint` and the sampled
    `driftConstraint` are both this function.
  - `Trace.Accepted`: every chip equation holds, and the numerators of each tuple add up to
    zero (`Bus.AllBalanced`). It has no challenge and no hypothesis about fingerprints.
  - `accepted_of_bivariate_constraints`: a trace is accepted if the constraint of every row
    vanishes at 82 values of `alpha`, for each of `7 N` values of `beta` and for each of `N`
    values of `gamma`. Here `N = 9 + 24 rows` is the number of terms. The values of `gamma` can
    depend on `beta`, and none may be a pole. The pair and sum columns are fixed for each `beta`
    and `gamma`, before `alpha`. No `beta` has to separate all tuples of the trace.
  - `exists_separating_for` and `tuples_cancel_of_betas` are the reason. Two distinct tuples
    collide for at most seven `beta` (`tuple_fingerprint_distinct`). To show that one tuple
    cancels, a `beta` has to tell it only from the `N - 1` others, so more than `7 (N - 1)` values
    are enough, and each tuple can use another one.
  - `accepted_of_constraints`: the same from a single `beta`, if it separates all tuples of the
    trace (`Bus.Separates`). Only this theorem and the lemma `tuples_cancel` for it assume that.
  - `memory_bus_coherent`: each read of the memory bus names a cell of the memory rows
    and has its value. So `Trace.memory` is an `Assignment`. `memory_address_injective`
    says that a cell has one place.
  - `fixed_cells`, `public_cells` and `constant_cells`: the first cells are `0`, `1`, `u`
    and `u²`, the next nine are the public words, and constants are base elements. A
    public word is a read, like that of a port. The memory row supplies the cell.
- `Chain`: the quaternary tree hash over the permutation of `Poseidon2`, and the Merkle
  chains of an accepted trace.
  - `permutation`: every three permutation rows compute the permutation.
  - `chain_sound`: the chain that a fold row asks for absorbs some blocks of the leaf in the
    memory and climbs some path. The digest lanes of the row are the root of this path, its
    index lane is the position of the path, and column 19 is the point `7 g^index`. It holds
    for any number of blocks and levels. `generator_levels` says that the generator of the
    row fixes the number of levels.
  - `chain_sound` needs that no chain of the program starts in the half-open interval
    `(first, last]` of the permutations of this one (`Alone`). A trace does not imply this by
    itself. If a program let a second chain start there, the first fold would receive the
    digest of the second. `Canonical` says more about the exported chains: their ranges are
    pairwise disjoint.
  - `compression_chain_ends`: with two permutations and the generator `ROOT16` the point is
    `7`, and the digest is `quaternaryLeaf8` of the first eight cells.
- `Trace`: an accepted trace in terms of the models above.
  - `gate_row`, `dot_row`, `digit_row`, `sbox_row` and `equality_row`: each such row
    satisfies on the memory the instructions in its chunk of the program hash.
  - `extension_fold_row`: if the two chunks of an extension fold decode and `Alone` holds for
    its chain, its two rows do two things from the same leaf cell on (`FoldRow.Opens`). The
    chain authenticates `4 * blocks` consecutive extension cells for the cells of the root
    and of the index, where `0 < blocks` and `blocks + path.length = f.permutations`. The value
    is `Chips.cosetFold` of sixteen cells: it folds them over the coset of the point of this
    index. Both are about the same cells if `blocks = 4`. A compression of the commitment has
    `blocks = 2`, so only the first eight of its sixteen cells are authenticated.
  - `base_fold_row`: the two rows of a base fold authenticate all sixteen elements of both
    leaves, at the same index, and fold the combination of the two leaves over the coset of
    the point.
  - The leaf, coins, value, point, index, generator and digests of a fold are cells that its
    chunks name.
  - `alone`: if the chunks of a program name disjoint chains, `Alone` holds for all of its
    folds. The kernel checks that they are disjoint for both keys, on all 213 and 426 chains.
  - `program_digest`: the claimed program digest is the sponge hash of the chunks.
  - `slice_satisfies`: the trace satisfies each `ProductionSlice` whose chunks it absorbs,
    with `quaternaryLeaf8` for the compression. `Absorbs` covers the chunks of the commitment
    and the second row of every fold in the whole program, also of the child verifiers.
    `accepted_commits2` and `accepted_commits4` add the soundness of `Production`: such a
    trace with the program digest of either key commits to the statements in the cells of
    its children.
- `FullProgram` and `ProgramTrace`: all rows of a program at once. A `FullProgram` has every
  chunk that a program digest hashes, in a `Table` that the kernel reads by position. The
  exporter writes up to 64 chunks as one numeral with 64 bits for each word. `Table.entry_eq` says
  that `Table.entry` takes each chunk out of a numeral that is packed like this (`Table.pack`). The
  field `program` is metadata: no check and no theorem connects it to the chunks.
  - `canonical_check_sound`: one Boolean check of the chunks gives `FullProgram.Canonical`.
    All words and control entries are in range, the folds and digit rows decode, and the
    Merkle chains of all folds are disjoint.
  - `full_program_sound`: an accepted trace that absorbs the chunks of a canonical program
    (`Trace.AbsorbsFull`) satisfies every row of it on its memory (`FullProgram.Realizes`).
    The only hypothesis about the rows is that the program hash absorbs them.
  - `AbsorbsFull.slice` and `covered_slice_satisfies` give `Trace.Absorbs` and
    `ProductionSlice.Satisfies` for a slice of such a program. `coversCheck` decides whether
    a slice is one.
- `Reflect`: checks that replay the compiler on the addresses of a program, with their
  soundness. Each function repeats a loop of `circuit.rs` or `recursion.rs` in its order. It
  takes one item of evidence for each row that the compiler refers to, and compares the wires
  of that row. Folds and equality rows are never shared, so a function gives their positions
  instead. The evidence and the positions are not trusted. If a check succeeds and `Realizes`
  holds, the output cells have the values of the formula in `RecursiveVerifier`. The proofs
  are inductions along the loops, so there is no syntax tree and no case for each row.
  - The checks of larger formulas are compositional. Besides `Realizes`, their theorems take
    what earlier checks proved about their input cells. `checkQueries_sound` takes the copies
    of the folding coins, `checkEquality_sound` the cells of the folded values and the powers
    of the batching coins, and `checkTerminal_sound` the copies, the squares of `eta`, the last
    claim and one weight for each claim.
  - `Arithmetic` has the operations of the compiler, `Combinators` the zerocheck, the opened
    values, the claims and the last equation, `Tape` the transcript with its copies, `Queries`
    the work, the indices and the folds, `Equality` the equality rows, `Checks` the rows
    `CheckRows` in both modes, and `Selectors` the selectors with and without restarts.
  - The constraint of the opened row has one function for each function of `air.rs`, over the
    tools in `Row`. `Relation` has the powers of `beta` and the public sum, `Bus`, `Terms` and
    `Lookups` the 24 lookup terms and their 14 equations, `Permutation` and `ThirdRow` the three
    rows of Poseidon2 with the capacity and the Merkle chain, and `Chips` and `Folds` all other
    chips. `Air` joins them: by `checkAIR_sound` the result has the value
    `Verifier.rowValue`, and the nine inverses of the public sum have witnesses. This is for a
    machine with any restarts. `checkHashEnd` has the line in the row index for each of them.
  - `Dag`, `Operations` and `Recorded` are for the recorded runs of `air.rs`. In the circuit of a
    list every row computes a new cell from earlier ones, so any inputs have an assignment with
    `Realizes` (`DagCircuit.realizes`). By `DagCircuit.computes` the cells have the values of the
    recorded operations. `evaluates_sound`, `selects_sound` and `relates_sound` find the formula of
    the models in the same rows, with the checks of the recursive verifier.
  - `Certificate`: `verifyCertificate` runs all checks with the evidence and the addresses of a
    `Certificate`, for the restarts of the inner machine and in either mode of `BaseCheck`. By
    `verifyCertificate_sound` an assignment with `Realizes` then satisfies
    `RecursiveVerifier.Rows` and `CheckRows`, for some proof and run. The types of the data are
    in `Evidence`.
  - `Wrapper`: `checkWrapper` repeats the rows of `shrink` after its verifier: 64 squarings for
    each of the eight cells of the inner program and key, the fold that compresses them, the
    outer key and the five other public words. By `verifyShrink_sound` an assignment with
    `Realizes` satisfies the rows of the verifier, `ShrinkWrapper` and `ShrinkChecks`.
  - `Tampered`: what the kernel refuses. For a child of `Aggregate::KEY` these are ten changed
    certificates, three of them with other evidence for the opened row, and the right certificate
    for seven programs with one chunk zeroed and for six with a single wire moved to the next
    cell. For `Aggregate::SHRINK_PROGRAM` they are nine changed certificates, six of them in the
    wrapper, other restarts, the other mode of `BaseCheck`, and the right certificate for six
    programs with a zeroed chunk and 46 with a single moved wire, all in the wrapper.
  - `Feasibility` is a small program of 48 chunks with 104 gates. The kernel evaluates its
    `Canonical` and five checks, among them a partial round of Poseidon2, and
    `mini_accepted` gives the values of its cells in an accepted trace. `mini_realizable` has
    an assignment that satisfies every row, also the folds with their Merkle paths, so these
    values are not about an empty set. It is no production program.
- `Transcript`: `transcript_tape` says that the permutations after the program hash are an
  overwrite sponge over the cells of the first tape, which starts again at each restart,
  and that the second tape has its challenges. By `transcriptInput_segment` the part from
  one restart to the next depends on nothing before it.
- `Frobenius`: `frobenius_isBase` says that `x^(2^64) = x^(2^32)` holds exactly for base
  elements. This is `Circuit::base_power`. For `x ≠ 0` the equation is `x^P = x`, and a
  polynomial of degree `P` has at most `P` roots. The exponents stay variables in the proof.
  `BaseCheck.holds_iff` says the same for both ways in which a program constrains a cell, by
  digit rows and by squarings.
- `Schedule`: the rounds, domains, tree heights and query counts of a WHIR opening, and
  what makes a schedule one that the recursive verifier can run.
- `Verifier`: the native verifier of a machine proof (`Verifier.Accepts`), the rows of the
  recursive one (`RecursiveVerifier.Satisfies`), and how they correspond.
  - `tape_runs_sponge`: the cells of both tapes are a run of the native transcript, message
    by message. A new session keeps the capacity and drops the rate.
  - `horner_matches_native`, `aux_value_matches_native`, `zerocheck_matches_native`,
    `eq_table_and_functional_matches_native`, `sumcheck_matches_native`,
    `read_fold_matches_chip` and `whir_claims_match_native`: each formula of `recursion.rs`
    equals the one of `proof.rs` or `core/whir`, for all inputs.
  - `zerocheck_equation_iff`: the last equation of the zerocheck, with witnesses for the
    inverses of the public denominators, holds exactly if no denominator is zero and the
    native equation holds.
  - `whir_matches_native`: the rows of `whir` imply the work, the authentic leaves and folds of
    all queries, and the last equation.
  - `check_rows_iff_regular`: the rows `CheckRows`, which only a program for a proof with a
    policy `AGG_*` has, hold exactly if the proof is `Verifier.Regular`. They constrain every
    cell that Rust decodes as a base element, and every point out of the domain
    (`outside_rows_iff`).
  - `recursive_verifier_sound`: `Satisfies` and `CheckRows` imply `Verifier.Checks true` for the
    same statement, and so `Verifier.Accepts`. There is no hypothesis about the proof. It holds
    for a machine with any restarts that fit its layout.
  - `legacy_recursive_verifier_sound`: without `CheckRows`, `Satisfies` implies
    `Verifier.Checks false`, and `Verifier.Accepts` only for a `Regular` proof. This is about
    the programs for all other proofs, such as the fixed core.
  - `openings_consistent`: in `Verifier.Accepts` each query has its own path, and Rust hashes
    one shared tree. Any two openings of a tree agree wherever their paths meet, or they
    give a collision of the Merkle leaf or node hash, which the theorem names.
  - `Verifier.Accepts` also evaluates the constraint without skips, and Rust uses
    `Native::absent`. So the native Rust verifier accepts such a proof if no two of its openings
    yield a collision of the Merkle leaf or node hash, and if the selectors at its point have
    `SkipExact`, the four conditions of `AirSkip`. At a uniform point the second one fails with a
    probability below `2^-185`. That Rust then accepts is read off its code and not proved.
- `Children`: these verifiers inside of an aggregate and of a shrink proof.
  - `child_key_fits`: the layout and the schedule of the children are valid. A child verifier
    has 201 transcript blocks for any proof, which is the distance of the restarts.
  - `aggregate_keys_fit`: the layouts and restarts of both aggregates are valid with the
    schedule of their proofs, so the theorems about a verifier apply to these proofs too.
  - `child_ports_are_transcript_cells`: the cells that the commitment reads as the statement
    of a child are those of the first message of its verifier.
  - `children_verified`: take an accepted trace of either machine whose memory commits to the
    statements in the ports and satisfies `ChildVerifier`, the rows of the verifier, for every
    child. Then every child is eligible and has a proof that passes `Checks true` for its
    statement, so `Accepts` holds. The public words are the commitment to exactly these
    statements. That the challenges are those of a sponge follows from the trace.
  - `shrink_wrapper_sound`: the program that proves one verification of an `AGG_*` proof
    again, for an inner machine without restarts and for both aggregates with theirs. It
    assumes that an assignment satisfies `RecursiveVerifier.Satisfies`, `ShrinkWrapper` and
    `ShrinkChecks`. `ProductionShrink` derives these for the programs of both aggregates. Then
    the cells of the wrapper are an inner statement of base elements. The outer statement is
    that of `outer_statement` for it, and its proof passes `Checks true`. If another inner
    statement has the same outer one, the eight cells of both are a collision of
    `quaternaryLeaf8`.
  - `legacy_shrink_wrapper_sound`: the same program for all other proofs. Its cells need not be
    base elements. Every inner statement with the outer statement passes `Checks false`, or its
    eight cells and those of the wrapper are a collision.
  - `ood_exponents`: the exponents of the filter for every point out of the domain, in a child
    and in a proof of an aggregate.
- `ProductionChecks2`, `ProductionChecks4` and `ProductionChildren`: the verifiers inside of
  the programs of both keys.
  - `aggregate2_program_canonical` and `aggregate4_program_canonical`: the kernel checks all
    chunks of both programs, and that the slices of `Production` are parts of them.
  - `aggregate2_certificates_pass` and `aggregate4_certificates_pass`: it evaluates
    `verifyCertificate` for all six children, and finds each verifier at the start of the
    transcript of its child.
  - `accepted_aggregate2_verifies_children` and `accepted_aggregate4_verifies_children`: an
    accepted trace with the program digest of a key, which absorbs the program of this key
    (`Trace.AbsorbsFull`), has `VerifiesChildren` for some proofs and runs. So every child has a
    proof that passes all checks of the native verifier. No hypothesis is about a row.
- `ProductionChecksShrink2`, `ProductionChecksShrink4` and `ProductionShrink`: the shrink
  programs of both keys.
  - `shrink2_program_canonical` and `shrink4_program_canonical`: the kernel checks all chunks of
    both programs, with their padding. The Merkle chains of all 156 folds are disjoint, also that
    of the fold in the padding.
  - `shrink2_certificate_passes` and `shrink4_certificate_passes`: it evaluates `verifyShrink` for
    the layout, the restarts, the schedule and the description of `Aggregate::KEY` and
    `Aggregate4::KEY`, with the mode `Checks::Powers`.
  - `aggregate_verifier_blocks`: the verifier of a proof of either aggregate has 202 of the 264
    transcript blocks of the program, for any proof.
  - `accepted_shrink2_verifies_aggregate` and `accepted_shrink4_verifies_aggregate`: an accepted
    trace with the program digest `SHRINK_PROGRAM`, which absorbs this program
    (`Trace.AbsorbsFull`), has `VerifiesProof` for some inner statement, proof and run. So the
    conclusion of `shrink_wrapper_sound` holds for the cells of the first message, and no
    hypothesis is about a row.
- `AirEquiv`: `rust_air_symbolic_equiv` is about all inputs, and not about a sample. The recorded
  run of `Relation::new` gives `beta^i`, `alpha^i` and `Bus.publicSum`, in total arithmetic with
  `0⁻¹ = 0`. Rust returns no relation if one of the nine public denominators is zero, so this is
  its result whenever all nine are nonzero. For both aggregates and their children, the recorded
  run of `selectors_at_point` gives `markedAtPoint` at any point, and that of `evaluate` gives
  `Bus.rowConstraint` with `Bus.lookup`, for any columns and any selectors. The one hypothesis is
  that `evaluate` gets the powers of `alpha` and `beta`, as `Relation::new` computes them.
  `AirChecks` has the evaluated checks. No polynomial is expanded: both sides are the value of
  one cell.
- `AirSkip`: `Native::absent` skips a block whose guard is zero. `nativeConstraint` is
  `Bus.rowConstraint` with these guards.
  - `native_skip_exact`: both are equal for any columns and challenges if the selectors have
    `SkipExact`. Most blocks are multiples of their guard and need nothing. Four are not. If
    `TRANSCRIPT + TO_CHAIN` is zero, so must be `TO_CHAIN`. If the second rows of both folds add up
    to zero, so must that of the base fold. If all program rows add up to zero, so must the wired
    rows, and the second fold rows with the digits. If the third permutation row is zero, so must
    be `TO_CHAIN`, `HASH + TRANSCRIPT`, `HASH_FIRST` and `HASH_LAST`.
  - `skip_exact_on_rows`: every row of a valid machine has `SkipExact`.
  - `skip_conditions_needed`: none of the four can be dropped. Selectors that are zero or one are
    not enough either. With `TRANSCRIPT` alone, the capacity equation is skipped and not zero.
- `Drift`: the models take exactly the values of `Compiled/Drift` at its one sample, and
  parts of `Verifier` the values of the proof in `Compiled/Verifier`.
  This is a regression check. A change on one side only fails the build if it
  changes a value at a sample, which is likely but not certain.
- `Rat`: exact nonnegative rationals with their order. `batch_le` is the union
  bound over `K` children: if `K` equal children fit for every cost in a set, then
  any `K` children with costs in the set fit, in every combination and order.
  `lt_batch` is the same statement for batches above the limit. A difference stops at zero, and
  `sub_add_cancel` says where it is the true one.
- `Soundness`: the admission of `soundcalc/soundcalc_wrapper/aggregate.py`. A
  profile is a record of two errors that `soundcalc` computed, and `all_profiles_derived` below
  proves both. That a real child has the errors of its profile is not proved.
  - `aggregate2_layer_exact` and `aggregate4_layer_exact`: the zerocheck, LogUp
    and work terms, added to the commitment error of `Compiled/Budget`, equal `aggregate_layer`
    of `soundcalc` exactly. `aggBridgePcs_derived` below proves this commitment error. The
    terms use the layouts in `Compiled/Machines`, the exported bits of work, and the
    constraint count, degree and tuple counts, which are literals. Both
    layers have at least 131 bits and fit the machine.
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

- `Soundcalc`: the formulas of `soundcalc/soundcalc_wrapper`, for every fraction of
  `Compiled/Budget`.
  - `Jbr`: the bounds of `ExplicitBounds` with any number `r` in place of `1 / √ρ`, for the rate
    `ρ = 2^(-b)`. `invRoot b` is at least the root (`invRoot_sq_ge`). It is exact for an even `b`,
    and the least fraction over `2^96` above the root for an odd one (`invRoot_tight`,
    `invRoot_least`). All bounds grow with `r` (`errorLinear_mono` and others), so `invRoot` gives
    at least those of every rational number whose square is at most `2^b`. For an odd `b` the root
    is irrational and not one of these numbers. They are at least the formula of the paper, with
    equality for an exact root (`errorLinearGamma_le`, `errorLinearGamma_exact`). `StrictJbr` is the
    condition `(1 - ρ) / 2 < γ` (`strictJbr_iff`). It implies that `γ` is positive, and
    `γ < 1 - √ρ` holds for every `m > 0` (`StrictJbr.miss_lt_one`, `rho_lt_miss_sq`). Both are
    statements about `1 - γ`, without a root.
  - `grinding_count` and `grinding_prob_eq`: of all `P` base elements, exactly
    `(P - 1) / 2^w + 1` are divisible by `2^w`. For `w ≤ 32` their share is `2^(-w)` times
    `1 + (2^w - 1) / P`, the factor by which work inflates an error.
  - `Whir`: the union bound of an opening under any `WhirConfig`, and `Valid`, the conditions that
    `WHIR.__init__` and `profiles.analyze` check. Every round with queries is in the strict
    regime, also the last. `whirUnionAt_mono` and `whirUnionAt_le_whirUnion` lift the outward
    rounding to the union. `conservative_ge` says that the terms of `conservative_oods` are at
    least those that they replace, for an exact list size.
  - `RvmLayer`: the errors of `AGG_BRIDGE_N22`, `AGG_SHRINK_N20`, `BRIDGE_N22` and `SHRINK_N20`
    from the schedules in `Compiled/Verifier`. They equal the fractions in `Compiled/Budget`
    exactly (`aggBridgeN22_derived` and others), and so do the commitment part of the bridge and
    both aggregate layers. `all_rvm_schedules_valid` has the conditions of `analyze_rvm_layer`.
    By `rvm_roots_exact` no root in these errors is rounded. `agg_johnson_m_optimal` compares the
    multiplicities of both schedules of an aggregate with all others up to 32.
    `aggregate_permutations_exact` computes the cost of a child verifier and finds it in the
    machines of both aggregates.
  - `BinaryWhir`: the openings over `GF(2^192)` of the guest bytecode of leanVM, of leanPCS and of
    gkr-keccak, which opens two words with one set of queries. Level zero of the last two has
    unique decoding, with the miss probability `(1 + ρ) / 2`. By `strictJbr_iff_uniqueMiss` the
    strict regime is where a query misses less often than that. All other levels in use are in it
    and have a multiplicity of at least three (`bytecode_levels_valid`, `openings_valid`).
    `ValidOpening` accepts only the sizes in use, 16 to 28 variables. `binary_outward` is the
    outward rounding of these openings. Only two levels of the bytecode opening are rounded
    (`opening_roots_exact`).
  - `Profiles`: the errors of all first proofs from the schedules `DUAL_*`, of all clients, and of
    the n19 circuit and the n17 verifier. `dual_schedules_valid` has the checks of the schedules.
    `all_profiles_derived` and `all_layers_derived` compare everything with `Compiled/Budget`.
    - `fullHeightClient_is_max`: the client of gkr-keccak at full height has the largest error of
      all 121 supported shapes. For `RATE16` this is a batch of `2^13` with a table of `2^20`, and
      for `RATE4` the largest shape.
    - `dedicatedError_mono`: a first proof at full height has at least the error of one with fewer
      rows or equality checks.
    - `dual_johnson_m_optimal`: with more work, the multiplicities 8 and 10 are the best ones up
      to 32. This is not claimed for the schedules of a single chain.
    - `leanpcsClient` in `Budget` has the names of admitted profiles, whose client error is zero.
      So `derivedEndToEnd` has the client error of these two and `derivedClient` that of all others.
    - `fixedN19_derived` and `stageBN17_derived` evaluate the errors of two BEEP games again. That
      these bound the games is proved by `sound` in
      [`BeepVmless/Schedules.lean`](../../tarn/l1-verifier/soundness/BeepVmless/Schedules.lean),
      and by `core_n19` and `outer_n17` in
      [`BeepVmlessSoundness.lean`](../../tarn/l1-verifier/soundness/BeepVmlessSoundness.lean).
      `exact_core` and `exact_outer` there are numeric identities.
    - `fixedN19` also has `Beep.fixedCost / |Ef|`. The number 11,796,795 is the summed degree budget
      of 83 root events of GKR and LogUp. They are outside of the BEEP game and enter `composed` in
      the Tarn package as hypotheses.
  - `Tampered`: what these checks refuse. `strict_radius_required` has a schedule with
    `γ = (1 - ρ) / 2`, which is refused, and the next multiplicity, which is accepted.
    `invalid_schedules_refused` breaks six other conditions, one at a time, and
    `invalid_first_proofs_and_openings_refused` those of first proofs and binary openings. It
    refuses openings of 6, 15 and 29 variables at both rates. `multiplicity_two_refused` has a
    level with `m = 2` in the strict regime, which only the bound `m ≥ 3` refuses, and one with
    `m = 3` at the rate 1/2, which only the strict regime refuses.
    By `largest_client_is_not_worst`, a bound for the largest client would not cover the others. By
    `weaker_work_refused`, two bits less work in every round of the bridges or of the children put
    two children with the worst profile above the limit, for every multiplicity up to 32.

In `Commitment`, `Production` and `Aggregate` the compression is an arbitrary function from
eight cells to four lanes. It has collisions, so no theorem assumes that it is injective.
For an accepted trace it is `quaternaryLeaf8`.

## What is not proved

- **Where the programs come from.** That the digest of each key and each `SHRINK_PROGRAM` is the
  hash of the exported program, that no chunk outside of `Compiled/Production` is a part of the
  commitment, and that the certificates are about the programs that Rust runs is checked by the
  Rust test and not in Lean. Lean proves what the exported programs enforce.
- **What surrounds the relation of `air.rs`.** `rust_air_symbolic_equiv` is about the recorded lists.
  - That they are what the crate runs, and that `AirOp.value` is what `Native` computes for each of
    the four operations, is checked or read off in Rust. Other layouts have no recorded run.
    Neither have the two constraints for machines without pair columns, so the theorem covers
    neither of them. One is `evaluate_one_tree`, for the generic one-tree machine
    (`verify_one_tree` in `proof.rs`). The other is that of the deployed fixed n19 core,
    `evaluate_with` and `evaluate_bound` in `fixed.rs`, which call `block_constraints` of `air.rs`
    and add wiring of their own.
  - For `Relation::new` the theorem is about total arithmetic, where the inverse of zero is zero.
    Rust returns `None` if one of the nine public denominators is zero, and `relation` in `proof.rs`
    then rejects. So the theorem is about the result of Rust whenever all nine are nonzero.
    `Verifier.Checks` requires this (`poles`), and a recursive verifier has no witness otherwise.
  - `proof.rs` and `recursion.rs` choose the inputs: the order of the opened columns, the challenges,
    the public words and the point. This is a part of the models of the two verifiers. The provers
    have two implementations of `Arith` of their own, which only matter for completeness.
    `ProverArith` in `proof/prover_arith.rs` skips a block like `Native`, if the value of its guard
    is zero. The CUDA prover builds one program for each selector mask (`trace` in
    `prover/prover-cuda/src/rows.rs`, on the recorder `Graph`). A mask has the selectors that are
    not zero on all rows of a range, and the others become the constant zero. `Graph` skips a block
    only if its guard is this constant. First proofs have relations of their own (`proof/late.rs`),
    and nothing here is about them.
  - The guards of `nativeConstraint` are written by hand. `native_skips_only_zero_blocks` compares
    the crate with and without skips, on rows of every kind and on random selectors. The values are
    the same if the four conditions hold. If one fails they can still be the same for particular
    inputs, but they differ in all samples of this test.
  - The native verifier evaluates at a random point, and `Verifier.Accepts` has no skips. The two
    can differ if one of the four conditions fails at this point. For a uniform point
    and `2^n` rows this has a probability of at most `4 n / |Ef|`, less than `2^-185`. Lean does not
    state this count, and no fraction of `Budget` charges it. The recursive verifiers never skip.
- **Other hand-written models.** The rest of the models restates `core/rvm/src` too. `Drift`
  compares one permutation, four tree hashes, one path of two levels, the native
  commitment of two batches and parts of one accepted proof. This detects drift and does
  not prove that the formulas are equal. No sample is a batch that the native commitment
  refuses. `Pack` is compared on the exported chunks, whose rows must be those of
  `Compiled/Commit`. The size limits in `Layout.Valid` have no such comparison.
  `Trace.next` and the running sum read zero after the last row, because the shifted
  kernel in `kernels` of `core/rvm/src/proof.rs` does not wrap around. The recorded runs and
  `Drift` have a single row with its next columns given, so they cannot detect another rule there.
- **Existence of accepted traces.** No theorem builds a trace with `Trace.Accepted`. So it
  is not mechanized that the theorems about accepted traces are not vacuous. The Rust tests
  prove and verify aggregates of two and four children, under keys of a test policy.
- **The program behind the digest.** An accepted trace with the digest of a key absorbs
  chunks with this sponge hash (`program_digest`). What these chunks are is the only hypothesis
  about the trace apart from `Trace.Accepted`. For the commitment alone it is `Trace.Absorbs`:
  the exported chunks are among them. They are the chunks of the commitment and the second row
  of every fold in the entire program, also of the child verifiers, which establish that all
  Merkle chains are disjoint. Without this a chain of the commitment could end in the digest of
  another one. For the children and for a shrink program it is `Trace.AbsorbsFull`, every chunk
  of the program. The program with this digest has all of these chunks and the same hash, so if
  the trace absorbs another program, the two collide. The collision resistance of the sponge
  connects the digest to both hypotheses, and it is assumed. Lean does not recompute the digest
  of a key.
- **Collision resistance.** That collisions of `quaternaryLeaf8`, of the tree over
  `quaternaryNode` and of the program hash are hard to find is assumed. The key of a child is
  such a digest. `shrink_wrapper_sound` and `ProductionShrink` give one inner statement for it,
  and only this assumption excludes others. The chains of the registry (`registry::step`) are
  made of the same digests.
- **Challenges.** The theorems need constraints that vanish at many values of `alpha`, `gamma`
  and `beta`. A verifier draws one of each and checks it through a zerocheck and a
  commitment. The probability that this misleads it is a summand of `Soundness`. By
  `accepted_of_bivariate_constraints`, the bad values of `beta` and `gamma` have a share below
  `9 N / |Ef|`, and the summand has `14 N / |Ef|`. That the summand bounds this event is not
  proved.
- **The one-tree core.** Its lookup argument is a GKR reduction in place of the pair
  columns. The constraint of the deployed core is `evaluate_with` in `core/rvm/src/fixed.rs`, and
  that of the generic one-tree machine is `evaluate_one_tree`. The core lies between an aggregate
  and the L1 verifier, and neither constraint is modelled.
- **Shrink programs of other proofs.** The rows of four programs are proved: those of both keys
  and of both `SHRINK_PROGRAM`. An `AGG_*` proof of a single leaf bridge has a shrink program too
  (`AGG_SHRINK_PROGRAM`, and `AGG_SHRINK_N26_PROGRAM` for an N26 first proof). Its chunks are not
  exported, so for it `shrink_wrapper_sound` still assumes `RecursiveVerifier.Satisfies`,
  `ShrinkWrapper` and `ShrinkChecks`. The Rust tests in `core/rvm/src/aggregate/tests/checks.rs`
  find the rows of `ShrinkChecks` in the compiled programs, and check that a proof with another
  limb in one of the cells is refused. They also do this for the four programs, where Lean proves
  it.
- **Which inner program a shrink proof has.** A shrink program fixes the machine and the
  description of the inner key, but its program digest is an input. The outer key is a digest of
  it. So `accepted_shrink_verifies_aggregate` is about an aggregate of `Aggregate::KEY` only for a
  reader who compares the outer key with the one for `KEY.program`, and up to a collision.
- **Two checks that a legacy program does not make.** The native verifier draws a point out of
  the domain again until it is outside of the folded-polynomial subgroup and the shifted
  evaluation coset. It also decodes the last lane of each root, the first values of the tables
  and the nonces as base elements. A program for a proof without a policy `AGG_*` takes the first
  draw and leaves these cells free. These are the shrink programs in the chain of a single proof
  and the fixed n19 core, which the L1 verifier pins. The core also verifies the last shrink
  proof of an aggregate. They give `Checks false`, and `Accepts` only for a `Regular` proof. That
  the opening is sound without these two checks is not proved, and no fraction of `Budget` charges
  it. The upper limbs of the last lane of a root enter the transcript and no other check, so a
  prover can draw later challenges again without another commitment. This needs an argument in the
  random oracle model that counts hash queries. The bridge over a first proof
  lacks the two checks as well, and no theorem is about it. The proof of the sample is
  `Regular`.
- **The converse.** An accepted proof need not satisfy the rows. A digit row refuses the lane
  `-1`, which the native verifier takes as work. And if the filter refuses the first point out
  of the domain, the native verifier draws again, but `CheckRows` has no witness. Over all proofs
  that such programs verify in an aggregate of four, this has a probability of at most
  `2^-163.26` ([security analysis](../../docs/security.md#flat-aggregation)). Completeness of the
  recursive verifier is not proved. The Rust tests run it on real proofs.
- **The model of the native verifier.** `Verifier.Accepts` is about a decoded proof with
  expanded paths, one for each query, and with the constraint without skips. Rust removes
  duplicate indices (`Queries::sample`), hashes one shared tree
  (`quaternary::Tree::authenticate`) and skips blocks with a zero guard. So its acceptance follows
  only up to a collision of the Merkle leaf or node hash, and if the selectors at the point of the
  proof have `SkipExact`. The encoding as bytes and the limit of
  `2^32` repeated draws are not modelled. The model takes any `WellFormed` schedule, any
  `description` and any field elements as public words. Rust derives the first two from a
  `Key` and takes a typed `ZkVmId`.
- **The comparison of this model.** `Drift` evaluates these parts of it on one real proof:
  the formulas, 14 steps of the transcript, the zerocheck with an exported value of the
  chips, the indices of all seven queries, one path with its fold, the fold of another query,
  the work, the last equation and `Regular`. The sample has two rounds, and the schedule of
  the children has three. `sampleProof` is a partial projection of the accepted proof. It is
  no witness of `Verifier.Accepts`, and no theorem says that one exists.
- **What an accepted child proof means.** No theorem derives a trace of the child from
  `Checks false` or `Accepts`. That is the soundness of the zerocheck and of WHIR.
- **The theorems behind the formulas.** `Soundcalc` derives every fraction of `Compiled/Budget`.
  It evaluates the bounds of BCHKS25 (Theorem 4.2), WHIR (Theorem 5.2) and BCIKS20, and proves that
  they are rounded outward and used in their range. The theorems themselves are assumed, and so are
  the bounds for every zerocheck, sumcheck, batch and lookup argument. Theorem 4.2 is used as a
  bound for mutual correlated agreement inside the Johnson bound. For leanPCS, gkr-keccak and the
  bytecode of leanVM, which are over `GF(2^192)`, these are modeling assumptions: this theorem and
  that of BCIKS20 on additive domains in characteristic two, and the reductions of gkr-keccak to its
  ring switch and paired opening. `formal/gkr-keccak` proves the algebraic steps of these two, but
  not the reductions to them
  ([security analysis](../../docs/security.md#modeling-assumptions)). Outward rounding is about
  rational numbers up to the root. For an odd `b`, that it also holds for the irrational root is
  not stated in Lean.
- **Sizes behind the formulas.** The formulas are written by hand after the Python code. They give
  the fractions of `Budget`, and no test compares them for other parameters.
  - The multiplicities are literals, and so are the constraints, degrees, ports, active rows and
    equality checks of first proofs and clients, and the tables of `BinaryWhir`.
  - For the recursion machine, the degree, the number of constraints and the lookup terms are those
    of the models (`rvm_sizes_agree`). `tupleDegree = 7` and `publicTerms = 9` are literals, which
    `soundcalc` compares with the measurements of the Rust tests.
  - `toSoundcalc` sets the degree of the constraints to 3 and the work before foldings, batches and
    points out of the domain to zero. The Rust test checks this degree. The two-adicity is 32.
- **The BEEP games.** The theorems for the n19 circuit and the n17 verifier are in the Tarn package,
  which uses Mathlib. Nothing connects the two packages but equal fractions. The game for n19 is a
  model and not the protocol of the one-tree core, which starts its zerocheck at the point and the
  claim that GKR leaves ([S-28](../../docs/security.md#s-28-and-lean-4360)).
- **Transcript framing.** The sponge absorbs no lengths and pads with zeros, three transcripts
  start from the same state, and `Key::description` leaves out `wrap_mode`, `constraint_degree`,
  `hash_size_bits`, `frontier_depth`, `min_zk_blinding_dof` and `aggregation`. The last one also
  selects the checks of the program that verifies the proof. That this is harmless depends on fixed
  message orders and on the current policies
  ([security analysis](../../docs/security.md#transcript-framing)).
- **Reduction.** `Soundness` adds errors. That a false aggregate implies one of
  the summed events is assumed, as is the scope of each profile. A client error of
  zero means that the profile covers the wrapper alone.

## Audit

`Rvm.lean` prints the axioms of every public theorem. `Audit.lean` reads the
elaborated environment, so it also checks cached builds. It rejects

- any axiom besides `propext` and `Quot.sound`, for every constant with its private
  helpers. `Classical.choice` is also allowed in `Field`, `Digits`, `Layout`, `Restart`,
  `Aggregate`, `Production`, `Batch`, `Chips`, `Poseidon2`, `Memory`, `Chain`, `Trace`,
  `Transcript`, `Frobenius`, `Verifier`, `Children`, `ProgramTrace`,
  `ProductionChildren`, `ProductionShrink`, `AirEquiv`, `AirSkip`, `SecurityClaims` and
  `Reflect` without `Table`, `Evidence`, `Equality`, `Dag` and `Tampered`, because the
  certificates of core's `grobner` depend on it. Three modules also use it themselves:
  `Memory` calls `Classical.byContradiction` to find the supplier of a tuple and to read a
  selector, `Reflect/Queries` calls `Classical.choose` to take one opening for each query,
  and `ProductionChildren` calls it to take one proof for each child.
  `Commitment`, `Circuit`, `Pack`, `FullProgram`, `Drift`, `Rat`, `Schedule`, `Soundness`,
  `Soundcalc`, `Compiled`, `Spec`, `SecurityClaimsConstructive`, `ProductionChecks2`,
  `ProductionChecks4`, `ProductionChecksShrink2`, `ProductionChecksShrink4`, `AirChecks`,
  `Reflect/Table`, `Reflect/Evidence`, `Reflect/Equality`, `Reflect/Dag` and `Reflect/Tampered` are
  constructive.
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
  theorem that is not printed exactly once. Helpers of the compiler need no print, but a
  theorem with a source range is never taken for one, whatever its name.
