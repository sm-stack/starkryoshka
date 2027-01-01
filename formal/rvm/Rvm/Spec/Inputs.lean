import Rvm.Spec.Types
import Rvm.Memory
import Rvm.Chain
import Rvm.Compiled.Aggregate2
import Rvm.Compiled.Aggregate4
import Rvm.Compiled.Air
import Rvm.Compiled.Budget
import Rvm.Compiled.Drift
import Rvm.Compiled.Machines
import Rvm.Compiled.Production
import Rvm.Compiled.Shrink2
import Rvm.Compiled.Shrink4
import Rvm.Compiled.Verifier
import Rvm.Children

/-! The data that the claims are about, where it comes from, and what is missing.

Lean does not check where these values come from. Two tests outside of Lean compare
every file in `Compiled` byte by byte with values that they compute again:

- `lean_export_in_sync` in `core/rvm/src/aggregate/tests/lean_export.rs` for
  `Machines`, `Production`, `Aggregate2`, `Aggregate4`, `Shrink2`, `Shrink4`, `Air`, `Verifier`,
  `Poseidon2Keys` and `Drift`, and for `Commit`, which only the proofs use. The modules whose
  names end with `Cert` are for the proofs too, and this file does not import them. They have the
  certificates of the four programs and of the recorded runs. Nobody has to trust them, because the
  kernel checks them.
- `test_lean_budget_in_sync` in `soundcalc/tests/test_aggregate.py` for `Budget`.

## What remains external

No claim covers the following. Each is an assumption of the security argument.

- **The relation of `air.rs`.** `rust_air_symbolic_equiv` proves for all inputs that
  `Relation::new`, `Air::selectors_at_point` and `evaluate` of `core/rvm/src/air.rs` compute
  `Bus.publicSum`, `markedAtPoint` and `Bus.rowConstraint`, for the layouts and restarts of both
  aggregates and of their children. For `Relation::new` this is about its result when the nine
  public denominators are nonzero. Five things about it are not proved.
  - *The recording.* A Rust test runs the functions of the crate on a recorder of the trait `Arith`.
    That the lists in `Compiled.Air` are its output without repeated operations, and that
    `AirOp.value` is what `Native` computes for each of the four operations, is checked or read off in
    Rust. The functions are generic, and a branch of them depends on a value only through `absent` and
    through a missing inverse, which the next items are about. Other layouts have no recorded run.
    Neither have the two constraints for machines without pair columns, so no claim covers them. One
    is `evaluate_one_tree`, for the generic one-tree machine (`verify_one_tree` in `proof.rs`). The
    other is that of the deployed fixed n19 core, `evaluate_with` and `evaluate_bound` in `fixed.rs`,
    which call `block_constraints` of `air.rs` and add wiring of their own.
  - *Poles.* The equality for the public sum is about total arithmetic, where the inverse of zero is
    zero (`AirOp.inverse`). Rust has no such inverse. If one of the nine public denominators is zero,
    `Relation::new` returns `None`, and `relation` in `proof.rs` rejects. So the claim is about the
    result of Rust whenever all nine are nonzero. `Verifier.Checks` requires this (`poles`), and a
    recursive verifier has no witness otherwise. That Rust returns `None` is read off its code.
  - *The callers.* `proof.rs` and `recursion.rs` choose the inputs: the order of the opened columns,
    the challenges, the public words and the point. `Verifier.rowValue` and the checks of the
    compiled programs restate this for the two verifiers. The provers have two implementations of
    `Arith` of their own, which only matter for completeness. `ProverArith` in
    `proof/prover_arith.rs` skips a block like `Native`, if the value of its guard is zero. The CUDA
    prover builds one program for each selector mask (`trace` in `prover/prover-cuda/src/rows.rs`,
    on the recorder `Graph`). A mask has the selectors that are not zero on all rows of a range, and
    the others become the constant zero. `Graph` skips a block only if its guard is this constant.
    First proofs have relations of their own (`proof/late.rs`), and no claim is about them.
  - *Skipped blocks.* `Native::absent` leaves out a block if its guard is zero.
    `native_skips_exact` says when the value is the same, for guards that are written by hand. This
    holds on every row of a valid machine. But `verify` evaluates at a random point, and
    `Verifier.Accepts` has no skips. If one of the four conditions of `SkipExact` fails there, the two
    can differ. A guard is a multilinear polynomial in the point
    (`restarts_and_capacity_sound`), and if it is zero on all rows then so are the selectors of its
    block. So for `2^n` rows and a uniform point this has a probability of at most `4 n / |Ef|`, which
    is less than `2^-185`. No claim states this count, and no fraction of `Budget` charges it. The
    recursive verifiers never skip.
  - *`Layout::is_valid`.* `Layout.Valid` restates it, and nothing compares these two.
- **Other hand-written models.** `Trace.next` and the running sum read zero after the last row. This
  restates the shifted kernel in `kernels` of `core/rvm/src/proof.rs`, which does not wrap around.
  The recorded runs and `Drift` have a single row with its next columns given, so they cannot detect
  another rule there. `Drift` compares one permutation, one digest of each kind of leaf and of a
  node, one path of two levels with `Tree::verify`, and `aggregatePublicHash` with the native
  `aggregate_public_hash` for one batch of two and one of four. It does not prove that these are
  equal, and it has no batch that the native function refuses. It also has the chips, the lookups and
  the whole constraint at one sample, for a reader who wants to see numbers.
- **Existence of accepted traces.** No claim says that a trace with `Trace.Accepted`
  exists. The Rust tests prove and verify aggregates of two and four children, under keys
  of a test policy.
- **Facts that only the Rust test checks.** `slice` in `lean_export.rs` compiles both
  programs. It checks that the exported chunks are part of the program whose digest is
  `KEY.program`, that they include every row that `leaf` and `commit` add, so that no
  other chunk belongs to the commitment, and that the ports are exactly the cells
  that each child verifier reads as its statement. `chains` has the second row of every
  fold. Lean checks that there is one for each fold of the layout. The test also checks that
  `aggregate2Program` and `aggregate4Program` are the programs whose digests are `KEY.program`,
  and counts their rows of each kind. Lean checks that these programs contain the exported
  slices, but it computes no digest. For the shrink programs of both keys the test runs `shrink`
  and the padding to `Layout::SHRINK_N20`. It checks that `aggregate2ShrinkProgram` and
  `aggregate4ShrinkProgram` have the digests `SHRINK_PROGRAM`, and counts the rows before the
  padding. It also exports `Key::description` of both keys.
- **Program hash.** In `accepted_trace_commits` and `accepted_aggregate_verifies_children` the
  claimed digest is `programHash2` or `programHash4`, and in `accepted_shrink_verifies_aggregate`
  it is `shrinkHash2` or `shrinkHash4`. It is the sponge hash of the chunks that the trace
  absorbs. What these chunks are is the only hypothesis about the trace apart from
  `Trace.Accepted`:
  - `accepted_trace_commits` needs `Trace.Absorbs`. The chunks are the constants, folds, digits,
    dots and gates of the commitment, and the second row of every fold of the whole program,
    also of the child verifiers.
  - `accepted_aggregate_verifies_children` and `accepted_shrink_verifies_aggregate` need
    `Trace.AbsorbsFull`, every chunk of the program.

  The program of the key has these chunks and this digest, so a trace that absorbs another
  program gives a collision of the sponge. That nobody finds one is assumed. Lean does not
  compute the digest of a program.
- **Poseidon2.** `poseidon2_three_rows_iff` says that three rows compute the permutation,
  and in `accepted_trace_commits` the compression is `quaternaryLeaf8`, made from it. That
  collisions of this function, or of a tree over `quaternaryNode`, are hard to find is not
  proved. `shrink_wrapper_sound` and `accepted_shrink_verifies_aggregate` give an inner statement
  for an outer key. That nobody finds another one with the same key is this assumption for
  `quaternaryLeaf8`. `batch_binding_and_domain_separation` returns a collision and holds for any
  compression.
- **Challenges.** `logup_sound_without_separation` and the claims about chips need constraints that
  vanish at several values of `alpha`, `gamma` and `beta`. A verifier draws one of each. The
  probability that one draw misleads it is in the error of the aggregate layer, and its connection
  to these claims is not proved. The same holds for the zerocheck and the commitment that carry the
  constraints to a verifier.
  - *Lookups.* With `N` terms, the claim leaves fewer than `7 N` bad values of `beta`, and for every
    other one fewer than `N` values of `gamma` besides at most `N` poles. That is less than
    `9 N / |Ef|`, and `Soundness.logup` charges `14 N / |Ef|`. No claim states this count.
  - *Separation.* `Trace.Accepted` does not say that some `beta` tells all tuples of a trace apart.
    Only the other way to an accepted trace, in `logup_memory_coherent`, assumes it. `soundcalc`
    does not charge such an assumption, which would be quadratic in `N`.
- **Shrink programs.** `Aggregate::SHRINK_PROGRAM` and `Aggregate4::SHRINK_PROGRAM` verify a proof
  of an aggregate. `accepted_shrink_verifies_aggregate` has no hypothesis about a row of them.
  - *The inner program is an input.* These programs fix the machine, the restarts, the schedule
    and the description of `KEY`, but not `KEY.program`. The inner program digest is part of the
    inner statement, and the outer key is the digest of it and of the inner key. So whoever reads
    the outer statement has to compare the outer key with the one for `KEY.program`. The last part
    of `VerifiesProof` then gives `KEY.program` or a collision.
  - *Two layers.* `Verifier.Accepts` for an aggregate does not give a trace of it, as the item on
    valid proofs below says. So `accepted_shrink_verifies_aggregate` and
    `accepted_aggregate_verifies_children` are not composed here.
  - *Shrink programs of leaves.* An `AGG_*` proof of a single leaf bridge also has a shrink
    program (`AGG_SHRINK_PROGRAM` and `AGG_SHRINK_N26_PROGRAM`). Their chunks are not exported. For
    them `shrink_wrapper_sound` still assumes that the program has the rows of the verifier, of
    `ShrinkWrapper` and of `ShrinkChecks`.
- **Which programs have all checks.** `recursive_verifier_sound` and `shrink_wrapper_sound` are
  about programs with the rows `CheckRows`. In Rust these verify a proof with a policy `AGG_*`:
  a child, the bridge below a child, or an aggregate. Lean proves that the programs of both
  aggregates and of their shrink proofs have these rows. For the other programs only the tests
  in `core/rvm/src/aggregate/tests/checks.rs` check it.
  - *Legacy programs.* The chain of a single proof, the bridge over a first proof and the fixed
    core keep their old programs, because the L1 verifier pins the key of the core. So the core
    also verifies the last shrink proof of an aggregate without these rows. Such a verifier takes
    the first point out of the domain, where the native one draws again until the point is
    outside of the folded-polynomial subgroup and the shifted evaluation coset. It also does not
    constrain some transcript cells to base elements, which the native one decodes as such: the
    last lane of each root, the first values of the tables and the nonces. It enforces
    `Verifier.Checks false`, and `Verifier.Regular` is the rest. The soundness of its opening has
    to be argued for `Checks false`, and no fraction of `Budget` charges the difference.
    - The missing filter costs nothing. For a point from the whole field the error is at most
      `n / |Ef|`, and `soundcalc` charges `n / (|Ef| - n - D)` for the filtered one, which is more.
    - The free limbs are an open obligation. The upper limbs of the last lane of a root enter the
      transcript and no other check. So a prover can draw all later challenges again without another
      commitment. The sum of interactive errors has one draw for each commitment. This needs an
      argument in the random oracle model that counts hash queries.
  - *Completeness.* The transcript of a recursive verifier has no second draw. If the filter
    refuses a first point, the native verifier accepts a proof with the next one, and the
    recursive verifier has no witness for this proof. An honest prover then has to change
    something and prove again. `docs/security.md` bounds the probability.
- **Model of the native verifier.** `Verifier.Accepts` restates `verify` of `proof.rs` and
  the direct opening of `core/whir` on a decoded proof. The encoding of a proof as bytes and
  the limit of `2^32` on repeated draws are not modelled.
  - *Expanded paths.* Every query has its own leaf and its own whole path. Rust removes
    duplicate indices (`Queries::sample`) and hashes one shared tree
    (`quaternary::Tree::authenticate`). `openings_form_one_tree_or_collide` proves that all openings
    of a tree agree wherever their paths meet, unless two of them yield a collision of the Merkle
    leaf or node hash.
  - *No skipped blocks.* The model evaluates the whole constraint, and Rust uses `Native::absent`.
    Both have the same value if the selectors at the point of the proof have `SkipExact`
    (`native_skips_exact`). At a uniform point this fails with a probability below `2^-185`, as the
    item on skipped blocks above says.
  - *Acceptance.* So the native Rust verifier accepts a proof with `Verifier.Accepts` if no two of
    its openings yield such a collision and the selectors at its point have `SkipExact`. That Rust
    then accepts is read off its code.
  - *Free parameters.* The model takes any `WellFormed` schedule, any restarts that fit the
    layout, any digest as `description` and any field elements as public words. Rust derives
    the schedule and the description from a `Key`, and computes the nine words from
    `PublicInputs` with a typed `ZkVmId`. The layout and the schedule of the children are those of
    `Child::key`, which the Rust test exports.
- **Comparison of the native verifier.** `rust_lean_verifier_matches` evaluates parts of the
  model on parts of one proof of a small machine that Rust accepts.
  - `sampleProof` is a partial projection of that proof, with the leaves of two queries and
    one path. It is no witness of `Verifier.Accepts`. As for `Trace.Accepted`, no claim says
    that a proof with `Verifier.Accepts` exists.
  - The order of messages and challenges comes from the Rust test, which writes it once more
    and compares it with the tapes of the recursive verifier and with a native transcript.
    The native verifier is not instrumented. It takes part because it accepts the same proof.
  - The value of `aux_value` is read from the tape of the recursive verifier, because the
    native function is private. The native `verify` calls it when it accepts the proof, so
    it is compared only indirectly.
- **What a valid proof means.** No claim derives a trace of the child from
  `Verifier.Accepts` or from `Checks false`. That is the soundness of the zerocheck and of
  WHIR, whose error `soundcalc` computes.
- **Lower layers.** No fraction of `Budget` is an input of the argument.
  `soundcalc_rvm_layers_derived` computes the errors of the recursion layers with two tables, and
  `soundcalc_budget_derived` those of every first proof, every client, `fixedN19` and `stageBN17`.
  What is left:
  - *The theorems of the papers.* `Rvm.Soundcalc` evaluates the bounds of BCHKS25 (Theorem 4.2),
    of WHIR (Theorem 5.2) and of BCIKS20 for unique decoding. It proves that they are rounded
    outward and that the parameters are in their range. That they bound the error of an opening is
    assumed. The same holds for the errors of every zerocheck, sumcheck, batch and lookup argument.
    - Every WHIR layer over `Ef` uses Theorem 4.2 of BCHKS25 as a bound for *mutual* correlated
      agreement, which WHIR needs, inside the Johnson bound and with `m` from 4 to 24. The layers
      n19 and n17 use BEEP.
    - The openings over `GF(2^192)` are those of leanPCS, of gkr-keccak and of the guest bytecode of
      leanVM. For them this is a modeling assumption: the same bound, as mutual correlated
      agreement, for additive domains in characteristic two. Every level with this bound has
      `m ≥ 3`, which `BinaryLevel.Johnson` requires.
    - Level zero of leanPCS and gkr-keccak uses unique decoding with the bound of BCIKS20, on the
      same additive domains.
  - *Reductions of gkr-keccak.* `indexedTerms` and `pairedErrorAt` have the degrees and events of
    its argument, and the argument is not proved here. `formal/gkr-keccak` counts roots over any
    field of characteristic two and takes the reduction to these events as a hypothesis. Its
    modules `RingSwitch` and `PairedOpening` prove the algebraic steps constructively. Its module
    `ProtocolField` constructs `K = GF(2^64)` and `E = GF(2^192)` and states these steps over `E`.
    `GkrKeccak/Spec.lean` lists its claims.
    - The fields have no hypotheses. Rabin's test for degree 64 is proved (`rabin_64`), and it shows
      that `x^64 + x^4 + x^3 + x + 1` is irreducible (`P64_irreducible`). `y^3 + y + 1` has no root
      in `K` (`cubic_no_root_in_K64`), and `E = K[y] / (y^3 + y + 1)` has `2^192` elements
      (`E192.space_card`).
    - A ring switch costs two linear tests. Some Frobenius row of a nonzero difference of slices
      does not vanish (`moore_row_survives`), because the rows are a Vandermonde matrix at the 64
      conjugates of `x`, which are distinct in `E` (`E192.gen_orbit_valid`). A false vector of
      slices then passes for at most `2 / 2^192` of the coins (`ring_switch_sound_E192`).
    - A paired opening reads two words at one set of positions, and counts as one interleaved word.
      It has two charges more than a single opening. The challenge `gamma` has
      `(2^depth + 1) / 2^192`, for one more proximity gap with unique decoding and a batch of two
      words, and `eta` has `1 / 2^192` for another batch. The total is `(2^depth + 2) / 2^192`, with
      the `depth` of level zero. The two batches are proved for any cross values fixed before
      `gamma` and `eta` are drawn (`paired_eval_sound_E192`). The proximity gap `2^depth / 2^192` is
      the unique decoding above, a hypothesis of `paired_opening_error_E192`.
    - Still assumed are the reduction of the acceptance of a false claim to these events, and that
      the Rust verifier agrees with the models. For `field.rs` the agreement is proved up to copies
      of its functions in Lean, without the integer multiplications of `clmul` and the addition
      chain of `K::inv`.
  - *Irrational roots.* `Q` has only rational numbers. For an odd `b` the root `√(2^b)` is
    irrational, so outward rounding is a statement about all rational numbers whose square is at
    most `2^b`. That it also holds for the root, by continuity, is not stated in Lean. Odd rates
    occur in the first proofs of n25 and in two levels of the guest bytecode of leanVM.
  - *Sizes of the relations.* That a real child has the errors of its profile is not proved. The
    constraints, degrees, ports, active rows and equality checks of first proofs and clients are
    literals in `Profiles`. So are the queries, the work and the multiplicities of the openings over
    `GF(2^192)` in `BinaryWhir`. The tests of `soundcalc` and Rust check some of these numbers.
    `publicTerms = 9` and `tupleDegree = 7` in `Soundness` are literals too. `soundcalc` compares
    them with measurements of the Rust tests.
  - *Fixed fields of a schedule.* `toSoundcalc` takes the lists of an exported schedule. It sets the
    degree of the constraints to 3, and the work before foldings, batches and points out of the
    domain to zero. The Rust test checks the degree. The two-adicity 32 of `Ef` is a literal.
  - *Transcription.* The formulas restate the Python code by hand. Lean checks that they give the
    fractions of `Budget`. Nothing in this repository compares them for other parameters. The
    multiplicities `explicit_m` belong to the analysis and not to a proof, and the bound holds for
    each one in the strict regime.
  - *The last two layers.* `fixedN19` and `stageBN17` have the errors of two BEEP games. The bounds
    of these games are theorems of another package with Mathlib, `tarn/l1-verifier/soundness`:
    `sound` in `BeepVmless/Schedules.lean`, and `core_n19` and `outer_n17` in
    `BeepVmlessSoundness.lean`. `exact_core` and `exact_outer` there only evaluate the sums, and so
    does this package, with the same parameters.
    - `fixedN19` also has `fixedCost / |Ef|`. The number 11,796,795 is the summed degree budget of
      83 root events of GKR and LogUp. They are outside of the bare BEEP game, and enter `composed`
      in `BeepVmlessSoundness.lean` as hypotheses.
    - The game for n19 is not the protocol of the core, and no theorem relates them. The core runs
      GKR before it draws `alpha`. Its zerocheck starts at the row of the last GKR claim,
      `leaf.row`, with the claim `alpha^68 * leaf.claim`. The model (`BeepRvm/Protocol.lean`) draws
      a new point and starts with zero. Each of the nine last steps of GKR draws three coins at
      once, and `composed` has an event in one coin for each. The numbers agree.
- **Transcript framing.** These conventions of the Rust code are part of the argument for
  Fiat–Shamir. `docs/security.md` explains them.
  - The sponge overwrites its rate, pads a message with zeros and absorbs no length. Two messages
    with the same blocks are told apart only because the protocol fixes the order and the length
    of all messages.
  - The transcripts of the recursion machine, of first proofs and of the fixed core start from the
    same capacity `emptyCapacity`. Only their first messages tell them apart.
  - `Key::description` leaves out `wrap_mode`, `constraint_degree`, `hash_size_bits`,
    `frontier_depth` and `min_zk_blinding_dof`, which are the same for all policies. It also leaves
    out the flag `aggregation`. This changes the bits of work, which the description has, and
    selects `Checks` for the program that verifies the proof, which only that program has.
  - `initialize` in `core/whir` joins the opened functional and the first value of a table with a
    challenge `beta`. This adds about `1 / |Ef|` for each polynomial of a list, which `whirUnion`
    leaves out. It is below `2^-185` for each opening.
- **Fiat–Shamir and extraction.** That a false aggregate implies one of the added
  errors needs the random oracle model and an extractor through the recursion. -/
namespace Rvm
namespace Spec
namespace Inputs

/-! ## Keys, from `Aggregate::KEY` and `Aggregate4::KEY` -/

/-- Block sizes and transcript restarts. The Rust test checks that the compiled
programs have these keys under `Policy::AGG_BRIDGE_N22`. -/
abbrev machine2 : Aggregate := Compiled.Two.machine
abbrev machine4 : Aggregate4 := Compiled.Four.machine

/-- `KEY.program`, the four lanes of the program digest. -/
abbrev programHash2 : List Nat := Compiled.Two.program
abbrev programHash4 : List Nat := Compiled.Four.program

/-! ## Commitments of the programs of both keys, from `Finished::chunks` -/

/-- The part of a program that commits to the children: all constants, and every
packed chunk that has a row of `leaf` or `commit`, with its position. The field `chains`
has the second row of every fold of the program, also of the child verifiers. The Rust test
takes them from the programs whose digests are `Aggregate::KEY.program` and
`Aggregate4::KEY.program`. -/
abbrev aggregate2CommitSlice : ProductionSlice := Compiled.Production.Two.slice
abbrev aggregate4CommitSlice : ProductionSlice := Compiled.Production.Four.slice

/-- Every chunk that the program digest of each key hashes. The field `program` only
names the digest. The Rust test checks that it is the one of these chunks. -/
abbrev aggregate2Program : FullProgram := Compiled.Aggregate2.program
abbrev aggregate4Program : FullProgram := Compiled.Aggregate4.program

/-- `SHRINK_PROGRAM` of both keys: the digest of the program that verifies a proof of an
aggregate, and every chunk of it, with the padding to `Layout::SHRINK_N20`. The Rust test
checks that the digest is the one of these chunks. -/
abbrev shrinkHash2 : List Nat := Compiled.Two.shrinkProgram
abbrev shrinkHash4 : List Nat := Compiled.Four.shrinkProgram
abbrev aggregate2ShrinkProgram : FullProgram := Compiled.Shrink2.program
abbrev aggregate4ShrinkProgram : FullProgram := Compiled.Shrink4.program

/-- The cells of each child: its program digest and public words, which are
transcript cells of its verifier, and the three packed leaf cells. -/
abbrev aggregate2ChildPorts : List LeafPorts := Compiled.Production.Two.ports
abbrev aggregate4ChildPorts : List LeafPorts := Compiled.Production.Four.ports

/-- Where the constants of the commitment are. -/
abbrev aggregate2CommitCells : CommitCells := Compiled.Production.Two.cells
abbrev aggregate4CommitCells : CommitCells := Compiled.Production.Four.cells

/-! ## The key of every child, from `Child::key`

The Rust test checks for three programs that `Key::description` does not depend on the
program. -/

/-- `Layout::SHRINK_N20`, which is also the layout of the shrink programs of both aggregates. -/
abbrev childLayout : Layout := Compiled.Verifier.Child.layout
/-- The schedule of `Policy::AGG_SHRINK_N20`. -/
abbrev childSchedule : WhirSchedule := Compiled.Verifier.Child.schedule
/-- The schedule of `Policy::AGG_BRIDGE_N22`, for the proofs of both aggregates themselves. -/
abbrev aggregateSchedule : WhirSchedule := Compiled.Verifier.Bridge.schedule
/-- The schedules of `Policy::BRIDGE_N22` and `Policy::SHRINK_N20`. Only the budget uses them:
the first below a single chain, the second for the last shrink proof above an aggregate. -/
abbrev singleBridgeSchedule : WhirSchedule := Compiled.Verifier.SingleBridge.schedule
abbrev shrinkSchedule : WhirSchedule := Compiled.Verifier.Shrink.schedule
/-- The schedules of first proofs, `DUAL_*` of `core/whir`. Only the budget uses them. The last
two have more work, for children of an aggregate of four. -/
abbrev dualN25Schedule : WhirSchedule := Compiled.Verifier.DualN25.schedule
abbrev dualN26Schedule : WhirSchedule := Compiled.Verifier.DualN26.schedule
abbrev dualN22Schedule : WhirSchedule := Compiled.Verifier.DualN22.schedule
abbrev dualN25Work18Schedule : WhirSchedule := Compiled.Verifier.DualN25Work18.schedule
abbrev dualN26Work22Schedule : WhirSchedule := Compiled.Verifier.DualN26Work22.schedule

/-! ## Recorded runs of `core/rvm/src/air.rs`

The Rust test runs the functions of the crate on a recorder of `Arith`, which turns every call of
an operation into one `AirOp`. An operation that is called again with the same operands is in a list
once. -/

/-- The runs for one machine: the 24 results of `Air::selectors_at_point`, and the one of
`evaluate`. -/
structure RecordedMachine where
  layout : Layout
  restarts : List Nat
  selected : List Nat
  result : List Nat

/-- Both aggregates, and the machine of their children and shrink programs. -/
abbrev recordedMachines : List RecordedMachine := [
  ⟨machine2.layout, machine2.restarts, Compiled.Air.Selectors.outTwo, Compiled.Air.Evaluate.outTwo⟩,
  ⟨machine4.layout, machine4.restarts, Compiled.Air.Selectors.outFour, Compiled.Air.Evaluate.outFour⟩,
  ⟨childLayout, [], Compiled.Air.Selectors.outChild, Compiled.Air.Evaluate.outChild⟩]

/-- The operations of `Air::selectors_at_point` for all three machines, one after the other. -/
abbrev recordedSelectors : List AirOp := Compiled.Air.Selectors.ops
/-- The operations of `evaluate` for all three machines. Most of them belong to all. -/
abbrev recordedEvaluate : List AirOp := Compiled.Air.Evaluate.ops

/-- `Relation::new`, with the eight powers of `beta`, the 82 powers of `alpha` and the public sum
as its results. The Rust test checks that all three machines make the same calls. -/
abbrev recordedRelation : List AirOp := Compiled.Air.Relation.ops
abbrev relationResults : List Nat := Compiled.Air.Relation.out

/-! ## Budget, from `soundcalc`

`soundcalc_rvm_layers_derived` and `soundcalc_budget_derived` prove every fraction. The tests
also compare the frozen tail (`shrinkN20`, `fixedN19`, `stageBN17`) and `singleBridgeN22` with
the pins of S-28 in `tarn/l1-verifier/soundness/BeepVmless/Pins.lean`, and the relation sizes
with `Machines`. -/

/-- The profiles that `soundcalc` admits as children, 15 for two and 17 for four. -/
abbrev profiles2 : List BudgetProfile := Compiled.Budget.admitted2
abbrev profiles4 : List BudgetProfile := Compiled.Budget.admitted4
/-- The errors of the aggregate layer in `soundcalc`. -/
abbrev aggregateLayer2 : Q := Compiled.Budget.aggregateLayer2
abbrev aggregateLayer4 : Q := Compiled.Budget.aggregateLayer4

end Inputs

/-! ## The sample of `Compiled/Drift`

One row, one point and one challenge, all arbitrary, with the values that the Rust
constraints take there. It is a regression check and not a proof of equality. -/

end Spec

/-- An element from its exported limbs. -/
def element (x : Nat × Nat × Nat) : Ef := ⟨Fp.ofNat x.1, Fp.ofNat x.2.1, Fp.ofNat x.2.2⟩

/-- An exported list as a function of the position. -/
def elements (xs : List (Nat × Nat × Nat)) (i : Nat) : Ef := element (xs.getD i (0, 0, 0))

/-- The cells of the exported row that a third permutation row reads. -/
def driftRow : ThirdRow where
  next := elements Compiled.Drift.next
  out i := elements Compiled.Drift.main (36 + i)
  nextGenerator := elements Compiled.Drift.main 59
  absorb := elements Compiled.Drift.main 60
  node := elements Compiled.Drift.main 61

/-- All 24 selectors at once. No real row has them, but the constraint is a polynomial. -/
def driftSelectors : Nat → Ef := elements Compiled.Drift.Bus.allSelectors

/-- The input of the sampled permutation, the first lanes of sixteen columns. -/
def driftState : Poseidon2.State := fun i => Ef.ofBase (elements Compiled.Drift.main i).c0

/-- A digest from its exported lanes. -/
def driftDigest (lanes : List Nat) : Digest := .ofLanes fun i => Fp.ofNat (lanes.getD i 0)

/-- The path of the exported opening. Its siblings go from the leaf to the root, three for each
level, in the order of their positions. A level has any digest at the position of the
path itself, where `Level` uses none. -/
def driftPath : List Level := (List.range 2).map fun v =>
  let child := Fin.ofNat 4 (Compiled.Drift.Tree.index / 4 ^ v)
  ⟨child, fun i => driftDigest (Compiled.Drift.Tree.siblings.drop
    (4 * (3 * v + if i.val < child.val then i.val else i.val - 1)))⟩

/-- `Digest` from 32 bytes, four big-endian words. -/
def digestOfBytes (bytes : List Nat) : Digest := .ofLanes fun i => Fp.ofNat (lane bytes i)

/-- `encode`: four big-endian words of eight bytes. -/
def digestBytes (d : Digest) : List Nat :=
  (List.range 4).flatMap fun i => (List.range 8).map fun j => (d.lane i).val / 256 ^ (7 - j) % 256

/-- The first `n` leaves of the exported batch. A leaf has an identifier and the bytes of
its chain key and of the hash of its public values. -/
def driftLeaves (n : Nat) : List Leaf := (Compiled.Drift.Tree.batch.take n).map fun x =>
  ⟨Fp.ofNat x.1, digestOfBytes x.2.1, fun i => Fp.ofNat (lane x.2.2 i)⟩

/-- Lookup term `k` of the exported row. -/
def driftTerm (l : Layout) (k : Nat) : Bus.Term :=
  Bus.term l driftSelectors (elements Compiled.Drift.main) (elements Compiled.Drift.next) k

/-- Lookup equation `i` of the exported row, from the exported terms. -/
def driftLookup (num den : Nat → Ef) (i : Nat) : Ef :=
  Bus.lookup num den (fun k => triple (elements Compiled.Drift.Bus.pairs) (3 * k))
    (triple (elements Compiled.Drift.Bus.sum) 0) (triple (elements Compiled.Drift.Bus.sumNext) 0)
    (element Compiled.Drift.Bus.publicSum) (driftSelectors Sel.FIRST) (driftSelectors Sel.LAST) i

/-- The constraint of the exported row, from the exported lookup equations. It is
`Bus.rowConstraint`, like `Trace.constraint`, and `row_constraint_batches_82_equations` in
`Rvm.Spec.Claims` says that this function is one batch of all equations. -/
def driftConstraint (l : Layout) (restarts : List Nat) (lookups : Nat → Ef) : Ef :=
  Bus.rowConstraint driftSelectors (elements Compiled.Drift.main) (elements Compiled.Drift.next)
    (elements Compiled.Drift.Bus.program) (hashEnd l restarts driftSelectors) lookups
    (element Compiled.Drift.alpha)

/-! ## The sample of `Compiled/Verifier`

A part of a proof of a small machine that the native `verify` accepts. The Rust test reads all
messages and challenges from the tapes of the recursive verifier of this proof, in an order
that it writes itself, and checks that a native transcript gives the same challenges. -/

section
open Compiled.Verifier.Sample

/-- Four lanes of the program digest and nine public words. -/
def sampleProgram : Digest := driftDigest program
def sampleWords (i : Nat) : Fp := Fp.ofNat (words.getD i 0)

/-- The siblings of the exported path. Its nodes have four digests each. -/
def samplePath : List Level := (List.range positions.length).map fun v =>
  ⟨Fin.ofNat 4 (positions.getD v 0), fun i => driftDigest (nodes.drop (16 * v + 4 * i))⟩

/-- A partial projection of the proof. The leaves of the first query of each round stand in
place of all others, and only the leaf of round one has its path. So `Verifier.Accepts` does
not hold for it. -/
def sampleProof : VerifierProof where
  mainRoot := (elements mainCommit 0, elements mainCommit 1)
  mainFirst := elements mainCommit 2
  auxRoot := (elements auxCommit 0, elements auxCommit 1)
  auxFirst := elements auxCommit 2
  zerocheck j i := elements zerocheck (Verifier.DEGREE * j + i)
  main := elements main
  aux := elements aux
  fold k i := elements fold (2 * k + i)
  root i := (elements root (2 * (i - 1)), elements root (2 * (i - 1) + 1))
  answer := elements answer
  closing := elements closing
  nonce := elements nonce
  auxOpening _ := ⟨fun k => Fp.ofNat (auxLeaf.getD k 0), []⟩
  mainOpening _ := ⟨fun k => Fp.ofNat (mainLeaf.getD k 0), []⟩
  opening _ _ := ⟨elements leaf, samplePath⟩

/-- Its challenges. Round zero has four queries. -/
def sampleRun : Run where
  beta := elements bus 0
  gamma := elements bus 1
  alpha := elements bus 2
  rho := elements rho
  point := elements point
  eta := element eta
  batch := elements weights 0
  scale := elements weights 1
  coin := elements coin
  ood := elements ood
  work := elements work
  query i j := elements query (4 * i + j)
  value i j := elements value (4 * i + j)
  mix := elements mix

/-- The steps of its transcript. -/
def sampleScript : List Step :=
  Verifier.script true layout schedule
    (Verifier.headCells (driftDigest description) (fun i => Ef.ofBase (sampleProgram.lane i))
      fun i => Ef.ofBase (sampleWords i))
    sampleProof sampleRun (Verifier.auxValue sampleProof.aux sampleRun.eta)
    (batch sampleRun.eta Verifier.MAIN_OPENINGS sampleProof.main)

end

end Rvm
