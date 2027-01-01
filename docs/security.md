# Security and verification scope

The wrapper proves acceptance by a particular registered verifier.
The application must separately decide whether that verifier, its
upstream proof system and its public statement meet its security policy.

## What the numbers cover

| Route | I-4 wrapper bits | Upstream execution |
|---|---:|---|
| Production | Generic adapter test | Synthetic statement |
| Counter | Generic adapter test | Counter relation |
| leanVM (Poseidon2 outer) | 129.107171 | 119.397250 bits under the conditional execution model |
| ZisK | 129.111637 | Full bound unestablished. A single conditional query and work event gives 123.764230 bits |
| SP1 v2 | 129.084117 | 100-bit upstream target. A single conditional query and work event gives 99.890801 bits |

Production and Counter exercise depth-two registration and verification.
Neither establishes a guest execution guarantee. The dedicated rows
charge the wrapper alone. A weaker inner system limits the combined
claim. No route in this table establishes 128-bit end-to-end zkVM security.

**Open obligation: legacy verifier programs.** Every wrapper chain contains recursive
verifiers that leave out two checks of the native verifier (`Checks::Legacy` in Rust,
`Checks false` in Lean). These are the fixed n19 core, all programs of a single chain, and the
bridges over first proofs below an aggregate. They do not constrain the upper limbs of some
cells that should be base elements. The soundness of such an opening needs an argument in
the random oracle model that counts hash queries. No figure in this document charges it. See
*Legacy programs* under [Flat aggregation](#flat-aggregation).

### Wrapper accounting

The [calculator](../soundcalc/soundcalc_wrapper/vmless_core.py) adds
error probabilities as exact fractions. Displayed bits are `−log₂ ε`.
The test suite compares the fractions with the local Lean
[pins](../tarn/l1-verifier/soundness/BeepVmless/Pins.lean).

| Layer | Budget in bits | Applies to |
|---|---:|---|
| AIR and bytecode opening | 134.947005 | leanVM |
| AIR | 134.003949 | SP1 v2 |
| AIR | 135.228060 | ZisK |
| Bridge n22 | 133.895491 | All three dedicated routes |
| Shrink n20 | 134.245822 | All three dedicated routes |
| Fixed n19 | 131.088369 | Shared |
| L1 verifier n17 | 129.696427 | Shared |

Each dedicated route includes one AIR and the four common layers.
Every layer below the L1 verifier must have ε ≤ 2⁻¹³¹. The L1 verifier separately
requires ε ≤ 2⁻¹²⁸. Admission requires

```text
2 × sum of layer errors ≤ 2⁻¹²⁸
```

Both soundcalc and Lean's `i4` theorem enforce the 129-bit threshold
before rounding. The `sharp` theorem also proves strict inequality at
the three pinned schedules.
These interactive wrapper bounds credit 16–24 bits of proof-of-work
(PoW) grinding per query phase, modeled as one uniform draw per attempt.
No independence between layer failures is required. WHIR uses explicit
Johnson-bound estimates. BEEP uses the kernel-checked Dual-LP list bounds.
WHIR uses no bound beyond the Johnson radius. BEEP goes beyond it, with list
bounds that are proved for random domains. The WHIR openings still rest on the
[modeling assumptions](#modeling-assumptions) below, in particular for fields of
characteristic two.

The concrete protocol relies on Merkle binding, the hash functions,
the transcript and Fiat–Shamir assumptions. The domain calculation
averages over random domain words. The implementation derives the words
from tagged Keccak output. A proof of the interactive game alone gives
no concrete quantum random-oracle reduction for these implementations.
The wrapper uses hashes and field arithmetic without a setup ceremony.

The width-16 base-leaf compression uses a distinct additive tag in
lane 15 and feed-forward on lanes 0–3. The verifier fixes the payload
type and tree height for every commitment. This framing is part of
the binding assumption. An additive tag in a full-width payload alone
does not establish disjoint domains. Deployments must pin the new
keys, image and reduction together.

### Modeling assumptions

The formulas of `soundcalc` bound the error of an opening only under these assumptions. Except for
the algebraic steps of gkr-keccak named below, none of them is proved in this repository. Every
WHIR level in the Johnson regime has a multiplicity `m >= 3`: those of the recursion machine and of
first proofs, of the guest bytecode of leanVM, of leanPCS and of gkr-keccak.

- **Mutual correlated agreement.** WHIR needs mutual correlated agreement (MCA) of its codes.
  Every WHIR layer over Goldilocks³ uses Theorem 4.2 of BCHKS25 as an MCA bound, inside the
  Johnson bound and with a multiplicity `m` from 4 to 24.
- **Characteristic two.** The openings of leanPCS, of gkr-keccak and of the guest bytecode of
  leanVM are over `GF(2^192)`. For them we use the same theorem, as an MCA bound, for
  interleaved Reed–Solomon codes on additive domains in characteristic two. The guest bytecode
  has `m = 4`, and the levels of leanPCS and gkr-keccak after level zero have `m` from 3 to 92.
- **Unique decoding.** Level zero of leanPCS and gkr-keccak uses the bound of BCIKS20 for unique
  decoding, on the same additive domains.
- **gkr-keccak.** Its [reduction](../core/gkr-keccak/README.md) has three algebraic steps.
  [`formal/gkr-keccak`](../formal/gkr-keccak/README.md) proves them constructively over any field
  of characteristic two, in `RingSwitch` and `PairedOpening`. Its file `GkrKeccak/Spec.lean` lists
  all claims without proofs.

  The module `ProtocolField` constructs the field of the protocol and states the steps over it.
  `x^64 + x^4 + x^3 + x + 1` is irreducible over `GF(2)` (`P64_irreducible`), by Rabin's test for
  degree 64, which is proved (`rabin_64`). So `K = GF(2)[x] / (x^64 + x^4 + x^3 + x + 1)` is a field
  with `2^64` elements (`K64`). `y^3 + y + 1` has no root in it, and `E = K[y] / (y^3 + y + 1)` is a
  field with `2^192` elements (`E192`, `E192.space_card`) and a basis of three limbs over `K`.

  The steps are:
  - A nonzero difference of slices survives in some Frobenius row (`moore_row_survives`). The rows
    are the Moore matrix of the basis `1, x, …, x^63` of `K`, a Vandermonde matrix at the 64
    conjugates of `x`. In `E` these conjugates are distinct and `x^(2^64) = x`
    (`E192.gen_orbit_valid`).
  - A ring switch is then two linear tests, one in a coin `g_b` and one in a coin `f_p`. A false
    vector of slices passes for at most `2 / 2^192` of the coins (`ring_switch_sound_E192`).
  - A paired opening reads two committed words at one set of query positions. They count as one
    interleaved word, and the two authentication paths give no more credit. Two challenges
    combine the two claims. For any cross values fixed before them, a false claim passes the
    batch for at most `1 / 2^192` in `gamma` and `1 / 2^192` in `eta`
    (`paired_eval_sound_E192`).

  These parts are still assumed:
  - The challenge `gamma` also has the line exception of `A + gamma B` in level zero,
    `2^depth / 2^192`, where `2^depth` is the number of query positions there. It is an instance
    of the unique decoding above. `paired_opening_error_E192` takes it as a hypothesis and adds
    the proved batch, for the total `(2^depth + 2) / 2^192` of `soundcalc`.
  - The reduction of the acceptance of a false claim to these events and to the other root events of
    GKR and its sumchecks. `root_events_l1_bound_E192` takes it as a hypothesis.
  - The agreement of Rust and Lean. The verifier has to compute the modeled target, weight and
    paired target. For the field, Lean proves on all words that `K64` has the reference product of
    the tests of `field.rs` and its square `reduce(spread(a))`, and that `E192` has its product of
    six carry-less products, its Frobenius map and its inverse. These Lean functions are copies of
    the Rust code, written by hand. The integer multiplications that compute a carry-less product in
    `clmul` and the addition chain of `K::inv` are not modeled. The Rust tests check them on samples.

The figures that include leanPCS as a client depend on the first three items, and those with
gkr-keccak on all four, the last through the parts that are still assumed. So do the worst cases
of aggregation, 129.004265 and 129.004061 bits. Every wrapper figure depends on the first item,
and those of leanVM also on the second through its bytecode opening.

### Transcript framing

- The sponge overwrites its rate, pads the last block of a message with zeros, and absorbs neither
  lengths nor labels. Messages that differ only in zeros at the end of the last block have the
  same blocks. The encoding is injective only because the protocol fixes the order and the length
  of all messages.
- The transcripts of the recursion machine, of first proofs and of the fixed core start from the
  same state `[TRANSCRIPT_TAG, 0, 0, 0]`. Only their first messages tell them apart: the digests of
  the protocol and the program, the digest of the program alone, or the constants and the image of
  the fixed core.
- `Key::description` leaves out five fields of the schedule: `wrap_mode`, `constraint_degree`,
  `hash_size_bits`, `frontier_depth` and `min_zk_blinding_dof`. `Policy::schedule` gives them the
  same values for every policy. It also leaves out the flag `aggregation` of the policy. This flag
  changes the bits of work, which the description contains. It also selects the checks of the
  shrink program that verifies the proof (`Checks::of_shrink`). These are part of that program and
  its digest, and not of the description. A policy that differs in one of the six fields alone
  would have to add it.
- WHIR joins the opened functional and the claim at the first point with a challenge `beta`. This
  adds about `1 / |F|`, or `2^-192`, for each candidate polynomial. `soundcalc` leaves it out.
  With the lists of these layers it is below `2^-185` for each opening, which is negligible.

### Flat aggregation

An aggregate is one more admission case of the same calculation. The
[calculator](../soundcalc/soundcalc_wrapper/aggregate.py) uses the measured
size of the compiled relation. It adds both first proofs, both bridges, both
children, the aggregate and the three frozen layers above it. Each proof is
charged once.

| Layer | Budget in bits | Count |
|---|---:|---:|
| Bridge n22, `AGG_BRIDGE_N22` | 137.419651 | 2 |
| Child n20, `AGG_SHRINK_N20` | 137.501087 | 2 |
| Aggregate n22, `AGG_BRIDGE_N22` | 137.419651 | 1 |
| Shrink n20, fixed n19 and L1 verifier n17 | unchanged | 1 each |

| Two children of the same kind | Client error | Combined bits |
|---|---|---:|
| leanVM | excluded | 129.112007 |
| ZisK | excluded | 129.120983 |
| SP1 v2 | excluded | 129.066111 |
| leanPCS Rate16 | excluded | 129.120823 |
| leanPCS Rate4 | excluded | 129.066111 |
| gkr-keccak at full height, Rate16 n26 | included | 129.004265 |

The last row is the worst of all 120 unordered pairs of the 15 admitted
profiles. Admission is `2 × sum ≤ 2⁻¹²⁸` in exact fractions. The table covers
the wrapper alone for leanVM, ZisK, SP1 and leanPCS, with a client error of
zero. Only the gkr-keccak profiles include their client. Its error, and so the last
row, rests on the [modeling assumptions](#modeling-assumptions) for characteristic two.

**leanPCS with its client.** The error of the production client is known, under the
same [modeling assumptions](#modeling-assumptions), and these pairs are below 129
bits. They are not admitted end to end under the current schedules, and the
calculator refuses them.

| Pair, client errors included | Combined bits |
|---|---:|
| leanPCS Rate16, twice | 128.952548 |
| leanPCS Rate4, twice | 128.946117 |
| leanPCS Rate16 and Rate4 | 128.949329 |
| leanPCS Rate16 and gkr-keccak at full height, Rate16 n26 | 128.978175 |
| leanPCS Rate4 and gkr-keccak at full height, Rate16 n26 | 128.974898 |

The same holds for leanPCS next to every other gkr-keccak profile with an n26
first proof.

**gkr-keccak at full height.** These profiles take the largest error over
batches of 2⁶ to 2¹⁶ and index depths of 16 to 26. They assume at most 160
equality check pairs in the first verifier. `check_large_index` in the
[tests](../core/rvm/src/gkr_keccak/tests.rs) asserts this cap for the circuits
that it builds, and CI runs one of them. No prover or verifier enforces it. The
bound is insensitive to it: 10⁶ checks give the same 129.004265 bits.

**Bridge policy.** The bound requires `AGG_BRIDGE_N22` below both children, and
the aggregate does not enforce it. A `BRIDGE_N22` proof shrunk under
`AGG_SHRINK_N20` is a valid child with the key of its single chain. With two
such bridges the worst pair has 128.918111 bits, and 128.976298 bits for the
worst wrapper without a client. One such bridge already lowers the worst pair to
128.960545. Two of them refuse every pair of the same kind except leanVM
(129.019383 bits), ZisK (129.027798) and leanPCS Rate16 (129.027649). Mixed pairs
of one of these three and one of the other twelve profiles split both ways: with
two such bridges, 15 of the 36 fit and 21 do not. The policy therefore makes no
exceptions. Consumers must accept only leaf keys of chains whose bridge, or
generic adapter, uses `AGG_BRIDGE_N22`. They need an allowlist for aggregate
leaves and must not reuse `keyOf` of the single chains.

**Relation.** This is the relation that the circuit is meant to enforce. It is a
specification, and only the parts under *Mechanization* below are proved about the
compiled circuit. A valid aggregate means that for both `i` there is an accepting
proof for `(P_i, z_i, v_i, h_i)` under `AGG_SHRINK_N20` and
`Layout::SHRINK_N20`, that `z_i` is not the ID of an aggregate, and that the
public values hash commits to the ordered leaves `(z_i, step(P_i, v_i), h_i)`.
The program `P_i` is a witness. The circuit does not decide whether it is
approved. Consumers must recompute each leaf from a chain key on their allowlist for
aggregate leaves, because anyone can aggregate a proof of an unknown program.

**Checks of the recursive verifiers.** A program that verifies a proof under an
`AGG_*` policy makes every check of the native verifier. The mode is
`recursion::Checks`. It follows from the policy of the key that the program is
compiled for, so a prover cannot choose it. Two checks were missing in the first
release of the recursion:

- *Base elements.* The native verifier decodes the last lane of each root, the
  first value of both tables and each nonce as base elements. The circuit
  constrains these cells. An aggregate uses three digit rows for each
  (`Checks::Digits`). A shrink program for an n22 proof has no digit rows left. It
  squares the cell 64 times and compares `x^(2^32)` with `x^(2^64)`
  (`Checks::Powers`). For `p = 2^64 - 2^32 + 1` they are equal exactly in the base
  field. Shrink also constrains the inner program digest and key before it
  compresses them, as `leaf` does in an aggregate.
- *Points out of the domain.* The native verifier draws a point `x` again if
  `x^(2^d) = 1` or `x^(2^D) = 7^(2^D)`. Here `d` is the number of variables left
  and `2^D` the size of the next domain. The circuit asks for the inverse of both
  differences.

*Completeness.* The transcript of the circuit has no second draw. A proof whose
first point is refused is valid for the native verifier, and no witness exists for
the circuit. The prover then has to make another proof of the same statement. The two
sets have at most `2^D + 2^d` elements of `p^3`. The union over all proofs that
such programs verify in one aggregate of four (the four bridges, the four children
and the aggregate) has a probability of at most `2^-163.26`. For two children it is
at most `2^-164.19`. A digit row also refuses the lane `-1` as work, as before.

*Legacy programs.* All other programs keep both gaps: the chains of a single
proof, the bridges over a first proof, and the fixed n19 core, whose key the L1
verifier pins. The core also verifies the shrink n20 above an aggregate. For these
the error analysis has to cover an opening without the two checks.

- The missing filter of points costs nothing. For a point from the whole field the error is at
  most `n / |F|`, and the calculation charges `n / (|F| - n - D)` for the filtered one.
- The missing base elements are open. The three kinds of cells have different roles. The names
  below are those of [`Verifier.lean`](../formal/rvm/Rvm/Verifier.lean).
  - *Roots.* The upper limbs of the last lane enter the transcript, and the comparison with the
    Merkle path leaves them out (`Authentic`). A prover can change them and draw all later
    challenges again, for the same commitment and one permutation each.
  - *First values of both tables.* They enter the transcript with their roots, and they are also
    summands of the first claim of WHIR (`claimBefore`, and `whir_with` in
    [recursion.rs](../core/rvm/src/recursion.rs)). So another upper limb changes the claim that
    the opening has to prove. Only the check that the value is a base element is missing.
  - *Nonces.* The nonce of a round enters the transcript before the work challenge
    (`roundSteps`), and no other check reads it. Its upper limbs give more nonces to try. Each
    one draws the work challenge and the queries of the round again.

  The sum of interactive errors has one draw for each commitment, so a proof has to count hash
  queries in the random oracle model. It is not written, and no layer charges for it.

The following obligations are specific to aggregation.

- **Extraction.** The bound adds the interactive errors of ten proofs. To
  conclude that the children exist, an extractor must recover both child proofs
  from the aggregate, and then the first proofs below them. This needs a
  knowledge assumption for each layer, with an extractor that composes through
  the recursion. No reduction in this repository provides it. The depth is
  constant because an aggregate cannot be a child.
- **Hashes in the circuit.** The circuit replays Poseidon2 transcripts. The
  reduction must treat this concrete permutation as the oracle of the children.
- **Restart.** The second transcript starts from `[TRANSCRIPT_TAG, 0, 0, 0]`
  at a row that the constraints and the protocol description fix. Without the
  restart its challenges would depend on the first child.
- **Commitment.** Binding of the leaves is collision resistance of the
  quaternary leaf hash with the tag `0x4147474c00000001` and the batch length
  in its first block. The hash reads lanes modulo p, so byte strings that are
  equal modulo p have the same leaf.
- **Duplicates.** Two equal leaves are valid. The commitment shows both.
  Consumers that need distinct or fresh statements must check this.
- **Mechanization.** [`formal/rvm`](../formal/rvm/README.md) proves parts of the
  aggregate relation:
  - the restarts and selectors for the layouts of `Aggregate::KEY` and `Aggregate4::KEY`;
  - that the lookup argument gives each memory cell one value, that gate, dot, digit,
    seventh power and equality rows enforce their instructions, and that three permutation
    rows compute Poseidon2;
  - that the two rows of an extension fold do two things from the same leaf cell on
    (`FoldRow.Opens`), if their chunks decode, its chain has ordered endpoints and no chain
    of a fold starts after its first and up to its last permutation. The Merkle chain
    authenticates `4 * blocks` consecutive extension cells for the root and the index in the
    cells of the fold, for any depth, where `0 < blocks` and
    `blocks + path.length = f.permutations`. The value is `Chips.cosetFold` of sixteen
    cells: the rows fold them over the coset of the point of this index. The two are about
    the same cells if `blocks = 4`. A compression of the commitment has `blocks = 2`, so
    only the first eight of its sixteen cells are authenticated;
  - that under the same conditions a base fold authenticates all sixteen elements of both of
    its leaves, at one index, and folds their combination over the coset of the point;
  - that the transcript permutations are an overwrite sponge over the first tape with the
    given restarts;
  - that the formulas of the recursive verifier equal those of the native one, and that the
    rows of a program for an `AGG_*` proof imply all native checks: the transcript with the
    filter of its points, the base elements, the zerocheck, the work, all Merkle paths, all
    folds and the last equation of WHIR (`recursive_verifier_sound`). For legacy programs it
    is the same without the two checks above (`legacy_recursive_verifier_sound`);
  - that the comparison of `x^(2^32)` with `x^(2^64)` accepts exactly the base field
    (`frobenius_isBase`);
  - soundness and completeness of the `leaf` and `commit` rows inside the programs of
    both keys (`aggregate_k2_k4_commit_sound_complete_and_separated`), read from the
    packed program chunks that a Rust test exports.

  The statements about a trace hold if the constraints vanish at enough distinct challenges. For a
  trace with `N` lookup terms these are `7 N` values of `beta`, with `N` values of `gamma` for
  each of them and 82 values of `alpha` for each pair. No `gamma` is a pole, and the auxiliary
  columns are fixed for each pair (`logup_sound_without_separation`). That no two tuples of the
  trace have the same fingerprint is not assumed. So for a false trace one draw of `beta` and
  `gamma` is bad with a probability below `9 N / |F|`, and `soundcalc` charges `14 N / |F|`. Lean
  does not state this probability. One `beta` is enough if it separates the tuples
  (`logup_memory_coherent`).

  A trace that satisfies the constraints of either key in this sense, with the program digest of
  the key, commits to the statements of its children, with `quaternaryLeaf8` over Poseidon2 for
  the compression. This has one hypothesis that is not proved: the program hash of the trace
  absorbs the exported chunks at their positions (`Trace.Absorbs`). These are the chunks of the
  commitment and the second row of every fold in the entire program, also of the child verifiers,
  because those second rows establish that all Merkle chains are disjoint. The digest of the key
  is proved to be the sponge hash of what the trace absorbs. That this is the program of the key
  is the collision resistance of the sponge.

  If the program hash absorbs every chunk of the program (`Trace.AbsorbsFull`), then each
  committed statement has a proof that passes all checks of the native verifier under the key of
  the children (`accepted_aggregate_verifies_children`). This has no hypothesis about the proof
  or about a row. The compiled programs of both keys are in Lean, with 3,036 and 6,000
  chunks. The kernel checks for all six verifiers inside of them that they have the rows of
  `verify` and `whir`, with the help of certificates from Rust that need no trust.

  These are the checks of a model of the native verifier (`Verifier.Accepts`), which differs from
  Rust in two ways. Each query has its own path in the model, and Rust removes duplicate indices
  and hashes one shared tree. And the model evaluates the constraint of the row without skips,
  while Rust leaves out blocks with a zero guard (`Native::absent`, see below). So the native Rust
  verifier accepts a proof that passes the checks of the model if two conditions hold:

  - No two of its openings yield a collision of the Merkle leaf or node hash. Lean proves that all
    openings of a tree then agree (`openings_form_one_tree_or_collide`).
  - The selectors at the point of its zerocheck satisfy the four conditions of
    `native_skips_exact`. Both evaluations then have the same value. At a uniform point this fails
    with a probability below `2^-185`.

  That Rust then accepts is read off its code.

  The same holds one layer above, for the programs `Aggregate::SHRINK_PROGRAM` and
  `Aggregate4::SHRINK_PROGRAM` that verify a proof of an aggregate
  (`accepted_shrink_verifies_aggregate`). If the program hash of an accepted trace absorbs all
  2,793 chunks of such a program, then its first message has an inner statement in the base field,
  the public words are the outer statement of it, and a proof of it passes all checks of the
  native verifier for the machine, the restarts, the schedule and the description of
  `Aggregate::KEY` or `Aggregate4::KEY`. Another inner statement with the same outer one is a
  collision of `quaternaryLeaf8`. The inner program digest is an input of these programs, and the
  outer key is a digest of it. So that the inner program is the one of the key follows from a
  comparison of the outer key, up to such a collision.

  No row of these four programs is a hypothesis: two aggregates and their two shrink programs.
  `shrink_wrapper_sound` is the general statement for an `AGG_*` proof of any machine. It assumes
  the rows of the recursive verifier (`RecursiveVerifier.Satisfies`), of the compression
  (`ShrinkWrapper`) and of `Checks::Powers` (`ShrinkChecks`). The shrink programs of single leaf
  bridges are not in Lean, so for them this remains a hypothesis. For a legacy program, such as
  the fixed n19 core, the cells need not be base elements (`legacy_shrink_wrapper_sound`).

  That the four exported programs have the digests of their keys and the pinned `SHRINK_PROGRAM`
  digests is checked by a Rust test and not in Lean. What connects a digest to the chunks that a
  trace absorbs is the collision resistance of the sponge.

  The relation of this model is that of `core/rvm/src/air.rs` for all inputs
  (`rust_air_symbolic_equiv`), for the machines of both aggregates and of their children. A Rust
  test runs `Relation::new`, `selectors_at_point` and `evaluate` of the crate on a recorder and
  exports every operation. Lean proves that these operations compute the public sum, the selectors
  at any point and the constraint of a row with its lookups. That the export is what Rust runs is
  checked by the test and not in Lean.

  For the public sum the equality is about total arithmetic, where the inverse of zero is zero.
  Rust has no such inverse: if one of the nine public denominators is zero, `Relation::new` returns
  `None` and the verifier rejects. So the theorem is about the result of `Relation::new` whenever
  all nine are nonzero. The model of the native verifier requires this as well
  (`Verifier.Checks.poles`).

  Other layouts have no recorded run. Neither have the two constraints for machines without pair
  columns, so the theorem covers neither of them. One is `evaluate_one_tree`, for the generic
  one-tree machine (`verify_one_tree` in `proof.rs`). The other is that of the deployed fixed n19
  core, `evaluate_with` and `evaluate_bound` in `fixed.rs`, which call `block_constraints` of
  `air.rs` and add wiring of their own.

  The native evaluation also skips a block if its selector, or a sum of selectors, is zero
  (`Native::absent`). Lean proves that this changes nothing if the selectors satisfy four
  conditions, that every row of a valid machine satisfies them, and that none can be dropped
  (`native_skips_exact`). The guards in this statement are written by hand. The native verifier
  evaluates at a random point, where a guard can be zero without its block. For `2^n` rows this has
  a probability of at most `4 n / |F|` with `|F| ≈ 2^192`, which is less than `2^-185`. The error
  budget does not include it. The recursive verifiers never skip.

  The other models are hand-written, and Lean compares them with Rust at samples: one permutation,
  the tree hashes, one path of two levels, the public hash of one batch of two and of four children,
  and parts of the native verifier on one accepted proof of a small machine. So how `proof.rs` and
  `recursion.rs` choose the inputs of the relation is not proved for all proofs. In the model the
  next row and the running sum read zero after the last row, because the shifted kernel of the
  prover does not wrap around. No sample can detect another rule there.

  That an accepted trace exists is not mechanized, and neither is that a proof exists which
  the model of the native verifier accepts. The step from many challenges to one,
  Fiat–Shamir, and the soundness of the zerocheck and WHIR of a child are outside. So the
  package does not prove that the children are valid. The theorems behind the formulas of
  `soundcalc`, the sizes of the relations of first proofs and clients, the Solidity contracts and
  the step from the Tarn verifier to S-28 are outside as well. The
  claims with all hypotheses are in
  [`Spec/Claims.lean`](../formal/rvm/Rvm/Spec/Claims.lean).
- **Mechanized budget.** The same package proves these statements about two and
  four children in exact arithmetic. All other figures of this section and the
  next come from `soundcalc` alone.
  - *Admission.* Every combination and order of admitted profiles has at least
    131 bits in each wrapper layer below L1 and at least 129 bits in total. Lean
    computes every error in this sum, see below. That a child proof has the errors of
    its profile is not proved.
  - *Worst cases.* The largest sums round to 129.004265 and 129.004061 bits.
  - *Refused bridges.* For two children, one `BRIDGE_N22` bridge in the worst
    pair, and two below any pair of the twelve profiles above. For four, one in
    the worst batch, and four below any admitted batch.
  - *Refused first proofs.* Any four of the twelve profiles that need more work,
    equal or mixed (`weak_first_proofs_refused_k4`). Batches that mix them with
    admitted profiles are not covered.
  - *Refused clients.* Any four leanPCS children with their clients, and one of
    them with more work next to three of the worst admitted children.

  - *Recursion layers with two tables.* The errors of both bridges, the n20 child, the n20
    layer of the frozen tail and the aggregate are computed in Lean from the schedules that
    Rust exports and the multiplicities 17, 11, 4 and 6 of their analysis. They equal those
    of `soundcalc` as fractions (`soundcalc_rvm_layers_derived`). Each schedule passes the
    checks of `soundcalc`, with every round in the strict Johnson regime. Their rates are
    even powers of 1/2, so no square root in these errors is rounded.
  - *First proofs, clients and the last two layers.* All other errors are computed in Lean as
    well (`soundcalc_budget_derived`), so no fraction of the budget is an input. First proofs
    use the schedules `DUAL_*` that Rust exports. Three sets of parameters are written by hand in
    Lean, and tests compare the fractions with `soundcalc`: the levels of the openings of leanPCS
    and gkr-keccak (`ladders16`, `ladders4`), the levels of the bytecode opening
    (`bytecodeLevels`), and the parameters of both BEEP games.
  - *BEEP games.* The errors of the fixed n19 circuit and the n17 verifier are sums that
    [S-28](#s-28-and-lean-4360) proves to bound its BEEP games, in `sound`
    (`BeepVmless/Schedules.lean`), `core_n19` and `outer_n17` (`BeepVmlessSoundness.lean`).
    `exact_core` and `exact_outer` only evaluate them. The error of the fixed n19 circuit also
    has `fixedCost / |F|`. The number 11,796,795 is the summed degree budget of 83 root events of
    GKR and LogUp. They are outside of the BEEP game and enter `composed` as hypotheses.
  - *gkr-keccak at full height.* Its client has the largest error of all 121 supported shapes,
    for both rates. The worst shape for Rate16 is a batch of `2^13` with a table of `2^20`,
    and not the largest one.
  - *Openings over `GF(2^192)`.* Level zero of leanPCS and gkr-keccak uses unique decoding.
    Every other level in use, and every level of the bytecode opening of leanVM, is in the
    strict Johnson regime with `m ≥ 3` (`soundcalc_binary_openings`).
  - *Outward rounding.* For all parameters, the formulas grow with the number that stands for
    `1 / sqrt(rate) = sqrt(2^b)`, and the square of the number in use is at least `2^b`. So no
    rational number up to the root gives a larger error. For an even `b` the root is one of
    them and is used exactly. For an odd `b`, as in the first proofs of n25 and two levels of
    the bytecode opening, it is irrational. That the bound also holds for the root itself
    follows by continuity, which is not stated in Lean. The share of field elements that pass
    `w ≤ 32` bits of work is exactly `2^-w (1 + (2^w - 1) / p)`
    (`soundcalc_outward_rounding_and_work`).

  What remains outside of Lean:
  - The theorems of BCHKS25, BCIKS20 and WHIR, which say that the formulas bound the errors of
    an opening, and the same for the zerocheck, sumcheck and lookup terms. BCHKS25 is used for
    mutual correlated agreement, see [Modeling assumptions](#modeling-assumptions).
  - Literals. These are the constraints, degrees, ports, rows and equality checks of first
    proofs and clients, the multiplicities `m`, and the tables of leanPCS. The recursion
    machine has nine public lookup terms and tuples of degree 7. A schedule has constraints of
    degree 3, a two-adicity of 32 and no work before foldings, batches and points out of the
    domain. Tests compare some of these with Rust, the fractions byte for byte with
    `soundcalc`, and the frozen tail with the pins of S-28.
  - Fiat–Shamir, extraction through the recursion, and the reduction from a false aggregate to
    the summed events.

### Four children

[`Aggregate4`](architecture.md#four-children) is a third admission case. The
frozen layers use 87.86% of the budget of 2⁻¹²⁹. Four first proofs, four bridges,
four children and the aggregate share the rest. The aggregate layer has the same
137.419651 bits as for two children, because its relation has the same height,
degree and number of constraints.

| Four children of the same kind | First proof work | Client error | Combined bits |
|---|---|---|---:|
| leanVM | 16 | excluded | 129.045313 |
| ZisK | 16 | excluded | 129.062501 |
| leanPCS Rate16 | 16 | excluded | 129.062194 |
| leanVM | 18 | excluded | 129.116365 |
| leanPCS Rate16 | 18 | excluded | 129.134105 |
| SP1 v2, leanPCS Rate4 | 22 | excluded | 129.130505 |
| gkr-keccak at full height, Rate16 n25 | 18 | included | 129.007359 |
| gkr-keccak at full height, Rate4 n25 | 18 | included | 129.037930 |
| gkr-keccak at full height, Rate16 n26 | 22 | included | **129.004061** |
| gkr-keccak at full height, Rate4 n26 | 22 | included | 129.034562 |

The sum is linear in the children. A set of profiles is therefore admitted in
every combination if four equal children of each profile are. The worst of all
4,845 batches of the 17 admitted profiles is four times gkr-keccak at full
height, Rate16 n26.

These batches are refused:

| Four children of the same kind | First proof work | Combined bits |
|---|---|---:|
| SP1 v2, leanPCS Rate4 | 16 | 128.958898 |
| gkr-keccak at full height, Rate16 n25 | 16 | 128.941360 |
| gkr-keccak at full height, Rate4 n25 | 16 | 128.970551 |
| gkr-keccak at full height, Rate16 n26 | 16 | 128.846095 |
| gkr-keccak at full height, Rate16 n26 | 22, 22, 20, 20, 20 | 128.998505 |
| gkr-keccak at full height, Rate16 n26, below `BRIDGE_N22` | 22 | 128.836632 |
| leanPCS Rate16 with its client | 16 | 128.754679 |
| leanPCS Rate16 with its client | 18 | 128.812504 |
| leanPCS Rate4 with its client | 16 | 128.743485 |
| leanPCS Rate4 with its client | 22 | 128.890035 |

No admitted profile allows a `BRIDGE_N22` bridge below all four children. For
leanPCS the client error alone is too large, whatever the first proof is.
`Aggregate4::admits` and `leaf_programs4` accept leanPCS for the wrapper alone.

**The relation enforces less than the bound needs.** As for two children, it does
not enforce the bridge policy. It does not enforce the work of the first proofs
either, and here that matters. Unlike the bridge policy, the last program of a
leaf chain does not show it. `the_leaf_key_binds_the_work_and_the_last_program_does_not`
in [four.rs](../core/rvm/src/aggregate/tests/four.rs) pins both facts. The bound
holds only for leaf keys from `leaf_programs4`, or computed in the same way.

The obligations above apply with 16 proofs in place of ten and three restarts in
place of one. Each restart has the same constraint, on one row each. The digest
`Aggregate4::KEY.program` covers wiring and constants and not these rows. They
are in the protocol description, and the shrink program `Aggregate4::SHRINK_PROGRAM`
has the hash of this description as a constant. The Rust test
`the_shrink_program_binds_every_restart` moves each restart by one block and gets
another program. That a proof under `SHRINK_PROGRAM` implies these restarts also needs
collision resistance of the hash and soundness of the shrink verifier, which are not
proved.

### Inner execution

- **leanVM (Poseidon2 outer)** uses revision `521e2b2`. The execution estimate assumes
  the upstream non-PCS degree envelope and binary additive-domain model
  with explicit m = 4. Query counts are 56, 32, 23 and 18 with 17 work
  bits per level. Adding the modeled execution error to the wrapper
  error gives 119.395528 bits. The separate bytecode opening already
  belongs to I-4.
- **ZisK** uses the Poseidon2 release leaf. Conditional on agreement
  at most 13/48, the calculation charges 54 query positions, the
  sampling bias of 18 lanes and the independent 22-bit work test.
  Other execution and composition events remain outside this estimate.
- **SP1** uses agreement at most 9/16 and independent uniform KoalaBear
  draws for one conditional event. Its 94 queries and 22-bit work test
  include low-bit bias. The estimate excludes sumchecks, folding,
  batching, recursive execution reduction and repeated trials.

**SP1 v1 is retired.** It omitted the boolean constraint on the prefix
selector `x1`. A v2 entry leaves an existing v1 entry in place. Consumers
must pin the v2 chain and refuse v1. Production admission of SP1 v2
requires an explicit governance exception for its inner security.
The wrapper threshold still applies. Local replay grants no approval.

## S-28 and Lean 4.36.0

The [soundness package](../tarn/l1-verifier/soundness) owns the
BEEP definitions, certified domains, schedules and composition proof.
The vendored Recmo sources retain their license. Certificate generation
is documented in [tools/beep_dual](../tools/beep_dual).

`python3 scripts/vmless.py lean` builds with Lake, scans local sources
for proof escapes and checks twelve printed axiom lists. `degrees` is
axiom-free. The other eleven use `propext`, `Classical.choice` and
`Quot.sound`. The gate rejects changed or missing reports.

| Theorem group | Result |
|---|---|
| `degrees`, `piop_bound` | Constraint, opening and independent copy-group degree accounting |
| `factored_leaf`, `leaf_index` | Dense and factored leaf projections agree |
| `closing_sound` | Terminal batching and seven quadratic rounds |
| `core_n19`, `outer_n17` | Bounds of the interactive BEEP games at their frozen schedules |
| `exact_core`, `exact_outer` | Values of the core and outer sums as exact fractions |
| `composed`, `sharp`, `i4` | Conditional composition and numerical admission |

The game considers a causal prover without a valid trace, both random
domains and all verifier coins. The list bound is 2⁹⁶ at agreements
20,000 and 942. Domain errors charge certificate failure and excess
collisions. Sampling is with replacement. Work is a uniform draw per
attempt. The prover fixes 128 coefficients before the second work draw.
`core_n19` and `outer_n17` follow from `sound` in `BeepVmless/Schedules.lean`.

The composition assumes a reduction from false acceptance to the stated
AIR, bridge and shrink errors, the two BEEP games and nonzero polynomial
events. It counts 72 quartic and nine cubic GKR events. LogUp charges
the bad fingerprint event and the cleared identity including poles.
The test for exact pins checks the lower-layer numerical inputs.

**The game for n19 is a model of the core and not its protocol.** `core_n19` adds
`fixedCost / |F|` to the error of the game. Here `fixedCost = 11,796,795` is the summed degree
budget of the 83 root events that `composed` takes as hypotheses: 72 of degree four and nine of
degree three for GKR, and two of degree 5,898,240 for LogUp. This number agrees with the calculator.
The deployed n19 core is proved from `fixed::prefix` in
[fixed/build.rs](../core/rvm/src/fixed/build.rs) and checked in
[`core/l1-verifier`](../core/l1-verifier/src/lib.rs), with BEEP as its opening. The generic
`verify_one_tree` in [proof.rs](../core/rvm/src/proof.rs) has the same GKR and zerocheck order, with
WHIR as its opening. Both differ from
[the model](../tarn/l1-verifier/soundness/BeepRvm/Protocol.lean) in these points, and no theorem
relates them:

- The core runs GKR first. Its zerocheck uses the row point of the last GKR claim (`leaf.row`)
  and starts at `alpha^68 * leaf.claim`. The model draws a new point and starts at zero.
- Each of the nine closing steps of GKR draws three coins at once (`u0`, `u1` and `lambda`).
  `composed` has one event for each step, a root of a polynomial in one variable (`RootEvent`).

**Unused constants.** `BeepVmless/Params.lean` also defines queries, work bits and sizes of the AIR
that no theorem uses. They are those of the outer n17 schedule. The n19 schedule has other work
bits in round zero, and other constraints, rows and openings. Both games take their values from
`BeepVmless/Schedules.lean`. The values for n17 agree in both files, and nothing in Lean compares
them.

The following obligations remain outside S-28.

- Derive the AIR semantics and nonzero polynomial conditions from the
  implementation, including all boundaries and wiring.
- Relate the one-tree core to the BEEP game for n19, with its GKR point, its
  starting claim and the closing steps with three coins.
- Argue the soundness of the legacy verifier programs (`Checks false`). The
  fixed n19 core is one of them, and so is every program of a single chain. Upper
  limbs without a constraint need an argument that counts hash queries.
- Relate concrete hashing and noninteractive transcripts to the games.
- Refine the full deployed call sequence to the abstract verifier,
  including Solidity, ABI parsing and registry policy.

## Frozen deployment and Tarn

The release [manifest](../tarn/l1-verifier/MANIFEST.json) has SHA-256

```text
4914fb2587fa928c0be8d35c2de753f9d3ba3d62d33cbf922fd79002609f3b69
```

It pins Tarn revision `7dfdba89cf34b5ce9296c695442741264a1a5208`,
the two packages' source and configuration inputs, Dispatch compiler
settings and five deployed runtime identities. This freeze updates
the fixed evaluator and the commitment to its image. The `qualification`
section binds the proof fixtures, guest openings, chain data, statements
and Lean schedule and budget inputs by SHA-256. It records
the schedules, interactive bounds, timings and Osaka receipts separately
from the compiler inputs. The registry is built separately. Its
constructor checks the pinned code dependencies.

On the optimized build, `tarn verify -j 1 --opt-jobs 1` passed
**555/555** modules. StageBVmless passed 451 and VmlessOpening passed
104. Each rejected both tampered artifacts. For each package,
`tarn audit -j 1` replayed all modules with `leanchecker --fresh` and
checked the satellite and 27 library pins. The reduction (23,204 bytes)
and opening (13,225 bytes) matched `Verified.code`. Their satellites
use 22,536 and 9,585 bytes respectively. Dispatch uses 205 bytes.
The generated theorems relate each runtime to its Tarn entry point for
all calldata under the satellite code pin, using `propext` and `Quot.sound`.
The result excludes Solidity, inter-contract composition and the
mathematical soundness of the verifier algorithm.

`sources` checks the input hashes and settings. Osaka replay restores
the optimized bundles into scratch, checks runtime identities and
executes the Solidity tests and five receipt transactions. These checks
reuse the release artifacts. A fresh translation validation requires
the pinned Tarn checkout and build described in the [README](../README.md).

## Integration rules

1. Bind the VM ID, guest or registered chain key, public values hash
   and proof together. Treat keys as canonical Goldilocks lanes.
   Do not use a raw-byte alias as a distinct program identity.
2. Match the output encoding agreed by the guest. Enforce byte-level
   application semantics outside the registry when required.
3. Pin the approved registry and chain. Only governance may add chains.
   Registration by itself does not audit a program.
4. Keep the exclusive 40,000-byte cap. Reject malformed framing,
   trailing data, wrong field encodings and unexpected return lengths.
5. Use the full registry call. The opening consumes a trusted 74-word
   suffix produced by the reduction. Direct calls bypass that binding.
6. Treat a changed AIR, schedule, transcript, chain, compiler setting
   or runtime as a new review. Check regenerated proof bytes and
   negative cases before approving any new release.
