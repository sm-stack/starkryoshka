# Fixed n20 verifier inside Poseidon2 BEEP and Stage B

## Decision

**The largest receipt in the three-route Osaka replay was 4,589,182 gas**, on
Production. All three routes passed the revised 4.8M gate on a single
deployment, with 210,818 gas to spare. This is 188,534 above the
4,400,648 screening estimate and 389,182 above the original 4.2M goal.
The 4.0M stretch goal and the original 900,000 core budget remain open.

Depth-three Case A used **4,573,874 gas**, saving 1,012,242 (18.12%)
against [B1](track-b1-core-pcs.md) and 1,741,632 (27.58%) against the
[frozen 6,315,506 transaction](l1-backbone-interface.md#i-7-bridge).
The fixed verifier retains n19, reduces the maximum delta exponent to
320 and uses 2,046 of 2,048 Stage B rows. The five-layer wrapper union
is 128.888265 bits under the assumptions below. The separate conditional
upstream execution bound is 119.397250 bits.
Both measured Tarn packages passed built-in translation validation
and all four bytecode tamper checks.

## Cold Osaka receipts

Foundry Anvil ran one `ProgramChainRegistry.verifyFor` transaction per
proof with the Osaka hardfork and the transaction gas limit enabled.
Deployment, chain addition and key registration ran in separate
transactions. All three cold receipts exceed their calldata floor.
The fast columns here and below are historical, before S-31. The PGO
measurements use the new S-31 dispatcher and the same proofs. This run
assigns indices 0, 1 and 2 in table order. The [five-route replay](track4-sp1.md#measured-chain)
puts Case A first, adding 12 intrinsic gas to Production and saving 12
on Case A. The largest five-route receipt is **4,589,194 gas**.

| Route | Depth | Proof B | Calldata B | Fast gas | PGO execution | **PGO receipt** | Saved vs B1 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Production | 2 | 38,816 | 39,012 | 4,996,788 | 3,948,190 | **4,589,182** | 982,461 |
| Counter | 2 | 38,656 | 38,852 | 4,982,992 | 3,936,641 | **4,575,637** | 1,005,907 |
| Case A | 3 | 38,752 | 38,948 | 4,981,222 | 3,933,438 | **4,573,874** | 1,012,242 |

### Transaction breakdown

Each execution row is the exclusive gas of an Anvil `callTracer` frame.
The registry row also excludes intrinsic gas, which Anvil includes in
the trace root. Both AIR calls use the same satellite. The reduction
including those two calls costs 2,223,006 gas on each proof. A second
satellite computes the opening functional.

| Component | Production | Counter | Case A |
|---|---:|---:|---:|
| Base and calldata | 640,992 | 638,996 | 640,436 |
| Registry | 33,912 | 33,757 | 33,850 |
| Dispatcher | 16,227 | 16,172 | 16,205 |
| Reduction Main, excluding both AIR calls | 1,443,603 | 1,443,603 | 1,443,603 |
| Satellite, fixed AIR and copy checks | 595,045 | 595,045 | 595,045 |
| Satellite, Stage B AIR | 184,358 | 184,358 | 184,358 |
| Opening Main, excluding functional | 914,784 | 903,445 | 900,116 |
| Satellite, opening functional | 760,261 | 760,261 | 760,261 |
| **Receipt** | **4,589,182** | **4,575,637** | **4,573,874** |

### Work within the two Tarn calls

The pinned Tarn Osaka runner replays the exact caller bytes for each
entry point, including the reduction output for the opening. The
profiler maps instruction costs to the compiler's function plans and
source spans. Shared helpers are charged to the calling phase. The
caller stub belongs to its named phase and the satellite dispatcher
to entry overhead. This shifts some gas between rows compared with
`callTracer`. Each module's summed gas must agree exactly with its
inclusive Anvil frame on every route. These are subdivisions of the
calls above.

| Reduction phase | Gas on each route |
|---|---:|
| Entry, statement, outer transcript, DEEP and zerocheck | 173,807 |
| Inner PCS | 426,219 |
| Inner opening projection | 29,590 |
| Core Poseidon2 | 351,667 |
| Stage B Poseidon2 | 349,533 |
| Shared permutation setup | 22,260 |
| Fixed selectors | 164,132 |
| Copy cycles and packets including LogUp leaf combination | 178,177 |
| Remaining fixed arithmetic and setup | 254,207 |
| Remaining Stage B AIR | 181,146 |
| Batched claim value | 92,268 |
| **Total reduction** | **2,223,006** |

The fixed arithmetic, selectors and wiring cost 596,516 in this
accounting. The 178,177 wiring subtotal covers cycles (53,478),
mirrored ports (34,968), leaves (32,509), chains (20,768) and
combination (36,454). Including core Poseidon2 brings the AIR to
948,183. Including the inner PCS and projection brings the core to
**1,403,992**, before shared overhead. The original 900,000 budget
missed by at least 503,992. The 595,045 satellite call alone would
undercount this work.

| Opening phase | Production | Counter | Case A |
|---|---:|---:|---:|
| Entry, resume, transcripts and sumchecks | 127,583 | 127,583 | 127,583 |
| Sampling, weights and leaf folds | 299,309 | 299,309 | 299,309 |
| Merkle paths | 158,614 | 147,275 | 143,946 |
| Terminal coefficients, seven closing rounds and final terms | 324,901 | 324,901 | 324,901 |
| Functional setup, row tables and opening kernels | 184,424 | 184,424 | 184,424 |
| Transcript, zerocheck and closing projections | 161,511 | 161,511 | 161,511 |
| GKR copy projection | 188,887 | 188,887 | 188,887 |
| Factored leaves, indices and padding | 229,816 | 229,816 | 229,816 |
| **Total opening** | **1,675,045** | **1,663,706** | **1,660,377** |

The last four functional rows sum to 764,638. Adding the claim value
in the reduction gives 856,906 gas for the value and projection
together. The different path lengths explain all the opening gas
variation on these fixtures.

### Runtime sizes

| Runtime | Fast B | Full PGO B | PGO headroom to 24,576 B |
|---|---:|---:|---:|
| Registry | 6,111 | 6,111 | 18,465 |
| Dispatcher | 162 | 205 | 24,371 |
| Reduction Main | 22,306 | 23,204 | 1,372 |
| Fixed AIR satellite | 19,035 | 22,249 | 2,327 |
| Inner PCS satellite | 9,628 | in Main | — |
| Opening Main | 14,122 | 13,225 | 11,351 |
| Functional satellite | 10,111 | 9,585 | 14,991 |

Full PGO moved the remaining Stage B AIR into the fixed AIR satellite.
The final reduction accepted 19 of 19 trials and the opening 15 of 15
with zero internal errors. Peak sampled process-tree RSS was 2.20 GB
for the final fast and full PGO builds, tests and profile with cached
reduction exports. The earlier clean reduction export and fast run
peaked at 2.85 GB.

## From the existing proof to the fixed table

The input is the existing two-tree `Policy::SHRINK_N20` and
`Layout::SHRINK_N20` proof. The prover first checks it with
`rvm::proof::verify`. It then uses `recursion::shrink` as a straight-line
expression builder. That verifier absorbs the inner statement, checks
the inner machine and WHIR claims, folds each pair of 16-lane base
leaves or single 16-element cubic leaf, checks the paths and finishes
with the I-5 key step. There are 29, 23 and 20 draws, with respective
quaternary heights 12, 11 and 10. The base round opens both trees.

`rvm::fixed` lowers these expressions directly. It never executes a
program, constructs a memory table or accepts a layout from a proof.
The verifier knows only the schedule, an image digest and the public
statement. The shrink program digest is a witness used in both the
inner statement and the I-5 hash of the program and previous key. The
zkVM ID and public-values hash pass through unchanged. The existing
registry's chain formula therefore remains the interface for a future
guest that reaches the same shrink relation.

The [lowering test](../crates/rvm/src/fixed/build.rs) compiles the
verifier for ZisK (0), SP1 (1) and leanVM (3) with the zero digest and
16 reproducible pseudorandom shrink digests. For every combination it
compares the block counts, all successor labels and the recomputed image,
and checks the public row against the guest statement. Blank proof readers
exercise circuit construction. The three measured proofs are leanVM
fixtures and fail verification if relabelled as ZisK or SP1. Tracks 3
and 4 still need their own adapters, admission checks and valid proofs.

### Exact layout

The core has 8,192 rows by 64 base columns. Columns 0–19 also open on the
next row with zero extension. The 84 openings are folded with eta.
Intervals are half-open. All rows below 6,381 are in three-row blocks.

| Rows | Count | Contents |
|---|---:|---|
| [0, 3) | 3 | Initial permutation |
| [3, 1464) | 1,461 | 487 permutations authenticating fixed wiring and constants |
| [1464, 2064) | 600 | 200 transcript permutations including the final empty block |
| [2064, 6381) | 4,317 | 1,437 path permutations and two for I-5 |
| [6381, 6439) | 58 | 29 two-tree folds |
| [6439, 6527) | 88 | 43 extension folds and I-5 |
| [6527, 6602) | 75 | Base-four digits, work and index checks |
| [6602, 6730) | 128 | Eight equality-product steps per row |
| [6730, 6830) | 100 | Two input and output transcript packets per row |
| [6830, 6903) | 73 | Fold arguments |
| [6903, 6978) | 75 | Index pairs |
| [6978, 7106) | 128 | Equality-product arguments |
| [7106, 7587) | 481 | Two dot products per row |
| [7587, 7625) | 38 | Four seventh powers per row |
| [7625, 8109) | 484 | Four multiply-adds per row |
| [8109, 8110) | 1 | Zero, one, basis elements and the public words |
| [8110, 8126) | 16 | 256 base constant slots |
| [8126, 8127) | 1 | I-5 input cells |
| [8127, 8192) | 65 | Spare |

The three permutation rows reuse the arithmetic column layout in
`rvm::layout::p2`. They contain the input and three full-round outputs,
then the fourth full-round output, carry, 22 partial outputs and fifth
full-round output, then the sixth output, carry, seventh output, final
output and chaining data. Fold, digit and equality rows use the existing
`fold`, `digits` and `equality` arithmetic columns. The last 1,397 active
rows place 16 cubic ports in lanes 0–47 and 16 successor labels in
lanes 48–63.

Even excluding the image hash, the 1,639 transcript and chain
permutations alone use 4,917 rows. A dense arrangement of the existing
16 inputs, eight sets of 16 outputs and 22 partial outputs would already
cost 272,074 base elements, above 262,144 for n18. This rules out a
simple repacking of these states. This design keeps n19 and 64 columns.

### Binding the wiring

Each compiler variable induces a cycle of its physical occurrences.
For a port with label `i`, successor `j` and cubic value `v`, define
`a = gamma - 1 - beta i - beta² v` and `b = gamma - 1 - beta j - beta² v`.
The row contributes the fraction `(b-a)/(ab)` on the wired interval.
Multiset equality requires the successor labels to permute the 22,352
positions and preserve values. Unused ports have singleton cycles.
Each label is then below 2¹⁵, so every packed four-label word is unique
in Goldilocks. The 5,588 packed words and 256 constant lanes occupy 487
rate-12 permutations. The final digest is pinned by `fixed::IMAGE`.
The mapping is inside the committed witness. No L1 table of individual
successors is required.

Tagged position and payload pairs connect the image, tape, digits,
power products, query arguments, I-5 inputs, leaf blocks, chain states
and final digests. A position is an affine offset within its block.
Base leaves explicitly supply zero padding after lane 15. The two
base chains use 14 permutations each, followed by extension chains of
15 and 14 permutations in their respective rounds. The I-5 chain
uses two. The schedule and chain transitions jointly fix starts,
absorption, path direction and ends.

The 16 paired fractions and eight packet slots use a 32-leaf
quaternary LogUp-GKR with eight zero-over-one leaves. Its top sum is
zero. The nine layers contain 72 four-coefficient rounds. The terminal
claim joins 13 degree-eight zerocheck rounds with weight `alpha^68`.
Row selectors are indicators of progressions of stride 1, 2 or 3.
At an extension point Rust splits the row into six low and seven high
bits and combines residue prefix sums. Tests compare these selectors
against direct multilinear interpolation over all rows. Tarn computes
the same cutoffs with one parity bit and three shared four-bit equality
and prefix tables. Four boundaries also need prefixes by residue mod 3.

## Commitment and outer table

The 65-byte statement and B1 Keccak core PCS framing remain the same.
The Poseidon2 transcript begins with a fixed description, the image
and nine public words. The four post-DEEP seed lanes are followed by
tag `0x5643`. The outer domain is `starkryoshka/vmless/outer/v1`.
The inner domain remains `starkryoshka/b1/core/v1`. Both Rust
(`beep/src/recursive.rs`) and the verified Tarn `src/Front.lean` absorb
that exact string. The prototype verifier and its separate fixtures
have been retired.

Both codes use random-domain logs 22 and 21, widths 4,096 and 128,
four cubic DEEP samples and 14 and 10 draws with replacement.
Core interleavings are 128 and 32 with work 24 and 21 bits.
Outer interleavings are 32 and 32 with work 22 and 21 bits.
The inner reduction occupies 5,008 public bytes. Its paths, private
sumcheck messages and final coefficients are inside Stage B.

The outer table uses 2,046 of 2,048 rows, three per block. The 175
transcript blocks, 498 leaf and path blocks and nine GKR blocks are
unchanged from B1. The outer zerocheck has 11 degree-eight rounds,
64 current, 20 next and six offset-three openings.

After binding the openings, the verifier draws delta and an independent
group coin. **Cubic pins rely on a base-field table.** In the fixed
basis `(1, u, u²)`, equality of `a + bu + cu²` pins all three lanes
because `a, b, c` are base-field elements. The same implication would
fail for arbitrary extension-field lanes. The round-0 BEEP commitment
uses base rows. In [the BEEP verifier](../crates/beep/src/verifier.rs),
`Opened::read` authenticates `(1 << K0) * 8` bytes per round-0 leaf and
`fold_base` parses each lane with `Reader::base`. The outer Tarn
[opening](../tarn/stage-b-vmless/opening/src/Queries.lean) checks the
same 32 canonical base lanes in `leaves0` and `foldRow`. Round 1 uses
extension values after folding. The pins apply to the original table.

The first polynomial has 90 openings, 24 statement and
seed triples, 107 machine triples, 16 boundary lanes, one closing
claim, one terminal AIR claim, 24 indices, 56 padding lanes and two
leaf sums. The second has 223 GKR terms, including the initial zero
pins. The resulting polynomial is `A(delta) + group B(delta)` with
degrees at most 320 and 222 respectively. The group coin is essential
when reusing powers.

The verifier factors each leaf index as `4q + l`. Rows contain three
groups of four base lanes or one group of four cubic values. The two
low-bit weights contract against the same four columns for all draws.
The remaining weights are shared across the 11 or eight leaf blocks.
Each leaf covers at most 30 rows from its first to its last block. Tarn
sums the low five row-bit terms in two groups, applying the high six
row-bit weights once per group. The index and padding sums each use a
reverse Horner pass over the draws. The dense prover expands the full
functional independently.

The outer PCS still sends the 128 coefficients before the final work
and query draw. A fresh coin batches the four DEEP and ten queried
answers with the current claim. Seven quadratic rounds expose one
multilinear point. The verifier folds the transmitted coefficients
locally and evaluates the combined functional at that point. The
additional 14 cubic scalars cost 336 bytes, raising the worst-case
proof from 39,088 to **39,424 bytes**.

## Soundness accounting

`soundcalc_wrapper.vmless_core` sums rational error bounds before taking
logarithms. It retains the first three Track 2 terms. Both BEEP layers
use the existing arbitrary-interleaving list bounds on random domains,
with the fold constants checked for their actual fold counts. The model
uses zero list-decoding conjectures. It charges both domain errors twice.
The [I-4 gate](l1-backbone-interface.md#i-4-security) checks each of
the four chain layers against `2^-131`, Stage B against `2^-128`, and
the five-layer union against `2 * union**2 <= LIMIT**2` with
`LIMIT = 2^-128` (128.5 bits).
Guest execution remains separate.

The core charges 68 for constraint batching, 13 × 9 for the zerocheck
and its initial row, 84 for opening batching and 72 × 4 + 9 × 3 for GKR,
all divided by the cubic field order.

**The LogUp term `2*18*40*8192/|F|` includes the pole event.**
There are at most `T = (2*16 + 8)*8192` denominator factors, counting
both factors in every paired fraction and one for each packet slot.
Each factor `gamma - t(beta)` has total degree at most 18. The bound
allows 16 payload elements plus tag and position. For a fixed committed
table and fixed beta, at most `T` values of gamma hit a pole. This costs
at most `T/|F|`, covered by one `18*T/|F|` allowance. Away from poles,
clearing denominators in a false signed multiset identity gives a
nonzero polynomial of degree at most `18*T`. The other allowance
covers its zero event. No extra pole term is needed.

Stage B uses the existing 200 constraints and a separate allowance for
the group coin. Both PCS instances add `(14 + 14) / |F|` for the
terminal batch and seven rounds.

| Quantity | Bits |
|---|---:|
| leanVM AIR n26 including bytecode opening | 131.963840 |
| Bridge n24 | 133.032198 |
| Shrink n20 | 133.680796 |
| Fixed core n19 | 131.088369 |
| Stage B n17 | 129.696427 |
| **Case A wrapper union** | **128.888265** |
| Upstream leanVM execution, conditional | 119.397250 |
| Wrapper plus that execution bound | 119.395246 |

### S-28 kernel check

The [Lean package](../tarn/stage-b-vmless/soundness/BeepVmlessSoundness.lean)
proves soundness of the **abstract interactive games**. From the repository
root, run the following commands with the frozen dependencies cached.

```sh
guard="$PWD/.context/tmp/global_h.sh"
"$guard" 3.5 python3 scripts/vmless.py lean
"$guard" 3.5 .venv/bin/python -m pytest -q soundcalc/tests/test_vmless_lean.py
```

`BeepVmless.sound` counts accepting outcomes over both random domains and
all verifier coins for an arbitrary causal prover with no valid trace.
`core_n19` and `outer_n17` specialize this to the Poseidon2 and Keccak
schedules. The proofs reuse the frozen kernel-checked Dual-LP covers at
agreements 20,000 and 942 with list size 2⁹⁶. There is no list-decoding
conjecture. The verifier samples with replacement and models work as a
uniform draw per attempt. Each strategy fixes its 128 coefficients before
the second work draw. The final batch has degree 14 and each of the
seven closing messages fixes a quadratic before the next coin.

`piop_bound` counts the independent group challenge after the openings.
With no copy group in the core its unused random coordinate can be ignored.
The bound reserves one field error beyond degree 83 in the core and,
following soundcalc, one beyond the degree-320 plus group bound in Stage B.
`factored_leaf` proves the separate dense-to-factored sum identity at
`4q + l` for arbitrary lane values. This identity costs no probability.

`composed` assumes the fixed verifier reduces a false acceptance to the
stated lower-layer errors, the two BEEP games and the indicated nonzero
polynomial events. It counts 72 quartic and nine cubic GKR events. For
LogUp, take a nonzero coefficient in beta and then, away from its roots,
the specialized numerator times the denominator in gamma. The latter
includes the poles and has degree at most `2T ≤ 18T`. Both events receive
the conservative `18T` budget. No independence between layers is needed.

`exact_core`, `exact_outer`, `sharp` and `i4` check the rational totals,
individual ceilings and squared union test. A pytest compares every
fraction in `Pins.lean` to soundcalc, including all three AIR inputs.
The AIR, bridge and shrink estimates are inputs to this proof. Deriving
the abstract AIR and nonzero polynomials from the implementation, modeling
the concrete hashes and refining the deployed bytecode to the game remain
separate work. Tarn translation validation covers a different step.
`make ci` runs the same Lean gate through `stage-b-vmless-check`. It scans
the package sources, runs `lake build` and checks all twelve printed
dependency lists. `degrees` is axiom-free. Each other theorem uses exactly
`propext`, `Classical.choice` and `Quot.sound`.

These are interactive algebraic bounds under binding commitments, ideal
transcripts, the prescribed work checks, the random-domain model and
the inherited upstream assumptions including the bytecode opening.
The wrapper figure excludes guest execution. It does not certify the
implementation, hash security or a concrete Fiat–Shamir reduction.

## Historical Osaka screening model

Replaying the two existing optimized Case A bundles in Tarn's EVM
runner gave 4,928,539 gas for B1 execution inside Main and 2,696,546
for B2's outer execution. B2's 3,375,267 total covers its outer call
only. The B1 functional costs 1,246,862, of which 591,672 goes to the
leaf and query calculation and 273,559 to the GKR projection.
The B2 functional costs 838,226, including 423,397 for query terms,
even at 239 powers. Scaling the entire B1 cost in proportion to the
maximum exponent would miss those operations.

The first substitution model gave 4,771,864 gas. The revision below
keeps B2's Main and outer AIR costs outside the functional and final
checks. The terminal estimate uses the B1 suffix kernels, its closing
rounds, B2's polynomial load and 127 multiplications for the local
fold. The leaf estimate keeps B1's path loop but replaces the column
construction with 156 multiplications after factoring the two low bits.
The measured extension multiplication frame costs 268 gas. These
substitutions omit extra loop, memory and dispatch costs.
B2's four-prefix selector figure is particularly optimistic for this
larger schedule. The model serves as a screening estimate, with no
claim of a lower bound on all designs.

| Modeled component | Gas |
|---|---:|
| Largest fixture intrinsic plus corresponding B1 registry | 674,346 |
| B2 outside functional and terminal | 1,252,201 |
| Folded outer terminal | 306,561 |
| Opening kernels and tables | 174,870 |
| Factored leaves and queries | 334,970 |
| Transcript, zerocheck and closing | 163,824 |
| GKR copy projection | 273,559 |
| Inner PCS including projection | 480,937 |
| Core Poseidon2 AIR | 306,316 |
| Core arithmetic | 230,884 |
| Core selectors | 57,298 |
| Core copy, packet and image terms | 144,882 |
| **Projected total** | **4,400,648** |

Even eliminating the entire estimated core selector and wiring cost
would leave **1,018,137** for the inner PCS, permutation and arithmetic.
Allocating the entire core permutation to Stage B would still leave
914,001 in the core and would leave the transaction total unchanged.
The 575 bytes remaining below the strict 40,000-byte limit can hold
only 23 additional cubic scalars. For example, four rounds of a
degree-13 sumcheck over the 14 first-round query terms would need
52 such scalars in a direct encoding. Shortening the query vectors
would also change the work schedule and the soundness analysis.
No such change was assumed.

## Verifier deployment and trust boundary

The executable verifier lives in [stage-b-vmless](../tarn/stage-b-vmless).
Exporting the combined source exceeded the 3.5 GB guard. Splitting the
job into two Tarn packages keeps both within the limit. The registry
source is copied unchanged at build time. Its generated code pins cover
the dispatcher, both Tarn entry points and every satellite. The dispatcher
has fixed call targets and no storage. All field arithmetic, copy and
image checks, selectors, reductions and proof parsing run in Tarn.

1. The registry obtains the registered program key and calls the dispatcher
   with the same `verify(bytes)` input as B1. The dispatcher forwards
   the exact caller bytes to `StageBVmless`.
2. The reduction checks the ABI length and padding, processes the public
   core reduction, runs both AIRs, and computes the claimed value. Its
   74 return words include the transcript state, the two batching coins
   and the evaluation points needed to finish the opening.
3. The dispatcher checks success and the exact 2,368-byte return length.
   It appends only this internal result to a copy of the original input.
   `VmlessOpening` authenticates the queried leaves, checks the proof
   ends exactly after the seven closing rounds, folds the 128 coefficients
   and checks the final equation against the factored functional.
   The dispatcher requires a successful, exactly 32-byte reply equal to
   `keccak256("starkryoshka/vmless/opening/ok/v1")`. It then returns
   the registry's canonical word `1`. A bare `1` from OPENING reverts.

The internal suffix costs execution gas but no transaction calldata.
Neither Tarn entry point is a standalone proof verifier. In particular
the opening assumes a trusted reduction result. Only the complete
registry path binds that result to the public statement. New programs
that reach the same n20 relation use normal chain and key registration.
Installing this verifier initially requires new code pins and deployment.

### Build iterations

The first fast build cost 5,090,185 gas for Production. The first
full PGO search improved the opening but retained the fast reduction.
Tarn rejected 14 reduction layouts during `CheckLayout/arrayRewrite`
and two during `CheckLayout/satellite`. The resulting complete receipts
were 4,851,938, 4,841,397 and 4,840,770 in route order.

The revised reduction unpacks four cubic values directly from three
words, shares the digest calculation across both root checks and reuses
the final residue prefix. It also uses fixed addition chains for the
known exponents. The opening shares the high row weights described
above and treats the diagonal shift separately.

The revised reduction paired with a 22,023-byte monolithic opening
reached 4,467,037 gas on Production in Foundry. Tarn's translation
checker rejected the opening's first resume loop. A smaller monolithic
layout also failed that check. Both are excluded from the result.
The opening package caps each runtime at 22,000 bytes with at most two
contracts, selecting the split planner that checks candidate layouts
with `GenBundle`. The measured cost of this change is 122,111 gas on
Production, including the change in code generation inside both opening
runtimes. All iterations use the same proof bytes and soundness parameters.

### Regression checks

One Forge deployment verifies all three registered routes. For each
route the test requires `InvalidProof` for a different registered key,
an altered public-values hash, the same key registered on another
chain, six single-byte changes, appended data and truncation. These
are 33 negative calls. The changed bytes cover the outer root, the
public core reduction, the first DEEP response and both ends of the
closing messages. This suite checks the return value and reverts.
The separate Anvil transactions reported above provide the cold gas numbers.

The pre-freeze integrated release runs passed 129 tests with default features
and 206 with all features. The latter included 15 BEEP, 55 RVM, four
fixed Stage B and 17 frozen Stage B RVM tests. The two runs skipped
three and twelve opt-in tests respectively. All 183 soundcalc tests
passed. Regenerating Production from its n20 input reproduced the
38,816-byte wrapped fixture byte for byte.

### Translation validation

Both packages were rebuilt with the pinned compiler and passed
`tarn verify -j 1 --opt-jobs 1` with `Tarn.Gen.GenBundle`. StageBVmless
passed 450 modules and VmlessOpening passed 104. Each rejected both
tampered artifacts. Peak sampled RSS was 2.90 GiB during the build
and 1.86 GiB during verification.

| Tarn runtime | SHA-256 of deployed bytes |
|---|---|
| StageBVmless | `31050ee26090201282560900a691c0c34f343c18541c2e740914d33278bd3b24` |
| AIR satellite | `4ee865b61941650091800789eaf0a06332ffcc6af23e75bf5b7e231344f000f3` |
| VmlessOpening | `c0239e07bf3e5a62617dbdd7a8d3de7e16a72e8e1b865c3437b567faf9c27cb9` |
| Functional satellite | `2c19d20ecc1a11d1c9ef4f5006d3b3ee96221e8b28ff4226e36e1301d363fe4e` |

Each generated theorem relates the runtime to its Tarn entry point
for every calldata input under its satellite code pin. Both report
`[propext, Quot.sound]`. The registry constructor checks the deployed
code hashes. The dispatcher Keccak-256 pin is
`0x3bcac22dbb299a74d0ffb99c53b190b2c2ff12ab561e8f915f04e373ab722789`.
The Solidity dispatcher, registry, composition of their calls and
end-to-end proof-system soundness are outside this validation scope.

### S-31 opening return word

The new return value adds 31 bytes to OPENING. Both satellites and the
reduction are byte-identical to the earlier deployment. Dispatch adds
43 bytes and 34 execution gas. The Forge test exercises the correct
word, bare one, a one-bit mutation and replies of 0, 31 and 33 bytes.
The registry's public interface stays unchanged. Deployment requires
the new opening address and code pins.

## Rust results and exact calldata accounting

The last two columns are calculated from the full ABI encoding of
`verifyFor(uint8,uint32,bytes32,bytes32,bytes)` with selector
`0xacc1ad91`. They exclude EVM execution. The floor applies to the
whole transaction. It is never added to the intrinsic charge.

| Route | Depth | Raw core B | Proof B | Calldata B | Intrinsic gas | Floor gas |
|---|---:|---:|---:|---:|---:|---:|
| Production | 2 | 60,208 | 38,816 | 39,012 | 640,992 | 1,570,980 |
| Counter | 2 | 61,072 | 38,656 | 38,852 | 638,996 | 1,565,990 |
| Case A | 3 | 60,496 | 38,752 | 38,948 | 640,436 | 1,569,590 |

Using the previous Case A proof's data cost plus 336 bytes gave a
preliminary 4,389,255 projection. The table above supersedes that proxy.
The final screening model takes the maximum of each route's actual
intrinsic charge plus its B1 registry overhead and uses the same
execution estimate across the three routes. Merkle overlap and
generated code layout can change actual execution.

| Route | Core s | Stage B s | Peak sampled GB |
|---|---:|---:|---:|
| Production | 116.58 | 28.97 | 0.69 |
| Counter | 118.77 | 30.30 | 0.64 |
| Case A | 118.58 | 29.43 | 0.64 |

Timings use a single prover thread. The core clock starts after
materialization. Production reused its raw core when the terminal
protocol changed. The peak is the larger sample of the two runs.

## Verification and reproduction

Run these commands from the repository root with Python 3.11+ and
Foundry on `PATH`. The [freeze manifest](../tarn/stage-b-vmless/MANIFEST.json)
pins the Tarn revision, both packages' Lean inputs and configuration,
`Dispatch.sol`, the Foundry configuration and solc settings. The two
shared Lean modules are hashed through both paths. Runtime hashes cover
the deployed bytes of the four Tarn contracts and the Solidity dispatcher.
Foundry executes the transactions on Osaka. For `Dispatch.sol`, the
compiled metadata records solc `0.8.28+commit.7893614a`, the Prague EVM
target, via IR and 200 optimizer runs. The manifest checks the requested
Foundry configuration and the effective compiler settings separately.

### Replay the frozen Osaka deployment

The `sources` check needs only the checkout. For a replay, put the
verified `stage-b-vmless-osaka.zip` in `.context/tmp` and run the
following commands. Skip `restore` if both pinned `.tarn/out` directories
are already present.

```sh
guard="$PWD/.context/tmp/global_h.sh"
"$guard" 3.5 python3 scripts/vmless.py sources
"$guard" 3.5 python3 scripts/vmless.py restore .context/tmp/stage-b-vmless-osaka.zip
"$guard" 3.5 python3 scripts/vmless.py foundry
"$guard" 3.5 python3 scripts/track_osaka.py
```

`restore` stages only the runtime and deployment files. It refuses to
replace a different local build. Both `restore` and `foundry` check the
source hashes, runtime bytes, CREATE2 addresses and freshly compiled
dispatcher against the manifest. The archive omits compiler plans, so
satellite calls in the trace use frame IDs. `foundry` runs Forge and
then measures the three cold transactions on one private Osaka Anvil.
Receipts and traces go to `.context/tmp/vmless-gas.json`.

Use `manifest` to repeat the checks without running transactions.
`snapshot` produces a candidate for review in `.context/tmp`. The
driver never rewrites the checked-in pins.

```sh
"$guard" 3.5 python3 scripts/vmless.py manifest
"$guard" 3.5 python3 scripts/vmless.py snapshot
cmp tarn/stage-b-vmless/MANIFEST.json .context/tmp/vmless-manifest.json
```

### Rust and soundcalc

```sh
"$guard" 3.5 cargo fmt --all --check
"$guard" 3.5 cargo clippy --release -j 1 --workspace --all-targets --all-features -- -D warnings
"$guard" 3.5 cargo test --release -j 1
"$guard" 3.5 cargo test --release -j 1 --workspace --all-features
"$guard" 3.5 env PYTHONPATH=soundcalc python3 -m soundcalc_wrapper.vmless_core
"$guard" 3.5 .venv/bin/python -m pytest -q soundcalc/tests
```

### Optional fixture generation and Tarn rebuild

The checked-in proofs suffice for replay. To regenerate the proofs,
`prepare-counter` first creates the Counter n20 proof, statement and
program in `.context/tmp`. Production and Case A use checked-in n20
inputs. Each run checks the input, rebuilds the image and compares the
outer statement with its fixture. The example caches raw proofs under
`.context/tmp/*.vmless`. Set `VMLESS_REBUILD=1` to regenerate them.
It writes wrapped proofs to `crates/stage-b-core-pcs/fixtures/vmless`.
An optional directory after the case name redirects both the core cache
and the wrapped proof there for [isolated benchmarks](prover-optimization.md).

```sh
for name in prepare-counter production counter case_a
do
    "$guard" 3.5 cargo run --release -j 1 -p starkryoshka-stage-b-core-pcs \
        --features prover --example vmless -- "$name" || exit 1
done
```

For a fresh translation check use the local Tarn CLI and Lake library
at revision `7dfdba89cf34b5ce9296c695442741264a1a5208` in
`.context/tmp/tarn`. The driver checks the checkout revision, seeds the
packages and obtains the opening benchmark inputs from the deployed
reduction on private Osaka Anvil. Both packages optimize for Production.

```sh
"$guard" 3.5 python3 scripts/vmless.py build
"$guard" 3.5 python3 scripts/vmless.py foundry
"$guard" 3.5 python3 scripts/vmless.py profile
"$guard" 3.5 python3 scripts/vmless.py verify
```

Each build uses `-j 1 --opt-jobs 1`. Foundry uses `forge build -j 1`,
`forge test -j 1` and single-threaded Anvil. Frame costs are saved in
`.context/tmp/vmless-frames.json`. The driver checks the manifest before
and after translation validation. The optional `fast` and `foundry-fast`
actions measure a separate, unpinned development build.
