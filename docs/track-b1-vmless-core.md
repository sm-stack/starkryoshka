# Fixed n20 verifier inside Poseidon2 BEEP and Stage B

## Decision

**Proceed to measurement under the revised 4.8M receipt gate.** The optimized Osaka profiles of
[B1](track-b1-core-pcs.md) and the separate B2 outer verifier give a
screening estimate of **4,400,648 gas**. The core accounts for **1,220,317**
including its Poseidon2 check, compared with the 900,000 upper budget.
The original 4.2M screening target is retained in soundcalc. The
revised gate applies to the maximum complete cold transaction across
all three routes. The estimate alone cannot establish that result.

The Rust implementation is a candidate for further work. It replaces
the core machine with a fixed circuit, reaches 320 as the maximum delta
exponent, and fits both table limits. It still requires two permutation
checks, the fixed arithmetic, a copy argument and two PCS reductions.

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
guest that reaches the same shrink relation. A deployed version would
require a new verifier and matching code pins once.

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
At an extension point the verifier splits the row into six low and
seven high bits and combines residue prefix sums. Tests compare these
selectors against direct multilinear interpolation over all rows.

## Commitment and outer table

The 65-byte statement and B1 Keccak core PCS framing remain the same.
The Poseidon2 transcript begins with a fixed description, the image
and nine public words. The four post-DEEP seed lanes are followed by
tag `0x5643`. The outer domain is `starkryoshka/vmless/outer/v1`.
The application selects the verifier before parsing the proof.
B1 still has its own verifier and fixtures.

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
group coin. Three consecutive base lanes represent one cubic field
element in the fixed basis. This works because the table entries are
base elements. The first polynomial has 90 openings, 24 statement and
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
The dense prover expands the full functional independently.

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

The core charges 68 for constraint batching, 13 × 9 for the zerocheck
and its initial row, 84 for opening batching, 72 × 4 + 9 × 3 for GKR,
and a conservative `2 × 18 × 40 × 8192` for the signed lookup
polynomials, all divided by the cubic field order. The lookup bound
counts both poles of each pair and allows 16 cubic payload elements
plus tag and position. The largest actual payload contains 12 elements.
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

These are interactive algebraic bounds under binding commitments, ideal
transcripts, the prescribed work checks, the random-domain model and
the inherited upstream assumptions including the bytecode opening.
The wrapper figure excludes guest execution. It does not certify the
implementation, hash security or a concrete Fiat–Shamir reduction.

## Osaka screening model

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

Run from the Valencia repository root. The Counter n20 proof, statement
and program are the existing `.context/tmp/counter.{n20,input,program}`
files. Production and Case A use checked-in n20 inputs. Each run checks
the input, rebuilds the same image and asserts that the outer statement
equals its checked-in counterpart. The example caches only raw proofs
under `.context/tmp/*.vmless`. Set `B1_REBUILD=1` to regenerate them.
The wrapped fixtures are under `crates/stage-b-core-pcs/fixtures/vmless`.

```sh
guard=/Users/smstack/conductor/workspaces/starkryoshka/sydney/.context/tmp/global_h.sh
export UV_CACHE_DIR="$PWD/.context/tmp/uv-cache"
for name in production counter case_a
do
    "$guard" 3.5 cargo run --release -j 1 -p starkryoshka-stage-b-core-pcs \
        --features prover --example b1 -- "$name" --vmless || break
done
"$guard" 3.5 cargo test --release -j 1 -p starkryoshka-rvm -p starkryoshka-beep \
    -p starkryoshka-stage-b-core-pcs --features prover --lib
"$guard" 3.5 cargo test --release -j 1 -p starkryoshka-stage-b-core-pcs
"$guard" 3.5 env PYTHONPATH=soundcalc python3 -m soundcalc_wrapper.vmless_core
"$guard" 3.5 uv run --with pytest python -m pytest -q \
    soundcalc/tests/test_vmless_core.py soundcalc/tests/test_core_pcs.py \
    soundcalc/tests/test_beep.py soundcalc/tests/test_rvm.py soundcalc/tests/test_stage_b_rvm.py
```
