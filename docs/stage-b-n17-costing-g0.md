# G0 · Can Stage B fit n17 and 4.5M cold Osaka gas?

**NO-GO for a backbone change.** Keep the frozen deployment and proceed
to Track 3 (ZisK) and Track 4 (SP1). In the current three-row layout,
the best argument against a rate or grinding change is the **row count**.
Even an unrealistically cheap opening of an n19 table at 26 work bits
needs 2,301 rows before statement, AIR and lookup costs. The available
budget is 2,048. A second compressor moves the same problem one layer up.

This is a paper study against `ac6c0b4`. The measured columns below come
from the two existing bundles. The candidate columns are calculations
under explicit assumptions. No candidate prover, verifier, Lean instance
or deployment was built.

| Option at 26 work bits per round | Core or core2 | Stage B rows | Cold gas model | Decision |
|---|---|---:|---:|---|
| A · fixed verifier of shrink | n19, 19/15 queries | 2,592 | 4,712,794 | NO-GO |
| B · RVM verifier of shrink | n19, 19/15 | 2,853 | 5,364,146 | NO-GO |
| C · fixed verifier of the current core | n18, 20/16 | 2,403 | 4,896,758 | NO-GO |
| C with a wider initial domain than Rust allows | n18, 18/14 | 2,277 | 4,847,016 | NO-GO |

The target is ≤4,500,000 gas, preferably 3.8–4.2M, including cold
`ProgramChainRegistry` execution, calldata and transaction base. All routes
keep leanVM n26, bridge n24 and `Key::SHRINK` with `Layout::SHRINK_N20`.
A fixed relation must still verify arbitrary admissible shrink statements,
bind the program digest and all nine public words, and preserve the I-5
chain key, guest governance and canonical encoding. Hardwiring Case A
would lose registry universality. Replacing the verifier would require
a new pinned bundle and deployment under the [freeze manifest](l1-backbone-interface.md#freeze-manifest-v1).

## Production gas ledger

The anchor is `production.bin` through `registry.verify`. Case A through
`verifyFor` costs 6,315,506 gas. See the [cold transaction measurements](l1-backbone-interface.md#gas)
and [Case A reproduction](track2-leanvm-air-design.md).

| Production interval | Gas |
|---|---:|
| Transcript, public inputs and DEEP | 172,758 |
| RVM replay | 974,821 |
| Stage B AIR | 837,913 |
| Claimed value and proof copy | 374,296 |
| BEEP opening | 985,194 |
| Final checks and handoff | 689,439 |
| Claim functional | 1,571,712 |
| Other Main | 10,022 |
| **Direct Tarn execution** | **5,616,155** |
| Registry and cold call difference | 37,486 |
| **Registry execution** | **5,653,641** |
| Calldata, 39,524 B including the 39,360 B proof | 628,952 |
| Transaction base | 21,000 |
| **Cold Osaka** | **6,303,593** |

The EIP-7623 floor is 1,593,380. The required saving is **1,803,593**.
Removing the full RVM replay alone still leaves **5,328,772**.

### How the intervals were measured

I replayed the existing `StageBRvmCore.hex` with the three `sat_i.hex`
files at their `bundle.json` addresses, using the local Tarn `evmrun prof`
opcode trace. The direct input matches the 39,524 bytes written by
`scripts/stage_b_rvm.py::calldata` to `.tarn/fixtures/production.bin`.
The 21,657 B Main returned 32 B. Sum the gas column in execution order, entering the
satellite on PC 0 and returning to Main after RETURN. The successive
intervals including dispatch are

```text
Main     Bus    Main  chips   Main  AIR     Main  Value   Main/copy
965465   338455 2229  246549  4738  435023  2609  263763  110533
BEEP     Main/final  Functional  Main
985194   689439      1571712     446
```

Within the first Main interval, cut before PC 11986 (`Air.permStage`,
172,758 cumulative) and at the second entry to PC 11218 (`airPerm`,
575,648 cumulative). This assigns the driver and first permutation to
Stage B, the second permutation through return to RVM. The four remaining
Main gaps total 10,022. The registry difference is measured outside this
trace. The entire 110,533 interval is charged to the Value-to-BEEP handoff,
including copy and call setup.

For the sources below, pair each satellite plan's ordered `FN` entry
PCs (third token) with its ordered bundle function names. There are 48
in satellite 0 and 45 in satellite 1. Map each PC to its containing
function, pushing on entry and popping back to the caller on return.
Charge a step to the **innermost** named bucket in the active stack,
including its unlisted helpers. Leave dispatch, other helpers and caller
glue in the remainder. This separates nested `capacity` and `projection`
and charges shared arithmetic once. The `.plan` offsets are specific to
the pinned build. The source paths in the next tables are relative to
[`crates/stage-b-rvm/src`](../crates/stage-b-rvm/src) and
[`tarn/stage-b-rvm/src`](../tarn/stage-b-rvm/src).

### Functional.lean · 1,571,712 gas

`tests.rs::functional_degree_is_pinned` pins **degree 4,903**. There
are **4,904 powers** of δ including δ⁰. `verifier.rs::verify_probed`
consumes the first 90. `claims.rs::emit` then advances by one for
`close` or by the length for a run or copy. A power can weight hundreds
of cells, and both sides of a copy share one weight per lane.

| Inclusive exponent range | Powers | Rust origin and corresponding Lean work |
|---|---:|---|
| 0–89 | 90 | `layout.rs` and `verifier.rs`, 64 current + 20 next + 6 shifted, `openingRows` |
| 90–882 | 793 | `script.rs::walk`, `claims.rs::Transcript` known lanes and published draws, `transcript` |
| 883–896 | 14 | `emit` transcript tag/capacity 4, leaf capacity 4, initial A/B/ACC/POW 4, final flags 2, `transcript` |
| 897 | 1 | 512 coefficients at the last nine coins, `closing` |
| 898–1,566 | 669 | `claims.rs::lookup`, 8×42 + 39 layer lanes, 72×3 round coordinates, 13×6 zerocheck copies |
| 1,567 | 1 | Leaf, products and 13×8 private coefficients against replay AIR, `zerocheck` |
| 1,568 | 1 | Two rounds of terms and answers, 19×2 sumcheck values and one OOD answer, `whir` and `queries` |
| 1,569–2,757 | 1,189 | 29×41, each 32 leaf + 4 padding + 1 answer + 1 coset copy + 3 accumulator/index/remainder |
| 2,758–2,759 | 2 | First work lane and its zero digits |
| 2,760–4,901 | 2,142 | 21×102, each 96 leaf + 1 answer + 2 coset copies + 3 accumulator/index/remainder |
| 4,902–4,903 | 2 | Second work lane and its zero digits |

The 793 pins in order are statement 60, first commitment 12, bus 6,
last-layer term coins 9, final node draws 12, zerocheck draws 39, main
openings 252, η 3, direct value 12, β 3, folds 45, root and OOD 24,
first query phase 107, folds 45, second query phase 83 and final folds
81. For example the 107 are 11 nonce-padding lanes, 7×12 empty lanes,
9 answer-padding lanes and 3 γ lanes. All four work powers and all
query copies together consume 3,335 powers.

| Functional bucket | Gas | Work |
|---|---:|---|
| `fields` | 18,553 | Copy inputs and form powers |
| `columnSums` | 108,906 | Shared column prefixes and digits |
| `kernels` | 45,848 | Opening shifts 0, 1 and 3 |
| `openingRows` | 4,505 | Combine opening runs |
| `rowTable` | 46,211 | Shared low-row equality tables |
| `transcript` | 128,203 | Pins and boundaries |
| `closing` | 166,182 | 128 four-coefficient groups |
| `lookup` | 272,260 | Layer, round and zerocheck copies |
| `zerocheck` | 60,396 | Weighted constraint chain |
| `whir` | 48,952 | Sumcheck, OOD, suffix products |
| `queries` | 649,094 | Both paths, folds, terms, answers and work |
| Dispatch, `project`, `run` and remainder | 22,602 | Glue and final combinations |
| **Total** | **1,571,712** | |

Within `queries` (PC 19329 to the return to PC 21388), entry to
`columns` at PC 18089 occurs at offsets 896 and 324,015 gas. This gives
896 setup, 323,119 for round 0 and 325,079 for round 1 including exit.
The intervals between successive `chain` entries (PC 19149) within a round
are constant at 10,408 and 14,463 respectively. Subtracting 29 and 21
such increments leaves 43,539 shared gas. This is a measured marginal
cost for this loop. Dividing total gas by polynomial degree would charge
a 512-element evaluation the same as a single lane.

### Value.lean · 374,296 gas

| Source bucket | Gas | Rust work |
|---|---:|---|
| `mainValue` | 32,708 | `native.rs::replay` batches 84 main openings at η |
| `projection` | 29,796 | Current/next functional and the 13-bit row carry |
| `terminal` excluding projection | 35,045 | Suffix, zero point, β, OOD term and two exclusions |
| `claims` | 129,081 | Reverse Horner walk of `claims.rs::emit`, including powers over gaps, roots, folds and triples |
| `openingSum` | 26,511 | Reverse walk of 90 openings in `verifier.rs` |
| Dispatch and remainder | 10,622 | `Value.run` and glue |
| Main after Value | 110,533 | Handoff to the BEEP opening |
| **Total** | **374,296** | |

Only λ at 934–936 contributes a nonzero lookup value. The query copies
have value zero. Their large contribution to `Functional` therefore does
not imply the same saving in `Value`.

### Rvm.lean · 974,821 gas

`native.rs::replay` delegates the public sum and machine AIR to
`starkryoshka_rvm::proof::native`. The bus combines 24 terms and eight
padding denominators at five coordinates. The first two groups below
are the two calls to satellite 0 before Stage B AIR.

| Source bucket | Gas |
|---|---:|
| `Bus.publicSum` | 13,636 |
| `Bus.selectors` including progression and cutoff | 149,707 |
| `Bus.ports` | 55,377 |
| `Bus.requests` | 17,956 |
| `Bus.instructions` | 22,958 |
| `Bus.chains` | 10,034 |
| `Bus.batch` | 38,557 |
| Bus dispatch and remainder | 30,230 |
| **Bus subtotal** | **338,455** |
| `capacity` | 6,642 |
| `third` excluding capacity | 20,353 |
| `folds` | 53,717 |
| `digits` | 64,217 |
| `nonlinear` | 24,566 |
| `linear` | 18,316 |
| Chip dispatch, batching and remainder | 58,738 |
| **Chip subtotal** | **246,549** |
| Main shared `Air.Perm`, second interval | 389,817 |
| **Total** | **974,821** |

### Air.lean · 837,913 gas

| Source bucket | Gas | Rust work |
|---|---:|---|
| Main driver and first `Air.Perm` interval | 402,890 | `air.rs::evaluate` three permutation rows |
| `fields` | 12,988 | Openings and public coefficients |
| `selectors` | 166,406 | `select.rs::evaluate` residue classes and prefixes |
| `airChain` | 48,337 | Routing, boundaries and state transitions |
| `airQuery` | 162,316 | Leaf folds, powers, term rows, digit checks |
| `lookup` | 17,370 | Lookup rounds, products and layer checks |
| Satellite dispatch and remainder | 27,606 | `evaluate`, `run` and glue |
| **Total** | **837,913** | Main 402,890 plus satellite 435,023 |

The two permutation evaluations are paid once each at random openings.
Shrinking the number of committed rows does not scale these two costs
linearly.

## What an n17 table can hold

Use [`layout.rs`](../crates/stage-b-rvm/src/layout.rs) and the
[exact transcript and Merkle counters](../soundcalc/soundcalc_wrapper/rvm.py).
A table of log size n has 64 columns and row log n−6. Thus n18 has
4,096 rows and n17 has 2,048, enough for **682 whole blocks** and two
spare rows. One Poseidon2 permutation, one leaf-fold/query check or
one work check occupies three rows. The nine lookup layer checks fit
in unused middle rows of round-zero queries. Give every candidate the
same free overlap and charge no extra rows for new constraints.

For the proof being checked, let b denote log₂ inverse rate, k the fold
count and h the first domain shrink. D counts domain bits and q counts
draws, including repeats. With two one-tree WHIR rounds,

```text
D0 = n + b0                  D1 = D0 − h
b1 = b0 + k0 − h             H_i = (D_i − k_i) / 2
M  = q0 (ceil(2^k0 / 12) + H0) + q1 (ceil(3·2^k1 / 12) + H1)
S  = sum_i [ceil((q_i + 1)/4) + ceil(q_i / 4)]
U  = n + ceil(2^(n−k0−k1) / 4) + S
T  = U + 6 + 2(n−6) + 21 + 1 + 2 + X
X  = 90 for the n19 RVM
   = ceil((1 + n−6)/4) − 1 for the fixed projection
rows = 3 (M + T + q0 + q1 + 2)
```

M counts permutations over q0+q1 independent authentication chains.
The first leaf is base-field, the second extension-field. T is the
transcript. U counts just folds, final polynomial, work/index draws
and answers. The remaining blocks cover the statement plus commitment,
degree-eight zerocheck, 84 openings, direct value, next root and OOD
answer. The RVM uses 72+18 GKR blocks. For fixed A and C I removed all
of GKR and allowed the row point and α to be drawn after an existing
message. The fixed model assumes no extra bus, opening, statement or
routing cost. For instance retaining 90 openings in core2 instead of 84
would add two blocks and six rows. All fixed row counts are exact for
that optimistic framing. They do not establish that such a relation
can be built.

The current core has H = (11,10), M = 29×14 + 21×18 = 784,
S = 28, T = 321 and **3×(784+321+50+2) = 3,471** rows. This reproduces
`stage_b_rvm.USED_ROWS`. For A at 26 bits the actual Merkle allowance
is 682−224−34−2 = **422**, for B it is **335**, and for C at b0 = 11
it is **485**. A target of 620 ignores the transcript and query blocks.

### Why shrinking the new core itself is difficult

* **A.** The unchanged two-tree n20 proof costs 199 transcript and
  1,437 authentication permutations. Even just its paths use 4,311
  rows. Together they need 4,908, before any arithmetic. A fixed
  verifier using this packing needs at least n19. Removing the RVM's
  program hash does not remove those paths.
* **B.** The n19 RVM already has the right relation and GKR shape.
  Changing only the WHIR profile retains the 90 transcript blocks and
  the on-chain machine evaluation. The frozen policy pins its profile.
  Even a parameter-only change would need new key and deployment pins.
* **C.** The existing n19 proof costs 321+784 permutations. Even
  authentication alone takes 2,352 rows. Core2 at n17 cannot receive
  that proof. At n18 the 3,471-row current layout leaves 625 rows
  for other work. This demonstrates space for the current trace only.
  Moving the native replay and functional inside core2, or exposing
  them again to L1, has additional cost. Give C a free implementation
  of that work for the row test below.

### A necessary bound independent of the chosen soundcalc grid

Use the [I-4](l1-backbone-interface.md#i-4-security) budget of at most
2^-131 for a new layer. In the explicit JBR model each query miss
probability is at least 2^(-b/2) before repetition. Even granting the
entire layer budget to each query term by itself and dropping all other
errors requires q ≥ ceil(2(131−W)/b) when both work budgets are at most
W. This covers unequal work schedules too. It gives the following
integer enumeration, with no dependence on an optimal choice of m.

```text
for b0 = 1 .. 32−n, k0,k1 = 1 .. 5, h = 1 .. min(2,k0)
    discard odd D0−k0 or D1−k1
    q_i = ceil(2(131−W)/b_i)
    compute M, U, T and rows above
    retain the minimum for each column
```

The relaxed domain limit uses Goldilocks two-adicity. Rust
[`validate_suite`](../crates/whir/src/lib.rs) further limits b0 to 12,
k to 5, queries to 64 per round and final length to 512. Ignoring
these additional exclusions where indicated can only lower a floor.
The WHIR-only column deletes **all** T−U, even the next root and OOD.

| W cap | n19 WHIR only | A | B | n18 WHIR only | C | C, b0 ≤ 12 |
|---:|---:|---:|---:|---:|---:|---:|
| 26 | 2,301 | 2,478 | 2,739 | 2,055 | 2,226 | 2,340 |
| 32 | 2,250 | 2,427 | 2,688 | 1,938 | 2,109 | 2,241 |
| 36 | 2,133 | 2,310 | 2,571 | 1,818 | 1,989 | 2,181 |
| 40 | 2,133 | 2,310 | 2,571 | 1,767 | 1,938 | 2,073 |
| 44 | 2,013 | 2,190 | 2,451 | 1,701 | 1,872 | 2,022 |
| 52 | 1,896 | 2,073 | 2,334 | 1,587 | 1,758 | 1,908 |
| 62 | 1,728 | 1,905 | 2,166 | 1,416 | 1,587 | 1,689 |

For example the n19 minimum at W = 26 uses (b0,k0,k1,h) =
(12,5,5,2), q = (18,14), M = 568 and U = 165. Even if a replacement
core were allowed the full 128.5-bit wrapper budget by itself, the
26-bit floors for A/B remain 2,478/2,739 and C remains at least
2,109. At 62 work bits B would still need 2,103 under that relaxation.
62 is the last even setting below the 63-bit transcript limit.

An extra query round does not rescue the 26-bit bound. Extend the
enumeration by carrying D ← D−h and b ← b+k−h, charging extension
leaves after round zero, one extra work block and two root/OOD blocks
per additional round. With three and four rounds respectively the
n19 WHIR-only floors with those extra root/OOD blocks are 2,481 and
2,898. For n18 they are 2,286 and 2,712. This tests the available
WHIR shapes. Different arities, wider rows, merged authentication or
a different opening protocol would need their own study.

## Parameter sweep and composition

The numerical test uses `soundcalc_wrapper` from this tree. Sum
probabilities as fractions, then display −log₂. Let F = p³ for
Goldilocks p. The first three terms of `track2.compose()` sum to
131.131111 bits. With the unchanged n19 core the subtotal is
130.623970 bits. Add **one** candidate layer for A/B to the first
subtotal or core2 for C to the second, then the proposed n17 BEEP
error. The five- and six-layer gates both use
`2 * union**2 <= profiles.LIMIT**2`. Execution ε_exec is separate
as in the [Track 2 design](track2-leanvm-air-design.md#separate-execution-accounting).

For reproducibility, the candidate calculation per row is equivalent
to the following Python with imports from `soundcalc_wrapper`.

```python
from fractions import Fraction
from soundcalc_wrapper import profiles, stage_b_rvm as sb, track2
from soundcalc_wrapper.field import GOLDILOCKS3, P

def candidate(n, b, k, h, m, q, w, extra=False, outer=(14, 10), work=(22, 21)):
    p = profiles.Profile(n, b, m, list(k), [h, 1], list(q), [w, w], 256, False)
    a = profiles.analyze(p, batch_size=1, row_log=n-6, algebraic=True)
    pcs = a.union - sum(a.piop.values())
    numerator = 68 + 9*13 + 315 + 14*(24*8192 + 9) + q[1] + 2*(n-sum(k)) + 84
    layer = (pcs + Fraction(numerator, GOLDILOCKS3.F)) * (1 + Fraction(2**w-1, P))
    last = sum(sb.beep_terms(5, sb.piop_numerator(260, 11, 8, 4903), outer, work).values())
    prefix = sum(list(track2.compose().values())[:4 if extra else 3])
    return layer, last, prefix + layer + last
```

This uses the one-tree PIOP charge in `rvm.analyze_rvm_layer`.
The numerator includes 68 batching powers, 13 degree-eight zerocheck
rounds plus row equality, 315 = 4×72 + 3×9 for GKR, twice the
degree-seven LogUp pole budget and the terminal terms. It reproduces
the current 132.378430 core bits. Keep that allowance even for the fixed options that omit GKR
from the transcript. A and C are **conditional budgets**. A replacement
relation would have to derive its own PIOP terms within the allowance.
Only positive even work through 26 is supported by the RVM policy.
Above that, the numbers extrapolate the algebraic formula including
Goldilocks work inflation. They do not imply an accepted profile.

I sampled n = 17, 18, 19, b0 from 6 through 32−n, k from 3 through
5 with even path heights, m from 1 through 24, and W in
{20,26,30,32,36,40,44,48,52,56,60}. Query candidates start at
ceil((131−W)/(b/2−log₂(1+1/(2m)))) with zero to two extra draws per
round. The search prunes large tables and candidates dominated on rows.
The table shows reproducible points, with k = (5,5), h = 2 unless
marked. The preceding necessary bound handles schedules the sample
misses. Each work entry applies to **both** rounds. For B the row column
uses the full RVM transcript. All other rows use the fixed projection.

| Route | n / row log | b0/b1 | m | q0/q1 | W | M | T | Rows | Layer bits | Union with 14/10 | Union with 13/10 |
|---|---|---|---:|---|---:|---:|---:|---:|---:|---:|---:|
| B current core | 19/13 | 8/11 | 8 | 29/21 | 20 | 784 | 321 | 3,471 | 132.378 | 129.087 | 128.659 |
| A | 19/13 | 12/15 | 2 | 20/16 | 20 | 640 | 226 | 2,712 | 132.551 | 129.104 | 128.671 |
| A | 19/13 | 10/13 | 5 | 22/17 | 26 | 653 | 228 | 2,766 | 131.913 | 129.032 | 128.618 |
| **A** | 19/13 | 12/15 | 2 | 19/15 | 26 | 604 | 224 | 2,592 | 132.340 | 129.083 | 128.656 |
| **B** | 19/13 | 12/15 | 2 | 19/15 | 26 | 604 | 311 | 2,853 | 132.340 | 129.083 | 128.656 |
| A | 19/13 | 12/15 | 2 | 18/14 | 32 | 568 | 224 | 2,478 | 131.821 | 129.019 | 128.608 |
| A | 19/13 | 12/15 | 2 | 17/13 | 40 | 532 | 224 | 2,364 | 132.621 | 129.110 | 128.676 |
| A | 19/13 | 12/15 | 2 | 13/11 | 58 | 428 | 220 | 2,022 | 131.519 | 128.972 | 128.572 |
| **C** | 18/12 | 11/14 | 4 | 20/16 | 26 | 604 | 159 | 2,403 | 131.857 | 128.890 | 128.510 |
| C | 18/12 | 11/14 | 3 | 16/13 | 48 | 487 | 156 | 2,022 | 132.165 | 128.925 | 128.537 |
| C, b0 > 12 | 18/12 | 13/16 | 2 | 18/14 | 26 | 568 | 157 | 2,277 | 132.056 | 128.913 | 128.528 |
| C, b0 > 12 | 18/12 | 13/16 | 1 | 17/14 | 32 | 552 | 157 | 2,226 | 132.328 | 128.942 | 128.550 |
| C, b0 > 12 | 18/12 | 13/16 | 2 | 16/12 | 40 | 496 | 155 | 2,043 | 131.417 | 128.825 | **128.460** |
| C, b0 > 12 | 18/12 | 13/16 | 2 | 15/12 | 42 | 480 | 154 | 1,989 | 132.053 | 128.913 | 128.528 |
| C, impossible input and b0 > 12, k = (5,4), h = 1 | 17/11 | 14/18 | 1 | 17/13 | 26 | 493 | 153 | 2,034 | 132.273 | 128.936 | 128.546 |

In the last row the **output** fits n17 but the preceding 3,471-row
trace cannot enter 2,048 rows. In the 2,043-row case, restoring the
six extra openings mentioned above would require **2,049** rows.
The 13/10 BEEP option there also fails the six-layer gate.

I checked the first row-fitting work levels separately for two rounds
with equal even work, the first-fold domain limit, k ≤ 5, final length
≤512 and the 14/10 BEEP projection. Start immediately above the W = 52
floor for A, 40 for C with b0 ≤ 12, and 32 for C allowing b0 ≤ 14.
At each even W enumerate all surviving shapes in the floor calculation,
all q pairs from the individual miss thresholds through 64 that fit,
and positive integers m until

```text
(2/3) (m+1/2)^5 × 2^(5 b1 / 2) × sum_{j=1..k1} 2^(n−k0−j) > 2^61.
```

This is just the leading positive term of the second-round fold
numerators in `whir_jbr.ExplicitBounds.get_error_linear`. Beyond it
the folds alone exceed 2^-131 since F < 2^192. Apply the full rational
test above to the survivors. The first fits are **58** bits for A,
**48** for C and **40** for the relaxed C. B fails even the optimistic
floor throughout the two-round range.

## BEEP size and Lean compatibility

Keep the n17 BEEP shape (5,5), four DEEP points per round, widths
4,096/128, domain logs 22/21, agreements 20,000/942, and list bound
2^96. The projected Stage B PIOP numerator is
259 + 11 + 11×8 + 4,904 = **5,262**, retaining 260 constraints,
degree eight, 90 openings and functional degree at most 4,903.
Larger relations must be charged again.

| BEEP queries | Work | BEEP bits | Five layers with existing n19 | Interpretation |
|---|---|---:|---:|---|
| 14/10 | 21/21 | 128.828112 | **128.462980** | Original n17 schedule misses I-4 |
| 14/10 | 22/21 | 129.696427 | **129.086906** | Primary projection, one more work bit |
| 13/10 | 29/21 | 129.085646 | **128.658807** | Current RVM query/work pair with five first folds |

The 13/10 option has limited room for C. Spending a full 2^-131
on core2 would give **128.398966** bits. The 14/10, 22/21 option
gives **128.747172** in that case. The sweep uses the actual candidate
term in each six-layer sum. These figures exclude inner execution.
The conditional 119.397-bit execution budget cannot support a claim
of 128 bits for the entire leanVM system.

[`BeepSoundness.lean`](../tarn/stage-b/soundness/BeepSoundness.lean)
already proves the abstract n17 game above 128 bits for 14/10,
21/21 with 252 constraints, 89 openings and functional degree 1,767.
The RVM theorem covers (6,5). The n17 column widths, agreements,
interleaving and DEEP split messages here preserve the hypotheses of
the existing Dual-LP certificates and fold constants. Both new schedules
are numerically compatible with ≥128 bits without a list-decoding
conjecture. Neither is a checked instance of those exact theorems.
A GO would require fresh Lean shape, PIOP, work/query and composition
instantiations, with only `propext`, `Classical.choice` and `Quot.sound`.
The abstract game still requires concrete AIR degree and Boolean
correctness obligations. The existing bytecode-to-Lean proof does not
discharge them. No conjectural security credit is used to pass a gate.

### Wire calculation

Follow `verifier.rs::verify_probed`,
[`beep::verify_rows`](../crates/beep/src/verifier.rs) and
[`sibling_count`](../crates/beep/src/lib.rs). Let P be public bytes,
d the distinct leaves per round and s the binary multiproof sibling
counts. Keep P = `Publics::LEN` = 3,216 as a common design allowance.
The exact n17 length in that envelope is

```text
P + 32 + 96 + 24(11×8 + 90)             publics, root, DEEP, zerocheck and openings
  + 10×144 + 32 + 96 + 16 + 128×24     sumchecks, root, DEEP, nonces and final
  + 256 d0 + 768 d1 + 32(s0 + s1)      leaves and siblings
= 12,272 + 256 d0 + 768 d1 + 32(s0 + s1)
```

At height H with d distinct leaves the maximum number of siblings
is `2 + sum(min(2^i,d) for i=1..H−1) − d`. At each depth spread the
leaves across as many prefixes as possible, then telescope twice the
number of parents minus the occupied children. The length is largest
at all-distinct queries with maximally separated prefixes.

| BEEP shape and queries | Before siblings, all distinct | Max siblings | Max proof |
|---|---:|---:|---:|
| n17 14/10 | 23,536 B | 254 + 176 | **37,296 B** |
| n17 13/10 | 23,280 B | 237 + 176 | **36,496 B** |
| n18 13/10, current wire before length search | 26,944 B | 237 + 176 | 40,160 B |

The two n17 bounds apply to A/B/C under the same allowance. Each extra
public byte adds one byte. With 14/10, P must be **≤5,919 B** to
guarantee a proof strictly below 40,000 B for all paths. With 13/10
the analogous cap is 6,719 B. Exposing an additional entire 3,216 B
public vector in C would break the 14/10 guarantee. The current n18
prover uses `open_within` and an exclusive verifier limit. No candidate
proof length has been measured.

## Proving cost on an M4 Pro

Use one worker and sequential layers. The [Track 2 run](track2-leanvm-air-design.md)
measured 1,834 s and 3.50 GiB for n26 including guest reconstruction,
then 403 s and 1.06 GiB for the four outer proofs. The previous serial
qualification on the same production fixture took 227.89 s for Stage B
and 252.21 s from the shrink proof. Their **24.32 s difference** is
a core proxy, including harness noise. Both sampled 0.53 GiB. For
comparison the [README](../README.md#phase-4-one-tree-core) reports
4.39 s and 0.38 GB for the one-tree n19 core on 12 threads.

The following estimates make the scaling and its uncertainty explicit.

* One nonce trial uses a width-16 Poseidon2 permutation. Use the README
  single-thread four-way kernel timing of 760 ns per permutation as
  a proxy for `transcript/src/poseidon2.rs::grind`. The two work phases
  cost about 2^(W+1) trials in expectation. Precisely, a uniform
  Goldilocks lane has ceil(p/2^W) acceptable values, so the geometric
  mean trial count per phase is p/ceil(p/2^W). A particular proof can
  take much longer. Ignoring nonce-space exhaustion favors high W.
* With k = (5,5) and h = 2 both encoded domains grow in the same ratio.
  Model other core work as (24.32 − 0.000000760×2^21) × 2^(D0−27)
  seconds. This scales even the fixed work, ignores cache effects and
  treats the new AIR as costing the same as the core. At D0 = 31
  the first encoding has 2^31 points, **16×** the current size.
* The [frozen B6 run](../README.md#beep-stage-b-unconditional-soundness)
  took 6.388 s and 526,434,304 B on 12 threads. Use 12×6.388 plus
  one extra expected 2^21 Keccak trials at 42/12 MH/s for work 22/21,
  about **77.3 s** serial. This is a linear scaling estimate. The
  42 MH/s parallel Keccak rate does not apply to Poseidon2. At the
  same modeled serial rate 29/21 adds about 153 s over 21/21.
* [`whir/src/prover.rs::commit`](../crates/whir/src/prover.rs) uses
  `Pruned4`. A 32-byte digest vector has L = 32×2^(D0−k0−2) bytes.
  Columns and transposed roots coexist for 2L. The first retained
  quaternary tree plus second-round transpose is at most 4L/3 + 2L/4
  for these shapes. Model peak as 2L plus the **entire** 0.53 GiB
  qualification peak as a reserve for other buffers. This deliberately
  double counts some storage. Actual RSS still needs measurement.
  Use the maximum across processes, including the unchanged n26 run.

| Serial tail from shrink proof | Core or core2 excluding grind | Expected grind | Total including n17 BEEP | Modeled tail RSS |
|---|---:|---:|---:|---:|
| A/B at b0 = 12, W = 26 | 363.6 s | 102.0 s | 542.9 s | 1.53 GiB |
| A at b0 = 10, W = 26 | 90.9 s | 102.0 s | 270.2 s | 0.78 GiB |
| C at b0 = 11, W = 26 | 90.9 s | 102.0 s | 294.5 s | 0.78 GiB |
| C at b0 = 13, W = 26 | 363.6 s | 102.0 s | 567.2 s | 1.53 GiB |
| C at b0 = 13, W = 32 | 363.6 s | 6,528.4 s | 6,993.5 s | 1.53 GiB |
| C at b0 = 13, W = 40 | 363.6 s | 1,671,258 s | ≈19.3 days | 1.53 GiB |
| C at b0 = 13, W = 42 | 363.6 s | 6,685,031 s | ≈77.4 days | 1.53 GiB |
| C at b0 = 11, W = 48 | 90.9 s | 427,841,965 s | ≈13.6 years | 0.78 GiB |
| A at b0 = 12, W = 58 | 363.6 s | 4.381×10¹¹ s | ≈13,883 years | 1.53 GiB |

C totals include another 24.32 s for the unchanged n19 core.
At feasible work levels the modeled pipeline peak stays dominated by
n26 at 3.50 GiB. The 4.5 GiB guard has not been tested on a new
implementation. Even granting ten times the measured kernel throughput,
two 40-bit searches would average nearly two days. At W = 40 one phase
alone averages 9.7 days at the kernel rate. That rules out practical
serial proving for the row-fitting examples without imposing an
arbitrary minute-scale deadline.

## Cold gas projection by source bucket

Replaying the frozen n17 NonZk input in `tarn/stage-b` with
`StageBCore.hex` and its satellites returned 32 B from a 23,368 B
Main for **3,066,832** direct gas. Its ordered intervals are Main
154,505, AIR 595,729, Main 3,940, claim 295,675, Main 1,221,404,
functional 795,084 and Main 495. The middle Main interval splits at
PC 16577, entry to `load` after the second authentication, into 582,311
and 639,093. The [B6 benchmarks](../README.md#beep-stage-b-unconditional-soundness)
record 34,728 proof bytes, 3,101,365 Foundry verification gas and
**3,654,414** Osaka receipt gas for that standalone NonZk statement.
The Zk reference is 34,640 B, 3,271,375 direct gas and **3,857,618**
receipt gas. Neither reference verifies the registry's shrink relation.

For a paper estimate assume the smaller table can be achieved. Give
all three options the n17 front, outer AIR, BEEP, final checks and
Main gaps at their **measured** costs, including the 14-query branch.
Retain the n18 Value/copy cost. For the cost of checking the inner
relation at openings, use one frozen n17 AIR as a proxy for A, the
actual n19 RVM replay for B, and the measured n18 AIR for C. This
optimistically leaves no separate charge for C's original n19 native
replay and linear functional. If those remain on L1 they must be added.

Project `Functional` by keeping the measured shared work, scaling
`closing` by the number of final coefficient groups, and taking the
observed marginal query costs. Remove `lookup` only for A/C. Retain
all transcript pins and full column setup in the price. The resulting
formula for the rows in the gas table is

```text
queries    = 43,539 + 10,408 q0 + 14,463 q1
functional = 1,571,712 − 649,094 − 166,182 − (272,260 if fixed else 0)
             + queries + ceil(166,182 × 2^(n−19))
calldata   = 16 × (164 + 32 ceil(37,296 / 32)) = 599,616
```

The calldata line prices every byte as nonzero, including ABI padding,
at the maximum proof length. This deliberately overcharges zero bytes.
The EIP-7623 floor is at most 21,000 + 40×37,476 = 1,520,040.
Use 37,486 gas for the measured cold registry differential. It can
change with bundle layout and proof length. The production column is
the actual call with its actual byte mix.

| Gas | Measured n18 | Measured n17 NonZk direct | A 19/15 | B 19/15 | C 20/16 | C 18/14 |
|---|---:|---:|---:|---:|---:|---:|
| Transcript, publics, DEEP | 172,758 | 154,505 | 154,505 | 154,505 | 154,505 | 154,505 |
| Inner relation replay | 974,821 | — | 595,729 | 974,821 | 837,913 | 837,913 |
| Stage B AIR | 837,913 | 595,729 | 595,729 | 595,729 | 595,729 | 595,729 |
| Value and handoff | 374,296 | 295,675 | 374,296 | 374,296 | 374,296 | 374,296 |
| BEEP opening | 985,194 | 582,311 | 582,311 | 582,311 | 582,311 | 582,311 |
| Final checks and handoff | 689,439 | 639,093 | 639,093 | 639,093 | 639,093 | 639,093 |
| Functional | 1,571,712 | 795,084 | 1,108,594 | 1,380,854 | 1,050,374 | 1,000,632 |
| Main remainder | 10,022 | 4,435 | 4,435 | 4,435 | 4,435 | 4,435 |
| **Direct** | **5,616,155** | **3,066,832** | **4,054,692** | **4,706,044** | **4,238,656** | **4,188,914** |
| Registry | 37,486 | — | 37,486 | 37,486 | 37,486 | 37,486 |
| Calldata | 628,952 | — | 599,616 | 599,616 | 599,616 | 599,616 |
| Base | 21,000 | — | 21,000 | 21,000 | 21,000 | 21,000 |
| **Cold transaction** | **6,303,593** | — | **4,712,794** | **5,364,146** | **4,896,758** | **4,847,016** |
| **Over 4.5M** | **1,803,593** | — | **212,794** | **864,146** | **396,758** | **347,016** |

The gas projections depend on the actual functional, AIR,
transcript framing, compiler layout, opening paths and replay. The
following sensitivity checks show which assumptions drive the decision.

* With **zero** inner replay the four totals would be 4,117,065,
  4,389,325, 4,058,845 and 4,009,103. Meeting 4.5M therefore leaves
  382,935, 110,675, 441,155 and 490,897 respectively to pay for that
  relation. At 4.2M subtract another 300,000 from each allowance.
  A single current permutation interval costs 389,817.
* Giving a new verifier the entire frozen n17 direct price plus registry
  and the projected calldata would give 3,724,934 before any added
  replay or more complex functional. That explains the appeal of the
  target. Retaining the n18 Stage B AIR instead adds 242,184 to each
  candidate. Using the 13-query maximum saves 12,800 on calldata alone.
  Its execution delta would need a new trace.
* Even the row-fitting A at W = 58 projects to 4,592,494. C projects
  to 4,811,737 at W = 48, or 4,797,274 at W = 40 and 4,786,866 at
  W = 42 in the wider-domain model. The serial
  work already rules both out. The NO-GO does not depend on the
  precision of these gas estimates.

## What would reopen G0

There is no implementation GO. A materially different layout would
merit another paper review if it can meet **all** of the following.

1. Show the complete trace, including the cost of receiving n20 or
   n19, all authentication, transcript and query rows, routing and
   any replay moved off L1. Stage B must use ≤2,048 rows of 64 columns.
2. Preserve every registered statement and chain transition, n20 and
   the n26/n24 route. Require exact I-4 union ≥128.5 bits for each
   admitted chain, ≤2^-131 per added layer, and a checked ≥128-bit
   BEEP instance with zero new conjectures.
3. Bound every accepted proof below 40,000 B, keep serial RSS within
   the 4.5 GiB guard and demonstrate practical M4 Pro time including
   nonce search. Report tail and full-pipeline timings separately.
4. Reconcile an actual cold Osaka receipt through the registry on
   production, counter and Case A, each ≤4,500,000 including intrinsic
   gas. Verify code-size limits, bytecode pins, parity and negative
   tests before considering a new deployment.

Until those conditions change, spend the engineering effort on the
two additional adapters while retaining the current backbone.
