# Architecture

The product boundary is a single statement and a single L1 verifier.
Five routes converge on the same shrink relation. Only the prover and
registration process need to know how a particular guest is verified.

## Flow

```text
Production / Counter      → adapter n24 ─┐
leanVM execution + opening → AIR n26 ─┐   │
ZisK Poseidon2 leaf        → AIR n22 ─┼→ bridge n24
SP1 shrink proof v2        → AIR n26 ─┘   │
                                         ↓
                                    shrink n20
                                         ↓
                         fixed verifier n19 · Poseidon2 BEEP
                                         ↓
                              Stage B n17 · Keccak BEEP
                                         ↓
                         registry → dispatch → reduction → opening
```

Here `n` counts log₂ **cells per table**. A table has 64 columns.
The n19 core has 8,192 rows and the n17 outer table has 2,048.
“VM-less” describes the fixed verifier after n20. The adapter, bridge
and shrink still use the recursion machine.

## Statement and registration

### I-6 · Statement encoding

[PublicInputs](../crates/statement/src/lib.rs) contains three fields.

| Offset | Size | Field |
|---:|---:|---|
| 0 | 1 | VM ID |
| 1 | 32 | Chain key V |
| 33 | 32 | Public values hash |

These 65 bytes form the Rust statement. Inside the registry's call to
Dispatch the ID occupies a full 32-byte word. Each digest is four
big-endian u64 lanes, most significant first. Arithmetic is over
`p = 2^64 − 2^32 + 1` and its cubic extension `u³ = u + 1`.
Lane zero occupies bytes 0–7 of its digest. Reduction modulo p maps
`0, p − 1, p, p + 1, 2^64 − 1` to `0, p − 1, 0, 1, 2^32 − 2`.

### I-5 · Program-chain registry

A registered chain contains the program digests below the fixed core,
innermost first. Starting with the guest key `vk`, each layer applies
`V ← step(program, V)`. The [reference](../crates/rvm/src/registry.rs)
and [Solidity registry](../tarn/stage-b-vmless/contracts/registry/ProgramChainRegistry.sol)
use the same Poseidon2 framing. The public values hash and ID pass
through every step unchanged.

| Chain | Ordered programs | Depth |
|---|---|---:|
| Production | example adapter, shrink | 2 |
| Counter | counter adapter, shrink | 2 |
| Case A | leanVM AIR, bridge, shrink | 3 |
| ZisK | ZisK AIR, bridge, shrink | 3 |
| SP1 v2 | SP1 AIR, bridge, shrink | 3 |

1. Governance calls `addChain(id, programs)`. Lists are append-only.
   Programs must be canonical. The registry rejects duplicates and
   proper suffixes within an ID. Depth is between one and eight.
2. Anyone may call `register(id, index, vk)`. The registry reduces
   each lane of the key modulo p, walks the chain once, then records
   both the forward entry and reverse mapping.
3. Consumers call `verifyFor(id, index, vk, pvh, proof)` to bind the
   intended guest and chain. `verify(id, V, pvh, proof)` is available
   when the application already knows the registered chain key.

A dedicated guest binds wiring, policy and shape through its program.
Adding a different guest requires approval of its chain. Changing claims
within the admitted shape can reuse the entry. Registry indices are local
to a deployment. Pin the deployment, ID and expected chain together.

## Dedicated AIRs

The [late commitment protocol](../crates/rvm/src/proof/late.rs) separates
the witness from values computed after lookup challenges. The fixed
table commitment and first cell belong to the key.

```text
description, key, statement
  → main → β, γ, ρ → quotient → evaluation points
  → late-1 → β′, γ′ → late-2 → constraint batching
  → row zerocheck → openings → two WHIR proofs
```

The first lookup checks wiring and base tuples. The second binds late
values. Separate dual openings authenticate (fixed, main) and (late-1,
late-2). Both openings check roots and first coefficients. The key
determines the shape before the prover starts.

The prover compiles the fixed and main columns once per proof.
`late::Prover` supplies those columns and the occupied row count in
`BaseTables`. Both late phases borrow them. Each table is committed
once inside `run`. Registration still computes an independent fixed
root, checked against the fixed columns before committing main.

- At n22 the four 32 MiB tables and their pruned trees stay resident.
  ZisK compares the fixed columns directly with an independent blank
  compilation. Its unused second bus yields an all-zero table. After a
  full zero check the prover hashes one group of four zero rows and
  repeats that parent. Stage A leaves hash the payload independently
  of index. The indexed Keccak path cannot use this shortcut.
- At n26 the four 512 MiB coefficient tables stay available for
  zerocheck and openings. Each pruned tree has 2^24 leaves. Its root
  stays in memory while the prover writes lower levels as canonical
  32-byte digests to an anonymous file. Opening reads just the required
  siblings in the same order as the resident tree. Bottom rows are
  still recomputed from the coefficients.
- Allow 2.67 GiB of temporary disk space for four trees. The OS temp
  directory can be selected with `TMPDIR` on macOS. The file handles
  belong to the trees and close on drop, including early errors. There
  is no cross-run cache. File failures propagate as proving errors.

### leanVM Case A

[Native verifier](../crates/leanvm-verifier) and
[AIR](../crates/rvm/src/leanvm.rs) target leanVM revision `521e2b2`.
The fixtures include two aggregates for the same guest. The statement
binds the guest IV, claims and deferred data. The key binds the bytecode
commitment, IV, admitted shape, schedules and fixed wiring.

- Check both bytecode claims after reducing execution.
- Admit 23 bytecode variables, four leanXMSS claims, one leanSPHINCS
  claim and one DA root. Require strict order within each claim list.
- Bind the announced sizes in the sponge. Reject challenge skips,
  including the native retry at p − 1, to keep the schedule fixed.
- Use 970,045 of 1,048,576 rows, including 103,407 wiring rows.
  The release test recomputes the second aggregate's wiring commitment
  and compares it with the registered key.

The [fixture directory](../crates/stage-b-core-pcs/fixtures) contains
the key, n26, n24 and n20 proofs, chain data and final statement.
The prefix replay checks the wiring and guest anchors independently.

### ZisK

[ZisK](../crates/zisk-verifier) targets the `fib_mod` Poseidon2 leaf
from 1.4.0-alpha, revision `85d48027effaac7df07f9f9fb57cbe95e2c3b704`.
The upstream release supplies the leaf and ROM key. The AIR fixes the ROM
and success flag, checks the quotient and FRI reductions, and binds 64 u32
output words through the PIL2 linear hash with tag `0x5a49534b00010040`.
Its first four lanes encode the local public values hash.

The AIR uses 44,874 of 65,536 rows. The pinned constants, quotient
program and opening tables are checked by `scripts/zisk_air.py --check`.
The native oracle uses the matching proofman and ZisK crates.

### SP1 v2

[SP1](../crates/sp1-verifier) starts from a pinned shrink shard for a
complete, successful execution. The guest key is eight KoalaBear words.
The output is SP1's 32-byte committed values digest in SP1 order.
The [exporter](../tools/sp1-export) isolates the upstream v6.10.0
dependencies and its own lockfile. Its input is a recorded compressed
proof. It verifies the compressed input, derives the shrink program with
VK checks enabled and verifies membership in the recursion key tree.

The fixed verifier checks the canonical witness, instruction wiring,
LogUp GKR, zerocheck and opening reduction over non-native arithmetic.
It occupies 933,524 rows. Version 2 enforces `x1 (1 − x1) = 0` for all
17,056 prefix steps. See the [admission policy](security.md) before use.

## Recursion and fixed core

The [RVM](../crates/rvm) compiles straight-line circuits into rows
connected by fixed write-once memory. The bridge verifies the dedicated
AIR proof. Shrink verifies that bridge, or one of the generic adapters,
and produces the common n20 statement. Both use Poseidon2 WHIR.

[Fixed materialization](../crates/rvm/src/fixed.rs) specializes the
n20 verifier. Its wiring image replaces dynamic machine dispatch.
The fixed circuit includes transcript replay, Merkle authentication,
coset folds, equality products and the chain-key step.

| Core row interval | Work |
|---|---|
| 0–2 | Initial permutation |
| 3–1,463 | 487 permutations authenticating wiring and constants |
| 1,464–2,063 | 200 transcript permutations |
| 2,064–6,380 | 1,437 path permutations and two chain-key permutations |
| 6,381–6,526 | 73 fold pairs |
| 6,527–6,729 | Digits, proof of work and equality products |
| 6,730–8,126 | 1,397 wired circuit rows |
| 8,127–8,191 | Unused capacity |

Each variable's occurrences form a cycle. Sixteen ports per wired row
give 22,352 labels below 2¹⁵. Four labels fit in one base word.
The 5,588 packed words and 256 constants fill 487 rate-12 blocks.
The verifier pins the digest `fixed::IMAGE`. LogUp checks successor
labels and values, with tagged packets for the fixed block links.
The quaternary GKR reduction checks the resulting fraction sums.

## BEEP and Stage B

Both [commitments](../crates/beep) use public random-domain logs 22
and 21, code widths 4,096 and 128, four cubic DEEP samples and 14 then
10 queries with replacement.

| Parameter | Core n19 | Stage B n17 |
|---|---:|---:|
| Commitment hash | Poseidon2 | Keccak-256 |
| Interleavings | 128, 32 | 32, 32 |
| Fold counts | 7, 5 | 5, 5 |
| Work bits | 24, 21 | 22, 21 |
| Degree-eight zerocheck rounds | 13 | 11 |
| Constraints | 69 | 200 |
| Openings | 84 | 90 |

The core exposes a 5,008-byte reduction. Stage B authenticates the
private paths, messages and terminal coefficients. The outer table uses
2,046 rows in three-row blocks for 175 transcript permutations, 498
leaf and path permutations and nine GKR blocks. The 90 evaluations
cover 64 current columns, 20 next-row columns and six at offset three.

The outer functional binds openings and statement claims with a
degree-320 batch. An independent challenge combines 223 copy checks.
Each commitment closes with 128 coefficients, a degree-14 batch and
seven quadratic rounds. The verifier contracts the low leaf bits
separately to avoid repeating the full dense projection on L1.

## Prover execution

Provers share a private Rayon pool capped at eight workers. Set
`STARKRYOSHKA_PROVER_THREADS` before its first use to choose its size.
The prover processes independent Merkle leaves,
cosets and zerocheck rows in parallel. Workers search disjoint nonce
ranges and retain the smallest successful nonce. Scheduling cannot
change the order of proof messages.

The [packed field kernels](../crates/field/src/packed.rs) use `wide`
only with the `prover` feature. Four lanes map to two NEON registers
on AArch64 or one AVX2 register on an x86-64 build targeting AVX2.
Other builds select scalar arithmetic at compile time. The verifier
CLI has no SIMD dependency. Workspace crates forbid unsafe Rust.

Only AArch64 NEON has been exercised on hardware here. The x86-64 AVX2
path has neither been tested nor benchmarked on x86-64 hardware.
In `wide` 1.8.0, `src/u64x4_backend.rs` implements unsigned AVX2
comparison by flipping bit 63 of both operands before signed
`_mm256_cmpgt_epi64`. Less-than swaps the operands and greater-or-equal
inverts the less-than mask. This source check covers the carry and
borrow comparisons used in packed reduction.

- Poseidon2 processes four independent width-16 states. Grinding
  precomputes the constant part of the initial linear layer.
- Full-width scalar products feed packed Goldilocks reduction.
  DIF butterflies and inverse DIT stages reuse the original twiddles.
- WHIR and BEEP interpolate four adjacent pairs at the same challenge.
  Zerocheck advances rows by adding adjacent cubic limbs in groups of
  four. Short tails use the scalar formulas.

## CPU measurements

These are stage wall times in seconds from the [release pairs](../README.md#prover-timings).
Each cell gives the `2ca2306` time followed by the new time. The first
two columns average the forward and reverse pairs. SP1 has one pair.
The residual includes startup, registration, bridge construction between
stages and shutdown. Each timed proof includes its verification.

| Stage | ZisK | Case A from n20 | SP1 v2 |
|---|---:|---:|---:|
| n26 | — | — | 392.874 → 284.315 |
| n22 | 29.930 → 31.463 | — | — |
| n24 | 33.518 → 35.539 | — | 37.983 → 28.863 |
| n20 | 21.800 → 25.438 | input | 24.934 → 21.032 |
| n19 | 28.760 → 28.184 | 25.322 → 24.577 | 30.651 → 24.847 |
| n17 | 7.337 → 7.097 | 6.016 → 5.635 | 7.162 → 5.696 |
| Residual | 4.447 → 2.664 | 0.107 → 0.085 | 36.944 → 34.413 |
| **Total** | **125.790 → 130.386** | **31.445 → 30.297** | **530.547 → 399.166** |

On ZisK, CPU time divided by eight times wall time ranged from 61.8%
to 81.3% on the same new binary. That ratio includes time waiting for
CPU on the shared host. A separate instrumented baseline spent 5.580 s
on registration and 0.018 s on the initial bridge setup. n22 grinding
took 24.037 s, and committing late-2 took 2.789 s. The n24 and n20
base commitments together took 44.223 s. Leaf and parent hashing
accounted for over 80% of the timed worker intervals in those commits.
Cosets and tree construction already run in the private pool. With
the changes, the corresponding registration took 2.141 s and late-2
commitment 0.071 s in a diagnostic run.

### SP1 n26 profile

These separate instrumented runs break down the n26 stage. They ran
under different host load from the release pairs. Use the release
pairs above for the end-to-end comparison. All times are seconds.

| Work | Baseline | New |
|---|---:|---:|
| Independent registration, outside n26 | 42.886 | 28.206 |
| Initial base compilation | 1.109 | 0.739 |
| Fixed commitment inside n26 | in base opening | 28.313 |
| Main commitment | 41.250 | 27.983 |
| Late-1 witness / commitment | 0.854 / 35.782 | 0.692 / 31.879 |
| Late-2 witness / commitment | 2.057 / 35.133 | 1.276 / 35.347 |
| Base regeneration before zerocheck | 0.900 | — |
| Zerocheck | 42.448 | 38.967 |
| Late pair opening | 125.699 | 41.102 |
| Base pair opening | 134.624 | 31.278 |
| **Verified n26** | **419.871** | **237.588** |

The baseline opening times include 73.009 and 87.726 s rebuilding
trees. The base opening also regenerated the columns in 1.290 s.
The new commitment times include 1.027 s total writing four trees.
Late-1 spills immediately before the late-2 commitment. Registration
and the four commitments in the proof account for five full trees
over the complete cold chain.

### BEEP profile

A separate instrumented Case A baseline spent 29.828 s on n19 and
7.533 s on n17. Encoding dominated. Worker columns below sum elapsed
times across concurrently running jobs, so they overlap in wall time.

| Stage, round | Encode wall | Points | Tree build | Evaluate | Hash |
|---|---:|---:|---:|---:|---:|
| n19, 0 | 21.191 | 1.380 | 2.128 | 93.637 | 71.664 |
| n19, 1 | 6.659 | 0.854 | 0.959 | 18.902 | 32.437 |
| n17, 0 | 4.330 | 1.481 | 2.347 | 25.716 | 4.560 |
| n17, 1 | 2.651 | 0.736 | 0.763 | 15.258 | 4.324 |

In the instrumented new build the two encodes took 19.287 and
4.750 s at n19 and 3.406 and 2.220 s at n17. The baseline n19 first
answers took 7.8 ms, both sumchecks 7.0 ms, grinding 938 ms and path
openings 13.5 ms. At n17 the two answer passes took
3.8 ms, sumchecks 5.1 ms, grinding 105 ms, path openings 2.9 ms and
zerocheck 57 ms. These costs did not justify a separate base-field
sumcheck or caching whole domain trees. The prover still builds one
tree per point block and shares it across all polynomials.

### Kernel selection

Scratch comparisons used identical inputs and checked equal outputs.
The M4 Pro runs retained four-lane products in BEEP's transform-domain
evaluation and four independent Horner accumulators in base-field WHIR.
In two series of single-worker tests, evaluating 524,288 outputs at
4,096-point blocks fell from 51.89 to 47.48 ms and from 47.50 to
43.56 ms. Reducing 32 tables of 2^20 coefficients fell from 27.52
to 21.79 ms and from 23.16 to 18.92 ms. The direct cutoff and batch
size stayed at four levels and eight polynomials.

For Poseidon2, the lazy scalar four-state routine led by 1–2% on one
worker. At eight workers, twelve alternating comparisons split six
wins each. Mean time per 524,288 four-state permutations was 364.884 ms
lazy and 363.844 ms packed. The existing packed implementation stays.

## On-chain execution

[Dispatch](../tarn/stage-b-vmless/contracts/Dispatch.sol) forwards the
original ABI call to StageBVmless. The reduction checks framing, replays
the transcript and evaluates the fixed and outer AIRs. It returns exactly
74 words. Dispatch appends only those words to the original call and
forwards the result to VmlessOpening. The opening checks the functional,
queries and terminal relation, then returns the expected domain marker.
Dispatch requires the exact return lengths and marker before returning one.

The registry pins Dispatch and the four Tarn runtimes. Use the registry
for verification. Neither Tarn entry point independently authenticates
the full statement and proof.
