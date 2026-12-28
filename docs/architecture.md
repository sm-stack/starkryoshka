# Architecture

The product boundary is a single statement and a single L1 verifier.
Five routes converge on the same shrink relation. Only the prover and
registration process need to know how a particular guest is verified.

## Flow

```text
Production / Counter      → adapter n22 ─┐
leanVM execution + opening → AIR n26 ─┐   │
ZisK Poseidon2 leaf        → AIR n22 ─┼→ bridge n22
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
`BaseTables`. Both late phases borrow them. Each column buffer is an
`Arc<Vec<Fp>>` so registration and proving can share the same storage.

- The default `fixed_commitment` plus `prove` path commits the fixed
  table at registration and again inside the proof. This costs five
  full table commitments across the two calls.
- Callers can retain a `late::FixedCommitment` from registration and
  pass it to `prove_with_fixed`. The first proof plus registration
  costs four commitments. Each additional proof costs three. SP1
  builds the handle from the blank program with no proof input.
- Before committing main, reuse checks the full WHIR schedule and
  every freshly compiled wiring coefficient against the handle. It
  releases the duplicate buffer and checks both root and coefficient
  zero against the key. Only public, unmasked Stage A setup is reusable.
  Each proof has its own witness trees, transcript and openings.

### WHIR schedules

All four schedules use four folds per round, quaternary Merkle paths,
one OOD sample per transition and domain shrinks of two bits except
for one bit in the final round. The explicit Johnson parameter m
affects the soundness bound only. The two dedicated sessions each
use the full query schedule, with repetitions charged separately.

| Layer | Blowup | m | Queries | Work bits |
|---|---:|---:|---|---|
| SP1 v2 and leanVM AIR n26 | 4× | 15 | 128, 62, 41, 31, 25 | 16 each |
| ZisK AIR n22 | 4× | 24 | 128, 62, 41, 31 | 16 each |
| Bridge n22 | 16× | 17 | 60, 40, 30, 24 | 18 each |
| Shrink n20 | 256× | 6 | 29, 23, 20 | 24, 22, 20 |

The [interactive soundness table](../README.md#interactive-wrapper-soundness)
lists individual layers and their combined bounds. The [security analysis](security.md#wrapper-accounting)
explains the layer caps and the scope of the proof.

The dedicated schedules alone can use the 128-draw buffers. The largest
session has 287 draws and four OOD terms. ZisK's final 14-bit index uses
two ordinary digit rows. First truncate the canonical lane to 16 bits.
Multiply by four, truncate to 16 bits again and divide by four. The
intermediate integer is below 2¹⁸, so the field product cannot wrap.

### Tree storage

- At n22 the four 32 MiB tables and their pruned trees stay resident.
  ZisK compares the fixed columns directly with an independent blank
  compilation. Its unused second bus yields an all-zero table. After a
  full zero check the prover hashes one group of four zero rows and
  repeats that parent. Stage A leaves hash the payload independently
  of index. The indexed Keccak path cannot use this shortcut.
- At n26 the four 512 MiB coefficient tables stay available for
  zerocheck and openings. Each pruned tree has 2^22 leaves. Its root
  stays in memory while the prover writes lower levels as canonical
  32-byte digests to an anonymous file. Opening reads just the required
  siblings in the same order as the resident tree. Bottom rows are
  still recomputed from the coefficients.
- Allow 0.67 GiB of temporary disk space for four trees. The OS temp
  directory can be selected with `TMPDIR` on Unix. On Linux, `/tmp`
  may be tmpfs and charge the spill to memory. Choose a disk-backed
  directory on memory-constrained hosts. The last owner closes each
  file on drop, including on error. A retained n26 handle keeps its
  512 MiB table and about 171 MiB on disk until dropped. There is
  no persistent cache. File failures propagate as proving errors.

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
the key, n26, n22 and n20 proofs, chain data and final statement.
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
New program digests require new registry entries. The deployed verifier,
the n19 wiring image and the n17 layout stay fixed.

| AIR proof inside the bridge | Occupied rows of 65,536 | Addressable cells of 32,768 |
|---|---:|---:|
| ZisK n22 | 40,676 | 22,112 |
| SP1 v2 n26 | 50,286 | 28,320 |
| leanVM Case A n26 | 48,879 | 25,024 |

Each count includes the final transcript block and rounds memory up
to a whole 16-cell row. In the ZisK fixture, `zisk.n22` is the dedicated
proof and `zisk.bridge.n22` is the recursive proof.

In a separate eight-worker run, the 16× ZisK candidate used the bridge
query counts and work bits with m = 16. It gave 132.887423 AIR bits and
used 25,399 rows and 15,472 cells. Proving and verifying the AIR and
bridge took 10.733 + 6.961 = 17.694 seconds, excluding registration.
The 4× schedule took 4.767 + 7.613 = 12.380 seconds in the same comparison.
Both fit, so the release uses 4×.

The bridge proof needs 2,798 Merkle permutations plus two for the chain
key in n20. There are 60 base folds and 95 extension folds including the
chain key. The last available extension fold drives one dummy chain of
176 permutations. Its zero leaf fills 162 rate blocks in separate
consecutive cells, followed by 14 quaternary levels at index zero.
The generator ends at the same order-16 root as any ordinary fold.
No output of the dummy feeds the statement or a real query. The existing
2,976-permutation layout occupies 16,373 of 16,384 rows.

Lowering n20 work to 22, 20, 18 or 20, 20, 18 with m = 8 gives
128.961006 or 128.914045 bits respectively for Case A. Both miss the
129-bit target. Lowering only the first round to 22 with m = 7 gives
129.044588 bits, but the [fixed n19 digit selectors](../crates/rvm/src/fixed.rs)
require widths of 12, 11 and 10 base-four digits. Keeping 24, 22 and
20 work bits preserves the deployed verifier.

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

Local measurements cover AArch64 NEON. The Ubuntu workflow runs field
and transcript unit tests with `-C target-feature=+avx2` when the runner
advertises AVX2. This Mac run provides no x86-64 tests or timings.
In `wide` 1.8.0, `src/u64x4_backend.rs` implements unsigned AVX2
comparison by flipping bit 63 of both operands before signed
`_mm256_cmpgt_epi64`. Less-than swaps the operands and greater-or-equal
inverts the less-than mask. This source check covers the carry and
borrow comparisons used in packed reduction.

- Poseidon2 processes four independent width-16 states. On AArch64
  the linear layers stay packed. The S-box unpacks once, computes
  four seventh powers with lazy scalar products and repacks canonical
  outputs. Grinding uses the same kernel with the constant part of
  the first linear layer precomputed. The minimum-nonce rule stays
  unchanged.
- Full-width scalar products feed packed Goldilocks reduction.
  DIF butterflies and inverse DIT stages reuse the original twiddles.
- WHIR and BEEP interpolate four adjacent pairs at the same challenge.
  Zerocheck advances rows by adding adjacent cubic limbs in groups of
  four. Short tails use the scalar formulas.
- The prover's zerocheck evaluator tests both high limbs before using
  a base-field product. It uses one, three or nine base products for
  base/base, mixed or cubic/cubic operands. Rows keep the same cubic
  representation. Verifier and consistency checks still use `Native`.

## CPU measurements

Each row covers the same five stages and input as its pair. The baseline
is `5235f79`. The AIR is n22 for ZisK and n26 for SP1 and Case A. The
bridge changes from n24 to n22. Stage times in seconds include proof
generation and verification. Other time covers preparation, registration,
work between stages and process startup and shutdown.

| Workload | Version | AIR | Bridge | n20 | n19 | n17 | Other | Wall | CPU | Peak RSS GiB |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| ZisK | Before | 25.544 | 31.866 | 22.826 | 28.362 | 7.646 | 2.398 | 118.643 | 676.722 | 0.855 |
| ZisK | After | 4.623 | 6.695 | 19.098 | 24.241 | 6.566 | 0.929 | 62.152 | 378.838 | 0.609 |
| SP1 v2 strict | Before | 238.006 | 26.927 | 18.314 | 25.224 | 6.584 | 38.979 | 354.034 | 2,011.116 | 2.984 |
| SP1 v2 strict | After | 94.625 | 6.642 | 22.705 | 23.205 | 6.078 | 8.739 | 161.994 | 986.737 | 2.615 |
| SP1 v2 shared-fixed | Before | 177.845 | 24.487 | 16.859 | 22.797 | 5.941 | 27.117 | 275.046 | 1,735.726 | 2.922 |
| SP1 v2 shared-fixed | After | 85.781 | 6.615 | 22.802 | 23.803 | 6.997 | 7.617 | 153.615 | 932.366 | 2.407 |
| leanVM Case A | Before | 180.692 | 24.849 | 16.357 | 22.062 | 5.976 | 70.730 | 320.666 | 1,787.287 | 3.035 |
| leanVM Case A | After | 87.267 | 7.118 | 28.767 | 22.311 | 6.408 | 50.105 | 201.976 | 1,039.395 | 2.672 |

The runs used fresh output directories and eight workers under the
3.5 GiB guard with `MallocLargeCache=0`. The measured process excludes
compilation and waiting for the guard. CPU is user plus system time.
Peak RSS is the macOS `wait4` high-water mark. ZisK and strict SP1 ran
baseline first. Shared-fixed ran the new binary first. Each comparison
has one sample per version on a shared host. All four comparisons
show lower wall and CPU totals. The largest reductions came from the
dedicated AIR and bridge. Case A spent 12.410 seconds more in n20,
which retained the same schedule and used a different proof input.

### SP1 registration and proof generation

| Mode | Version | Registration | n26 prove only | Verified n26 |
|---|---|---:|---:|---:|
| SP1 v2 strict | Before | 38.492 | 237.999 | 238.006 |
| SP1 v2 strict | After | 8.229 | 94.613 | 94.625 |
| SP1 v2 shared-fixed | Before | 26.830 | 177.838 | 177.845 |
| SP1 v2 shared-fixed | After | 7.291 | 85.764 | 85.781 |

### Case A preparation

The n26 harness regenerates the guest opening, then prepares the
witness and registers the fixed commitment. Preparation total is
cumulative through registration. These times are included in Other.
The bridge and shrink were timed in a second process and the fixed core
and Stage B in a third. Each boundary uses byte-checked fixtures.
The totals sum these three process times, with peak RSS taken across
the three. The baseline ran first.

| Version | Guest opening | Further preparation | Prep total | n19 + n17 |
|---|---:|---:|---:|---:|
| Before | 42.044 | 28.191 | 70.235 | 28.037 |
| After | 41.831 | 7.884 | 49.715 | 28.719 |

### Kernel measurements

The earlier M4 Pro microbenchmarks reported in `5235f79` used identical
inputs, alternating order and output checks. Times are median milliseconds after warmup. Each column
compares the same amount of work at a fixed worker count. Batches scale
with the number of workers except for the fixed-size n14 proof.

| Work | One worker | Eight workers |
|---|---:|---:|
| 98,304 permutations per worker, packed → scalar S-box in packed rounds | 75.89 → 61.55 | 144.86 → 112.78 |
| Same number of nonce candidates, packed → scalar S-box | 81.98 → 60.79 | 147.04 → 112.88 |
| SP1 round 0 AIR, native → specialized | 14.37 → 7.04 | 23.30 → 12.94 |
| SP1 round 1 AIR | 19.73 → 10.79 | 33.07 → 19.48 |
| SP1 round 4 AIR | 63.40 → 33.09 | 93.98 → 51.17 |
| SP1 round 5 AIR | 63.13 → 34.05 | 97.07 → 51.63 |
| n14 test AIR proof, strict → retained fixed table | 2,339.79 → 1,925.95 | 547.24 → 471.78 |

The SP1 AIR samples used 128 row pairs per worker and nine evaluations
per pair. A separate eight-worker profile replayed the actual SP1 n26
challenges and reproduced all 3,840 zerocheck bytes. These baseline
seconds exclude sampling experiments and cache construction. The
two worker columns sum overlapping elapsed intervals.

| Rounds | Reduction wall | Row construction across workers | Difference, advance and AIR across workers |
|---|---:|---:|---:|
| 0 | 13.162 | 3.017 | 102.129 |
| 1–4 | 24.475 | 15.293 | 179.716 |
| 5–19 | 3.253 | 0.070 | 25.509 |

The round-four cache took another 0.264 s to build. Lazy dot products
did not consistently speed up row construction, so the cache still
starts after five folds. The prover specializes arithmetic in the late
and recursion-machine zerocheck loops.

### Alternatives measured and discarded

Each entry shows one-worker / eight-worker milliseconds. The GPR tests
used scalar integer arithmetic. Separate series have separate controls.

| Work | Existing | Candidate |
|---|---:|---:|
| Poseidon2, best of one and two GPR states with carry, mask or select | 76.34 / 132.27 | 87.12 / 144.32 |
| 2²² forward DIF, GPR radix 2 | 36.77 / 68.71 | 51.27 / 90.11 |
| 2²² forward DIF, GPR radix 4 | 36.77 / 68.71 | 45.38 / 78.02 |
| 2²² inverse DIT, GPR radix 4 | 33.68 / 66.98 | 43.82 / 80.12 |
| 2²² WHIR coset, GPR radix 4 | 41.88 / 77.94 | 50.55 / 86.76 |
| BEEP evaluation at width 4,096, GPR radix 4 | 49.23 / 84.47 | 57.41 / 102.72 |
| Same evaluation, packed radix 4 | 49.23 / 84.47 | 53.49 / 99.33 |
| Same evaluation, scalar spectral products | 49.23 / 84.47 | 54.68 / 101.76 |
| BEEP evaluation at width 128, GPR radix 4 | 20.50 / 31.48 | 22.66 / 36.52 |

The tests covered widths 128 and 4,096 and coset sizes 2¹⁹ through
2²². Packed radix 2, scalar coset scaling, packed spectral products
and the existing middle product remain in use. Grinding keeps the
four-lane search and benefits from the same S-box as Merkle hashing.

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
