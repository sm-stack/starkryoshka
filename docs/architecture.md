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
late-2). The n22 prover keeps the four 32 MiB tables and their pruned
commitment trees through opening. This avoids rebuilding three trees.
At n26 the prover releases each commitment after reading the root and
rebuilds one pair at a time for opening. Both paths check all four
roots and first coefficients. No proof chooses its own shape.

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
