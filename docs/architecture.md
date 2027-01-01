# Architecture

The product boundary is a single statement and a single L1 verifier.
Five routes converge on the same shrink relation. Only the prover and
registration process need to know how a particular guest is verified.

## Flow

```text
Production / Counter      → adapter n22 ─┐
leanVM execution + opening → AIR n25 ─┐   │
ZisK Poseidon2 leaf        → AIR n22 ─┼→ bridge n22
SP1 shrink proof v2        → AIR n26 ─┘   │
                                         ↓
                                    shrink n20
                                         ↓
                         fixed verifier n19 · Poseidon2 BEEP
                                         ↓
                              L1 verifier n17 · Keccak BEEP
                                         ↓
                         registry → dispatch → reduction → opening
```

Here `n` counts log₂ **cells per table**. A table has 64 columns.
The n19 core has 8,192 rows and the n17 outer table has 2,048.
“VM-less” describes the fixed verifier after n20. The adapter, bridge
and shrink still use the recursion machine.

## Statement and registration

### I-6 · Statement encoding

[PublicInputs](../adapters/statement/src/lib.rs) contains three fields.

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
`V ← step(program, V)`. The [reference](../core/rvm/src/registry.rs)
and [Solidity registry](../tarn/l1-verifier/contracts/registry/ProgramChainRegistry.sol)
use the same Poseidon2 framing. The public values hash and ID pass
through every step unchanged.

| Chain | Ordered programs | Depth |
|---|---|---:|
| Production | example adapter, shrink | 2 |
| Counter | counter adapter, shrink | 2 |
| leanVM (Poseidon2 outer) | leanVM AIR, bridge, shrink | 3 |
| ZisK | ZisK AIR, bridge, shrink | 3 |
| SP1 v2 | SP1 AIR, bridge, shrink | 3 |
| Aggregate (VM ID 4, key `AGGREGATE_VKEY_V1`) | aggregate, shrink | 2 |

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

The [late commitment protocol](../core/rvm/src/proof/late.rs) separates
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

All schedules use four folds per round, quaternary Merkle paths,
one OOD sample per transition and domain shrinks of two bits except
for one bit in the final round. The explicit Johnson parameter m
affects the soundness bound only. The two dedicated sessions each
use the full query schedule, with repetitions charged separately.

| Layer | Blowup | m | Queries | Work bits |
|---|---:|---:|---|---|
| SP1 v2 AIR n26 | 4× | 15 | 128, 62, 41, 31, 25 | 16 each |
| leanVM AIR n25 | 8× | 15 | 88, 52, 36, 28 | 16 each |
| ZisK AIR n22 | 4× | 24 | 128, 62, 41, 31 | 16 each |
| Bridge n22 | 16× | 17 | 60, 40, 30, 24 | 18 each |
| Shrink n20 | 256× | 6 | 30, 24, 21 | 20, 18, 16 |

[Aggregation](#flat-aggregation) uses the queries of the last two rows with
more work.

The [interactive soundness table](reproduction.md#interactive-wrapper-soundness)
lists individual layers and their combined bounds. The [security analysis](security.md#wrapper-accounting)
explains the layer caps and the scope of the proof.

The dedicated schedules alone can use the 128-draw buffers. The largest
session has 287 draws and four OOD terms. ZisK's final 14-bit index uses
two ordinary digit rows. First truncate the canonical lane to 16 bits.
Multiply by four, truncate to 16 bits again and divide by four. The
intermediate integer is below 2¹⁸, so the field product cannot wrap.

### Merkle leaves and tree storage

Stage A compresses a 16-element base leaf with one width-16 Poseidon2
permutation. Add `LEAF16 = 0x4c45414600000002` to lane 15, permute, then
add the first four original lanes to the first four outputs. Internal
nodes use `NODE = 0x4e4f444500000001`. The verifier fixes the leaf type,
tree height and root for each round. The 48-lane extension payload still
uses four rate-12 sponge blocks. I-5 still uses two blocks. The BEEP
commitments and indexed Keccak paths retain their original framing.

In the bridge and shrink circuits a full base leaf occupies six cubic
cells. The last two limbs are zero. A chain start uses the outgoing
generator slot for the leaf type. The fold request binds this type,
and two lookup slots bind the last four lanes after removal of the tag.
The fixed verifier binds the same values in the leaf packet.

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
  siblings in the same order as the resident tree. Recomputing bottom rows
  from the coefficients uses no additional disk space.
  Queries sharing a coset reuse one polynomial remainder. Four related
  cosets first reduce modulo a common polynomial of degree 4L. A
  butterfly splits this result into four degree-below-L remainders.
  Coefficient tiles bound worker scratch. The final small transforms
  restore the requested row order, including repeated indices.
- The bridge keeps its full evaluation tree in memory. Grouped hashing
  lets workers split a commitment even when it has few cosets.
- Allow 0.67 GiB of temporary disk space for four trees. The OS temp
  directory can be selected with `TMPDIR` on Unix. On Linux, `/tmp`
  may be tmpfs and charge the spill to memory. Choose a disk-backed
  directory on memory-constrained hosts. The last owner closes each
  file on drop, including on error. A retained n26 handle keeps its
  512 MiB table and about 171 MiB on disk until dropped. There is
  no persistent cache. File failures propagate as proving errors.

### leanVM (Poseidon2 outer)

The [native verifier](../adapters/leanvm-verifier) and
[AIR](../core/rvm/src/leanvm.rs) verify leanVM `521e2b2` proofs with the
[`poseidon2-outer` patch](../patches/README.md), which uses Poseidon2 for
the outer Merkle tree and Fiat-Shamir sponge and preserves in-VM Keccak-256.
The fixtures include two aggregates for the same guest. The statement
binds the guest IV, claims and deferred data. The key binds the bytecode
commitment, IV, admitted shape, schedules and fixed wiring.

- Check both bytecode claims after reducing execution.
- Admit 23 bytecode variables, four leanXMSS claims, one leanSPHINCS
  claim and one DA root. Require strict order within each claim list.
- Bind the announced sizes in the sponge. Reject challenge skips,
  including the native retry at p − 1, to keep the schedule fixed.
- Use 432,978 of 524,288 rows, including 19,024 wiring rows.
  The release test recomputes the second aggregate's wiring commitment
  and compares it with the registered key.

The traced verifier keeps lane and slice weights separate through the
Keccak rounds. An 8 × 8 cyclic correlation accounts for the carry between
slice digits. Both openings share one equality kernel across all queries
at a level. The test oracle replays the original dense arithmetic on
both aggregates. leanVM uses four 256 MiB tables and the same 2²⁸-point
initial evaluation domain as SP1. Its final polynomial has 512 coefficients.

The prover streams guest IV validation and computes the guest opening
on the prover pool. It hashes leaves in groups of four and parallelizes
the binary levels. The first six folds select lanes before the smaller
folds. The scalar encoder uses per-twist lookup tables for carry-less
products. The opening path bypasses the verifier’s witness origins and
counting state. A pending sponge block is flushed once before workers
search for the smallest nonce.

The [fixture directory](../core/l1-verifier/fixtures) contains
the key, n25, n22 and n20 proofs, chain data and final statement.
The prefix replay checks the wiring and guest anchors independently.

### ZisK

[ZisK](../adapters/zisk-verifier) targets the `fib_mod` Poseidon2 leaf
from 1.4.0-alpha, revision `85d48027effaac7df07f9f9fb57cbe95e2c3b704`.
The upstream release supplies the leaf and ROM key. The AIR fixes the ROM
and success flag, checks the quotient and FRI reductions, and binds 64 u32
output words through the PIL2 linear hash with tag `0x5a49534b00010040`.
Its first four lanes encode the local public values hash.

The AIR uses 44,874 of 65,536 rows. The pinned constants, quotient
program and opening tables are checked by `scripts/zisk_air.py --check`.
The native oracle uses the matching proofman and ZisK crates.

### SP1 v2

[SP1](../adapters/sp1-verifier) starts from a pinned shrink shard for a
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

The [RVM](../core/rvm) compiles straight-line circuits into rows
connected by fixed write-once memory. The bridge verifies the dedicated
AIR proof. Shrink verifies that bridge, or one of the generic adapters,
and produces the common n20 statement. Both use Poseidon2 WHIR.
This release changes the program digests, n19 wiring image and reduction
runtime. It requires new registry entries and deployment pins. All five
routes use the same fixed verifier and the same n17 layout.

| AIR proof inside the bridge | Occupied rows of 65,536 | Addressable cells of 32,768 |
|---|---:|---:|
| ZisK n22 | 39,076 | 21,088 |
| SP1 v2 n26 | 48,686 | 27,296 |
| leanVM n25 | 36,132 | 21,584 |

Each count includes the final transcript block and rounds memory up
to a whole 16-cell row. In the ZisK fixture, `zisk.n22` is the dedicated
proof and `zisk.bridge.n22` is the recursive proof.

The bridge proof uses 2,678 Merkle permutations and two chain-key
permutations in n20. Its 60 base folds and 95 extension folds include
the chain key. A final dummy chain uses 162 rate blocks and 14 quaternary
levels at index zero. Its output is independent of the statement and
real queries. The 2,856-permutation layout uses 16,013 of 16,384 rows.

At the previous n20 query counts, single-permutation base leaves save
58 permutations or 174 fixed rows. The new schedule adds one query per
round and reduces work by four bits per round. Expected n20 grinding
falls from 22,020,096 to 1,376,256 candidates per proof. The L1 verifier work
schedule stays at 22 and 21 bits. This limits the protocol changes to
the inner layers and their fixed reduction. The generic n19 recursion
machine uses 8,146 rows. The fixed verifier used on L1 uses 8,114.

[Fixed materialization](../core/rvm/src/fixed.rs) specializes the
n20 verifier. Its wiring image replaces dynamic machine dispatch.
The fixed circuit includes transcript replay, Merkle authentication,
coset folds, equality products and the chain-key step.

| Core row interval | Work |
|---|---|
| 0–2 | Initial permutation |
| 3–1,451 | 483 permutations authenticating wiring and constants |
| 1,452–2,057 | 202 transcript permutations |
| 2,058–6,365 | 1,434 path permutations and two chain-key permutations |
| 6,366–6,517 | 76 fold pairs |
| 6,518–6,728 | 78 digit rows including work checks and 133 equality rows |
| 6,729–8,113 | 1,385 wired circuit rows |
| 8,114–8,191 | Unused capacity |

The compiler attaches pure copies of the constant zero directly to
the permanent zero cycle. It uses variable identities, independently
of witness values. It orders the digit rows by width and binds each
to its original draw through the wiring. Sixteen ports per wired row
give 22,160 labels below 2¹⁵. Four labels fit in one base word.
The 5,540 packed words and 256 constants fill 483 rate-12 blocks.
The verifier pins the digest `fixed::IMAGE`. LogUp checks successor
labels and values, with tagged packets for the fixed block links.
The quaternary GKR reduction checks the resulting fraction sums.

## Flat aggregation

An [aggregate](../core/rvm/src/aggregate.rs) is one proof of two statements,
or of four with [`Aggregate4`](#four-children). It joins the chains before the
frozen part and leaves everything after it unchanged, including the L1 verifier.

```text
first proof → bridge n22 → child n20 ─┐
                                      ├→ aggregate n22 → shrink n20 → n19 → n17
first proof → bridge n22 → child n20 ─┘
```

| Proof | Policy | Work bits | m |
|---|---|---|---:|
| Bridges and aggregate n22 | `AGG_BRIDGE_N22` | 24, 22, 22, 22 | 11 |
| Children n20 | `AGG_SHRINK_N20` | 24, 24, 20 | 4 |
| Shrink n20 above the aggregate | `SHRINK_N20` | 20, 18, 16 | 6 |

Every child has the layout `Layout::SHRINK_N20`. Its program is part of the
statement, so children of different systems fit one aggregate program. The five
proofs with more work need 157,286,400 expected grinding candidates.

**Leaf keys.** The aggregate enforces `AGG_SHRINK_N20` for the children and does
not enforce the policy of the bridges below them. The n20 proof of a single
chain is not a child. Its weaker `BRIDGE_N22` proof can still be shrunk again
under `AGG_SHRINK_N20`. Program digests exclude the policy of their own proof, so
this child is valid and its leaf key is the registered key of the single chain.
A bridge under `AGG_BRIDGE_N22` gives another shrink program and another key.
Consumers must accept only leaf keys of chains whose bridge, or generic
adapter, uses `AGG_BRIDGE_N22`. Keep an allowlist for aggregate leaves. Do not
reuse `keyOf` of the single chains. The admitted bound does not hold otherwise.

[StarkryoshkaAggregateApp](../contracts/src/StarkryoshkaAggregateApp.sol)
enforces this rule. Its allowlist takes the programs and the inner key of a leaf
chain, never a finished key, and requires the last program to be a shrink
program that is known for the VM ID. Such a machine verifies one bridge layout,
and only under `AGG_BRIDGE_N22`, so a single chain is refused.

| VM ID | First proof | Clients | Last program of a leaf chain |
|---|---|---|---|
| 3 | N25 | leanVM, leanPCS Rate16, gkr-keccak of up to 524,288 rows | `AGG_SHRINK_PROGRAM` |
| 3 | N26 | leanPCS Rate4, gkr-keccak of up to 1,048,576 rows | `AGG_SHRINK_N26_PROGRAM` |
| 0, 1 | their own | ZisK, SP1 | none pinned, refused |

The bridge layout of VM ID 3 depends only on the size of the first proof. A test
in [aggregate/tests.rs](../core/rvm/src/aggregate/tests.rs) compiles the bridge
of every client in the table and compares both programs, and another one compares
them with the Solidity constants. ZisK and SP1 have other bridge layouts. Their
shrink programs must be computed and added under their own VM ID before they can
be leaves.

A shrink program does not tell which client system is below it. leanPCS chains
end in the same two programs, and the calculator refuses the leanPCS pairs whose
[client error](security.md#flat-aggregation) takes them below 129 bits. Whoever
fills the allowlist must decide that from the first program and the inner key.

**Checks.** Every program that verifies an `AGG_*` proof makes all checks of the
native verifier. It constrains the cells that the native one decodes as base
elements, and it refuses points out of the domain that the native one draws again.
The policy of the verified key selects the mode, `recursion::Checks`:

| Verified proof | Program | Mode | Base element |
|---|---|---|---|
| Children n20, `AGG_SHRINK_N20` | `Aggregate`, `Aggregate4` | `Digits` | 3 digit rows |
| Bridges and aggregate n22, `AGG_BRIDGE_N22` | leaf and aggregate shrink n20 | `Powers` | 64 squarings |
| All others | single chains, fixed n19 core | `Legacy` | not checked |

The legacy mode keeps the programs of the registered single chains and the wiring
image of the core, which the L1 verifier pins. See the
[security analysis](security.md#flat-aggregation) for what it leaves open.

**Machine.** The generic machine starts one transcript. `Aggregate` is a
separate AIR with its own protocol tag. It sets the capacity to
`[TRANSCRIPT_TAG, 0, 0, 0]` at a second fixed transcript block, whose position
is part of the protocol description. It adds no constraint and no lookup.

| Aggregate n22 | Value |
|---|---:|
| Occupied rows of 65,536 | 16,630 |
| Addressable cells of 32,768 | 12,672 |
| Permutations: program hash, transcript, chains | 1,012, 403, 2,874 |
| Second transcript starts at block | 201 |
| Constraints, degree, lookup terms per row | 82, 8, 24 |

**Statement.** The aggregate has the VM ID 4, the constant key
`AGGREGATE_VKEY_V1 = "starkryoshka/rvm/aggregate/v1\0\0\0"` and a public
values hash. One registered chain therefore serves all batches. For a child with
program `P`, key `v`, VM ID `z` and hash `h`, let `V = step(P, v)`, which is its
complete chain key. With four lanes each and `p(a, b, c) = a + b·u + c·u²`,

```text
L  = [p(V0, V1, V2), p(V3, z, h0), p(h1, h2, h3)]
A' = C(p(A0, A1, A2), p(A3, 0x4147474c00000001, K), L[2j], L[2j + 1])
```

`K` is the number of leaves, `A` starts at zero and `C` is the Merkle leaf hash
of eight cubic cells. `aggregate_public_hash` computes `A` natively. The circuits
support `K = 2` and `K = 4`. They check that every packed word is in the base
field, including `A3` between two pairs, that `z < 2¹⁶` and that `z ≠ 4`. The [vectors](../core/l1-verifier/fixtures/aggregate_public.json)
cover mixed VM IDs, reversed order and noncanonical bytes.
[AggregatePublic](../contracts/contracts/src/AggregatePublic.sol) is the same
function in Solidity. It reads keys and hashes by their lanes modulo `p`, so two
encodings of one leaf give one hash. An application must not use the raw bytes
of a submitted hash to detect replays.

**Registration.** Governance appends the two programs of `Aggregate::programs`
under VM ID 4 once. The inner key to register is `AGGREGATE_VKEY_V1`. A chain
key derived from zero or from any other value is another statement, and no
aggregate verifies under it. The frozen registry and L1 verifier are unchanged.

**Proving.** The device proves an aggregate with the kernels of the generic
machine. The `Machine` enum in
[accelerator.rs](../core/rvm/src/accelerator.rs) tells the backend which of the
three machines it runs: the generic one, the aggregate of two or the aggregate
[of four](#four-children). Every later transcript start is one more row of an
uploaded selector column and one factor of the row program, which is traced from
the Rust AIR. The program cache includes the positions of all restarts in its key.
`cuda-prove --route aggregate` starts from the two pinned children, and
`--route aggregate4` from the four. `POST /aggregate` of the
[prover server](../prover/prover-cuda/README.md#aggregates) joins two or four
client proofs or normalized proofs.

The `aggregate` fixture joins the pinned leanVM and gkr-keccak first proofs.
See the [security analysis](security.md#flat-aggregation) for the bound
and its assumptions.

### Four children

`Aggregate4` verifies four children of the same shape on the same `2¹⁶` rows. It
has its own protocol tag and three restarts. The policies, the statement and the
layers above it are those of the aggregate of two. Its programs differ, so
`Aggregate4::programs` is a second chain under VM ID 4 with the same inner key
`AGGREGATE_VKEY_V1`. The keys and proofs of the aggregate of two are unchanged.

| Aggregate n22 of four | Value |
|---|---:|
| Occupied rows of 65,536 | 33,160 |
| Addressable cells of 32,768 | 25,056 |
| Permutations: program hash, transcript, chains | 2,000, 805, 5,748 |
| Later transcripts start at blocks | 201, 402, 603 |
| Constraints, degree, lookup terms per row | 82, 8, 24 |
| Shrink verifier rows of 16,384, before padding | 13,856 |

The positions of the restarts are part of the protocol description, which the
program of the shrink machine holds as a constant. `Aggregate4::SHRINK_PROGRAM`
binds them. `Aggregate4::KEY.program` does not, since it is the digest of wiring
and constants. The positions must be nonzero, strictly increasing and inside the
transcript. At each of them the constraints fix the capacity to
`[TRANSCRIPT_TAG, 0, 0, 0]`, as they do for the first transcript. The nine proofs
with more work need 285,212,672 expected grinding candidates, without the first
proofs.

**First proofs need more work.** Four children share the error budget of two, and
the work of most single chains is not enough. `MoreWork` in
[late.rs](../core/rvm/src/proof/late.rs) is the same relation with more work in
every query round. Tables, constraints, queries and the fixed commitment stay.

| First proof | Single chain | Below `Aggregate4` | m |
|---|---|---|---:|
| N25 | 16 bits each | `AGG4_N25`, 18 bits each | 8 |
| N26 | 16 bits each | `AGG4_N26`, 22 bits each | 10 |

| Client | 16 bits | `MoreWork` |
|---|---|---|
| leanVM, leanPCS Rate16 | admitted | admitted |
| ZisK | admitted | does not exist |
| leanPCS Rate4, SP1 v2 | refused | admitted |
| gkr-keccak, every rate and size | refused | admitted |

leanPCS is admitted for the wrapper alone. With the
[error of its client](security.md#four-children) no batch of four leanPCS leaves
has 129 bits.

**Leaf keys of four.** The aggregate enforces neither the policy of the bridges
nor the work of the first proofs. **The last program of a leaf chain does not show
that work.** It depends on the layout and the policy of the bridge, and more work
changes neither. A chain with 16 bits therefore also ends in
`AGG_SHRINK_PROGRAM` or `AGG_SHRINK_N26_PROGRAM`. The work is in the client key,
in the first program and in the bridge program, and only the complete leaf key
binds all of them.

Compute the programs of an accepted leaf with `leaf_programs4`. It takes the
relation and the client key, refuses first proofs that the table refuses, and
compiles the bridge under `AGG_BRIDGE_N22`. Accept a leaf only under the chain
key of these programs.
[StarkryoshkaAggregate4App](../contracts/src/StarkryoshkaAggregate4App.sol) keeps
this allowlist. On chain it can only check the last program, as
`StarkryoshkaAggregateApp` does. That is enough for the aggregate of two and
**not for this one, so whoever fills the list must approve every leaf
independently with `leaf_programs4`.** A leaf that needs no `MoreWork` can be on
both lists, but its place on the list for pairs does not show that. Each of the
two contracts reverts for a batch of the other size.

**Registered wiring.** `MoreWork` changes no table and no commitment. A prover
that registered the wiring of a client key for single chains or pairs proves
below `Aggregate4` with the same handle. The prover server does so and keeps one
copy in device memory. The keys of the two chains differ and are cached apart.

The `aggregate4` fixture joins the leaves leanVM, gkr-keccak, gkr-keccak and
leanVM. The leanVM leaf is the one of the aggregate of two. The gkr-keccak leaf
has a new first proof under `AGG4_N25` of the same pinned client. The host tests
compare the row and lookup programs of the device with the Rust AIR.

## BEEP and the L1 verifier

Both [commitments](../core/beep) use public random-domain logs 22
and 21, code widths 4,096 and 128, four cubic DEEP samples and 14 then
10 queries with replacement.

| Parameter | Core n19 | L1 verifier n17 |
|---|---:|---:|
| Commitment hash | Poseidon2 | Keccak-256 |
| Interleavings | 128, 32 | 32, 32 |
| Fold counts | 7, 5 | 5, 5 |
| Work bits | 24, 21 | 22, 21 |
| Degree-eight zerocheck rounds | 13 | 11 |
| Constraints | 69 | 200 |
| Openings | 84 | 90 |

The core exposes a 5,008-byte reduction. The L1 verifier authenticates the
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

The [packed field kernels](../core/field/src/packed.rs) use `wide`
only with the `prover` feature. Four lanes map to two NEON registers
on AArch64 or one AVX2 register on an x86-64 build targeting AVX2.
Other builds select scalar arithmetic at compile time. All workspace
crates forbid `unsafe` Rust, and `make verifier` builds an `unsafe`-free
CLI. Its dependency checks exclude SIMD and architecture-specific
crates from both the CLI and the no-default-features library graph.
The optional [prover ISA crate](../prover/prover-isa) is outside the
workspace and both verifier graphs. It confines `unsafe` to three uses
behind safe functions. AArch64 PMULL, paired SHA3 and x86-64 PCLMULQDQ
kernels run only after a CPU feature check, and scalar code handles
unsupported CPUs. Vector loads, stores and lane operations use only the
NEON or SSE2 baseline or run inside those kernels. The AArch64 Poseidon2
kernel needs only baseline NEON, and its Montgomery product is a short
inline `asm!` block on general registers without memory access.
The release profile uses fat LTO and one code generation unit.

Local measurements cover AArch64 NEON. The Ubuntu workflow requires
AVX2 and PCLMULQDQ and runs the field, transcript, leanVM witness and
prover ISA unit tests with both features enabled. A second job runs the
transcript, leanVM witness and prover ISA tests on an ARM64 runner.
In `wide` 1.8.0, `src/u64x4_backend.rs` implements unsigned AVX2
comparison by flipping bit 63 of both operands before signed
`_mm256_cmpgt_epi64`. Less-than swaps the operands and greater-or-equal
inverts the less-than mask. This source check covers the carry and
borrow comparisons used in packed reduction.

- leanVM and leanPCS leaves, tree nodes and grinding hash eight
  independent width-16 Poseidon2 states at once and compute only the
  four output lanes they need. On AArch64 the prover ISA crate
  interleaves the eight states. NEON holds each lane as two 32-bit limbs
  for the linear layers, and the integer unit computes the S-boxes with
  Montgomery products. Other targets run two batches of four.
- The remaining Poseidon2 callers process four states. On AArch64
  the linear layers stay packed. The S-box unpacks once, computes
  four seventh powers with lazy scalar products and repacks canonical
  outputs. Grinding in the STARK transcript uses the same kernel with the
  constant part of the first linear layer precomputed. AArch64 staggers
  two such batches. The minimum-nonce rule is the same for both widths.
- Full-width scalar products feed packed Goldilocks reduction.
  DIF butterflies and inverse DIT stages reuse the original twiddles.
- WHIR and BEEP interpolate four adjacent pairs at the same challenge.
  Zerocheck advances rows by adding adjacent cubic limbs in groups of
  four. Short tails use the scalar formulas.
- The prover's zerocheck evaluator tests both high limbs before using
  a base-field product. It uses one, three or nine base products for
  base/base, mixed or cubic/cubic operands. Rows keep the same cubic
  representation. Verifier and consistency checks still use `Native`.
- Round zero evaluates seven points because both Boolean endpoints
  vanish. Later rounds recover one endpoint from the current claim,
  with a direct branch for a zero weight. The prover gathers rows in
  blocks and reuses the first cached gather for folding. SP1 advances
  affine lookup terms by differences and interpolates instruction
  gates at their own degree. The terminal native evaluation checks
  the resulting claim.
- BEEP shares the two fixed public point arrays (48 MiB) across n19
  and n17 in a single process. The multipoint evaluator doubles inverse
  precision with size-2m transforms. The padded half of the recursive
  round-one tree reuses its identical zero subtrees.

## CPU measurements

These are matched workloads on the same shared M4 Pro, with one run
per build and workload. Tier 1 is `e57867d`, Tier 2 is `1fe6813`, and
Tier 3 is this release. The eight-worker processes used
`MallocLargeCache=0` under a 3.5 GiB guard. The harness excludes
compilation and lock waits. It records wall and CPU seconds and the
process high-water mark via `wait4`. The leanVM total sums three
processes and takes their maximum RSS. Its bridge and shrink run also
wrote the new proof files and checked them before replay.

Stages include verification. Setup is registration for SP1 and further
preparation after the guest opening for leanVM. The ZisK AIR is n22.
Both other AIRs used n26 in these historical runs. Other time includes unsegmented setup,
cross-checks, process startup and file handling. Values are rounded
independently to milliseconds.

| Workload | Build | Guest | Setup | AIR | Bridge | n20 | n19 | n17 | Other | Wall | CPU | Peak GiB |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| ZisK | `7a66352` | – | – | 5.222 | 7.563 | 22.435 | 25.975 | 7.701 | 1.012 | 69.907 | 401.161 | 0.612 |
| ZisK | Tier 1 | – | – | 3.149 | 6.424 | 19.928 | 23.321 | 6.151 | 0.961 | 59.934 | 355.152 | 0.651 |
| ZisK | Tier 2 | – | – | 3.649 | 7.566 | 23.881 | 25.629 | 5.974 | 0.977 | 67.677 | 357.046 | 0.651 |
| ZisK | Tier 3 | – | – | 2.532 | 4.797 | 12.445 | 21.504 | 5.192 | 0.724 | 47.195 | 306.398 | 0.649 |
| SP1 v2 strict | `7a66352` | – | 8.826 | 105.484 | 7.097 | 25.578 | 26.255 | 7.318 | 0.524 | 181.081 | 1026.663 | 2.608 |
| SP1 v2 strict | Tier 1 | – | 7.709 | 67.993 | 6.707 | 23.834 | 23.049 | 6.075 | 0.480 | 135.846 | 789.553 | 2.756 |
| SP1 v2 strict | Tier 2 | – | 8.283 | 78.755 | 7.138 | 29.979 | 29.299 | 8.073 | 0.556 | 162.083 | 796.116 | 2.755 |
| SP1 v2 strict | Tier 3 | – | 4.625 | 56.139 | 5.014 | 12.877 | 21.005 | 4.981 | 0.457 | 105.098 | 648.445 | 2.752 |
| SP1 v2 shared-fixed | `7a66352` | – | 9.192 | 109.323 | 7.865 | 25.610 | 23.808 | 6.442 | 0.355 | 182.595 | 985.678 | 2.616 |
| SP1 v2 shared-fixed | Tier 1 | – | 7.407 | 58.707 | 6.490 | 23.968 | 23.282 | 6.034 | 0.336 | 126.223 | 738.942 | 2.741 |
| SP1 v2 shared-fixed | Tier 2 | – | 9.385 | 71.160 | 7.469 | 27.297 | 27.538 | 6.775 | 0.394 | 150.018 | 764.867 | 2.757 |
| SP1 v2 shared-fixed | Tier 3 | – | 4.299 | 49.297 | 5.319 | 14.310 | 23.329 | 5.879 | 0.324 | 102.757 | 617.989 | 2.766 |
| leanVM | `7a66352` | 43.645 | 8.100 | 89.281 | 6.255 | 25.442 | 22.651 | 5.971 | 0.490 | 201.837 | 1055.234 | 2.672 |
| leanVM | Tier 1 | 5.885 | 7.896 | 65.687 | 6.611 | 28.515 | 24.159 | 6.189 | 0.513 | 145.454 | 820.348 | 2.798 |
| leanVM | Tier 2 | 7.134 | 9.941 | 64.821 | 5.627 | 24.356 | 21.076 | 4.822 | 0.483 | 138.259 | 849.483 | 2.818 |
| leanVM | Tier 3 | 5.999 | 5.739 | 60.174 | 5.468 | 13.805 | 24.638 | 5.918 | 0.322 | 122.062 | 671.388 | 2.779 |

SP1 strict recomputes the fixed commitment. Shared-fixed checks and
reuses the registration handle. Both modes emitted identical files
within each build. On this shared host, competing work affected elapsed
time, particularly in Tier 2. The data do not isolate a whole-prover
speedup from CPU instructions or LTO. The new transcript changes nonce
counts, so the Tier 3 timing also reflects a different amount of work.

### Accepted fixture nonces

The baseline, Tier 1 and Tier 2 proofs are byte-identical. Values below
are the encoded nonces in round order. Searches begin at zero. Batching
and concurrent searches can evaluate extra candidates. The
[manifest](../tarn/l1-verifier/MANIFEST.json) also records the AIR,
bridge and guest opening nonces.

| Route | Build | n20 | n19 | n17 |
|---|---|---|---|---|
| ZisK | Through Tier 2 | 3927043, 5474010, 876584 | 16258786, 490363 | 4072808, 430109 |
| ZisK | Tier 3 | 2181813, 309988, 3553 | 7445449, 162839 | 999350, 2043215 |
| SP1 v2 | Through Tier 2 | 33611108, 2809458, 296758 | 8426300, 2408702 | 948054, 603672 |
| SP1 v2 | Tier 3 | 632252, 63342, 73706 | 522465, 8168608 | 7838506, 1437769 |
| leanVM | Through Tier 2 | 46961697, 13617459, 698842 | 27072833, 162490 | 1748125, 1202237 |
| leanVM | Tier 3 | 1649450, 297112, 29388 | 17614576, 1112915 | 2295573, 2312804 |
| Production | Through Tier 2 | 8081208, 2045089, 1151872 | 12134676, 3869134 | 508646, 1561535 |
| Production | Tier 3 | 112581, 323677, 47916 | 8708143, 1967991 | 436170, 1766729 |
| Counter | Through Tier 2 | – | 4051379, 2429196 | 4076096, 2126982 |
| Counter | Tier 3 | – | 24172274, 1214329 | 3787095, 264049 |

Counter retains only the terminal proof. Its n20 value is omitted.

### Kernel measurements

Seven-trial medians on the M4 Pro, in nanoseconds per operation. Each
row compares candidates within a single microbenchmark. The scalar
baselines differ across harnesses.

| Operation | Reference | Candidate | Decision |
|---|---:|---:|---|
| K1 Poseidon2 stagger | 624.801 | 616.398 | Use for AArch64 grinding |
| K1 grinding confirmation | 611.724 | 603.172 | Keep |
| Lazy Poseidon2 linear layers | 624.801 | 758.490 | Drop |
| K2 hybrid DIF butterfly | 0.785 | 0.626 | Keep |
| Scalar Keccak rotation change | 127.294 | 127.924 | Drop |
| Paired ARM SHA3 Keccak | 160.362 | 79.040 | Keep |
| PMULL cubic binary-field product | 35.145 | 11.380 | Keep |
| NEON Poseidon2 lane routing | 781.902 | 875.471 | Drop |

Fat LTO with one code generation unit fit the memory guard. The guarded
Tier 3 release example build peaked at 1.55 GiB sampled tree RSS.

## On-chain execution

[Dispatch](../tarn/l1-verifier/contracts/Dispatch.sol) forwards the
original ABI call to StageBVmless. The reduction checks framing, replays
the transcript and evaluates the fixed and outer AIRs. It returns exactly
74 words. Dispatch appends only those words to the original call and
forwards the result to VmlessOpening. The opening checks the functional,
queries and terminal relation, then returns the expected domain marker.
Dispatch requires the exact return lengths and marker before returning one.

The registry pins Dispatch and the four Tarn runtimes. Use the registry
for verification. Neither Tarn entry point independently authenticates
the full statement and proof.
