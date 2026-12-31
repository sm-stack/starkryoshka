# NVIDIA prover and microbenchmarks

This standalone Cargo package is excluded from the Rust workspace. The
prover registers safe, prover-only interfaces in transcript, WHIR, BEEP, RVM and the leanVM witness generator.
The verifier graph has no driver dependency. `make cuda-check` needs no
toolkit or GPU. Lookup parity tests use the host C++17 compiler. The default CPU mock test compares fresh proofs before and
after registration and checks scalar rejection of bad work nonces. CPU tests
also interpret the packed AIR programs for each production shape, compare
weighted samples to native Rust, and check guest roots, siblings and nonce
replay. The ignored device test below repeats those comparisons against CUDA.

## End-to-end proving on Linux

Use CUDA 12.8 or newer, a matching NVIDIA driver, nvidia-smi, Rust stable
and a single visible GPU. Build and run from the repository root. For a
5090, run the device parity test before the full chains. It includes the
real SP1 n26, leanVM n25, both leanPCS membership profiles and GKR-Keccak n25. It needs
several GiB of host RAM. For leanVM, leanPCS and GKR-Keccak it compares both GPU
lookup roots against commitments to the CPU tables, then samples rows
using only the resident lookup handles.

```sh
make cuda-kernels CUDA_ARCHS=120
cargo test --locked --release --manifest-path prover/prover-cuda/Cargo.toml \
  --features cuda --lib cuda_resident_openings -- --ignored
make cuda-prove CUDA_ARCHS=120 CUDA_ROUTE=all >prove.json 2>prove.log
```

Choose `zisk`, `sp1`, `leanvm`, `leanpcs`, `gkr-keccak`, `aggregate`,
`aggregate4` or `all`. To reuse the built binary and CUBIN without compiling
again, run `prover/prover-cuda/target/release/cuda-prove --route leanpcs --warm`.
Use `--warm` to repeat each route in the same process, reusing its public
bridge and shrink keys, fixed-wiring commitment, compiled plans, buffers
and leanVM guest. The warm pass rebuilds the fixed table on the host and
fails unless it equals the registered one. Proofs and their witness
commitments are regenerated for both passes. Use
`--verify-intermediate` for the extra native late, bridge and n20 checks.
The program loads the CUBIN from this crate's target directory.
It prints stage wall times to stderr and one JSON summary to stdout. An
error or byte mismatch exits unsuccessfully. A mismatch writes the produced
bytes to a new owner-only file under `/tmp/cuda-prove-<pid>-<stage>.bin`.
Times include verification and host work. Public spectra initialization
is shown separately. Proofs
are generated in memory and compared to embedded fixtures. Every stage
consumes the freshly generated predecessor. leanVM also regenerates the
guest opening and key. Its n19 core has no checked-in reference, so the
cold pass checks it by `CheckedCore` and labels it `verified`. Later passes
must reproduce the cold bytes. The five final proofs
must match the pinned bytes and pass the same `vmless::verify` used by
the standalone verifier under the registered public inputs.

Use `cuda-prove --route gkr-keccak --warm` for the depth-32 Keccak-256 chain.
Each membership benchmark starts from its checked-in masked Rate16 client.
It replays membership verification, recomputes the registered key, and
compares all five fresh proofs including n19. Each pass fails on a nonzero
`declined` count, a missing row session, or a mismatch in `metrics.lookups`.
The expected sequences are `first`, `second` at n25 and `aux` at both the
bridge and n20. The CPU mock uses samples of all four real tables on a
smaller domain, with the original 8× or 4× blowup. The host C++ simulator
checks every active lookup row. The Rate4 test proves a separate client
with fresh masks and uses the full n26 table dimensions.

Use `cuda-prove --route aggregate --warm` for the flat aggregate of two
children. It starts from the pinned `aggregate_leanvm.n20` and
`aggregate_gkr_keccak.n20`. Its stage `children` is their verification on the
host, which `POST /aggregate` reports as `client`. It then proves `aggregate
n22`, `n20`, `n19` and `n17` and compares all four with their fixtures. Its total is `four_stage_ms`. The checks of `declined`, row sessions
and lookups above apply to it as well. The warm pass reuses only the compiled
row programs, since every key of an aggregate is a constant.

`--route aggregate4` is the same for four children, with the same stage names. They
are `aggregate_leanvm.n20`, `aggregate4_gkr_keccak.n20` twice and
`aggregate_leanvm.n20` again. The references are the `aggregate4` fixtures.

### Concurrent wraps

Use `cuda-prove --route leanpcs --concurrent 2` to measure throughput. After
the cold and warm serial passes, it starts N complete warm wraps at once (at
most 8). Each wrap has its own lane: two CUDA streams, a BEEP arena and row
scratch, or 768 MiB in total. Lanes share spectra, fixed commitments,
twiddles, compiled plans, kernels and the buffer pool. Every stage of every
wrap must match the same bytes as a serial wrap. The lookups, row sessions
and declined operations of the N wraps must add up to N times those of the
serial warm pass.

A stage waits for its peak device memory before it starts. The estimates
are constants in `stages.rs` and `cuda_prove.rs`, and the budget is the memory available
after the serial passes less 1 GiB. Two n25 or n26 first proofs may not fit
together in 32 GB. The second then waits while bridge, shrink and host work
of other wraps continues. All wraps share the prover's Rayon pool of at most
eight workers, so throughput can be limited by the host.

The JSON gains a `concurrent` list with `proofs_per_sec`, `speedup` over the
serial warm wrap, sorted `latency_ms`, mean stage times and
`peak_vram_bytes`. Stage times and latency include waits for memory. Both
sides of `speedup` include preparation. Without the flag the output is
unchanged.

### Timings and device memory

The JSON labels each pass. Five-stage totals exclude registration, guest
and key preparation. Each stage reports disjoint `metrics.host_ms` spans
and their share of wall time in `attributed_pct`. The leanVM guest stage
splits cache preparation (`guest_setup`), proving the two bytecode claims
(`guest_opening`) and the remaining recorded execution (`generate`).
Nested `whir_detail_ms` spans measure lazy column sums, finish (including
the first folded commit), subsequent commits, OOD evaluation, combine,
sumcheck rounds, grinding and openings. Nested `beep_detail_ms` spans split
n19 into commitments, DEEP rows, sumchecks, grinding and openings.
Launches are asynchronous, so later spans can include earlier GPU work.
These spans and `row_sessions` are already included in host wall times.
Each completed row session reports GPU event time, wall time through tail
readback, plan reuse, live slots and total instructions across distinct
masks. `declined` counts row fallbacks before sampling and WHIR fallbacks
from `fold_pair` or `Pair::commit`. `peak_vram_bytes` is a
device-wide high-water sample at tree completion and row allocation. It
excludes freed blocks kept by the driver pool, which nvidia-smi counts. Use
external sampling to capture transients. Route totals include the maximum
slot and instruction counts over individual sessions.

One context owns two streams, a 256 MiB BEEP scratch arena and the public
D0 and D1 spectra (704 and 192 MiB). The host builds these spectra once
and uploads them in batches. The four encodings reuse those allocations.
Uploads of 1 MiB or more go through a ring of four pinned 8 MiB buffers.
The host fills one in parallel while earlier ones are in flight, and waits
for the event of a buffer's last copy before writing to it again. An
exact-size device pool holds up to 4 GiB of idle buffers and releases them
under memory pressure. Leases return after the last owner drops them. The
driver's own pool keeps freed blocks mapped instead of returning them to the
OS at every synchronize. A failed allocation trims both pools and retries
for as long as a trim finds leases to release.
Within that limit, the bridge retains two 512 MiB code buffers and two
quaternary node buffers. A 512 MiB n26 input uses a separate lease class.
`metrics.bridge_pool` counts hits and misses for these four leases and
reports allocation wall time. Compare warm runs after n26 with ZisK to
check whether the policy removes the observed commit delay.
MPE writes alternating buffers while the second stream hashes the preceding
tile. Authentication levels remain on the device. The host recomputes only
the handful of requested BEEP payloads.

WHIR stores one bit-reversed DIF output plane per limb and retains the
complete quaternary tree. The host gathers only queried rows and missing
siblings, then uses the verifier's coset fold on those rows. Shared fixed
commitments retain the same device handles. Zero witnesses need one digest
per level. A cache retains twiddles and shift powers by coefficient and
domain exponents and separates the 64-coset fast path. Elsewhere, scaling
includes the first one to four binary stages, so that every later global
pass is radix 16 and the last ten stages run in one shared-memory tile. For
base commitments including (22,26), the final tile writes the codeword and
hashes the leaf in the same kernel. `tests/ntt.cpp` runs the scaling and
radix-16 kernels on the host with 32 threads per warp and compares every
output word to the Rust codeword. It replaces the tile by plain radix-2
stages.

Tensor openings contract resident base columns against the host tensor
weights. The device returns an inner product for the initial claim check
and two messages per coin per term. After the first block the host packs
the short folded row factors with the column factors. CUDA forms both
dense vectors, commits the polynomial and evaluates it at the OOD point.
The geometric progressions for OOD and STIR split exponents at 1024,
keeping storage proportional to the sum of the two factor lengths. The
host updates the transcript and claim in draw order, including repeated
queries. The dense pair stays on the device until at most 4096 entries
remain. Private rank checks run on the CPU.

The binary first and second tables, SP1 second table and generic auxiliary
table go directly from lookup kernels to base commitments. leanVM scans
432,978 active rows at a column stride of 2^19. The pinned leanPCS Rate16
client uses 358,790 active rows at the same stride. The depth-zero Rate4
test uses 469,592 active rows at a stride of 2^20, the same stride as SP1.
The bridge and shrink auxiliary kernels use strides of 2^16 and 2^14.
Each table starts with the empty prefix. The host supplies binary segment bounds
and node indices from the fixed wiring. Each completed node advances the
power of rho. Device error flags cover poles, invalid indices and nonzero
dedicated terminal sums. The generic auxiliary sum closes against public
terms in the AIR. The release tests stream CPU fixture columns through
`tests/lookup.cpp`, which runs the CUDA row bodies with a serial prefix
in place of warp shuffles. The parallel scan still needs a device check.

### Phase 2A host reference

One cold ZisK run on Apple silicon using the row interpreter on CPU and
native CPU commitments gave the following nested wall times in ms. These
are CPU-only measurements. Device waits, the device folded commit and
the remaining host cost on a 5090 machine require a separate run with
`cuda-prove --route all --warm`.

| Stage | Lazy | Finish | Extension commits | OOD | Combine |
|---|---:|---:|---:|---:|---:|
| ZisK n22 | 61.922 | 60.969 | 3,035.369 | 5.353 | 774.798 |
| Bridge n22 | 28.767 | 28.380 | 5,082.359 | 2.674 | 178.945 |
| n20 | 7.320 | 7.519 | 19,196.302 | 0.634 | 24.252 |

## Wrap server

`prover-server` wraps indexed proofs of any `Blueprint` over HTTP. Each wrap
verifies the submitted proof, proves n25 or n26, bridge n22, n20, n19 and n17 afresh
and checks the result with `vmless::verify` before it replies.

```sh
make cuda-server CUDA_ARCHS=120 CUDA_SERVER_ARGS='--lanes 2'
```

Without `--features cuda` the same binary proves on the CPU, for development.
That is much slower and needs several GiB of RAM per wrap.

| Flag | Default | Meaning |
|---|---|---|
| `--bind` | `127.0.0.1:8080` | Listen address |
| `--lanes` | 2, or 1 on CPU | Wraps proved at once, at most 8 |
| `--max-cached-vks` | 32, or 4 on CPU | Verifying keys kept ready, see below |
| `--max-body-bytes` | 16777216 | Largest request body |
| `--max-inflight` | 2 × lanes | Wraps running or waiting for a lane, at most 256 |

There is no authentication or TLS. Keep the server on loopback or behind a
proxy that adds both.

`POST /wrap` takes the bytes of `BlueprintVk::to_bytes` and
`SuccinctProof::to_bytes` from `starkryoshka-sdk`:

```json
{"profile": "rate16", "hash": "keccak256", "vk_hex": "0x...", "public": [10, 1], "proof_hex": "0x...", "schedule": "auto"}
```

`profile` is `rate16` (`Poseidon2Goldilocks`) or `rate4` (`Poseidon2Rate4`).
`hash` selects the public values hash, `keccak256` for contracts or
`poseidon2`. Public words are JSON integers up to 2^64 - 1, so clients must
not round them to doubles. The optional `schedule` sets the size of the first
proof, `n25` for up to 524,288 rows or `n26` for up to 1,048,576. The default
`auto` picks the smaller one that fits. Rows depend only on the verifying key
and `hash`, so every proof of a circuit gets the same size. The two sizes are
separate programs with their own `inner_vkey` and `program_vkey`. The reply
holds `zkvm_id`, `program_vkey`, `inner_vkey`, `chain`, `public_values_hash`,
`proof_hex`, the chosen `schedule`, `stage_ms` (the first proof is `n25` or
`n26`), `total_ms` and `cached_fixed`. The server wraps any program, so a reply
says nothing about which circuit was proved. Contracts must accept only
registered keys.

### Aggregates

`POST /aggregate` joins two or four statements in one L1 proof. Each child has
one tag. `wrap` holds a body of `POST /wrap`, and `normalized` a proof under
`AGG_SHRINK_N20` that was made elsewhere. Both kinds can be mixed:

```json
{"children": [
  {"wrap": {"profile": "rate16", "hash": "keccak256", "vk_hex": "0x...", "public": [10, 1], "proof_hex": "0x..."}},
  {"normalized": {"zkvm_id": 3, "program": "0x...", "program_vkey": "0x...", "public_values_hash": "0x...", "proof_hex": "0x..."}}
]}
```

`program` is the last program of the child's chain and `program_vkey` the key in
its statement, which covers the programs before it. The server verifies all
children before it proves anything. It takes client proofs through the first
proof, a bridge under `AGG_BRIDGE_N22` and n20 under `AGG_SHRINK_N20`, one after
the other. It then proves the aggregate n22, n20, n19 and n17 on the same lane
and checks the result.

A client proof ends in `AGG_SHRINK_PROGRAM` if its first proof is n25 and in
`AGG_SHRINK_N26_PROGRAM` if it is n26. The Solidity allowlist knows both, for VM
ID 3 only. A normalized child can come from any chain that ends in n20 under
`AGG_SHRINK_N20`, ZisK and SP1 included. The server accepts these as well, but
a consumer has to add the shrink program of their bridges first. See
[leaf keys](../../docs/architecture.md#flat-aggregation).

A batch of four is another program with its own `chain`, and its
[first proofs need more work](../../docs/architecture.md#four-children). The
server proves every `wrap` child of such a batch with that work, 18 bits per round
at n25 and 22 at n26. The leaf therefore has another `inner_vkey` and `chain_vkey`
than in a batch of two, equal to those of `leaf_programs4`. **The server cannot
check the work of a `normalized` child.** leanVM, ZisK and, for the wrapper alone,
leanPCS Rate16 have enough at 16 bits, so one child serves batches of both sizes.
gkr-keccak, SP1 and leanPCS Rate4 do not. With 16 bits they still give a valid
proof here, but `leaf_programs4` refuses their leaf. Consumers have to approve
every leaf key for batches of four independently with `leaf_programs4`.

The reply holds the L1 statement (`zkvm_id` 4, `program_vkey` and
`aggregate_public_hash`), `inner_vkey` and `chain` of the aggregate, `proof_hex`,
`leaves`, `stage_ms` and `total_ms`. A leaf has the three values that
`aggregate_public_hash` commits to (`zkvm_id`, `chain_vkey` and
`public_values_hash`), `program` and its own `stage_ms`. A leaf from a client
proof also has `inner_vkey`, `chain`, `schedule` and `cached_fixed`.

| `stage_ms` of the reply | Time spent on |
|---|---|
| `queue` | Decoding the request and waiting for a lane |
| `client` | Native verification of all submitted proofs, `wrap` or `normalized` |
| `children` | Proving the `wrap` children up to n20, one after the other. About zero without any |
| `n22`, `n20`, `n19`, `n17` | The proofs of the aggregate itself |

`stage_ms` of a leaf splits up the same time for one child and does not add to
it. Its `client` is the share in `client`. For a `wrap` child, `prep`, `n25` or
`n26`, `n22` and `n20` are the share in `children`.

The server does not decide which programs are acceptable. A consumer checks
every `chain_vkey` against its own allowlist, see
[Aggregates](../../contracts/README.md#aggregates). The `chain_vkey` of a leaf
differs from the `program_vkey` of `/wrap` for the same proof, and only the
former belongs on that list.

A request occupies one lane and one of the `--max-inflight` slots, whatever its
children are. Client proofs share cached keys with `/wrap`, and each stage waits
for device memory in the same queue. The fixed wiring of a key is registered once
for all three uses. Its bridge and shrink keys for batches of four are built on
the first such batch. Unlike `/wrap`, this endpoint refuses
unknown and repeated fields at every level. Its parser stops at the first of
them, and where a fifth child begins. Any number of children but two or four, an
unknown tag or `zkvm_id` 4 gives status 400, and a child that does not verify
gives 422 with its index. Raise `--max-body-bytes` if the client proofs of a
batch exceed 16 MiB of JSON.

### Status and errors

`GET /health` replies with `status`, `degraded`, `cuda`, `lanes`,
`cached_vks`, `max_cached_vks`, `inflight` and `completed`. It answers while
wraps run. After a panic in the prover it replies 503 with status `degraded`
until the process restarts. Wraps are still attempted.

Errors are `{"error": "..."}` with status 400 (malformed HTTP, JSON or hex),
404, 405, 408 (no complete head within 5 s or body within another 30 s), 413,
422 (rejected key, public words or proof, too many rows for the schedule, or
an n26 wrap on a device that is too small), 500 (prover failure) or 503 (all
wrap slots busy, with `Retry-After`). A busy server replies before it reads
the body.

The first wrap of a key commits its fixed wiring and builds the bridge and
shrink keys. Later wraps reuse them and report `cached_fixed: true`. Their
compiler only emits the witness columns and a fingerprint of the wiring it
would have written. If the fingerprint differs from the registered one, the
wrap rebuilds the wiring and fails unless it equals the registered table. The
two public hashes, two rates and two sizes are separate programs.

A cached n25 key holds about 3 GiB of device memory, and one n25 proof needs
another 13 GiB. At n26 these are 4 and 20 GiB, so n26 needs a card with 32 GB.
While an n26 wrap runs, idle keys are evicted until its proof fits. The server
therefore lowers `--max-cached-vks` to what fits at startup, four on an RTX
5090 with two lanes, and reports the result in `/health`. Beyond that it
evicts the least recently used key that no wrap is using. If all are in use, a
wrap with a new key waits. Later wraps queue behind it, even those with a
cached key, while the admitted ones finish. Cached keys and running stages
share one memory budget, so more cached keys leave less room for concurrent
stages. A small stage may start before a larger one that waits for memory, but
at most eight do so before the larger one gets its turn.

## Row zerocheck and guest opening

The generic bridge and shrink, fixed n19, ZisK n22, SP1 n26, leanVM
n25, leanPCS n25/n26 and outer n17 use the same row session. The outer
layout includes offset-one and offset-three lanes with zero padding. Its host reconstructs
one endpoint from the incoming claim, including the zero-rho case.
The backend traces each Rust evaluator over symbolic inputs, folds
constants and eliminates dead operations. A block covers 256 consecutive
pairs. It can omit a selector only if the entire
original support is zero. Masks merge by OR after each fold.

SP1 evaluates the full polynomial at each requested point. This includes
all 125 poles, even for zero multiplicities. The CPU shortcut using
forward differences is unnecessary. leanVM uses the same batching,
integer lift and local chips as the native evaluator. The host owns the
skip mask, interpolation, transcript and terminal check. The last device
fold returns 256 rows in row-major order for the remaining eight rounds.

The engine retains up to eight plans with their device instructions and
block descriptors. A hit requires the same layout or dedicated shape and
all original masks. For an aggregate it also requires the same starts of all
later transcripts, which the row program contains as constants. All programs bind fresh challenges and public
inputs on each call, including the derived powers and batching weights of
fixed n19. Tables stay private to the proof. The compiler tries dependency
orders based on operand pressure, locality and original trace order. It
keeps the shortest bounded schedule, reloading distant values as needed.
Last-use allocation recycles temporaries and the interpreter forwards the
last two results in registers.

### Row memory budget

One 512 MiB arena covers all live interpreter temporaries. Launch waves
split the flattened sample-by-block grid. Only scratch addresses restart
at each wave. Each block uses `256 * slots * 24` bytes, shared by no other
block in that wave. SP1, ZisK, fixed and outer programs use a 48-slot
limit. Binary and generic programs have up to 80 slots. The compiler marks
base-valued operands in each instruction for round zero. Only those
temporaries use single-limb loads and stores. Transcript parameters and
the accumulated relation retain their extension limbs. Later rounds
ignore the marks. A plan exceeding the slot limit or 16 MiB of instructions
and constants declines before sampling. A missing row backend after a
device-only commitment aborts the proof because no host coefficients exist.

The CPU simulator counted instructions across distinct selector masks,
including masks formed by later folds. The bridge plans use blank
recursive circuits. Phase 2A used the older leanVM n26 schedule,
so the n25 rows have no Phase 2A baseline. The aggregate row uses the
trace of the pinned aggregate. Performance still needs hardware
measurement.

| Machine | Phase 2A instructions | Slots | Phase 2B instructions |
|---|---:|---:|---:|
| SP1 n26 | 58,834 | 48 | 58,834 |
| leanVM n25 | — | 80 | 63,248 |
| leanPCS Rate16 n25, depth 0 | — | 80 | 44,006 |
| leanPCS Rate4 n26, depth 0 | — | 80 | 49,431 |
| ZisK n22 | 25,576 | 48 | 25,576 |
| ZisK bridge n22 | 69,324 | 80 | 45,980 |
| SP1 bridge n22 | 68,833 | 80 | 45,492 |
| leanVM bridge n22 | — | 80 | 37,927 |
| leanPCS Rate16 bridge n22 | — | 80 | 37,927 |
| leanPCS Rate4 bridge n22 | — | 80 | 40,241 |
| Aggregate n22 | — | 80 | 42,641 |
| n20 | 52,161 | 80 | 34,873 |
| n19 | 51,415 | 48 | 51,415 |
| n17 | 23,923 | 48 | 23,923 |

A full wave fits 1,820 blocks with 48 slots or 1,092 blocks with
80 slots. Both use 536,739,840 bytes.

leanVM, leanPCS and GKR-Keccak Rate16 use the generic coset kernel for all four WHIR
rounds, with blowups of 8, 32, 128 and 512. Their 2^19 rows halve the base table
upload and first fold allocation relative to SP1 and leanPCS Rate4. All start
with the same 2^28-point commitment domain.

Passes that write the whole codeword before the final tile, including
scaling. A radix-2 or radix-16 pass also reads all of it.

| Coefficient exponent | Radix-2 tail | Fused scaling |
|---|---:|---:|
| 25 | 7 | 4 |
| 21 | 6 | 3 |
| 17 | 5 | 2 |
| 13 | 4 | 1 |
| 22 | 4 | 3 |
| 18 | 3 | 2 |
| 14 | 2 | 1 |
| 20 | 3 | 3 |
| 16 | 2 | 2 |
| 12 | 1 | 1 |

Four base WHIR codewords and their trees use about 10.67 GiB for each
of these routes. The BEEP spectra and arena use 1.125 GiB. Round zero reads the
base coefficients directly from the four WHIR commitments. For generic
machines only the selector columns are uploaded separately. Shifted lanes
read offset one with zero past the last row. The first fold writes 336
extension lanes at half height. Further folds alternate between two buffers
so the original commitments stay immutable.

| Route | Base coefficients | First fold | Second fold | Equality weights | Estimated subtotal |
|---|---:|---:|---:|---:|---:|
| leanVM, leanPCS and GKR-Keccak Rate16 n25 | 1 GiB | 1.96875 GiB | 0.984375 GiB | 6 MiB | 16.25 GiB |
| SP1 and leanPCS Rate4 n26 | 2 GiB | 3.9375 GiB | 1.96875 GiB | 12 MiB | 20.21 GiB |

The estimates include 512 MiB of interpreter scratch, allocated when the
prover starts. They exclude the
leanVM guest cache, idle buffers, twiddles, programs, smaller reductions,
driver and allocator overhead.

Run the production row comparison without CUDA on a CPU host with

```sh
cargo test --release --manifest-path prover/prover-cuda/Cargo.toml --lib n25_n26_ -- --nocapture
```

The default test suite also exercises the registered fixed n19 hook and
checks its complete prefix against unaccelerated Rust.

### Guest opening

The host validates bytecode, derives the Keccak IV and serializes rows.
CUDA replicates the unencoded message, runs the descending binary FFT
and hashes the resulting codeword. Bits eight and above use a shared
8 × 256 table of byte products. Lower bits use up to four fused layers with 16 × 16
nibble tables. Both paths preserve all 64 bits of each binary limb. A guest owns its validated IV, words,
level-zero codeword (1 GiB), Merkle nodes (128 MiB) and root. CUDA packs
the binary words for the 48- and 64-word leaves and gathers only requested
rows and siblings. Challenge-dependent trees are rebuilt on each pass.
Run the CPU fixture check separately with
`cargo test --release --manifest-path prover/prover-cuda/Cargo.toml --lib cached_guest_opening -- --ignored --nocapture`.

Stage A and Keccak grinders search increasing windows of 2^18 through
2^22 candidates depending on difficulty. The 24-bit search uses 2^22.
Guest grinding retains 2^18. The host replays the winner.

## Microbenchmarks on Linux

Use a matching NVIDIA driver and CUDA 12.8 or newer development image
with nvcc, nvidia-smi, a supported host compiler and glibc, Rust stable,
and enough host RAM for a 2 GiB pinned allocation. The harness selects
CUDA ordinal 0. Use a single visible GPU and an otherwise idle host.

```sh
make cuda-check
make cuda-kernels CUDA_ARCHS=120
make cuda-bench CUDA_ARCHS=120 >run.jsonl 2>run.log
```

Use 89 for a 4090, 90 for an H100. By default all three CUBINs are
compiled. `NVCC` can select another compiler on PATH. Driver symbols
load dynamically. The build uses the CUDA 12.8 driver ABI on 12.8 and
13.x. Review the ptxas register and spill reports in the log for the
exact compiler and architecture used.

The benchmark aborts at the first failed check or driver error. Human
output goes to stderr and JSON Lines to stdout. A successful run ends with
the n26 row prototype summary. Record the git revision, GPU UUID, clocks,
power limit and driver/toolkit versions with each run. For additional checking
run the resulting release binary under Compute Sanitizer memcheck,
racecheck and synccheck separately from performance runs.

## What the numbers include

* Timings average warm launches. GPU time uses
  CUDA events. Wall time includes submission and synchronization. Link
  timings include the specified copies. Empty launch latency includes
  synchronization and a 32-byte readback. Link metadata covers the devices
  listed by nvidia-smi.
* The arithmetic tests check edge cases and 2^19 independent chains of
  512 products per timed launch. Hash tests check every lane or digest.
  PoW counts every candidate in each ascending
  262,144-nonce window, including the final partial search past the winner.
  Both winners are checked against the CPU minimum.
* The small WHIR test checks all 2^20 evaluations and the Rust commitment.
  The n26 microbenchmark zero-extends the n25 leanVM fixed polynomial
  on the same domain to exercise the 64-column fast path. It checks
  coefficient zero, and compares all 32 root bytes to `leanvm.key`. Timing
  starts with coefficients, twiddles and shift powers already resident.
  The standalone LDE materializes the codeword. The commitment fuses the
  final 1024-point tiles with leaf hashing. Both paths must match the root.
  Medium tree levels launch one warp per CTA. The last three levels
  share one warp. All parent levels occupy disjoint regions of one arena.
* Bench 5 evaluates pretransformed rows against prebuilt public spectra.
  Each variant checks all polynomials and points in block zero against the
  production encoder, then the last polynomial of the final block against
  independent Horner evaluation. D1 tree and Horner share the same layout.
  D0 uses 32 KiB of shared memory per polynomial. D1 assigns one warp per
  polynomial and four warps per CTA. Both use read-only spectrum loads
  with PTX limb multiplication. Leaf hashing pairs lanes for aligned
  128-bit loads, then exchanges the two off-diagonal words by shuffle.
* Bench 5b checks every leaf digest and root for all three variants against full
  CPU encodings of the benchmark polynomials. Allow time for this untimed
  reference pass. D0 hashes 128 lanes in 11 permutations and D1 hashes 96
  in eight. D1 pads the upper half with zero digests. The GPU computes all
  parents, including the padded subtrees. The serial measurements time
  each hash interval with CUDA events, including the parents in the last
  interval. There is no separate wall time for these intervals.
* D0 runs 32 tiles of 32 point blocks each. The two-stream variant alternates
  between two 128 MiB buffers. Per-buffer events order evaluation, hashing
  and reuse. The default stream joins the hash stream before building the
  tree. Full digest and root checks gate both variants. The n19
  `sum_gpu_ms` includes pipelined D0 and serial D1. CPU preprocessing,
  uploads, transcript, sumcheck, grinding and openings are excluded.
* The 16 and 20 GiB probes run separately after the polynomial buffers are
  dropped. They write and read back a pattern on device over every word.
  A successful allocation alone does not pass the probe.

## Bench 7 row prototype

The bridge benchmark folds 150 extension columns over 2^16 rows for all
16 rounds. The n26 benchmark folds 336 columns over 2^20 rows for rounds
0 through 4. Both use deterministic dense synthetic openings and fixed
extension challenges. Inputs are column-major. All folds are checked
against Rust in bounded chunks.

The timed kernels compute the degree-eight part shared by the RVM third
permutation row and leanVM. They restrict F6, F7, OUT and their selector
(49 columns) to each of the nine points, evaluate 32 Poseidon2 residuals,
batch with powers of alpha and sum against the RVM equality table. The CPU
oracle advances by successive differences and uses `gadgets::full`. The host
precomputes transposed external-layer weights for the GPU. After two
stages of reduction, each round produces nine extension elements.

The sum covers sampling, reduction and full-width folding on resident
tables. It excludes other AIR terms, witness gathering, equality-table
setup, endpoint recovery, interpolation and the transcript. It does not
estimate a complete SP1 or leanVM proof. The CPU parity pass and readbacks
are outside the event intervals.

## n26 memory traffic

The 2 GiB codeword contains 64 cosets. The original Horner reduction read
the 512 MiB coefficient table once per coset. Six global radix-4 passes
and a tiled pass each read and wrote the codeword, then hashing read it
again. The new reduction loads the table once across all cosets and uses
eight 8-point transforms per column. Three in-place radix-16 passes cover
the first twelve DIF stages. Two half-warps exchange first-stage outputs
so each lane holds an eight-element transform.

| Logical traffic | Day 1 | Round 1 |
| --- | ---: | ---: |
| Coefficients read | 32 GiB | 0.5 GiB |
| Initial codeword write | 2 GiB | 2 GiB |
| Global DIF reads and writes | 24 GiB | 12 GiB |
| Standalone final tile read and write | 4 GiB | 4 GiB |
| Final tile and leaf input in commitment mode | 6 GiB | 2 GiB |

The last two rows are alternative paths. These counts exclude twiddles,
shift tables, digest traffic and cache effects. Measure actual bandwidth
and latency on the target GPU.
