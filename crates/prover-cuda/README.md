# NVIDIA prover and microbenchmarks

This standalone Cargo package is excluded from the Rust workspace. The
prover registers safe, prover-only interfaces in transcript, WHIR, BEEP, RVM and the leanVM witness generator.
The verifier graph has no driver dependency. `make cuda-check` needs no
toolkit or GPU. The default CPU mock test compares fresh proofs before and
after registration and checks scalar rejection of bad work nonces. CPU tests
also interpret the packed AIR programs for each production shape, compare
weighted samples to native Rust, and check guest roots, siblings and nonce
replay. The ignored device test below repeats those comparisons against CUDA.

## End-to-end proving on Linux

Use CUDA 12.8 or newer, a matching NVIDIA driver, nvidia-smi, Rust stable
and a single visible GPU. Build and run from the repository root. For a
5090, run the device parity test before the full chains. It includes the
real SP1 n26 and Case A n25 tables and needs several GiB of host RAM.

```sh
make cuda-kernels CUDA_ARCHS=120
cargo test --locked --release --manifest-path crates/prover-cuda/Cargo.toml \
  --features cuda --lib cuda_resident_openings -- --ignored
make cuda-prove CUDA_ARCHS=120 CUDA_ROUTE=all >prove.json 2>prove.log
```

Choose `zisk`, `sp1`, `case_a` or `all`. To reuse the built binary and CUBIN
without compiling again, run
`crates/prover-cuda/target/release/cuda-prove --route zisk`.
The program loads the CUBIN from this crate's target directory.
It prints stage wall times to stderr and one JSON summary to stdout. An
error or byte mismatch exits unsuccessfully. A mismatch writes the produced
bytes to a new owner-only file under `/tmp/cuda-prove-<pid>-<stage>.bin`.
Times include verification
and host work, with public spectra initialization shown separately. Proofs
are generated in memory and compared to embedded fixtures. Every stage
consumes the freshly generated predecessor. Case A also regenerates the
guest opening and key. Its n19 core has no checked-in reference, so it
is checked by `CheckedCore` and labeled `verified`. The three final proofs
must match the pinned bytes and pass the same `vmless::verify` used by
the standalone verifier under the registered public inputs.

One context owns two streams, a 256 MiB BEEP scratch arena and the public
D0 and D1 spectra (704 and 192 MiB). The host builds these spectra once
and uploads them in batches. The four encodings reuse those allocations.
MPE writes alternating buffers while the second stream hashes the preceding
tile. Authentication levels remain on the device. The host recomputes only
the handful of requested BEEP payloads.

WHIR stores one bit-reversed DIF output plane per limb and retains the
complete quaternary tree. The host gathers only queried rows and missing
siblings, then uses the verifier's coset fold on those rows. Shared fixed
commitments retain the same device handles. Zero witnesses need one digest
per level. A cache retains twiddles and shift powers by coefficient and
domain exponents and separates the 64-coset fast path. Each large dense
sumcheck uploads the coefficient and weight vectors once per WHIR block.
Each coin needs two extension messages back per pair of vectors. At the
block boundary the CPU needs the folded coefficients for the commitment
and OOD answer and the weights for new constraints. Tensor terms discard
their folded sums. Private rank checks and small blocks stay on the CPU.

## Row zerocheck and guest opening

The generic bridge and shrink, fixed n19, ZisK n22, SP1 n26 and Case A
n25 use the same row session. The backend traces each Rust evaluator over
symbolic inputs, folds constants and eliminates dead operations. A block
covers 256 consecutive pairs. It can omit a selector only if the entire
original support is zero. Masks merge by OR after each fold.

SP1 evaluates the full polynomial at each requested point. This includes
all 125 poles, even for zero multiplicities. The CPU shortcut using
forward differences is unnecessary. Case A uses the same batching,
integer lift and local chips as the native evaluator. The host owns the
skip mask, interpolation, transcript and terminal check. The last device
fold returns 256 rows in row-major order for the remaining eight rounds.

The engine retains up to eight plans with their device instructions and
block descriptors. A hit requires the same layout or dedicated shape and
all original masks. Generic and dedicated programs bind fresh challenges
and public inputs on each call. Fixed n19 precomputes powers while tracing,
so its cache key includes all concrete parameters. Tables stay private to
the proof. The interpreter forwards the last two results in registers.

### Row memory budget

One 512 MiB arena covers all live interpreter temporaries. Launch waves
split the flattened sample-by-block grid. Only scratch addresses restart
at each wave. Each block uses `256 * slots * 24` bytes, shared by no other
block in that wave. A plan exceeding 1024 slots or 16 MiB of instructions
and constants declines before the first round. The driver also checks
available memory before allocating the fold tables. CPU fallback is only
available before sampling starts.

| Production AIR | Slots | Blocks per wave | Active scratch bytes |
|---|---:|---:|---:|
| SP1 | 247 | 353 | 535,701,504 |
| Case A | 172 | 508 | 536,838,144 |

Case A uses the generic coset kernel for all four WHIR rounds, with
blowups of 8, 32, 128 and 512. Its 2^19 rows halve the base table
upload and first fold allocation relative to SP1. Both AIRs start
with the same 2^28-point commitment domain.

For n26, four base WHIR codewords and their trees use about 10.67 GiB.
The BEEP spectra and arena use 1.125 GiB. Round zero uploads 2 GiB of
unshifted base tables. It reads the 20 shifted lanes of each table at
offset one with zero past the last row. The first fold writes 336 extension
lanes at half height (3.9375 GiB). The second fold fits back in the original
2 GiB buffer. Further folds alternate between these two allocations.

Including interpreter scratch and 12 MiB of equality weights, this gives
a subtotal of about 18.24 GiB before twiddles, programs, smaller reductions,
driver and allocator overhead. The log reports device-wide used memory at
setup, kernel event time and wall time through readback. Measure peak VRAM
separately during the full run.

Run the production row comparison without CUDA on a CPU host with

```sh
cargo test --release --manifest-path crates/prover-cuda/Cargo.toml --lib n26_ -- --nocapture
```

The default test suite also exercises the registered fixed n19 hook and
checks its complete prefix against unaccelerated Rust.

### Guest opening

The guest retains bytecode validation, Keccak IV derivation, additive FFT
and row serialization on the CPU. CUDA packs the binary words for the
48- and 64-word leaves, builds each binary tree and returns the root and
queried siblings. All grinders search increasing windows of 262144
candidates and replay the winner on the host.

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
  The n26 microbenchmark zero-extends the n25 Case A fixed polynomial
  on the same domain to exercise the 64-column fast path. It checks
  coefficient zero, and compares all 32 root bytes to case_a.key. Timing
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
permutation row and Case A. They restrict F6, F7, OUT and their selector
(49 columns) to each of the nine points, evaluate 32 Poseidon2 residuals,
batch with powers of alpha and sum against the RVM equality table. The CPU
oracle advances by successive differences and uses `gadgets::full`. The host
precomputes transposed external-layer weights for the GPU. After two
stages of reduction, each round produces nine extension elements.

The sum covers sampling, reduction and full-width folding on resident
tables. It excludes other AIR terms, witness gathering, equality-table
setup, endpoint recovery, interpolation and the transcript. It does not
estimate a complete SP1 or Case A proof. The CPU parity pass and readbacks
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
