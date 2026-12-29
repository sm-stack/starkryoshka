# NVIDIA prover microbenchmarks

This Cargo package is excluded from the Rust workspace. It reads the CPU
prover implementations as references. No production prover or verifier
links the benchmark. A driver, CUDA toolkit and GPU are unnecessary for
`make cuda-check`. Running the binary without its feature exits with an
explicit diagnostic.

## Linux run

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
  The n26 test builds the real Case A fixed columns on the CPU, checks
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
