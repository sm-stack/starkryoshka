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
the 20 GiB touch record. Record the git revision, GPU UUID, clocks, power
limit and driver/toolkit versions with each run. For additional checking
run the resulting release binary under Compute Sanitizer memcheck,
racecheck and synccheck separately from performance runs.

## What the numbers include

* Timings average warm launches on the default stream. GPU time uses
  CUDA events. Wall time includes submission and synchronization. Link
  timings include the specified copies. Empty launch latency includes
  synchronization and a 32-byte readback. Link metadata covers the devices
  listed by nvidia-smi.
* The arithmetic tests check edge cases and chained products. Hash tests
  check every lane or digest. PoW counts every candidate in each ascending
  262,144-nonce window, including the final partial search past the winner.
  Both winners are checked against the CPU minimum.
* The small WHIR test checks all 2^20 evaluations and the Rust commitment.
  The n26 test builds the real Case A fixed columns on the CPU, checks
  coefficient zero, and compares all 32 root bytes to case_a.key. Timing
  starts with coefficients, twiddles and shift powers already resident.
  The codeword is transformed in place. Parent levels occupy disjoint
  regions of one arena.
* BEEP timing covers evaluation of pretransformed rows against prebuilt
  public spectra. It excludes CPU preprocessing, uploads, leaf hashing and
  openings. Each variant checks all polynomials and points in block zero
  against the production encoder, then the last polynomial of the final
  block against independent Horner evaluation. The D1 tree and Horner
  timings use the same inputs and output layout.
* The 16 and 20 GiB probes run separately after the polynomial buffers are
  dropped. They write and read back a pattern on device over every word.
  A successful allocation alone does not pass the probe.
