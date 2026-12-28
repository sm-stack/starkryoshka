# VM-less prover performance

With eight workers the median full chain ran **4.43× faster for ZisK** and
**5.09× faster for SP1 v2**. All ten proof files and both registrations
matched the frozen Rust binaries. The largest prover RSS sample across the
three optimized trials was **2.839 GiB**. The outer guard peaked at 2.86 GiB
on those trials.

SP1 n26 fell from 38 min 56 s to a median of **8 min 19 s**. All three
n26 runs finished below ten minutes. The shorter targets were less consistent.
ZisK trial 3 reached 28.103 s for core and 6.469 s for Stage B. Across both
fixtures, one of six core runs was below 30 s and three of six Stage B runs
were below 8 s. The SP1 core median was 34.447 s and its Stage B median was
9.165 s.

## Wall time

Each speedup divides the single-thread baseline by the median of three
cache-free optimized runs. The whole-chain median is computed independently.
Times are rounded to milliseconds.

| Route and layer | Before s | Trial 1 s | Trial 2 s | Trial 3 s | Median s | Speedup |
|---|---:|---:|---:|---:|---:|---:|
| ZisK AIR n22 | 191.084 | 46.384 | 45.155 | 41.138 | 45.155 | 4.23× |
| ZisK bridge n24 | 189.950 | 45.288 | 38.910 | 34.851 | 38.910 | 4.88× |
| ZisK shrink n20 | 116.729 | 32.978 | 28.372 | 24.558 | 28.372 | 4.11× |
| ZisK core n19 | 141.536 | 39.817 | 31.099 | 28.103 | 31.099 | 4.55× |
| ZisK Stage B n17 | 33.952 | 10.278 | 7.481 | 6.469 | 7.481 | 4.54× |
| ZisK whole chain | 692.413 | 180.479 | 156.372 | 140.048 | 156.372 | 4.43× |
| SP1 AIR n26 | 2335.666 | 533.041 | 454.221 | 499.167 | 499.167 | 4.68× |
| SP1 bridge n24 | 305.459 | 42.746 | 40.754 | 43.332 | 42.746 | 7.15× |
| SP1 shrink n20 | 207.272 | 31.992 | 27.685 | 30.560 | 30.560 | 6.78× |
| SP1 core n19 | 264.426 | 34.447 | 31.117 | 39.328 | 34.447 | 7.68× |
| SP1 Stage B n17 | 42.536 | 9.165 | 6.949 | 9.575 | 9.165 | 4.64× |
| SP1 whole chain | 3338.816 | 701.336 | 601.300 | 656.443 | 656.443 | 5.09× |

## Sampled peak memory

| Route and layer | Before GiB | Trial 1 GiB | Trial 2 GiB | Trial 3 GiB |
|---|---:|---:|---:|---:|
| ZisK AIR n22 | 0.316 | 0.375 | 0.378 | 0.376 |
| ZisK bridge n24 | 1.032 | 1.151 | 1.164 | 1.163 |
| ZisK shrink n20 | 1.010 | 0.952 | 1.172 | 1.171 |
| ZisK core n19 | 0.541 | 0.853 | 0.668 | 1.143 |
| ZisK Stage B n17 | 0.636 | 0.902 | 0.884 | 0.812 |
| ZisK whole chain | 1.032 | 1.151 | 1.172 | 1.171 |
| SP1 AIR n26 | 2.845 | 2.759 | 2.839 | 2.838 |
| SP1 bridge n24 | 0.734 | 0.753 | 0.755 | 0.754 |
| SP1 shrink n20 | 0.421 | 0.463 | 0.464 | 0.463 |
| SP1 core n19 | 0.382 | 0.416 | 0.418 | 0.417 |
| SP1 Stage B n17 | 0.496 | 0.404 | 0.468 | 0.405 |
| SP1 whole chain | 2.845 | 2.759 | 2.839 | 2.838 |

## What was timed

The host was a 24 GB Apple M4 Pro with eight performance cores and four efficiency cores.
The baseline used the release binaries saved at `90d481f`, after the S-31 freeze.
`global_h.sh 3.5` kept builds and benchmarks mutually exclusive and set
`RAYON_NUM_THREADS=1`. Each optimized run used eight workers in a private pool.
All runs used the same Rust release profile, without native CPU flags or changes to the
proof schedule, difficulty, or encoding.

Each example ran in a fresh directory. A layer timer starts before proof generation and
stops after Rust verification and writing the proof. Chain time includes registration,
circuit preparation between layers, and recording the registration JSON. This matters
for SP1, where the initial wiring commitment is separate from the timed n26 proof.
The two fixtures have different transcripts and different nonce search times.

The [benchmark driver](../scripts/bench_prover.py) samples the prover process tree
with `ps` at 0.5-second intervals. It assigns a sample to a layer using the example's
elapsed duration and the time its completion line arrived. The outer guard independently
samples the entire command tree approximately once per second. Shorter peaks can be
missed. GiB means 2³⁰ bytes. The worker cap and the measured peaks describe one proof
chain at a time. Concurrent chains need their own memory budget.

The first SP1 baseline attempt was stopped by the guard at **3.52 GiB** before it
produced a proof. That attempt contributes no timing to the tables. For the completed
SP1 baseline and all measured optimized SP1 runs we used `MallocSpaceEfficient=1`
and `MallocLargeCache=0` with the same executable for the baseline retry.
The retry also used a second, 3.38 GiB stop threshold. The benchmark driver's default
additional cutoff for the optimized prover is 3 GiB. ZisK used the default allocator
settings. The baseline ZisK run and trial 1 on ZisK included macOS call-stack sampling.
Trials 2 and 3 had only RSS sampling. Other applications were active, so these are
shared-host wall times. The three trials use the same retained Rust changes.

## Where the time and memory went

- The profiles showed Poseidon2 leaf hashing, WHIR coset reduction, butterflies,
  and proof-of-work searches in both large chains. The existing Rayon iterators for
  cosets, folds, sumcheck, tree levels and both nonce searches now run in one shared
  [prover pool](../crates/transcript/src/pool.rs). The first call reads
  `STARKRYOSHKA_PROVER_THREADS`. The default is the available parallelism capped at
  eight. Requests are clamped to that range with a minimum of one.
  Standalone low-level callers can use `prover_pool()?.install(...)`.
- WHIR keeps three pending children in DIF order and hashes the parent as soon as
  the fourth arrives. At n26 each base job uses 32 MiB of transform storage and
  24 MiB of child digests. The first extension round limits the transform to
  12 MiB per job. Opening four rows in one pass reduces scans of the base table.
  Delaying an extension table copy avoids overlapping another 96 MiB with the old trees.
- The dedicated prover discards each temporary commitment tree before building
  the next witness. It evaluates zerocheck row pairs with local accumulators and
  materializes the folded cache after five folds. The first four-table layer
  therefore borrows the four base tables. The prover-side AIR and witness arguments
  now require `Sync`. Verification has no new trait bound.
- Each lookup job writes 1,024 rows directly into disjoint column slices.
  A prefix pass adds preceding block totals. The fixed core builds its copy leaves
  and folds its zerocheck rows in parallel. LogUp-GKR builds indexed parent and
  column vectors in parallel.
- BEEP reuses per-job scratch, evaluates eight polynomials at a time against
  a shared subproduct tree and gathers payloads in sorted query order.
  For 4,096-point blocks of 128 polynomials the two remainder buffers together
  fell from 8 MiB to 512 KiB per job. The quaternary tree fills pre-sized parent
  levels directly. A separate experiment unrolling the MPE butterflies by four
  slowed the outer stage in both paired comparisons and was discarded.
- The SP1 zerocheck profile showed cubic multiplication as a hot path.
  Folding each product's high word with the Goldilocks identity allows three
  canonical reductions per cubic product. One million dependent extension
  products took 18.834 ms before and 8.114 ms after in the release timing test.
  The new tests compare against Karatsuba and the existing convolution oracle.
  The DIF plan fuses its last two stages. Poseidon2 grinding initializes four
  lazy lanes directly. Both searches still select the smallest valid nonce.

## Compatibility

All five proofs per chain and the registration JSON matched the original
single-thread output byte for byte. Each example verified its intermediate
proofs in Rust. The saved baseline binaries also replayed the optimized bytes.
These comparisons concern the deterministic non-ZK schedules. Private-mode
provers still obtain fresh randomness.

The registry receives the wrapped n17 proof. Intermediate layers are checked
by their Rust verifiers and bound by the chain. Each Osaka replay used a single
`ProgramChainRegistry` for the regenerated ZisK and SP1 v2 proofs and the frozen
Production, Counter and leanVM Case A proofs.

| Cold Osaka route | Proof bytes | Receipt gas |
|---|---:|---:|
| Production | 38,816 | 4,589,194 |
| Counter | 38,656 | 4,575,637 |
| leanVM Case A | 38,752 | 4,573,862 |
| ZisK | 38,784 | 4,579,083 |
| SP1 v2 | 38,848 | 4,573,923 |

All 33 original mutations, the 30 registered-key and cross-VM checks, and
the exact OPENING return-word test passed. The largest runtime remained
23,204 bytes. The S-31 [manifest](../tarn/stage-b-vmless/MANIFEST.json)
retained SHA-256 `aef966119b197a366a18b997e6df1f0e1944dafab4ecd0971c34a277d88fd7e8`.
The workspace release suite passed 230 tests with 12 ignored. Formatting,
Clippy with warnings denied, the ZisK AIR check and all 191 soundcalc tests passed.

## Reproduce in Sydney

Set `H` from the workspace root. Save the two baseline executables from
`90d481f` before rebuilding the optimized examples. The driver accepts
`--bin-dir` for those saved binaries. Keep the output directories fresh.

```sh
H="$PWD/.context/tmp/global_h.sh"
B=.context/tmp/prover-baseline
O=$(mktemp -d "$PWD/.context/tmp/bench-XXXXXXXX")

"$H" 3.5 cargo build --release -j 1 \
  -p starkryoshka-sp1-verifier -p starkryoshka-zisk-verifier \
  --features prover --example sp1 --example zisk

"$H" 3.5 env STARKRYOSHKA_PROVER_THREADS=1 \
  python3 scripts/bench_prover.py zisk "$O/base-zisk" --bin-dir "$B/bin" --profile
"$H" 3.5 env MallocSpaceEfficient=1 MallocLargeCache=0 STARKRYOSHKA_PROVER_THREADS=1 \
  python3 scripts/bench_prover.py sp1 "$O/base-sp1" --bin-dir "$B/bin" --stop-gib 3.38

"$H" 3.5 env STARKRYOSHKA_PROVER_THREADS=8 \
  python3 scripts/bench_prover.py zisk "$O/zisk" --reference "$O/base-zisk"
"$H" 3.5 env MallocSpaceEfficient=1 MallocLargeCache=0 STARKRYOSHKA_PROVER_THREADS=8 \
  python3 scripts/bench_prover.py sp1 "$O/sp1" --reference "$O/base-sp1"

"$H" 3.5 "$B/bin/zisk" "$O/zisk"
"$H" 3.5 env MallocSpaceEfficient=1 MallocLargeCache=0 "$B/bin/sp1" "$O/sp1"
"$H" 3.5 python3 scripts/track_osaka.py "$O/base-zisk" "$O/base-sp1"
"$H" 3.5 python3 scripts/track_osaka.py "$O/zisk" "$O/sp1"
```
