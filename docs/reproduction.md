# Wrapper routes and reproducible builds

Starkryoshka wraps a registered proof in a hash-based STARK that one
Ethereum verifier can check. Seven routes share a fixed n19 core and an
n17 L1 verifier opening. The deployed path uses Poseidon2 and Keccak-256.
There is no trusted setup.

The `leanvm` route verifies leanVM `521e2b2` proofs with the
[`poseidon2-outer` patch](../patches/README.md), which switches the outer
Merkle tree and Fiat-Shamir sponge to Poseidon2 and keeps in-VM Keccak-256 intact.

The `leanpcs` route verifies a masked membership-v5g proof under the same VM ID 3.
The application uses SHAKE256-320 for its leaf, path and message. Poseidon2
binds the W, index and T openings. The pinned client uses log_rows 18 and
a depth-zero tree. A depth-32 deployment requires its own trusted index,
fixed commitment and program chain. The public hash is the first 32 bytes
of the 40-byte message. All five words enter the reduction and transcript.

The `gkr-keccak` route uses VM ID 3, chain index 4. Its Rate16 client
proves depth-32 Keccak-256 membership and a nullifier from the same secret.
The public hash is Keccak-256 over the ASCII domain `gkr-keccak/statement/v2`,
the one-byte padding suffix, one-byte depth, root and nullifier in that order.
The registered suffix is 0x01. Both digests are 32 bytes. See the
[conditional masking model](../core/gkr-keccak/README.md) before use.

The five dedicated wrappers exceed 129 interactive bits under the
zero-conjecture bounds. They use two dual WHIR sessions, a
65,536-row bridge at 16×, and a common n20, n19 and n17 tail.
The n20 schedule uses 30, 24 and 21 queries with 20, 18 and 16 work
bits. Single-permutation base leaves and direct zero wiring let the
fixed n19 verifier fit in 8,114 of 8,192 rows.
Their upstream execution guarantees differ. Read
[security and limitations](security.md) before interpreting the
numbers or registering a chain. [Architecture](architecture.md)
describes the AIRs, registry and L1 call sequence.

## Interactive wrapper soundness

| Route | Dedicated AIR | Bridge n22 | Shrink n20 | Fixed n19 | L1 verifier n17 | Composed bits |
|---|---:|---:|---:|---:|---:|---:|
| ZisK | 135.228060208 | 133.895491330 | 134.245821581 | 131.088369103 | 129.696426618 | 129.111636673 |
| SP1 v2 | 134.003948727 | 133.895491330 | 134.245821581 | 131.088369103 | 129.696426618 | 129.084117028 |
| leanVM (Poseidon2 outer) | 134.947005009 | 133.895491330 | 134.245821581 | 131.088369103 | 129.696426618 | 129.107171051 |
| leanPCS (1/16) | 135.222570440 | 133.895491330 | 134.245821581 | 131.088369103 | 129.696426618 | 129.111557397 |
| leanPCS (1/4) | 134.003948632 | 133.895491330 | 134.245821581 | 131.088369103 | 129.696426618 | 129.084117025 |

These interactive wrapper bounds credit 16–24 bits of proof-of-work
(PoW) grinding per query phase, modeled as one uniform draw per attempt.
Soundcalc adds exact error probabilities before converting to bits.
The table rounds the result to nine decimal places. leanVM includes
the guest bytecode opening. Lean composes the pinned rational fractions.
Python tests verify that they match soundcalc. These bounds exclude
upstream execution security and a concrete quantum Fiat–Shamir reduction.

The membership AIR uses N25 at rate 1/16 and N26 at rate 1/4. The
production verifier for log_rows 22 materializes 424,975 and 554,297 rows
respectively. Including the PIOP and all three openings gives 129.022198488
and 129.023133022 interactive bits in soundcalc. The pinned 1/16 client uses 358,790. The ignored
`real_membership_client` test generates a fresh masked client with OS
entropy. The ignored `generate_leanpcs_chain` test reproves all five
stages from the checked-in client and compares every proof byte.
Set `LEANPCS_OUTPUT` to a scratch directory with a `vmless` subdirectory
to save regenerated files. Replacing the client changes downstream proofs.

The V2 GKR-Keccak trace uses 306,810 rows and 91 equalities at Rate16,
and 334,014 rows and 112 equalities at Rate4. Both require N25. The
conditional interactive totals including the client are 129.084618489 and
129.088926416 bits respectively. Run the ignored `generate_gkr_keccak_chain`
test to compare all five proofs against the pinned client. Set
`GKR_KECCAK_OUTPUT` to a scratch directory with a `vmless` subdirectory
to write a new chain. The `gkr_keccak_depth32` test writes a new Rate16 client
only when `RVM_WRITE_STATEMENT=1` and `GKR_KECCAK_CLIENT` names an output file.

The [aggregate](architecture.md#flat-aggregation) fixtures join the pinned
leanVM and gkr-keccak first proofs. `aggregate_chain_verifies` compiles every key
and replays the proofs. The ignored `generate_aggregate_chain` test proves both
bridges and children, the aggregate and its three outer layers on the CPU, and
compares every fixture. Set `AGGREGATE_OUTPUT` to a scratch directory to write
them instead. `python3 -m soundcalc_wrapper.aggregate` in `soundcalc/` prints
the bound for two and for four children of each profile.

The [aggregate of four](architecture.md#four-children) has its own fixtures with
the prefix `aggregate4`. `aggregate4_chain_verifies` compiles its keys and replays
its proofs. The ignored `generate_aggregate4_chain` test proves everything from
the pinned gkr-keccak client and the pinned leanVM first proof, and compares or
writes the fixtures in the same way. The first proof under `AGG4_N25` is not a
fixture. `vmless/aggregate4.bin` has 38,592 bytes and passes the unchanged L1
verifier.

```sh
cargo test --release -p starkryoshka-l1-verifier --lib --features prover -- \
  --ignored --exact tests::aggregate::chain::generate_aggregate4_chain
```

On a GPU, `cuda-prove --route aggregate` starts from the two pinned children
`aggregate_leanvm.n20` and `aggregate_gkr_keccak.n20`. It verifies them, proves
n22, n20, n19 and n17, and compares each proof with its fixture. The last one is
`vmless/aggregate.bin`. It fails if any lookup or row sum fell back to the CPU.
`--route aggregate4` does the same from its four children, `aggregate_leanvm.n20`
and `aggregate4_gkr_keccak.n20` twice each, up to `vmless/aggregate4.bin`.

```sh
make cuda-kernels CUDA_ARCHS=120
make cuda-prove CUDA_ARCHS=120 CUDA_ROUTE='aggregate --warm' >aggregate.json
make cuda-prove CUDA_ARCHS=120 CUDA_ROUTE='aggregate4 --warm' >aggregate4.json
```

Ignored tests cover the rest. Run them on the device with `--features cuda`, one
process per test because the device can be installed once. The first two also run
on the CPU in release, in about 1 GB of memory, and
`aggregate4_of_pinned_children_matches_fixture` needs no device either:

| Test in `prover/prover-cuda` | Compares |
|---|---|
| `normalized_children_match_fixtures` | Both children, from the pinned n25 proofs |
| `aggregate_of_normalized_children_matches_fixture` | The service behind `POST /aggregate` with `vmless/aggregate.bin` |
| `aggregate_of_a_client_proof_is_warm_after_a_wrap` | Cold and warm aggregates of a fresh client proof, and `wrap` of the same proof |
| `aggregate_of_two_client_proofs_with_one_cached_key` | Aggregates of an n25 and an n26 client in both orders, with a cache that holds one key |
| `child_with_more_work_matches_fixture` | `aggregate4_gkr_keccak.n20`, from the pinned client under `AGG4_N25` with the wiring registered for a single chain |
| `aggregate4_of_pinned_children_matches_fixture` | The service behind `POST /aggregate` with `vmless/aggregate4.bin` |
| `aggregate4_of_client_proofs_with_one_cached_key` | Batches of four with n25 and n26 clients and a cache that holds one key. Every leaf chain against `leaf_programs4` |

## Cold Osaka replay

The replay uses the pinned runtimes. [osaka.json](../core/l1-verifier/fixtures/osaka.json)
records it for the seven single chains. **The aggregate row is not in that file.** It
comes from a separate Anvil replay with the same runtimes and the measuring code
of [track_osaka.py](../scripts/track_osaka.py). `testGas` below gives the same
execution gas in Foundry.

Each completed row measures a separate `verifyFor` transaction after registration
on one fresh Anvil Osaka deployment. Receipts include the base transaction
and calldata. Deployment and registration are excluded.

| Route | VM ID | Index | Proof B | Calldata B | Execution gas | Receipt gas |
|---|---:|---:|---:|---:|---:|---:|
| Production | 3 | 1 | 38,592 | 38,788 | 3,941,856 | 4,578,940 |
| Counter | 3 | 2 | 38,976 | 39,172 | 3,941,045 | 4,584,645 |
| leanVM (Poseidon2 outer) | 3 | 0 | 38,976 | 39,172 | 3,924,324 | 4,568,464 |
| leanPCS membership (1/16) | 3 | 3 | 38,336 | 38,532 | 3,932,159 | 4,566,299 |
| GKR-Keccak (1/16) | 3 | 4 | 39,264 | 39,460 | 3,925,791 | 4,574,755 |
| ZisK | 0 | 0 | 39,072 | 39,268 | 3,933,046 | 4,578,734 |
| SP1 v2 | 1 | 0 | 38,976 | 39,172 | 3,929,143 | 4,573,487 |
| Aggregate | 4 | 0 | 39,168 | 39,364 | 3,931,173 | 4,578,601 |

Production and Counter are generic machine fixtures. Dedicated routes
start with a real aggregate, membership proof, Poseidon2 leaf or shrink proof. Indices
depend on registration order. Changing a zero index to one changes the
calldata charge by 12 gas.

Counter has the smallest margin at 15,355 gas. The largest proof in
this replay is 39,264 bytes. The largest pinned runtime is 23,204 bytes.
The wire ceiling from independent outer multiproofs is 39,424 bytes.
The verifier rejects
lengths at or above 40,000 bytes. The replay fails on any
receipt at or above 4,600,000 gas.

An aggregate consumer also computes the batch hash. `testGas` in
[Aggregate.t.sol](../contracts/test/Aggregate.t.sol) and
[Aggregate4.t.sol](../contracts/test/Aggregate4.t.sol) makes each call a cold
transaction. There the aggregate chain has index 1, which adds 12 gas.

| Call for two leaves | Execution gas | Receipt gas |
|---|---:|---:|
| `AggregatePublic.batchHash` | 245,404 | |
| `registry.verifyFor` | 3,931,173 | 4,578,613 |
| `_verifyAggregate`: allowlist, `batchHash` and `verifyFor` | 4,196,879 | 4,845,671 |

| Call for four leaves | Execution gas | Receipt gas |
|---|---:|---:|
| `AggregatePublic.batchHash` | 490,485 | |
| `registry.verifyFor` | 3,940,526 | 4,578,378 |
| `_verifyAggregate`: allowlist, `batchHash` and `verifyFor` | 4,452,963 | 5,094,495 |

The last row of each table is 2,422,835 gas per leaf for two leaves and
1,273,623 for four. These batches have two different leaf keys. Every further key
adds one cold storage read to the allowlist check.

## Quick start

Use stable Rust with rustfmt and Clippy, Python 3.11+ with pytest,
Lean 4.36.0 and Foundry with Osaka support and solc 0.8.28.
Rust verification needs only the workspace and Cargo dependencies.

Run from the repository root. On a shared Mac, export
`STARKRYOSHKA_GUARD` with the absolute path to the common
`global_h.sh` before running any commands. Set `PYTHON` to the Python
interpreter with the test dependencies. On a standalone machine,
the function runs commands directly when no guard is configured.

```sh
run_checked() {
  if [ -n "${STARKRYOSHKA_GUARD:-}" ]; then
    "$STARKRYOSHKA_GUARD" 3.5 "$@"
  else
    "$@"
  fi
}
py="${PYTHON:-python3}"
export PYTHONDONTWRITEBYTECODE=1
mkdir -p .context/tmp
run_checked make -j 1 verifier
run_checked target/release/starkryoshka verify leanvm
run_checked target/release/starkryoshka verify zisk adapters/zisk-verifier/fixtures/zisk.bin
```

The CLI embeds the seven pinned statements and reference proofs.
`verify <production|counter|leanvm|zisk|sp1|leanpcs|gkr-keccak> [proof.bin]` accepts an
optional replacement proof against that route's pinned statement.
The CLI exits unsuccessfully on a bad proof or an unknown route.
For an application-supplied statement use the Rust library entry point
`starkryoshka_l1_verifier::vmless::verify`.

## Checks

| Target | Checks |
|---|---|
| `make verifier` | Isolated CLI build, seven fixture replays and verifier dependency checks |
| `make check` | Verifier checks, formatting, release Clippy, library builds without default features, frozen sources, PIL and Poseidon2 constants |
| `make test` | Release workspace tests with all features and soundcalc pytest |
| `make ci` | Both targets plus the twelve Lean theorem checks |
| `make osaka` | Runtime pins, Foundry tests, cold receipts and rejection controls |

For the 3.5 GiB guard on a shared Mac, limit CI to four prover workers
and disable the large allocation cache. Proof benchmarks use eight
workers in separate processes.

```sh
run_checked env STARKRYOSHKA_PROVER_THREADS=4 MallocLargeCache=0 \
  make -j 1 ci PYTHON="$py"
run_checked make -j 1 osaka PYTHON="$py"
```

The soundness package reads pinned Mathlib dependencies from
`tarn/l1-verifier/soundness/.lake/packages`. Populate that cache
once before working offline. The local BEEP definitions and certificates
are tracked. The optional WHIR reference checkout lives in
`.context/tmp/soundcalc-ref`.

Osaka uses the optimized Tarn outputs from the release build below.
With a matching prebuilt archive, run
`run_checked "$py" scripts/vmless.py restore /path/to/archive.zip`
first. The replay also looks for `.context/tmp/stage-b-vmless-osaka.zip`
when the build outputs are absent. Set `TARN_OSAKA_ARCHIVE` to select a
different prebuilt archive for the scratch deployment. Previous releases have different
runtime pins. Generated deployment files stay in scratch. Read `.context/tmp/track-osaka.json` for the
receipt breakdown. The replay checks registered keys, modified public
hashes, changed proofs and cross-ID substitutions.

## Prover timings

Each cell gives **wall seconds / CPU seconds / peak RSS in GiB**.
These historical leanVM timings used n26. One run per variant used eight workers on a shared 24 GB M4 Pro with
`MallocLargeCache=0` and a 3.5 GiB guard. Wall times include registration,
proving and verification. leanVM includes the guest opening and preparation.

| Workload | `7a66352` | Tier 1 | Tier 2 | Tier 3 | Single-run wall reduction |
|---|---:|---:|---:|---:|---:|
| ZisK | 69.907 / 401.161 / 0.612 | 59.934 / 355.152 / 0.651 | 67.677 / 357.046 / 0.651 | 47.195 / 306.398 / 0.649 | 32.5% |
| SP1 v2 strict | 181.081 / 1026.663 / 2.608 | 135.846 / 789.553 / 2.756 | 162.083 / 796.116 / 2.755 | 105.098 / 648.445 / 2.752 | 42.0% |
| SP1 v2 shared-fixed | 182.595 / 985.678 / 2.616 | 126.223 / 738.942 / 2.741 | 150.018 / 764.867 / 2.757 | 102.757 / 617.989 / 2.766 | 43.7% |
| leanVM (Poseidon2 outer) | 201.837 / 1055.234 / 2.672 | 145.454 / 820.348 / 2.798 | 138.259 / 849.483 / 2.818 | 122.062 / 671.388 / 2.779 | 39.5% |

Tier 1 (`e57867d`) optimizes safe Rust and enables fat LTO. Tier 2
(`1fe6813`) adds optional prover-only CPU kernels. Both reproduced
the baseline fixtures byte for byte. Tier 3 changes Stage A leaf
compression and the n20 schedule. Competing processes affected wall
time, especially during Tier 2. Different Tier 3 transcripts also
change actual grinding work.

See the [stage breakdown](architecture.md#cpu-measurements).
The [release manifest](../tarn/l1-verifier/MANIFEST.json) records
the runs to six decimal places, peak RSS in bytes, the four WHIR
schedules, the bridge footprints and the five cold receipts.

## Reproduce proofs

Build the examples once and use a new output directory per run.
The harness rejects existing directories so cached files cannot
silently turn a proving measurement into replay. Its leanVM reference
check covers the final proof. Compare `leanvm.vmless` between output
directories with `cmp` to check the intermediate core as well.

```sh
run_checked cargo build --locked --release -j 1 --features prover \
  -p starkryoshka-l1-verifier -p starkryoshka-zisk-verifier \
  -p starkryoshka-sp1-verifier --example vmless --example zisk --example sp1
export MallocLargeCache=0
run_dir=$(mktemp -d .context/tmp/proofs.XXXXXX)
run_checked env STARKRYOSHKA_PROVER_THREADS=8 "$py" scripts/bench_prover.py \
  leanvm "$run_dir/leanvm" --reference core/l1-verifier/fixtures/vmless
run_checked env STARKRYOSHKA_PROVER_THREADS=8 "$py" scripts/bench_prover.py \
  zisk "$run_dir/zisk" --reference adapters/zisk-verifier/fixtures
run_checked env STARKRYOSHKA_PROVER_THREADS=8 "$py" scripts/bench_prover.py \
  sp1 "$run_dir/sp1" --reference adapters/sp1-verifier/fixtures --stop-gib 3.46
run_checked env STARKRYOSHKA_PROVER_THREADS=8 "$py" scripts/bench_prover.py \
  sp1 "$run_dir/sp1-shared" --shared-fixed --reference adapters/sp1-verifier/fixtures --stop-gib 3.46
run_checked "$py" scripts/track_osaka.py \
  "$run_dir/zisk" "$run_dir/sp1" "$run_dir/leanvm"
```

`timing.json` records verified stage times, process wall time, worker
count and sampled peak RSS. It also records CPU time with `wait4` and
the process high-water mark on macOS and Linux. Compilation and lock
waits are excluded. The SP1 command raises the sampled cutoff above
its 3 GiB default while keeping the outer 3.5 GiB guard in force.

For Production pass `production` and a scratch directory to the `vmless`
example. For Counter run `prepare-counter` and then `counter` with the
same directory. leanVM prefix regeneration is available through the
ignored `production_n25` and `vmless_leanvm_recursion` tests. The
benchmark modes `leanvm-n25` and `leanvm-recursion` take the respective
release test executable via `--test-binary`. Use `--stop-gib 3.46` for
`leanvm-n25` under the same outer guard as SP1.

## Revalidate a release build

A rebuild requires the pinned Tarn checkout and its release binary in
`.context/tmp/tarn`. The freeze revision and validation scope are in
[security](security.md). Replaying a prebuilt bundle needs no
compiler checkout.

```sh
run_checked "$py" scripts/vmless.py sources
run_checked "$py" scripts/vmless.py build
run_checked "$py" scripts/vmless.py verify
tarn_bin="$PWD/.context/tmp/tarn/target/release/tarn"
(cd tarn/l1-verifier && run_checked "$tarn_bin" audit -j 1)
(cd tarn/l1-verifier/opening && run_checked "$tarn_bin" audit -j 1)
run_checked "$py" scripts/track_osaka.py
```

The manifest is read-only. Candidate snapshots go to scratch for review.
The release uses full optimization. A fast development build has a
different runtime identity and cannot pass the release pins.
