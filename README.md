# Starkryoshka

Starkryoshka wraps a registered proof in a hash-based STARK that one
Ethereum verifier can check. Five routes share a fixed n19 core and an
n17 Stage B opening. The deployed path uses Poseidon2 and Keccak-256.
There is no trusted setup.

The three dedicated wrappers exceed 129 interactive bits under the
zero-conjecture bounds. They use 4× WHIR in two dual sessions, a
65,536-row bridge at 16×, and the existing n20, n19 and n17 tail.
Their upstream execution guarantees differ. Read
[security and limitations](docs/security.md) before interpreting the
numbers or registering a chain. [Architecture](docs/architecture.md)
describes the AIRs, registry and L1 call sequence.

## Interactive wrapper soundness

| Route | Dedicated AIR | Bridge n22 | Shrink n20 | Fixed n19 | Stage B n17 | Composed bits |
|---|---:|---:|---:|---:|---:|---:|
| ZisK | 135.228060208 | 133.895491330 | 133.680795571 | 131.088369103 | 129.696426618 | 129.092075532 |
| SP1 v2 | 134.003948727 | 133.895491330 | 133.680795571 | 131.088369103 | 129.696426618 | 129.064923035 |
| leanVM Case A | 133.879042471 | 133.895491330 | 133.680795571 | 131.088369103 | 129.696426618 | 129.060676001 |

These interactive wrapper bounds credit 16–24 bits of proof-of-work
(PoW) grinding per query phase, modeled as one uniform draw per attempt.
Soundcalc adds exact error probabilities before converting to bits.
The table rounds the result to nine decimal places. Case A includes
the guest bytecode opening. Lean composes the pinned rational fractions.
Python tests verify that they match soundcalc. These bounds exclude
upstream execution security and a concrete quantum Fiat–Shamir reduction.

## Cold Osaka replay

Each row measures a separate `verifyFor` transaction after registration
on one fresh Anvil Osaka deployment. Receipts include the base transaction
and calldata. Deployment and registration are excluded.

| Route | VM ID | Index | Proof B | Calldata B | Execution gas | Receipt gas |
|---|---:|---:|---:|---:|---:|---:|
| Production | 3 | 1 | 38,432 | 38,628 | 3,963,990 | 4,598,814 |
| Counter | 3 | 2 | 38,720 | 38,916 | 3,931,977 | 4,571,925 |
| leanVM Case A | 3 | 0 | 38,688 | 38,884 | 3,928,818 | 4,568,230 |
| ZisK | 0 | 0 | 38,848 | 39,044 | 3,937,742 | 4,580,218 |
| SP1 v2 | 1 | 0 | 39,072 | 39,268 | 3,934,151 | 4,579,899 |

Production and Counter are generic machine fixtures. Dedicated routes
start with a real aggregate, Poseidon2 leaf or shrink proof. Indices
depend on registration order. Changing a zero index to one changes the
calldata charge by 12 gas.

The largest pinned runtime is 23,204 bytes. The wire ceiling from
independent outer multiproofs is 39,424 bytes. The verifier rejects
lengths at or above 40,000 bytes. The five-route replay fails on any
receipt at or above 4,600,000 gas.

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
run_checked target/release/starkryoshka verify case_a
run_checked target/release/starkryoshka verify zisk crates/zisk-verifier/fixtures/zisk.bin
```

The CLI embeds the five pinned statements and reference proofs.
`verify <production|counter|case_a|zisk|sp1> [proof.bin]` accepts an
optional replacement proof against that route's pinned statement.
The CLI exits unsuccessfully on a bad proof or an unknown route.
For an application-supplied statement use the Rust library entry point
`starkryoshka_stage_b_core_pcs::vmless::verify`.

## Checks

| Target | Checks |
|---|---|
| `make verifier` | Isolated CLI build, five fixture replays and verifier dependency checks |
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
`tarn/stage-b-vmless/soundness/.lake/packages`. Populate that cache
once before working offline. The local BEEP definitions and certificates
are tracked. The optional WHIR reference checkout lives in
`.context/tmp/soundcalc-ref`.

Osaka uses optimized Tarn outputs or the prebuilt
`.context/tmp/stage-b-vmless-osaka.zip`. Generated sources and deployment
files stay in scratch. Read `.context/tmp/track-osaka.json` for the
receipt breakdown. The replay checks registered keys, modified public
hashes, changed proofs and cross-ID substitutions.

## Prover timings

One full five-stage run per variant on a shared 24 GB M4 Pro, with
eight workers, release builds, `MallocLargeCache=0` and a 3.5 GiB
process-tree guard. Wall and CPU times are seconds. Each pair compares
`5235f79` with the graded schedules. Both include registration and
verification. Host load and proof-specific grinding affect single runs.

| Workload | Wall before → after | CPU before → after | Peak RSS GiB before → after | Wall reduction |
|---|---:|---:|---:|---:|
| ZisK | 118.643 → 62.152 | 676.722 → 378.838 | 0.855 → 0.609 | 47.6% |
| SP1 v2 strict | 354.034 → 161.994 | 2,011.116 → 986.737 | 2.984 → 2.615 | 54.2% |
| SP1 v2 shared-fixed | 275.046 → 153.615 | 1,735.726 → 932.366 | 2.922 → 2.407 | 44.1% |
| leanVM Case A | 320.666 → 201.976 | 1,787.287 → 1,039.395 | 3.035 → 2.672 | 37.0% |

SP1 strict commits the fixed table again inside `prove`. Shared-fixed
retains registration's commitment for `prove_with_fixed`. Both produced
identical proofs at each revision. Case A includes the guest opening,
witness preparation and fixed commitment. It combines three verified
segments, adding wall and CPU time and taking the largest process RSS.
See the [stage breakdown](docs/architecture.md#cpu-measurements).
The [release manifest](tarn/stage-b-vmless/MANIFEST.json) records
the runs to six decimal places, peak RSS in bytes, the four WHIR
schedules, the bridge footprints and the five cold receipts.

## Reproduce proofs

Build the examples once and use a new output directory per run.
The harness rejects existing directories so cached files cannot
silently turn a proving measurement into replay. Its Case A reference
check covers the final proof. Compare `case_a.vmless` between output
directories with `cmp` to check the intermediate core as well.

```sh
run_checked cargo build --locked --release -j 1 --features prover \
  -p starkryoshka-stage-b-core-pcs -p starkryoshka-zisk-verifier \
  -p starkryoshka-sp1-verifier --example vmless --example zisk --example sp1
export MallocLargeCache=0
run_dir=$(mktemp -d .context/tmp/proofs.XXXXXX)
run_checked env STARKRYOSHKA_PROVER_THREADS=8 "$py" scripts/bench_prover.py \
  case_a "$run_dir/case_a" --reference crates/stage-b-core-pcs/fixtures/vmless
run_checked env STARKRYOSHKA_PROVER_THREADS=8 "$py" scripts/bench_prover.py \
  zisk "$run_dir/zisk" --reference crates/zisk-verifier/fixtures
run_checked env STARKRYOSHKA_PROVER_THREADS=8 "$py" scripts/bench_prover.py \
  sp1 "$run_dir/sp1" --reference crates/sp1-verifier/fixtures --stop-gib 3.46
run_checked env STARKRYOSHKA_PROVER_THREADS=8 "$py" scripts/bench_prover.py \
  sp1 "$run_dir/sp1-shared" --shared-fixed --reference crates/sp1-verifier/fixtures --stop-gib 3.46
run_checked "$py" scripts/track_osaka.py \
  "$run_dir/zisk" "$run_dir/sp1" "$run_dir/case_a"
```

`timing.json` records verified stage times, process wall time, worker
count and sampled peak RSS. It also records CPU time with `wait4` and
the process high-water mark on macOS and Linux. Compilation and lock
waits are excluded. The SP1 command raises the sampled cutoff above
its 3 GiB default while keeping the outer 3.5 GiB guard in force.

For Production pass `production` and a scratch directory to the `vmless`
example. For Counter run `prepare-counter` and then `counter` with the
same directory. Case A prefix regeneration is available through the
ignored `production_n26` and `vmless_case_a_recursion` tests. The
benchmark modes `case_a-n26` and `case_a-recursion` take the respective
release test executable via `--test-binary`. Use `--stop-gib 3.46` for
`case_a-n26` under the same outer guard as SP1.

## Revalidate a release build

A rebuild requires the pinned Tarn checkout and its release binary in
`.context/tmp/tarn`. The freeze revision and validation scope are in
[security](docs/security.md). Replaying a prebuilt bundle needs no
compiler checkout.

```sh
run_checked "$py" scripts/vmless.py sources
run_checked "$py" scripts/vmless.py build
run_checked "$py" scripts/vmless.py verify
tarn_bin="$PWD/.context/tmp/tarn/target/release/tarn"
(cd tarn/stage-b-vmless && run_checked "$tarn_bin" audit -j 1)
(cd tarn/stage-b-vmless/opening && run_checked "$tarn_bin" audit -j 1)
run_checked "$py" scripts/track_osaka.py
```

The manifest is read-only. Candidate snapshots go to scratch for review.
The release uses full optimization. A fast development build has a
different runtime identity and cannot pass the release pins.
