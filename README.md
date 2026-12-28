# Starkryoshka

Starkryoshka wraps a registered proof in a hash-based STARK that one
Ethereum verifier can check. Five routes share a fixed n19 core and an
n17 Stage B opening. The deployed path uses Poseidon2 and Keccak-256.
There is no trusted setup.

The three dedicated wrappers clear the 128.5-bit I-4 admission test.
Their upstream execution guarantees differ. Read
[security and limitations](docs/security.md) before interpreting the
numbers or registering a chain. [Architecture](docs/architecture.md)
describes the AIRs, registry and L1 call sequence.

## Cold Osaka replay

Each row measures a separate `verifyFor` transaction after registration
on one fresh Anvil Osaka deployment. Receipts include the base transaction
and calldata. Deployment and registration are excluded.

| Route | VM ID | Index | Proof B | Calldata B | Execution gas | Receipt gas |
|---|---:|---:|---:|---:|---:|---:|
| Production | 3 | 1 | 38,816 | 39,012 | 3,948,190 | 4,589,194 |
| Counter | 3 | 2 | 38,656 | 38,852 | 3,936,641 | 4,575,637 |
| leanVM Case A | 3 | 0 | 38,752 | 38,948 | 3,933,438 | 4,573,862 |
| ZisK | 0 | 0 | 38,784 | 38,980 | 3,937,955 | 4,579,083 |
| SP1 v2 | 1 | 0 | 38,848 | 39,044 | 3,931,579 | 4,573,923 |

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

```sh
run_checked make -j 1 ci PYTHON="$py"
run_checked make -j 1 osaka PYTHON="$py"
```

On the 24 GB Mac, the guard stopped an eight-worker workspace test
at 3.58 GiB during the second aggregate wiring check. The full suite
passed with a sampled 2.89 GiB peak using the following settings.
The prover benchmarks below use eight workers in fresh processes.

```sh
run_checked env STARKRYOSHKA_PROVER_THREADS=4 MallocLargeCache=0 \
  make -j 1 ci PYTHON="$py"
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

Eight prover workers on a shared 24 GB M4 Pro, release builds, fresh
output directories and a 3.5 GiB process-tree guard. Times are seconds.
Wall time includes registration and verification. CPU is user plus
system time from `wait4`. Forward runs put `0130278` first. Reverse runs
put the new binary first. Both columns use ordinary `prove()`, including
the fixed commitment inside SP1 n26. Case A starts from verified n20.

| Workload | Order | Baseline wall | New wall | Baseline CPU | New CPU |
|---|---|---:|---:|---:|---:|
| ZisK | Forward | 101.417 | 91.505 | 704.208 | 593.678 |
| ZisK | Reverse | 117.107 | 104.201 | 756.395 | 618.181 |
| Case A | Forward | 30.723 | 27.661 | 202.161 | 188.566 |
| Case A | Reverse | 33.221 | 28.919 | 210.808 | 193.949 |
| SP1 v2 | Forward | 555.895 | 273.757 | 2,431.707 | 1,892.832 |
| SP1 v2 | Reverse | 369.577 | 362.397 | 2,360.517 | 2,004.350 |

- **ZisK** averaged 109.262 → 97.853 s, down 10.44% wall and 17.03% CPU.
- **Case A** averaged 31.972 → 28.290 s, down 11.52% wall and 7.37% CPU.
- **SP1** averaged 462.736 → 318.077 s, down 31.26% wall and 18.68% CPU.
  Host load varied considerably. Wall savings were 50.75% forward and
  1.94% reverse. Two pairs cannot establish a stable wall-time gain
  of that magnitude.

**Opt-in SP1 reuse** took 240.553 s including registration in a separate
run adjacent to the 273.757 s strict run. The n26 proving calls alone
took 153.616 s with reuse and 183.530 s without it. Peak prover RSS
was 3.148 GiB with reuse and at most 3.017 GiB in the strict runs.
Allow 2.67 GiB of temporary disk for n26. On Unix, set `TMPDIR` to
disk-backed storage if the system temp directory uses memory.

The separate leanVM n26 harness took 263.436 s including guest opening
and registration, with 3.249 GiB peak RSS. All five final proofs matched
`b2804d4` byte for byte. Production, Counter and Case A also matched the
intermediate n19 proofs regenerated from that revision.
See the [stage breakdown](docs/architecture.md#cpu-measurements) for
the Case A prefix, SP1 registration, RSS and kernel comparisons.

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
count and sampled peak RSS. Time spent compiling and waiting for the
shared lock is excluded. Sampling can miss short peaks. The table above
used a separate scratch harness to record the OS high-water mark. The
SP1 command raises the harness cutoff above its 3 GiB default while
keeping the outer 3.5 GiB guard in force.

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
run_checked "$py" scripts/track_osaka.py
```

The manifest is read-only. Candidate snapshots go to scratch for review.
The release uses full optimization. A fast development build has a
different runtime identity and cannot pass the release pins.
