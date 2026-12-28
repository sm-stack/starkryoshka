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

Release examples built from `2ca2306` and the current sources used
eight private prover workers on a shared 24 GB M4 Pro. Each run started
in a fresh directory and verified all generated layers. The forward
pair ran the baseline first. The reverse pair ran the new binary first.
Times are seconds, including registration and verification. CPU is the
prover's user plus system time from `wait4`. Both runs in each pair
used the same 3.5 GiB guard.

| Workload | Order | Baseline wall | New wall | Baseline CPU | New CPU |
|---|---|---:|---:|---:|---:|
| ZisK n22 through n17 | Forward | 132.736 | 149.461 | 776.917 | 738.886 |
| ZisK n22 through n17 | Reverse | 118.844 | 111.312 | 757.661 | 724.367 |
| Case A from n20 input | Forward | 31.449 | 30.745 | 212.508 | 204.434 |
| Case A from n20 input | Reverse | 31.441 | 29.850 | 208.727 | 200.415 |
| SP1 v2 n26 through n17 | Forward only | 530.547 | 399.166 | 3,010.235 | 2,395.982 |

- **SP1** used 24.76% less wall time and 20.41% less CPU in one pair. n26 went from
  392.874 to 284.315 s. Peak prover RSS rose from 2.411 to 3.120 GiB.
  The maximum sampled process tree was 3.14 GiB. Allow another 2.67 GiB
  of temporary disk space for n26.
- **Case A** averaged 3.65% less wall time and 3.89% less CPU. These
  measurements start with the verified n20 fixture and cover n19 and
  n17. Peak prover RSS was 0.783 GiB.
- **ZisK** averaged 4.65% less CPU and 3.65% more wall time. The wall
  result changed sign with run order. Peak prover RSS went from
  1.274 to 1.191 GiB. There is no consistent wall-time win here.

A separate Case A regeneration verified n26 in 246.292 s, n24 in
31.583 s and n20 in 21.752 s. The n26 harness took 320.119 s including
guest opening and registration, with 3.112 GiB peak prover RSS.
All five final proofs matched `b2804d4` byte for byte. The three core
proofs missing from that revision's fixtures were also compared against
fresh outputs from a build of that revision.

These small samples include shared-host scheduling noise. See the
[stage breakdown](docs/architecture.md#cpu-measurements) for the
individual layer timings and kernel comparisons.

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
