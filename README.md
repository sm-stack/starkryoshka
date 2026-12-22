# starkryoshka

## Phase 1 mini-circuit

The [Goldilocks circuit](docs/phase0-spec.md#phase-1d-2-mini-circuit)
proves one width-four Poseidon2 permutation with 12-bit range checks.
All four policies use one WHIR opening over 65,536 logical entries. ID 0
selects this demo only. It does not verify a zkVM proof. Both inputs and
outputs are public. Read the [privacy limits](docs/security-invariants.md#zero-knowledge)
before using masked mode.

Replay the saved fast fixtures without proving. The Wasm runner uses Node
and the Rust `wasm32-unknown-unknown` target.

```sh
cargo run --release -p starkryoshka-cli --no-default-features -- verify-e2e fast
make wasm-e2e
forge test --match-contract 'Wrapper(E2E|Negative)Test' -vv
```

To regenerate a case, use
`cargo run --release -p starkryoshka-cli -- emit-e2e fast direct-zk`.
Cases are `direct`, `direct-zk`, `tree` and `tree-zk`. The profiles are
`fast` (insecure, queries 4/3/2 and 8-bit grinding) and `n16` (generated
JBR schedule, queries 26/22/18 and grinding 26/24/24). Both keep the same
circuit, domain sizes and Keccak-256 commitments. The verifier pins the
profile and both policies. The fast Solidity subclasses live only in tests.

Run `make bench-e2e PROFILE=fast` to replace all four fast fixtures and
measure them. The separate, expensive production-schedule command is
`make bench-e2e PROFILE=n16`. It runs the CLI's `bench-e2e` subcommand,
times each child process with `/usr/bin/time -l` on macOS, replays the
new files with the release verifier built without prover features, calls
the Solidity ABI with `WRAPPER_N16=true` and prints runtime sizes.
Prover timing covers trace construction, commitments and proving.
Process peak RSS includes fixture serialization and replay. Each private
proof uses fresh OS entropy, so proof length and gas can change.

### Fast fixture measurements

One Apple M4 Pro run with the v3 circuit. These measurements apply only
to the checked-in test parameters. Sizes are bytes and include a separate
32-byte witness root in each total. Rust verification excludes JSON decoding.

| Setup | Mode | Prove (s) | Peak RSS (B) | Verify (ms) | Zerocheck | LogUp | WHIR | Total |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| DirectEval | NonZk | 2.160877792 | 880558080 | 2.067792 | 1536 | 6912 | 10520 | 19000 |
| DirectEval | Zk | 4.344769417 | 1086832640 | 8.945458 | 1584 | 7488 | 13816 | 22920 |
| CommittedTree L9 | NonZk | 3.298329292 | 1052295168 | 2.040125 | 1536 | 6912 | 12720 | 21200 |
| CommittedTree L9 | Zk | 6.813383209 | 1464991744 | 8.988958 | 1584 | 7488 | 16400 | 25504 |

Foundry measures gas around the external call, with cold helper contracts.
Transaction bytes include selector, ABI fields, dynamic length and padding.
Calldata uses 4/16 per zero/nonzero byte. Floors include 21,000 intrinsic
gas. Pectra uses 10/40 per byte and Glamsterdam models a uniform 64.
The floor is a lower bound on transaction cost, never an additional charge.

| Setup | Mode | Verify gas | Tx bytes | Calldata gas | Pectra | Pectra at 40/B | Glamsterdam |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| DirectEval | NonZk | 5883876 | 19172 | 272336 | 701840 | 787880 | 1248008 |
| DirectEval | Zk | 9140035 | 23108 | 365696 | 935240 | 945320 | 1499912 |
| CommittedTree L9 | NonZk | 5846804 | 21380 | 307556 | 789890 | 876200 | 1389320 |
| CommittedTree L9 | Zk | 9142597 | 25668 | 406560 | 1037400 | 1047720 | 1663752 |

### Production n16 measurements

Apple M4 Pro, v3 mini-circuit, 26/22/18 queries and 26/24/24-bit grinding.
The proof components and totals are in bytes. Each total includes the
32-byte root. The same timing and calldata conventions apply as above.

| Setup | Mode | Prove (s) | Peak RSS (B) | MiB | Verify (ms) | Root | Zerocheck | LogUp | WHIR | Total | KiB |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| DirectEval | NonZk | 48.50 | 829,456,384 | 791 | 2.52 | 32 | 1,536 | 6,912 | 47,640 | 56,120 | 54.80 |
| DirectEval | Zk | 40.33 | 1,158,725,632 | 1,105 | 9.19 | 32 | 1,584 | 7,488 | 53,176 | 62,280 | 60.82 |
| CommittedTree L9 | NonZk | 33.47 | 922,386,432 | 880 | 2.64 | 32 | 1,536 | 6,912 | 62,480 | 70,960 | 69.30 |
| CommittedTree L9 | Zk | 12.36 | 1,437,335,552 | 1,371 | 9.21 | 32 | 1,584 | 7,488 | 68,688 | 77,792 | 75.97 |

| Setup | Mode | Foundry verify gas | Tx bytes | Pectra | Pectra at 40/B | Glamsterdam |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| DirectEval | NonZk | 9,712,176 | 56,292 | 2,182,860 | 2,272,680 | 3,623,688 |
| DirectEval | Zk | 14,010,316 | 62,468 | 2,504,810 | 2,519,720 | 4,018,952 |
| CommittedTree L9 | NonZk | 10,237,469 | 71,140 | 2,773,720 | 2,866,600 | 4,573,960 |
| CommittedTree L9 | Zk | 14,582,111 | 77,956 | 3,123,190 | 3,139,240 | 5,010,184 |

For the production schedule, deploy the reviewed `GkrVerifier` and
`N16WhirVerifier(mode, root, data)`, then
`WrapperVerifier(mode, setup, gkr, pcs)`. Use zero root and zero data
address in DirectEval. In CommittedTree deploy `FrontierData` with the
16,384 raw frontier bytes for that mode. The constructor returns a STOP
prefix and the payload, so the deployed length is 16,385 bytes. The
PCS reconstructs the root and the wrapper checks the circuit-specific
root. Verify the helper implementations before pinning their addresses.

## Two-stage mini-circuit wrapper

The [off-chain wrapper](docs/phase0-spec.md#stage-a-inner-wrapper) uses
width-eight Proth191 Poseidon2 with 8 full and 57 partial rounds, four-way
Merkle trees and DirectEval. The [native Stage B circuit](docs/phase0-spec.md#stage-b-native-verifier)
fits n17 with one degree-six Zerocheck, no lookup and a single Keccak
witness tree. Rust, Wasm and [Solidity](contracts/src/StageBWrapperVerifier.sol)
verify both production policies with the same [compiled projection](docs/phase0-spec.md#compiled-stage-b-projection).
Stage B uses public mode in both cases. Its [two-round WHIR opening](docs/phase0-spec.md#stage-b-opening-and-transport)
uses folds 4 and 5, 18 and 15 queries and 26 and 24 bits of work.
The [GPU profiles](soundcalc/README.md#two-stage-profiles) are estimates.
Only the CPU profile is enabled for production verification.

### Verified Stage B EVM core

The [Tarn project](tarn/stage-b) implements the complete n17 verification
algorithm for both inner modes. Call [StageBTarnWrapperVerifier](contracts/src/StageBTarnWrapperVerifier.sol)
through `IWrapperVerifier`. It pins the shared runtime and checks the
ordered code hashes of the same immutable pages as the reference. The
packet between contracts adds no transaction calldata. **A direct call to
the raw core does not authenticate its program.**

Tarn verifies translation of the Lean entry to EVM. The algorithm,
Solidity facade and setup generator remain subject to review and testing.
See the [proof scope and packet layout](docs/phase0-spec.md#tarn-core-and-trust-boundary).

S3-B keeps a single degree-six Zerocheck and a single witness tree.
The new layout aligns the inner verifier's repeated operations and
contracts their wiring directly. The v4 transcript binds the layout
change. Each table column uses a real production proof. S2 and S3
share a schedule but have different roots, nonces and Merkle paths.

| Metric | NonZk S2 | NonZk S3 | Zk S2 | Zk S3 |
| --- | ---: | ---: | ---: | ---: |
| Live FMAs | 21,128 | 11,048 | 25,990 | 13,174 |
| Map B before headers | 164,608 | 61,888 | 200,160 | 72,896 |
| Data pages | 7 | 3 | 9 | 3 |
| Proof B | 47,712 | 47,360 | 47,648 | 47,744 |
| Tarn revm core gas | 5,979,231 | 4,715,181 | 6,786,001 | 5,152,317 |
| Tarn Foundry verify gas | 6,321,441 | 4,785,937 | 7,261,368 | 5,243,421 |
| Tarn Osaka receipt gas | 7,134,614 | 5,594,069 | 8,075,520 | 6,059,100 |
| Tarn standalone deploy gas | 40,024,672 | 18,300,864 | 47,827,608 | 20,684,579 |

The combined projection loop fell from 59.2% to 48.6% of core gas.
Cold verification fell 24.3% and 27.8%. The 3.8M and 4.3M Foundry
targets and 4.6M and 5.2M Osaka targets remain unmet. Three pages per
mode also exceed the two-page target. The pages alone exceed the 12M
standalone deployment budget.

Osaka receipts include intrinsic gas and calldata. Ratios use the
actual Pectra byte mix and the 64 gas/byte Glamsterdam estimate.

| S3 inner | Foundry Solidity | Foundry Tarn | Osaka Solidity | Osaka Tarn | Tarn / Pectra | Tarn / Glamsterdam |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| NonZk | 9,042,524 | 4,785,937 | 9,870,208 | 5,594,069 | 2.935× | 1.827× |
| Zk | 9,878,812 | 5,243,421 | 10,714,042 | 6,059,100 | 3.147× | 1.963× |

The shared Tarn runtime grew from 15,960 to 19,745 bytes and the
facade shrank from 2,420 to 1,516 bytes. There are no satellites.
`make tarn-ship` checked 70 proof modules, confirmed exactly
`[propext, Quot.sound]`, rejected two altered runtimes and passed
`leanchecker --fresh`. See the [deployment breakdown](docs/phase0-spec.md#solidity-and-tarn-measurements)
and [comparison with two LogUp bus placements](docs/phase0-spec.md#compiled-stage-b-projection).

Use the checked-in Solidity export for Foundry and CI. The CI drift check
compares the Lean and manifest fingerprint, runtime SHA-256 and facade
Keccak pin. To repeat the full proof and regenerate the export, put
Tarn v0.1.0-beta.1 and Lean 4.36.0 on PATH. The release target packs both
production fixtures, runs the optimizer and `tarn ship`, then exports the
constructor containing the verified runtime. The new path uses assembly
only in Tarn's generated constructor. The facade uses Solidity 0.8.28.

```sh
forge test --match-contract 'StageBTarn(E2E|Negative)Test' -vv
make tarn-osaka
make tarn-ship
(cd tarn/stage-b && tarn profile)
```

### Production comparison

DirectEval, Apple M4 Pro, 12 cores and 24 GB RAM. The one-stage rows
use the Phase 1 n16 measurements above. The two-stage rows use an n16
inner circuit and a public n17 outer circuit. Only the outer proof goes
to L1. The first time in each pair is the original Stage A measurement.
The second is a fresh Stage B run on that same production inner proof.
Both include grinding. Peak RSS is the larger of the two separate process
peaks. Two-stage Rust verification averages ten replays of the outer proof.
Fresh masks and the number of grinding attempts affect timings.

| Path | Mode | Prove s | Peak RSS B | Rust ms | Proof B | KiB | Foundry verify gas | JBR union bits |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| One stage n16 | NonZk | 48.50 | 829,456,384 | 2.52 | 56,120 | 54.80 | 9,712,176 | 128.251214 |
| One stage n16 | Zk | 40.33 | 1,158,725,632 | 9.19 | 62,280 | 60.82 | 14,010,316 | 128.075425 |
| Two stages n17 | NonZk | 119.652 + 46.548 | 2,350,940,160 | 0.487 | 47,360 | 46.25 | 9,042,524 | 128.602930 |
| Two stages n17 | Zk | 174.199 + 59.150 | 2,463,678,464 | 0.525 | 47,744 | 46.625 | 9,878,812 | 128.204018 |

| Path | Mode | Tx B | Pectra actual mix | Pectra at 40/B | Glamsterdam at 64/B |
| --- | --- | ---: | ---: | ---: | ---: |
| One stage n16 | NonZk | 56,292 | 2,182,860 | 2,272,680 | 3,623,688 |
| One stage n16 | Zk | 62,468 | 2,504,810 | 2,519,720 | 4,018,952 |
| Two stages n17 | NonZk | 47,524 | 1,905,700 | 1,921,960 | 3,062,536 |
| Two stages n17 | Zk | 47,908 | 1,925,620 | 1,937,320 | 3,087,112 |

The outer proofs save 8,760 and 14,536 bytes over one stage.
The table above uses the Solidity reference for every Foundry call.
The S3 outer prover uses the same streaming schedule as S1 and S2.
The new tag and root change the query paths and nonce search. Timings
are single runs with some concurrent compilation.

| Inner | S2 outer s | S2 RSS B | S3 outer s | S3 RSS B | Terminal fields sent | Terminal bytes saved |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| NonZk | 33.481 | 1,553,907,712 | 46.548 | 1,553,383,424 | 233 of 256 | 552 |
| Zk | 27.024 | 1,566,720,000 | 59.150 | 1,561,296,896 | 249 of 256 | 168 |

The floors include 21,000 gas. Actual 4/16 calldata charges are
753,880 and 761,848 gas. Foundry forwards 15.5M gas with cold helpers.
The Osaka runs use `--hardfork osaka --enable-tx-gas-limit`.
The interactive JBR bounds assume the documented grinding model.
Generic classical collision security is capped at 128 bits by Keccak-256.

| Deployed component | Runtime bytes |
| --- | ---: |
| GkrVerifier (shared) | 14,072 |
| WrapperVerifier (one stage) | 14,147 |
| N16WhirVerifier (one stage) | 18,319 |
| StageBWrapperVerifier | 3,199 |
| StageBWhirVerifier | 18,108 |
| StageBProjection | 3,389 |
| NonZk data pages | 2 × 24,576 + 12,928 |
| Zk data pages | 2 × 24,576 + 23,936 |

See [deployment](docs/phase0-spec.md#fixed-data-and-deployment) for page
encoding and the two compiler profiles. Each full data page reaches
EIP-170 exactly. The setup requires several deployment transactions.
The verification transaction uses the same four-argument ABI as Phase 1.

Run the on-chain measurements or produce a fresh pair in a scratch
directory. Replace `zk` with `nonzk` for the public policy.

```sh
forge test --match-contract 'StageB(E2E|Negative)Test' -vv
cargo build --release -p starkryoshka-wrapper-core --features prover --example bench_stages
mkdir -p .context/tmp/bench
/usr/bin/time -l target/release/examples/bench_stages .context/tmp/bench a zk
/usr/bin/time -l target/release/examples/bench_stages .context/tmp/bench b zk
```

To reproduce just the S3 outer measurement, use the production inner fixtures
as inputs to the release binary above. The byte comparisons check the
complete outer proofs, including both nonces and Merkle openings.

```sh
mkdir -p .context/tmp/s3-replay
for mode in nonzk zk
do
    cp "crates/wrapper-core/tests/stage_a_vectors/$mode.bin" ".context/tmp/s3-replay/a-$mode.bin"
    /usr/bin/time -l target/release/examples/bench_stages .context/tmp/s3-replay b "$mode"
    cmp ".context/tmp/s3-replay/b-$mode.bin" "crates/wrapper-core/tests/stage_b_vectors/$mode.bin"
done
```

Replay the two production proofs with operation counters, run the fast
provers, or generate fresh proofs with 26/24-bit work. The last command
can take several minutes. `make wasm-e2e` also replays all four production
proofs with the verifier built without prover features.

```sh
cargo test --release -p starkryoshka-wrapper-core --features metrics --test stage_a -- --nocapture
cargo test --release -p starkryoshka-wrapper-core --all-features --test stage_a fast -- --nocapture
cargo test --release -p starkryoshka-wrapper-core --all-features --test stage_a -- --ignored --nocapture
```

Run the outer prover on the saved production Stage A inputs with the
test-only schedule or production grinding.

```sh
cargo test --release -p starkryoshka-wrapper-core --all-features --test stage_b -- --nocapture
cargo test --release -p starkryoshka-wrapper-core --all-features --test stage_b -- --ignored --nocapture
```

## Standalone WHIR

See the [protocol and wire format](docs/phase0-spec.md#whir-transcript-and-compact-proof)
and [security limits](docs/security-invariants.md). The PCS verifies public
multilinear evaluations and an optional sparse linear claim. The enclosing zkVM verifier is still separate.

Run `make ci` to replay the saved vectors in Rust and Foundry. To regenerate
a single vector or measure verification, run the following from the root.

```sh
cargo run --release -p starkryoshka-cli -- emit-whir n16
cargo run -p starkryoshka-cli --no-default-features -- verify-whir
forge test --match-contract WhirParityTest -vv
```

`n16` and `n16-private` use the generated schedule with 26/24/24-bit grinding.
`fast`, `private`, `single` and `full` are insecure test cases. Each command
to emit a profile replaces its corresponding JSON fixture. Private generation
uses fresh OS entropy. Only replay of saved private bytes is deterministic.
The benchmark times commitment and proof generation on synthetic tables,
excluding claim preparation, serialization to JSON and verifier replay.

## Unified GKR and WHIR

The [Phase 1D-1 fixtures](crates/cli/src/unified.rs) use 4096 rows and
16 columns of capacity. Zerocheck and LogUp-GKR share one n16 WHIR proof.
The private cases pack 283 independent mask coefficients before commitment.
Run the following to replay the four fixtures and inspect the projections.

```sh
cargo run -p starkryoshka-cli --no-default-features -- verify-unified
forge test --match-contract UnifiedTest -vv
make soundcalc
```

Regenerate a fixture with
`cargo run --release -p starkryoshka-cli -- emit-unified single-private`.
The other profiles are `single`, `dual` and `dual-private`. Omitting the
profile regenerates all four. These synthetic tests use production grinding
and public inputs. See the [privacy limits](docs/security-invariants.md#zero-knowledge)
before using private mode.
