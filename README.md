# starkryoshka

## Phase 1 mini-circuit

The [Goldilocks circuit](docs/phase0-spec.md#phase-1d-2-mini-circuit)
proves one width-twelve Goldilocks Poseidon2 permutation natively, with
no limb decomposition and no lookup.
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

The Phase 1 tables in this section were measured on Proth191 at `b66be7f`.
The regenerated G2 fixtures have different sizes. Their timing and gas
measurements are pending.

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

Step G2 moves both stages to Goldilocks³, using $p=2^{64}-2^{32}+1$ and
the cubic extension $X^3-X-1$. The [off-chain wrapper](docs/phase0-spec.md#stage-a-inner-wrapper)
uses width-sixteen Goldilocks Poseidon2 with rate 12, four-way Merkle trees
and DirectEval. WHIR round 0 commits base-field leaves of 8 B and later
rounds commit extension leaves of 24 B. The [native Stage B circuit](docs/phase0-spec.md#stage-b-native-verifier)
fits n17 with one degree-eight Zerocheck $X^7+AB-Y=0$. It needs no limb
decomposition, no lookup and a single Keccak witness tree. Rust and
`#![no_std]` Wasm verify both production policies with the same
[compiled projection](docs/phase0-spec.md#compiled-stage-b-projection).
Stage B uses public mode in both cases. Its [two-round WHIR opening](docs/phase0-spec.md#stage-b-opening-and-transport)
uses $b_0=12$, folds 5 and 4, 18 and 14 queries and 26 and 24 bits of work.

The Solidity verifiers, the Tarn core and the Foundry harnesses still
implement the Proth191 S3 protocol archived at `b66be7f`. Step G3 ports
them. Until then every gas figure below is a Proth191 measurement, and
the on-chain path does not accept Goldilocks proofs.

| Metric | NonZk Proth191 S3 | NonZk Goldilocks³ G2 | Zk Proth191 S3 | Zk Goldilocks³ G2 |
| --- | ---: | ---: | ---: | ---: |
| Stage B cells of 131,072 | 101,618 | 111,785 | 112,740 | 117,410 |
| Stage B rows | 98,146 | 105,907 | 109,060 | 111,170 |
| Active 512-slot blocks of 256 | 233 | 223 | 249 | 256 |
| Projection live FMAs | 11,048 | 14,877 | 13,174 | 16,418 |
| Map bytes before headers | 61,888 | 68,928 | 72,896 | 77,952 |
| Data pages of 24,512 B | 3 | 3 | 3 | 4 |
| L1 proof B | 47,360 | 39,168 | 47,744 | 39,800 |
| Composed JBR bits | 128.602930 | 129.151634 | 128.204018 | 128.445877 |

Each live FMA in the Goldilocks projection is an extension-field
multiply-add. The Zk map exceeds the three-page
target by 138 of 2,436 words.

### Verified Stage B EVM core (Proth191 S3)

The following describes the archived Proth191 deployment. The
[Tarn project](tarn/stage-b) implements the complete Proth191 n17
verification algorithm for both inner modes. Call [StageBTarnWrapperVerifier](contracts/src/StageBTarnWrapperVerifier.sol)
through `IWrapperVerifier`. It pins the shared runtime and checks the
ordered code hashes of the same immutable pages as the reference. The
packet between contracts adds no transaction calldata. **A direct call to
the raw core does not authenticate its program.**

Tarn verifies translation of the Lean entry to EVM. The algorithm,
Solidity facade and setup generator remain subject to review and testing.
See the [proof scope and packet layout](docs/phase0-spec.md#tarn-core-and-trust-boundary).

| Proth191 metric | NonZk S2 | NonZk S3 | Zk S2 | Zk S3 |
| --- | ---: | ---: | ---: | ---: |
| Tarn revm core gas | 5,979,231 | 4,715,181 | 6,786,001 | 5,152,317 |
| Tarn Foundry verify gas | 6,321,441 | 4,785,937 | 7,261,368 | 5,243,421 |
| Tarn Osaka receipt gas | 7,134,614 | 5,594,069 | 8,075,520 | 6,059,100 |
| Tarn standalone deploy gas | 40,024,672 | 18,300,864 | 47,827,608 | 20,684,579 |

Osaka receipts include intrinsic gas and calldata.

| Proth191 S3 inner | Foundry Solidity | Foundry Tarn | Osaka Solidity | Osaka Tarn |
| --- | ---: | ---: | ---: | ---: |
| NonZk | 9,042,524 | 4,785,937 | 9,870,208 | 5,594,069 |
| Zk | 9,878,812 | 5,243,421 | 10,714,042 | 6,059,100 |

Use the checked-in Solidity export for Foundry and CI. The CI drift check
compares the Lean and manifest fingerprint, runtime SHA-256 and facade
Keccak pin. To repeat the full proof and regenerate the export, put
Tarn v0.1.0-beta.1 and Lean 4.36.0 on PATH.

```sh
forge test --match-contract 'StageBTarn(E2E|Negative)Test' -vv
make tarn-osaka
make tarn-ship
(cd tarn/stage-b && tarn profile)
```

### Production comparison

DirectEval, Apple M4 Pro, 12 cores and 24 GB RAM. The two-stage rows use
an n16 inner circuit and a public n17 outer circuit. Only the outer proof
goes to L1. Each time pair is Stage A followed by Stage B on that same
inner proof, and both include grinding. Peak RSS is the larger of the two
process peaks. Rust verification averages ten replays of the outer proof.

The Goldilocks³ rows are single runs on an idle machine. Stage B is
deterministic and reproduced the checked-in vectors byte for byte.
The NonZk Stage A rerun also matched its vector. Zk Stage A draws fresh
masks, so its rerun took 65.079 s for a different 48,872-byte proof.
The Stage B Zk row wraps the checked-in 49,352-byte inner proof.

| Path | Mode | Prove s | Peak RSS B | Rust ms | Proof B | KiB | JBR union bits |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Proth191 one stage n16 | NonZk | 48.50 | 829,456,384 | 2.52 | 56,120 | 54.80 | 128.251214 |
| Proth191 one stage n16 | Zk | 40.33 | 1,158,725,632 | 9.19 | 62,280 | 60.82 | 128.075425 |
| Proth191 S3 two stages | NonZk | 119.652 + 46.548 | 2,350,940,160 | 0.487 | 47,360 | 46.25 | 128.602930 |
| Proth191 S3 two stages | Zk | 174.199 + 59.150 | 2,463,678,464 | 0.525 | 47,744 | 46.625 | 128.204018 |
| Goldilocks³ G2 two stages | NonZk | 22.611 + 39.494 | 951,451,648 | 0.656 | 39,168 | 38.25 | 129.151634 |
| Goldilocks³ G2 two stages | Zk | 65.079 + 25.346 | 1,642,659,840 | 0.700 | 39,800 | 38.867 | 128.445877 |

Proving is 2.68 and 2.58 times faster than the Proth191 S3 sums. Peak
RSS falls by 59% and 33%. The outer proofs are 8,192 and 7,944 bytes
smaller. Rust verification is 35% and 33% slower because the projection
has more FMAs and each one multiplies in the extension field.

Transaction bytes add 164 ABI bytes to the word-padded proof. The floors
include 21,000 gas. Pectra uses 40 gas per byte and Glamsterdam models a
uniform 64. A floor is a lower bound on transaction cost.

| Path | Mode | Tx B | Pectra at 40/B | Glamsterdam at 64/B |
| --- | --- | ---: | ---: | ---: |
| Proth191 S3 two stages | NonZk | 47,524 | 1,921,960 | 3,062,536 |
| Proth191 S3 two stages | Zk | 47,908 | 1,937,320 | 3,087,112 |
| Goldilocks³ G2 two stages | NonZk | 39,332 | 1,594,280 | 2,538,248 |
| Goldilocks³ G2 two stages | Zk | 39,972 | 1,619,880 | 2,579,208 |

The interactive JBR bounds assume the documented grinding model.
Generic classical collision security is capped at 128 bits by Keccak-256.

Produce a fresh pair in a scratch directory. Replace `zk` with `nonzk`
for the public policy.

```sh
cargo build --release -p starkryoshka-wrapper-core --features prover --example bench_stages
mkdir -p .context/tmp/bench
/usr/bin/time -l target/release/examples/bench_stages .context/tmp/bench a zk
/usr/bin/time -l target/release/examples/bench_stages .context/tmp/bench b zk
```

To reproduce just the outer measurement, use the production inner vectors
as inputs. The byte comparisons check the complete outer proofs,
including both nonces and Merkle openings.

```sh
mkdir -p .context/tmp/b-replay
for mode in nonzk zk
do
    cp "crates/wrapper-core/tests/stage_a_vectors/$mode.bin" ".context/tmp/b-replay/a-$mode.bin"
    /usr/bin/time -l target/release/examples/bench_stages .context/tmp/b-replay b "$mode"
    cmp ".context/tmp/b-replay/b-$mode.bin" "crates/wrapper-core/tests/stage_b_vectors/$mode.bin"
done
```

Replay the production proofs with operation counters, run the fast
provers, or generate fresh proofs with 26/24-bit work. `make wasm-e2e`
also replays all four production proofs with the verifier built without
prover features.

```sh
cargo test --release -p starkryoshka-wrapper-core --features metrics --test stage_a -- --nocapture
cargo test --release -p starkryoshka-wrapper-core --all-features --test stage_a -- --nocapture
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
