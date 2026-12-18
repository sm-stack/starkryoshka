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
witness tree. Both production proofs replay in Rust and Wasm. Stage B
uses public mode in both cases. The Solidity verifier currently supports
the sextic reduction. Full outer EVM verification remains future work.

| Inner mode | Stage B cells | Stage B rows | Fast outer bytes | Production outer bytes | Interactive union bits |
| --- | ---: | ---: | ---: | ---: | ---: |
| NonZk | 101,552 | 98,080 | 13,016 | 53,272 | 128.525100 |
| Zk | 112,674 | 108,994 | 13,048 | 52,856 | 128.144608 |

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
