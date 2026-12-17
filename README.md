# starkryoshka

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
