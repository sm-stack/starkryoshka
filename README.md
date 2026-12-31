# Starkryoshka

**Universal post-quantum L1 proof wrapper.** Prove a native Keccak circuit or
wrap an external proof for one Ethereum verifier. The five routes share a
hash-based recursion engine, an RTX 5090 CUDA prover and a registered L1
verification path costing about **4.57M gas** per cold Osaka transaction.

| Start here | What you can build |
|---|---|
| [Native SDK](sdk/) | Full-ZK Keccak circuits for membership, shielded notes and post-quantum signatures. Verify directly or preprocess public wiring once. |
| [External adapters](adapters/) | Wrap SP1, ZisK, leanVM or leanPCS proofs through the same RVM. |

Both paths finish at the [universal verifier](contracts/). A new application
can register a compatible program chain and key without deploying its own
verifier. For circuits wrapped with `BlueprintExecution::new_keccak`, contracts
can recompute `publicValuesHash` with one Keccak-256 call through the
[Solidity helpers](contracts/README.md#keccak-256-public-inputs). The default
`BlueprintExecution::new` uses Poseidon2 instead.
Review the circuit and its public inputs separately.

## Quickstart

From the repository root with stable Rust and Make, prove and verify a
depth-32 membership statement, then replay the L1 fixtures.

```sh
cargo run --release -p starkryoshka-sdk --example merkle_membership
make verifier
```

Expect seven passing replays, including two generic machine fixtures.
In the [membership example](sdk/starkryoshka-sdk/examples/merkle_membership.rs),
the verifier supplies the expected root and nullifier as eight public words.

```rust
use starkryoshka_sdk::{KeccakMode, Poseidon2Goldilocks, merkle_membership};
let circuit = merkle_membership(32, KeccakMode::Keccak256).map_err(|_| "compile")?;
let proof = circuit.prove::<Poseidon2Goldilocks>(&private, &public).map_err(|_| "prove")?;
circuit.verify(&public, &proof).map_err(|_| "verify")?;
```

The [circuit builder](core/gkr-keccak/README.md#circuit-builder) supports batches
of up to 65,536 rows. Indexed proofs share a single WHIR opening for the
masked witness and public wiring.

Try the [transfer](sdk/starkryoshka-sdk/examples/shielded_transfer.rs) or
[signature](sdk/starkryoshka-sdk/examples/pq_signature_verify.rs) example next.

## Measured performance

| M4 Pro, eight threads | Direct proof | Indexed proof |
|---|---:|---:|
| Depth-32 client | ~78–111 ms | — |
| Large client, B = 2048 | ~0.45–0.75 s | ~0.69 s |

The large circuit combined about 1,440 Keccak-f permutations, leanSPHINCS
and depth-64 trees. It was measured with the earlier signature circuit that
was specialized to one digit schedule. The indexed time is the median of five
Rate16 proofs on a shared host, excluding preprocessing.

`verify_lean_sphincs` is now a fixed circuit. One verifying key and
`programVkey` cover every leanSPHINCS:160-v1 signature, and the WOTS+C digits
stay private. A signature takes 2,045 permutations (B = 4096). Combined with
seven depth-64 paths and a depth-64 frontier, the 2,557-permutation
[indexed verifier test](core/gkr-keccak/README.md#indexed-blueprint-verification)
uses 410,331 of 524,288 RVM N25 rows with the paired Rate16 opening.

| Registered route | RTX 5090 warm wrapping | Cold Osaka receipt |
|---|---:|---:|
| `zisk` | 0.76 s | 4,578,734 gas |
| `gkr-keccak` | 0.97 s | 4,574,755 gas |
| `leanvm` | 0.99 s | 4,568,464 gas |
| `leanpcs` | 0.98 s | 4,566,299 gas |
| `sp1` | 1.64 s | 4,573,487 gas |

Wrapping times are warm five-stage totals, excluding preparation, measured at
`2907bb0` on an RTX 5090 with a 5.1 GHz 16-vCPU host. Four concurrent wraps
(`cuda-prove --route leanpcs --concurrent 4`) reached 1.06 proofs/s there.
Host speed matters: with a 3.2 GHz host, [PR #5](https://github.com/sm-stack/starkryoshka/pull/5)
measured 0.77 s for `zisk`, 1.01 s for `gkr-keccak`, `leanvm` and `leanpcs`,
1.62 s for `sp1`, and 1.04 proofs/s.

Client proving and [GPU wrapping](prover/prover-cuda/README.md) are separate
measurements. The [Osaka receipts](core/l1-verifier/fixtures/osaka.json)
include calldata and the transaction base cost. Registration and deployment
are excluded. The pinned GKR route wraps a depth-32 membership client.

## Repository map

```text
sdk/         Native Rust API and three runnable examples
adapters/    zkVM verifiers, membership and public statements
core/        RVM, GKR, WHIR, leanPCS, L1 verifier and verification CLI
prover/      Standalone CUDA and CPU instruction-set backends
contracts/   Solidity interfaces, Keccak-256 public inputs and integration guide
formal/      Lean 4 proofs for GKR-Keccak and the RVM aggregates, no Mathlib
security/    Assumptions, verification steps and leanPCS migration
soundcalc/   Exact interactive error budgets and regression tests
tarn/        Frozen L1 verifier, registry and Lean proofs
```

## Security and reproducibility

Use synthetic inputs. The Full-ZK argument is conditional. The **129-bit
interactive wrapper floor** excludes upstream execution assumptions and
a concrete quantum Fiat–Shamir reduction. Read the [security guide](security/)
before relying on a proof. See [architecture](docs/architecture.md) and
[route details, benchmarks and reproduction](docs/reproduction.md) for
the pinned statements, deployment checks and release procedure.
