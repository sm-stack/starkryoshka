# Native Keccak SDK

`starkryoshka-sdk` re-exports the [binary circuit engine](../core/gkr-keccak/README.md)
and [three PCS profiles](../docs/leanpcs.md). The default `prover` feature
enables fresh proofs and public preprocessing. Set `default-features = false`
for a verifier that uses `no_std` and `alloc`.

## Run the examples

```sh
cargo run --release -p starkryoshka-sdk --example merkle_membership
cargo run --release -p starkryoshka-sdk --example shielded_transfer
cargo run --release -p starkryoshka-sdk --example pq_signature_verify
```

- [Membership](starkryoshka-sdk/examples/merkle_membership.rs) hashes a secret
  into a leaf and a domain-separated nullifier, then proves a depth-32 path.
- [Transfer](starkryoshka-sdk/examples/shielded_transfer.rs) binds a spent
  note to two output commitments and a public fee. The ledger must enforce
  root validity and prevent nullifier reuse.
- [Signature](starkryoshka-sdk/examples/pq_signature_verify.rs) authenticates
  a signing key in a Merkle tree and verifies a standard leanSPHINCS vector.
  One fixed circuit and verifying key cover every signature. The WOTS+C
  digits stay private.

## Choose a profile

The [membership example](starkryoshka-sdk/examples/merkle_membership.rs)
uses `Poseidon2Rate4` for fast indexed proving. It targets sub-second
client proofs on multicore CPUs after preprocessing. Actual timing depends
on circuit size, hardware and nonce search. `Poseidon2Goldilocks` (Rate16)
gives the smallest proofs. Both support RVM verification when the compiled
program fits N25. Use `Shake256_320` for native EIP-8288 verification.

## Choose how to verify

Compile a `CircuitBuilder` once. Supply private `Inputs.words` and `Inputs.bits`
in their respective declaration orders. Public words are a separate slice.
A digest contains four little-endian words. Assert every expected output.

| Mode | Prover | Verifier |
|---|---|---|
| Direct | `circuit.prove::<Suite>(&private, &public)` | `circuit.verify(&public, &proof)` |
| Indexed | `key.prove_succinct(&private, &public)` | `vk.verify_succinct(&public, &proof)` |

For indexed mode, call `circuit.preprocess::<Suite>()` once to get a
`BlueprintKey` and store its `key.vk()` independently. A verifier must trust
the circuit or the resulting `BlueprintVk` before accepting proofs. Use fresh
masks for each proof. The [API](starkryoshka-sdk/src/lib.rs) includes a
minimal example.

Send keys and proofs as `to_bytes()` and restore them with `from_bytes()`. The
[wrap server](../prover/prover-cuda/README.md#wrap-server) accepts both.

For L1 use, wrap the indexed proof with `BlueprintExecution::new_keccak` in the
RVM. Its `publicValuesHash` equals `starkryoshka_sdk::blueprint_keccak_hash(&public)`
and contracts recompute it with one Keccak-256 call. See the
[Solidity helpers](../contracts/README.md#keccak-256-public-inputs).
See [security](../security/) for the experimental masking
model and [contracts](../contracts/) for wrapping and registration.
