# Security and verification

The admission floor is **at least 129.0 interactive bits**. From the repository root
with Python 3.11+ and pytest, run

```sh
python3 -m pytest soundcalc/tests
make verifier
cargo test --release -p starkryoshka-gkr-keccak --features prover
```

[Soundcalc](../soundcalc/) sums exact error probabilities before rounding.
The floor covers the wrappers for ZisK, SP1, leanVM, leanPCS and GKR-Keccak.
The [Blueprint tests](../soundcalc/tests/test_gkr_keccak.py) cover powers of two
from B = 64 through 4096 for all three direct suites. The indexed
`BlueprintVk` tests cover those batches and index logs 16 through 26 at
Rate16, full N25 height and 124 equalities. This is a budget check.
Confirm that a new layout actually fits and account for its equality count.
The measured B = 2048 layout includes both openings and gives
129.047775325 bits.

## What the bounds assume

- WHIR uses the BCHKS25/Johnson interactive bounds and explicit grinding
  assumptions. BEEP uses the certified Dual-LP list bounds. Hash binding,
  Fiat–Shamir and upstream execution security remain separate assumptions.
  The wrapper does not upgrade a weaker guest proof or establish a concrete
  quantum random-oracle bound. See [route limitations](../docs/security.md).
- The experimental Full-ZK argument combines Theorem-1 commitment masking
  with Libra-style sumcheck masks. It relies on an ideal commitment and
  transcript model, rank and nondegeneracy conditions and fresh randomness.
  Reuse only public wiring. Keep witnesses out of constants, public inputs
  and specialization parameters. Use synthetic inputs pending further review.
  Read the [masking argument and abort conditions](../core/gkr-keccak/README.md).
- Pin the circuit or indexed verifying key and expected statement independently.
  Bind frontier counts, validate tree roots and enforce nullifier uniqueness
  in the application. The [registry guide](../contracts/) describes L1 checks.

## EIP-8288 leanPCS migration

Keep the application hash and circuit fixed. Choose the proof suite once in
the [SDK](../sdk/starkryoshka-sdk/), as in the [signature example](../sdk/starkryoshka-sdk/examples/pq_signature_verify.rs).

```rust
type Suite = starkryoshka_sdk::Poseidon2Goldilocks;
```

For a SHAKE-based leanPCS client replace the type with
`starkryoshka_sdk::Shake256_320`. The same change works from
`Poseidon2Rate4`. Both `circuit.prove::<Suite>` and
`circuit.preprocess::<Suite>` keep the same wiring. Regenerate proofs,
rebuild and pin any indexed keys and use a matching verifier. The suite
changes commitments and transcript challenges. It leaves the application's
Keccak mode, witness encoding and public statement unchanged.

Today's L1 path wraps supported Poseidon2 profiles through the RVM.
SHAKE targets the [leanPCS implementation](../core/leanpcs/) for prospective
native Ethereum support. A suite change alone cannot activate an EIP or
make a whole GKR proof a native PCS opening. Confirm the deployed ABI,
protocol revision, parameters and surrounding reduction before switching settlement.
