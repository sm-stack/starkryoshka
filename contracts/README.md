# Verify a wrapped proof on Ethereum

All eight test routes share one verifier deployment. The
[registry](../tarn/l1-verifier/contracts/registry/ProgramChainRegistry.sol)
authenticates program chains and calls [Dispatch](../tarn/l1-verifier/contracts/Dispatch.sol),
which checks the L1 reduction and opening. The
[cold Osaka replay](../core/l1-verifier/fixtures/osaka.json) measures about
4.57M gas per transaction including calldata, excluding deployment and registration.

## Application call

Import [IStarkryoshkaVerifier](src/IStarkryoshkaVerifier.sol) and pin a trusted registry
address, VM ID, chain index and inner key. Governance adds the program chain.
Anyone can register an inner key for that chain. Registration order determines the index.

```solidity
// Compute expectedHash from the application's actual public values.
require(registry.verifyFor(vmId, chainIndex, innerKey, expectedHash, proof));
```

Supply only the wrapped proof bytes (strictly below 40,000 bytes).
Failures revert. The alternative registry call `verify` takes the registered
chain key and returns the chain index and canonical inner key. Check both.
The [CLI](../core/cli/src/main.rs) and [fixture metadata](../core/l1-verifier/fixtures/)
illustrate the statements. The replay uses VM IDs 0 for ZisK, 1 for SP1,
and 3 for the remaining routes, including the SDK blueprint. Never infer a chain from VM ID alone.

## Core encoding

The registry calls `IStarkryoshkaCore.verify(bytes)` at the **Dispatch address**.
Its single ABI bytes argument is `abi.encodePacked(uint256(vmId), chainKey, expectedHash, proof)`.
The first three words occupy 96 bytes. The hashed statement uses the same fields
with a one-byte VM ID (65 bytes total). Require a successful call returning
exactly 32 bytes encoding integer 1. The registry performs this check and pins
the core code hash. See the [canonical interfaces](../tarn/l1-verifier/contracts/registry/IProgramChainRegistry.sol).

Reusing this deployment removes per-app L1 verifier deployment and verifier
audit work. Review the circuit, public input encoding, registration policy
and application state transitions separately. A new SDK circuit needs
a compatible wrapper and registered key before L1 use.

## Local Osaka tests

Run `forge test --root contracts -vv` from the repository root. The suite
deploys the reduction, opening, Dispatch and registry once for all eight
routes. It measures `verifyFor` with `gasleft()` in the calling contract.
The numbers include ABI encoding and reflect account warming within one
test transaction. The cold replay above measures separate transactions.

Dispatch and ProgramChainRegistry import generated files by relative path.
The suite compares both local sources byte for byte with their frozen
originals before deployment. Symlinks supply the registry dependencies
and preserve the original compiler paths for Dispatch. The libraries under
`test/generated/` contain the pinned Tarn creation code.
The registry constructor checks all four verifier runtime hashes and the
Dispatch runtime hash. The test also compares deployed code hashes directly
with the frozen manifest. The compiler targets Prague with solc 0.8.28 and
Foundry executes the tests on Osaka.

The SDK example uses the same verification path as the other fixtures.
To regenerate its three compact files from a fresh masked client proof, run
`cargo test --locked --release -j 1 -p starkryoshka-l1-verifier --features prover --lib generate_sdk_blueprint_chain -- --ignored --nocapture`.
This opt-in test generates all five stages and verifies the outer proof
before writing the statement, registration JSON and proof.
