# Verify a wrapped proof on Ethereum

All five routes share one logical verifier deployment. The
[registry](../tarn/stage-b-vmless/contracts/registry/ProgramChainRegistry.sol)
authenticates program chains and calls [Dispatch](../tarn/stage-b-vmless/contracts/Dispatch.sol),
which checks the Stage B reduction and opening. The
[cold Osaka replay](../core/stage-b-core-pcs/fixtures/osaka.json) measures about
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
The [CLI](../core/cli/src/main.rs) and [fixture metadata](../core/stage-b-core-pcs/fixtures/)
illustrate the statements. The replay uses VM IDs 0 for ZisK, 1 for SP1,
and 3 for leanVM, leanPCS and GKR-Keccak. Never infer a chain from VM ID alone.

## Core encoding

The registry calls `IStarkryoshkaCore.verify(bytes)` at the **Dispatch address**.
Its single ABI bytes argument is `abi.encodePacked(uint256(vmId), chainKey, expectedHash, proof)`.
The first three words occupy 96 bytes. The hashed statement uses the same fields
with a one-byte VM ID (65 bytes total). Require a successful call returning
exactly 32 bytes encoding integer 1. The registry performs this check and pins
the core code hash. See the [canonical interfaces](../tarn/stage-b-vmless/contracts/registry/IProgramChainRegistry.sol).

Reusing this deployment removes per-app L1 verifier deployment and verifier
audit work. Review the circuit, public input encoding, registration policy
and application state transitions separately. A new SDK circuit needs
a compatible wrapper and registered key before L1 use.
