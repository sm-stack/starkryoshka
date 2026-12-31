# Verify a wrapped proof on Ethereum

One verifier deployment serves every route: the eight single chains of the tests
and the aggregates of two and of four statements. The
[registry](../tarn/l1-verifier/contracts/registry/ProgramChainRegistry.sol)
authenticates program chains and calls [Dispatch](../tarn/l1-verifier/contracts/Dispatch.sol),
which checks the L1 reduction and opening. The
[cold Osaka replay](../core/l1-verifier/fixtures/osaka.json) of seven single
chains measures about 4.57M gas per transaction including calldata, excluding
deployment and registration. An aggregate costs [about as much](../docs/reproduction.md#cold-osaka-replay),
whether it covers two statements or four.

## Application call

Import [IStarkryoshkaVerifier](src/IStarkryoshkaVerifier.sol) and pin a trusted registry
address, VM ID, chain index and inner key. Governance adds the program chain.
Anyone can register an inner key for that chain. Registration order determines the index.

```solidity
// Excerpt. Compute expectedHash from the application's actual public values.
require(registry.verifyFor(vmId, chainIndex, innerKey, expectedHash, proof));
```

Supply only the wrapped proof bytes (strictly below 40,000 bytes).
Failures revert. The alternative registry call `verify` takes the registered
chain key and returns the chain index and canonical inner key. Check both.
The [CLI](../core/cli/src/main.rs) and [fixture metadata](../core/l1-verifier/fixtures/)
illustrate the statements. The VM IDs are 0 for ZisK, 1 for SP1, 4 for an
[aggregate](#aggregates) and 3 for all other routes, including the SDK blueprint.
Never infer a chain from VM ID alone.

## Keccak-256 public inputs

A circuit wrapped with `BlueprintExecution::new_keccak` exposes the Keccak-256
digest of its public words, which contracts recompute without Poseidon2:

```text
publicValuesHash = keccak256("starkryoshka/blueprint/keccak/v1" || word_0 || word_1 || ...)
```

Each word takes eight little-endian bytes in declaration order.
[StarkryoshkaPublic](src/StarkryoshkaPublic.sol) encodes integers with `word64`.
A `bytes32` digest is packed as is, without any byte swap.
[StarkryoshkaApp](src/StarkryoshkaApp.sol) pins the registry, VM ID, chain index and inner key:

```solidity
// Abbreviated: the imports and the constructor are left out.
contract Tree is StarkryoshkaApp {
    uint96 public immutable limit;
    bytes32 public root;
    uint64 public count;
    // constructor: sets the limit and initial tree, and passes the pins to StarkryoshkaApp.

    function append(bytes32 newRoot, bytes calldata proof) external {
        bytes memory payload = abi.encodePacked(
            StarkryoshkaPublic.word64(uint64(limit)), // public_word96, low word first
            StarkryoshkaPublic.word64(uint64(limit >> 64)),
            StarkryoshkaPublic.word64(count),
            root,
            newRoot
        );
        _verifyKeccakPublic(payload, proof);
        root = newRoot;
        ++count;
    }
}
```

Take policy values such as `limit` from contract state, not from the caller.
If several deployments can share the same pins and state, also make
`block.chainid` and `address(this)` public inputs of the circuit.

`_verifyKeccakWords` accepts raw `uint64` words instead. Rust applications get
the same digest from `starkryoshka_sdk::blueprint_keccak_hash`. The public hash
is part of the wrapped program, so both modes of one circuit have different
inner keys and program chains. See the
[demo application](test/StarkryoshkaApp.t.sol) for a complete flow with a real proof.

## Aggregates

One proof can cover two statements or four. Each size has one registered chain
that is the same for every batch: VM ID 4, two `programs` and the inner key
`AggregatePublic.AGGREGATE_VKEY`. Register that key, not zero.

| Leaves | Programs of the chain | Consumer |
|---:|---|---|
| 2 | [aggregate.json](../core/l1-verifier/fixtures/aggregate.json) | [StarkryoshkaAggregateApp](src/StarkryoshkaAggregateApp.sol) |
| 4 | [aggregate4.json](../core/l1-verifier/fixtures/aggregate4.json) | [StarkryoshkaAggregate4App](src/StarkryoshkaAggregate4App.sol) |

[AggregatePublic](contracts/src/AggregatePublic.sol) computes the public values
hash from the ordered leaves:

```solidity
// Excerpt. The caller fills `leaves` and pins `registry` and `aggregateIndex`.
AggregatePublic.Leaf[] memory leaves; // (vmId, chainKey, publicValuesHash), two or four of them
bytes32 batch = AggregatePublic.batchHash(leaves);
require(registry.verifyFor(4, aggregateIndex, AggregatePublic.AGGREGATE_VKEY, batch, proof));
```

This only shows that all leaves have a proof under some programs. **Check every
leaf key against an allowlist of chains whose bridge uses `AGG_BRIDGE_N22`. Never
take it from `registry.keyOf`.** The key of a single chain also gives a valid
leaf, but with a weaker bridge that the security bound of the aggregate excludes.
`StarkryoshkaAggregateApp` does this check for batches of two:

```solidity
// Abbreviated: the imports, the constructor, `onlyOwner` and the replay check are left out.
contract Batches is StarkryoshkaAggregateApp {
    // Only governance. Refuses a chain whose last program is not a known shrink program of vmId.
    function allow(uint8 vmId, bytes32[] calldata programs, bytes32 vkey) external onlyOwner {
        _allowLeaf(vmId, programs, vkey);
    }

    function settle(AggregatePublic.Leaf[] calldata leaves, bytes calldata proof) external {
        // Rebuild each publicValuesHash from state and reject replays here.
        _verifyAggregate(leaves, proof);
    }
}
```

The known programs are `AGG_SHRINK_PROGRAM` and `AGG_SHRINK_N26_PROGRAM`, for
leaves of VM ID 3 with an n25 or an n26 first proof. ZisK and SP1 chains need
their own, see [leaf keys](../docs/architecture.md#flat-aggregation). Revoking a
leaf that is not allowed reverts.

### Batches of four

`StarkryoshkaAggregate4App` has the same functions, errors and events for the
chain of [batches of four](../docs/architecture.md#four-children). Four leaves
share the error budget of two, so some first proofs need more work than in a pair:

| Client | Leaf for a batch of four |
|---|---|
| leanVM, ZisK, leanPCS Rate16 | Can be the leaf of a pair, with 16 bits of work per round |
| gkr-keccak, SP1, leanPCS Rate4 | Needs a first proof with `MoreWork`, and so has another key |

leanPCS is admitted for the wrapper alone: once the error of its client is
included, four leanPCS leaves have
[less than 129 bits](../docs/security.md#four-children).

**The contract cannot see the work of a first proof.** Both kinds of leaves end in
the same shrink programs, so `_allowLeaf` stops a weaker bridge and accepts a leaf
with too little work. Whoever fills the allowlist has to rule that out:

- Derive `programs` and `vkey` offline with `leaf_programs4(air, key)` and
  `key.vk(&air)`, for the same relation `air` that the first proof uses.
  `leaf_programs4` refuses every relation with too little work.
- Approve every leaf independently in this way, also one that a
  `StarkryoshkaAggregateApp` already allows. Its place on that list shows nothing
  about batches of four. Never share one allowlist between the two.
- Give each app the index of its own chain. An app reverts with
  `UnsupportedBatchLength` for any other number of leaves, so with the wrong
  index it accepts nothing.

The library reverts on empty and odd batches and on a leaf with VM ID 4. The
order of the leaves matters, and one batch can hold the same leaf twice. Hashes
are read modulo the Goldilocks prime in four lanes, so several `bytes32` values
stand for one leaf. Key replay protection by `Poseidon2Goldilocks.canonical` or
by values from your own state. The tests contain a complete consumer for
[two](test/Aggregate.t.sol) and for [four](test/Aggregate4.t.sol) leaves.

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

Run `forge test --root contracts -vv` from the repository root. Every test
contract that checks a proof deploys the same frozen reduction, opening, Dispatch
and registry for itself. `StarkryoshkaE2E` verifies all eight single chains on one deployment.
`AggregateTest` and `Aggregate4Test` have the aggregates and deploy anew for each
of their tests.

`StarkryoshkaE2E` measures `verifyFor` with `gasleft()` in the calling contract.
Its numbers include ABI encoding and reflect account warming within one test
transaction. The cold replay above measures separate transactions, and so does
`testGas` of both aggregates.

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
Use `generate_sdk_blueprint_keccak_chain` for the Keccak-256 fixture behind the demo application.
