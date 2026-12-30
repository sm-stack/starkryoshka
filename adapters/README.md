# External proof adapters

Choose an adapter by its input proof format. Each route binds the admitted
proof to a [public statement](statement/src/lib.rs) before recursion.

| Route | Input | Start here |
|---|---|---|
| `sp1` | SP1 6.10.0 shrink shard in the pinned recursion shape | [Verifier](sp1-verifier/src/lib.rs) · [chain test](sp1-verifier/tests/chain.rs) |
| `zisk` | ZisK 1.4 Poseidon2 final leaf | [Verifier](zisk-verifier/src/lib.rs) · [chain test](zisk-verifier/tests/chain.rs) |
| `leanvm` | Aggregate from the [Poseidon2 outer patch](../patches/README.md) | [Verifier](leanvm-verifier/src/lib.rs) · [RVM integration](../core/rvm/src/leanvm.rs) |
| `leanpcs` | Indexed binary WHIR membership proof | [Membership](membership/src/lib.rs) · [client parameters](../docs/leanpcs.md) |

For native GKR-Keccak circuits use the [SDK](../sdk/). To check a wrapped
proof against a pinned statement, run `make verifier` and then
`target/release/starkryoshka verify <route> [proof.bin]` from the repository root.
See the [reproduction guide](../docs/reproduction.md) for fixture generation
and the [registry guide](../contracts/) for L1 verification.
