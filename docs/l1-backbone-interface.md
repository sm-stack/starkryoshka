# L1 backbone interface

Every zkVM reaches L1 through one backbone (review ruling R1):

```text
zkVM proof ─▶ adapter (generic RVM program, or a dedicated AIR)
           ─▶ [I-7 bridge, generic n24]  (only if the dedicated proof needs it)
           ─▶ RVM shrink n20 (Layout::SHRINK_N20)
           ─▶ core n19 (Key::CORE_SHRINK, one tree)
           ─▶ Stage B BEEP n18 (< 40,000 bytes)
           ─▶ L1 verifier + program-chain registry
```

This document freezes the interface between L1 and everything below it.
The interface must not change when a zkVM, an adapter or a dedicated AIR is
added: new zkVMs only add registry entries (I-5). Changing I-1 to I-6 needs
a new L1 deployment. `tarn/stage-b/` and `contracts/` are not affected; they
predate this backbone, and the L1 verifier for it is not written yet.

## I-1 Statement

Stage B proves one `PublicInputs`
(`crates/adapters/common/src/lib.rs`):

| Field | Bytes | Meaning |
|---|---|---|
| `zkvm_id` | 1 | `ZkVmId`: 0 ZisK, 1 SP1, 2 Airbender, 3 leanVM |
| `program_vkey` | 32 | The chain key `V` of I-5, not the zkVM's own key |
| `public_values_hash` | 32 | The zkVM program's public values, passed through unchanged |

Every shrink layer replaces `program_vkey` and keeps the other two fields
(`recursion::outer_statement`).

## I-2 Proof and verifier

- A proof is a byte string of **fewer than 40,000 bytes**
  (`stage_b_rvm::MAX_BYTES`). The prover refuses to produce a longer one
  (`Error::ProofTooLarge`). It retries the round-0 and round-1 nonces until
  the proof is short enough.
- `stage_b_rvm::verify(public, bytes)` accepts or rejects. It is pinned to
  the production parameters and has no other inputs.
- The L1 verifier must accept exactly the proofs that this function accepts.
  Its Rust implementation is the reference.

## I-3 Fixed keys

The verifier has these constants built in. None of them depends on the zkVM.

- `Key::CORE_SHRINK`: policy `CORE_SHRINK_N19`, its block sizes and its
  program digest. It verifies every n20 shrink proof.
- `Layout::SHRINK_N20`: the block sizes of every n20 shrink machine. Every
  adapter and bridge proof is verified by a program with these sizes.
- The Stage B BEEP n18 parameters (`PRODUCTION`).

A test pins each of them (`core_shrink_machine_is_fixed`, the Stage B
`production` and `pipeline_*` tests). If an RVM change alters one of them,
the old fixtures become stale and the L1 key changes.

## I-4 Security

- The wrapper (adapter n24, shrink n20, core n19, Stage B) is **128.813 bits**
  (`python -m soundcalc_wrapper`). Stage B's (k0=6, k1=5) Lean instance is not
  kernel-checked, so this figure is conditional.
- The wrapper must stay at **128.5 bits or more** for every chain the registry
  admits. Each layer a chain adds must cost at most 2^-131. A dedicated AIR
  must report its own terms; Track 2 does so in
  [`track2-leanvm-air-design.md`](track2-leanvm-air-design.md#soundness-budget).
- The inner zkVM proof is assessed separately (`--inner-bits`). Stage B
  makes no claim about it.

## I-5 Program-chain registry

### Chain key

A shrink layer whose inner proof is for a program `P` maps the statement's
key `k` to

```text
step(P, k) = encode(H(P[0], P[1], P[2], P[3], w(k)[0], w(k)[1], w(k)[2], w(k)[3]))
```

`H` is the eight-cell Poseidon2 leaf digest (`merkle::quaternary::leaf(0, ·)`).
`w(k)` gives the four words of I-6, and `encode` turns four lanes into 32
big-endian bytes. For a zkVM verification key `vk` and the programs
`P_1, …, P_d` below the core, innermost first, Stage B proves

```text
V = step(P_d, … step(P_2, step(P_1, vk)))
```

The chain depth `d` depends on the zkVM:

| Route | Chain (innermost first) | d |
|---|---|---|
| Generic RVM adapter | `[adapter program, shrink n20 program]` | 2 |
| Dedicated AIR, direct shrink | `[AIR program, shrink n20 program]` | 2 |
| Dedicated AIR behind the I-7 bridge | `[AIR program, bridge n24 program, shrink n20 program]` | 3 |

The core program is the same for every route (I-3) and is not in the chain.

### Registry

- Each `zkvm_id` has **one immutable ordered list** of program digests,
  fixed when the zkVM is added.
- `register(zkvm_id, vk)` computes `V` once and stores
  `V → (zkvm_id, vk)`. Registering the same pair again changes nothing. A
  different pair with the same `V` is refused (this needs a Poseidon2
  collision).
- Verification calls `stage_b_rvm::verify(statement, proof)`. It then looks
  up `statement.program_vkey` in **one map access** and accepts only if an
  entry exists and its `zkvm_id` equals `statement.zkvm_id`. L1 returns the
  registered `vk` and `public_values_hash`.
- Verification costs the same whatever the chain depth, because the chain is
  walked once at registration.

### Reference implementation

`crates/rvm/src/registry.rs` has `step`, `chain_vkey` (`no_std`) and the
`Registry` model (with the `prover` feature). Its tests:

- `the_registry_chain_matches_the_production_fixtures`: the generic chain
  `[adapter, shrink n20]` maps the adapter statement to the statement in
  `core_n19.statement`, byte for byte. The test also covers registration,
  idempotence, an unknown zkVM, a wrong zkVM and a wrong key.
- `a_dedicated_air_bridges_through_a_generic_adapter`: a depth-3 chain
  through the I-7 bridge, where every step equals `outer_statement`.

```rust
use starkryoshka_rvm::registry::{Registry, chain_vkey};
let mut registry = Registry::new([(ZkVmId::LeanVm, vec![adapter, shrink])]);
let v = registry.register(ZkVmId::LeanVm, vk)?;        // once
assert_eq!(v, chain_vkey(&[adapter, shrink], &vk));
// after stage_b_rvm::verify(statement, proof) succeeds:
let vk = registry.lookup(&statement).ok_or(Unregistered)?;
```

## I-6 Canonical encoding of statement words

The RVM statement has nine Goldilocks words (`proof::public_words`):

| Word | Value |
|---|---|
| 0 | `zkvm_id` |
| 1–4 | `program_vkey`, four lanes of eight **big-endian** bytes |
| 5–8 | `public_values_hash`, four lanes of eight big-endian bytes |

Each lane is reduced modulo `p = 2^64 − 2^32 + 1`, so every byte string has
words. L1 reduces the same way. Two notes:

- **Big-endian, not little-endian.** The review asked for little-endian.
  The lanes stay big-endian because they must match `poseidon2::encode`, the
  encoding of every digest in the transcript, and the checked-in fixtures.
  Switching would change every program key and fixture.
- **Aliasing.** A lane `x ≥ p` and the lane `x − p` have the same word. This
  happens only if a lane's top 32 bits are all ones. Two statements are the
  same if and only if their words are the same. The registry therefore keys
  on words through `step`, and L1 returns the registered `vk`, never the
  bytes a caller supplied. To exploit the aliasing, a public values hash would
  need a second preimage that differs only by `p` in one lane.

## I-7 Bridge

Some dedicated relations produce a proof that the frozen `Layout::SHRINK_N20`
cannot verify, for example the n25 leanVM AIR (its transcript or fold blocks
exceed the frozen sizes). For those, the shrink program of the dedicated key
is completed as a **generic RVM program at adapter height** (policy
`ADAPTER_N24`, 2^18 rows). Its proof then takes the generic path, which
`SHRINK_N20` verifies by construction. The cost is one extra n24 proof and
one more program in the chain (I-5). Nothing else changes: the core key, the
Stage B key and L1 are the same.

`a_dedicated_air_bridges_through_a_generic_adapter` runs this path with the
example `Counter` AIR: bridge → `SHRINK_N20` → `Key::CORE_SHRINK`.

## Prerequisites for a dedicated zkVM circuit (Tracks 3 and 4)

ZisK and SP1 come later (ruling R3). Before a dedicated circuit for either one
starts, it needs, as leanVM has (`crates/leanvm-verifier`, `patches/`):

1. A **pinned upstream commit**, with any patch checked in and its
   provenance recorded (SHA-256 manifest, export commands).
2. A **real proof fixture** exported from that commit, together with the
   claims and keys it needs.
3. A **`no_std` native oracle** of the upstream verifier, with an accept test
   on the fixture and mutation-reject tests (every region of the proof, the
   claims, the program and the lengths).
4. A counted design note in the shape of
   [`track2-leanvm-air-design.md`](track2-leanvm-air-design.md): operation
   counts measured on the fixture, a row budget, the route (direct or I-7),
   and the soundness terms against I-4.
