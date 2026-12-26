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
predate this backbone. The I-5 registry contract is in
`tarn/stage-b-rvm/contracts/src/ProgramChainRegistry.sol`; the Tarn port of
`stage_b_rvm::verify` that it calls is in I-8.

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
  the production parameters and has no other inputs. It refuses a proof of
  40,000 bytes or more before reading it (`Error::ProofTooLarge`), so the
  prover's bound is also a verifier rule. `the_verifier_bounds_the_length`
  checks 39,999 bytes (read, then rejected for trailing bytes), 40,000 and
  40,001 bytes (refused unread).
- The Stage B transcript hashes the 65 statement bytes as supplied
  (`starkryoshka/stage-b-rvm/v2/beep` context), so a proof is for exact
  bytes. The relations below Stage B read only the words of I-6.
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
  (`python -m soundcalc_wrapper`). Stage B alone is 129.086 bits, and its
  (k0=6, k1=5) instance is kernel-checked in `tarn/stage-b-rvm/soundness`:
  `BeepRvmSoundness.beep_stage_b_rvm_sound` bounds the accepting fraction by
  `epsTotal`, and `stage_b_rvm_sharp` proves `epsTotal < 0.48 · 2^-128`
  (axioms `propext`, `Classical.choice`, `Quot.sound`; `make
  stage-b-rvm-check`). This is the abstract game at the production
  parameters (the AIR is abstract, as in `tarn/stage-b`); a Lean refinement
  from the deployed bytecode to `BeepRvm.accept` is not done and is a
  separate future checkpoint. The RVM layers below Stage B are soundcalc
  figures.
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

### Identity of a key

A key's identity is its **canonical form** `canonical(k) = encode(w(k))`:
the four words of I-6, re-encoded. `step` reads only `w(k)`, so two keys
with the same canonical form have the same `V`, and `V` itself is always
canonical (`encode` writes reduced words). The registry computes, stores,
compares and returns canonical forms only; it never stores the bytes a
caller supplied.

### Registry

- **Chains.** Each `zkvm_id` has an **append-only list of chains**. A
  chain is a nonempty list of at most `MAX_DEPTH = 8` canonical program
  digests, innermost first, and is named by its index in the list. Adding a
  chain never changes an existing one. Refused: a chain the zkVM already has
  (`DuplicateChain`), an empty or too long one (`ChainLength`), a
  noncanonical digest (`NonCanonicalProgram`, L1 only), and a chain that is
  a proper suffix of one of the zkVM's chains or has one as a proper suffix
  (`SuffixChain`).
- **Why no suffixes.** If `[P_2, …, P_d]` and `[P_1, …, P_d]` were both
  chains of a zkVM, the key `step(P_1, vk)` behind the first would have the
  same `V` as `vk` behind the second, and one `V` would stand for two
  entries. Without suffixes, two entries of a zkVM with the same `V` need a
  Poseidon2 collision.
- **Keys.** `register(zkvm_id, chain_index, vk)` canonicalizes `vk`, walks
  the chain once and stores `(zkvm_id, V) → (chain_index, canonical(vk))`
  and the reverse `(zkvm_id, chain_index, canonical(vk)) → V`. Entries are
  keyed by **`(zkvm_id, V)`**, so zkVMs that share a chain cannot lock each
  other out. An unknown chain is refused (`UnknownChain`). Registering the
  identical entry again returns `V` (idempotent); a different entry at the
  same `(zkvm_id, V)` is refused (`AlreadyRegistered`) and the stored entry
  is kept: entries are immutable. Registration is permissionless.
- **Alias front-running.** An attacker who registers `vk + p` (one lane
  raised by `p`) before the honest `vk` gets the same `V` and stores the same
  entry, `canonical(vk)`. The honest call then returns the same `V`.
  Without canonicalization, the attacker's bytes would be the stored `vk`.
- **Verification**, two forms (`IProgramChainRegistry.sol`):
  - `verify(zkvm_id, program_vkey, public_values_hash, proof) → (uint32
    chainIndex, bytes32 vkey)` looks up `(zkvm_id, canonical(program_vkey))`
    in **one map access**, runs the Stage B core on the statement as given
    and returns the entry's chain and canonical inner key.
  - `verifyFor(zkvm_id, chainIndex, vkey, public_values_hash, proof) →
    bool` reads `V` from the reverse map, runs the core on `(zkvm_id, V,
    public_values_hash)` and returns true. A consumer that pins its zkVM,
    chain and key uses this form: no later chain, added by governance, can
    stand in for the one it trusts.
  Both revert on any failure (unregistered, `proof.length ≥ 40,000`, a core
  whose code hash changed, a rejected proof).
- Verification costs the same whatever the chain depth, because the chain is
  walked once at registration.

### Governance and version lifecycle

- **Adding a chain** is a governance action: a new zkVM, a new adapter or
  dedicated AIR version, or an I-7 bridge for an existing zkVM. It appends a
  chain; the new chain gets the next index. The chain's soundness must meet
  I-4 before it is added. Governance cannot edit or remove chains or
  entries, and consumers of `verifyFor` are not affected by new chains.
- **Registering a key** is permissionless. It reveals nothing a prover could
  not compute and costs one chain walk.
- **Retiring a chain.** Chains and entries are never deleted or edited, so
  a proof that was valid stays valid. A chain found unsound cannot be
  disabled in place; it is retired by deploying a new L1 verifier whose
  registry omits it. This is the same path as a change to I-1 to I-6 or to
  the freeze manifest.
- **Version** of the registry rules: `registry/v2` (this section). v1
  keyed entries by `V` alone, refused a repeated registration and had no
  `verifyFor`.

### Reference implementation

`crates/rvm/src/registry.rs` has `canonical`, `lanes`, `step`, `chain_vkey`
(`no_std`) and the `Registry` model (with the `prover` feature). Its tests:

- `the_registry_chain_matches_the_production_fixtures`: the generic chain
  `[adapter, shrink n20]` maps the adapter statement to the statement in
  `core_n19.statement`, byte for byte, and `step` equals the Merkle leaf
  digest. It also covers empty, too long, duplicate and suffix chains, an
  appended chain getting index 1, an unknown chain, the `+p` alias
  front-run, idempotent registration, the reverse map, two zkVMs sharing a
  chain, another zkVM and a wrong key.
- `a_dedicated_air_bridges_through_a_generic_adapter`: a depth-3 chain
  through the I-7 bridge, where every step equals `outer_statement`.
- `registry_vectors_match_the_solidity_fixture`: the vectors the L1
  contract replays.

The L1 contract, `tarn/stage-b-rvm/contracts/src/ProgramChainRegistry.sol`
(interface `IProgramChainRegistry.sol`), implements the same rules with an
on-chain Poseidon2 (`Poseidon2Goldilocks.sol`). Its Foundry tests replay the
Rust vectors: depth 2 and 3, the `+p` alias, all-ones lanes and 256 random
steps. Gas: one step 233,661, `register` 540,749 at depth 2 and 775,000 at
depth 3, `lookup` 3,110.

```rust
use starkryoshka_rvm::registry::{Registry, chain_vkey};
let mut registry = Registry::new();
let chain = registry.add_chain(ZkVmId::LeanVm, &[adapter, shrink])?; // governance
let v = registry.register(ZkVmId::LeanVm, chain, &vk)?;              // idempotent
assert_eq!(v, chain_vkey(&[adapter, shrink], &canonical(&vk)));
// after stage_b_rvm::verify(statement, proof) succeeds:
let entry = registry.lookup(&statement).ok_or(Unregistered)?;
// or, pinning the zkVM, chain and key:
let v = registry.key_of(ZkVmId::LeanVm, chain, &vk).ok_or(Unregistered)?;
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
  happens only if a lane's top 32 bits are all ones. The relations below
  Stage B see only words, so the registry identifies keys by their canonical
  form (I-5) and L1 returns the registered canonical `vk`, never the bytes a
  caller supplied. Stage B itself hashes the raw bytes (I-2), so a proof for
  `x` does not verify for `x − p`. To exploit the aliasing, a public values
  hash would need a second preimage that differs only by `p` in one lane.

One helper, `proof::lanes`, computes the words for the prover, the
verifier and the registry (`registry::lanes` re-exports it), and
`proof::canonical` is the canonical form.

## I-8 L1 verifier

`tarn/stage-b-rvm` is `stage_b_rvm::verify` for `Key::CORE_SHRINK` and
`PRODUCTION` in Lean, compiled to EVM by the pinned Tarn (`7dfdba8`): one
main contract and seven satellites at CREATE2 addresses that it calls with
`STATICCALL`. The registry calls `verify(bytes)` with
`uint256(zkvm_id) || V || public_values_hash || proof`.

| Item | Value |
|---|---|
| `coreHash`, the code hash of the main contract | `0x46b52fea5e1172e8e9a65a11ed5f759427b9cb8425e05ed4ef73bcc4e3bb251b` |
| Runtime: main, largest satellite, all eight contracts | 23,848 B, 22,534 B, 153,905 B (EIP-170 limit 24,576 B each) |
| Largest creation code | 24,307 B (EIP-3860 limit 49,152 B) |
| Sizes, code hashes and addresses of every contract | `contracts/src/generated/manifest.json` |

`ProgramChainRegistry` pins `coreHash`. The hash covers the satellite
addresses, but not whether a satellite is deployed: a call to an empty
account succeeds. A deployment must therefore check `stageBRvmCoreReady`
(`StageBRvmCoreHash.sol`), which compares the code hash of all eight
contracts. No contract has a reachable `DELEGATECALL`, `SELFDESTRUCT` or
other state-changing opcode, so one check is final.

What is proved and what is tested:

- **Proved in the Lean kernel** (`tarn build`, `tarn audit`; axioms `propext`
  and `Quot.sound`): the deployed bytecode computes the Lean function
  `StageBRvm.run` on every calldata, given that the satellites hold their
  pinned code.
- **Tested, not proved:** `StageBRvm.run` agrees with the Rust verifier. The
  Lean sources reproduce its intermediate values on both production proofs
  (`scripts/stage_b_rvm.py replay`). Rust, the Lean sources
  (`scripts/stage_b_rvm.py parity`) and the EVM (`StageBRvmE2E.t.sol`) all
  refuse the same 104 mutations.
- **Not done:** a Lean refinement from the bytecode, or from `StageBRvm.run`,
  to `BeepRvm.accept`. The soundness theorem of I-4 is about the abstract
  game, so the two are not connected by a proof. This is a separate future
  checkpoint.

### Gas

Osaka rules, `StageBRvmE2E.t.sol`, optimized build, every account cold:

| | `production.bin` | `counter.bin` |
|---|---:|---:|
| Proof | 39,360 B | 39,776 B |
| Calldata of `registry.verify` | 39,524 B | 39,940 B |
| Execution, `registry.verify` | 7,529,731 | 7,522,822 |
| Calldata gas | 628,952 | 635,764 |
| Base | 21,000 | 21,000 |
| **Transaction** | **8,179,683** | **8,179,586** |
| EIP-7623 floor (not binding) | 1,593,380 | 1,610,410 |
| Margin to the 2^24 transaction limit | 8,597,533 | 8,597,630 |

**This misses the target of 7M gas by about 1.18M.** The core's execution on
`production.bin`, by stage:

| Stage | Gas |
|---|---:|
| Transcript, publics and the DEEP rows | 194,772 |
| RVM replay: the bus and the constraint polynomial (2 satellites) | 1,461,287 |
| Stage B constraint evaluation (2 satellites) | 1,416,725 |
| Claimed value of the opening, and the copy of the proof to memory | 500,998 |
| BEEP opening (1 satellite) | 981,183 |
| Final checks of the opening | 690,243 |
| Claim functional (2 satellites) | 2,221,526 |
| Rest of the main contract | 25,511 |

The replay, the constraints, the claimed value and the functional run on a
generated register machine: about 9,400 products in the cubic extension at
about 440 gas each. Fusing pairs of products and giving scalings by base
elements an operation of their own was estimated to save about 0.3M, so it
would not reach the target and was left out. Reaching it takes fewer
products, that is, a smaller claim functional or constraint system.

Other costs: deployment of the eight contracts 31,858,888 gas (execution
only, in eight creations), `register` 548,725 at depth 2 and 784,979 at
depth 3 as a cold call.

## Freeze manifest v1

The Round 2 review (`3297967`) approved freezing these items; Round 3
(`22b8b66`) approved this manifest. Changing any line is a new L1
deployment. Tests pin each line: `freeze_manifest_v1` (the three
digests), `core_shrink_machine_is_fixed` (the core key and the shrink
sizes), `lane_vectors` (lane order), `the_lean_parameters_match_the_crate`
(the Stage B schedule against `RvmParams.lean`), `the_production_fixtures_verify`
and `the_verifier_bounds_the_length` (the proofs and the length policy).

| Item | Value |
|---|---|
| `Key::CORE_SHRINK` | policy `CORE_SHRINK_N19` (2^13 rows, one tree), the block sizes in `proof.rs` |
| — program digest | `e9c5b0b735764689dae23d8cb1e60a6205c88665577221fcee1406c8b8ce1361` |
| — description digest | `6c5d0b08e4ee3fd7a3f12e970d8848ceb111c053af7187ea8ac6ff70ddb80a74` |
| `Layout::SHRINK_N20` | 2^14 rows: hash 931, transcript 264, chain 2,976, base folds 60, ext folds 96, digits 160, equality 352, dots 840, sboxes 72, gates 961, constants 24, memory 1,160 |
| — description digest (`Policy::SHRINK_N20`) | `685989866a90c52ec8c3b4f80756d68b1b066dc292327c646209118b2fcbca2d` |
| Stage B n18 schedule (`PRODUCTION`) | domains 2^22 / 2^21, queries 13 / 10, work 29 / 21 bits, folds (k0, k1) = (6, 5) |
| Stage B context | `starkryoshka/stage-b-rvm/v2/beep` |
| Proof length | strictly fewer than 40,000 bytes, refused unread by `verify` |
| Lane order | lane `i` of a 32-byte value is bytes `8i..8i+8`, big-endian, lane 0 most significant; EVM: `uint64(x >> (192 - 64*i)) % p` |
| Production proofs | `crates/stage-b-rvm/fixtures/production.bin` (39,360 B), `counter.bin` (39,776 B) |

Lane vectors (`lane_vectors`), one lane of eight bytes → word:

| Lane bytes | Word | Note |
|---|---|---|
| `0000000000000000` | `0` | |
| `0100000000000000` | `2^56` | lane 0 is big-endian |
| `ffffffff00000000` | `p − 1` | largest canonical lane |
| `ffffffff00000001` | `0` | `p`, aliases 0 |
| `ffffffff00000002` | `1` | `p + 1`, aliases 1 |
| `ffffffffffffffff` | `2^32 − 2` | `2^64 − 1`, aliases `2^32 − 2` |

Aliased key: `canonical` maps
`00…00 ‖ 00…00 ‖ ffffffff00000008 ‖ 00…00` (lane 2 is `p + 7`) to
`00…00 ‖ 00…00 ‖ 0000000000000007 ‖ 00…00`, and both have the same `V`.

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
