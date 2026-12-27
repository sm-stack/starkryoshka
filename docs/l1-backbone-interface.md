# L1 backbone interface

Every zkVM reaches L1 through one backbone (review ruling R1):

```text
zkVM proof ─▶ adapter (generic RVM program, or a dedicated AIR)
           ─▶ [I-7 bridge, generic n24]  (only if the dedicated proof needs it)
           ─▶ RVM shrink n20 (Layout::SHRINK_N20)
           ─▶ fixed core n19 (Poseidon2 BEEP)
           ─▶ VM-less Stage B BEEP n17 (Keccak, < 40,000 bytes)
           ─▶ L1 Dispatch + ProgramChainRegistry
```

This document freezes the interface between L1 and everything below it.
The interface must not change when a zkVM, an adapter or a dedicated AIR is
added: new zkVMs only add registry entries (I-5). Changing I-1 to I-6 needs
a new L1 deployment. `tarn/stage-b/` and `contracts/` are not affected; they
predate this backbone. The [VM-less deployment](track-b1-vmless-core.md)
uses `tarn/stage-b-vmless/` and reuses the I-5 registry contract from
`tarn/stage-b-rvm/contracts/src/ProgramChainRegistry.sol`. The n18
`stage_b_rvm::verify` bridge described in I-2, I-3, I-8 and the original
freeze manifest remains a historical reference.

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

Every admitted chain must provide **at least 128.5 bits of wrapper
security**. Each layer a chain adds must cost at most 2⁻¹³¹. A dedicated
AIR must report its own terms, as in the [Track 2 soundness budget](track2-leanvm-air-design.md#soundness-budget).
For the VM-less chains below, soundcalc
checks the union bound with exact fractions before rounding to bits.
For `LIMIT = 2**-128` the admission test is `2 * union**2 <= LIMIT**2`.

### VM-less Stage B n17 admission

The roughly 128.89-bit I-4 figures cover the **wrapper only**. Each
route inherits its inner zkVM security as-is. None of these figures
certifies 128-bit end-to-end execution security.

| ID | VM | I-4 wrapper bits | Inner execution security |
|---:|---|---:|---|
| 0 | ZisK | 128.896643 | 123.764230 bits for a single conditional query and work event. Full bound unestablished. |
| 1 | SP1 | 128.892033 | 100-bit upstream target. 99.890801 bits for a single conditional query and work event. Full bound unestablished. |
| 3 | leanVM Case A | 128.888265 | 119.397250 bits under the conditional execution model. |

**SP1 v1 is retired and must never be added to a production registry.**
It omitted the `x1` booleanity check. Appending v2 cannot revoke a v1 entry.

**Production `addChain(1, …)` for SP1 v2 requires an explicit governance exception**
accepting SP1's inner security for the proposed chain. The I-4 wrapper
threshold still applies. A successful local Osaka replay grants no
production approval.

See [ZisK](track3-zisk.md), [SP1](track4-sp1.md) and
[leanVM Case A](track-b1-vmless-core.md) for assumptions and calculations.

### Original Stage B n18 reference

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

### Dedicated AIR guest admission

For leanVM, ZisK and SP1 the I-7 bridge compiles the trusted key
into its n24 program.
`crates/rvm/src/recursion/late.rs::bridge` fixes the inner statement
key, its precomputed I-5 step and the wiring commitment used in WHIR.
**Each distinct guest requires a governance `addChain`** under its zkVM ID
before registration. New claims for the same guest and admitted shape
reuse that entry. The common shrink layout, core and L1 code stay fixed.

#### Track 2 guest admission

The [Case A admission rules](track2-leanvm-air-design.md#admission-and-statement)
also bind the fixed draw schedule and claim order. The native sponge
skips a challenge lane equal to p − 1. The recorder and AIR reject such
a draw because the schedule has no retry slot. Native
`AggregateClaims::is_sorted` requires adjacent 80-byte claims to increase
strictly in lexicographic byte order within each list. The AIR subtracts
right from left from the last byte up and requires a final borrow.
Duplicates fail, and a singleton has no comparison. Hashing separately
reorders the parameter and root.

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
  I-4 before it is added. Production ID 1 also requires the explicit
  exception described in I-4. Governance cannot edit or remove chains or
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

[`tarn/stage-b-rvm`](../tarn/stage-b-rvm) implements `stage_b_rvm::verify`
for `Key::CORE_SHRINK` and `PRODUCTION` in Lean. The registry calls
`verify(bytes)` with `uint256(zkvm_id) || V || public_values_hash || proof`.
The pinned Tarn compiler (`7dfdba8`) splits the 83,507 B monolith into Main
and three satellites. Main calls the satellites with `STATICCALL`.

The `ProgramChainRegistry` constructor checks Main and all three satellites.
Each verification also checks Main's hash before the static call.
For this bundle, `coreHash` is
`0xd308c3e6180952fae6bf52d8c8dfe837c027af70cf94eacc479d95f924931a8a`.

| Contract | Work | Runtime | Initcode |
|---|---|---:|---:|
| Main | Transcript, shared Poseidon2 rounds, final checks | 21,657 B | 21,860 B |
| `0x5deFBbe745A7194144a529221C04587C1391d8FA` | BEEP opening | 17,664 B | 17,674 B |
| `0x620Dd7eBFd5EFD6243D93Cd1583fd2eF10Eca19c` | Stage B AIR and claim functional | 21,504 B | 21,514 B |
| `0x11BbEFff9BE820885d527613b52E17Ac1C02931C` | RVM bus and chips, claimed value | 23,460 B | 23,470 B |
| **Total** | | **84,285 B** | **84,518 B** |

Each contract fits EIP-170 (24,576 B runtime) and EIP-3860 (49,152 B
initcode). The [manifest](../tarn/stage-b-rvm/contracts/src/generated/manifest.json)
lists code hashes and CREATE2 addresses. Main's hash commits to the satellite
addresses, but a call to an empty account succeeds. At deployment,
`stageBRvmCoreReady` in `StageBRvmCoreHash.sol` must check all four code
hashes. The S-13 scan in `scripts/stage_b_rvm.py pin` rejects reachable
state-changing opcodes, including `DELEGATECALL` and `SELFDESTRUCT`.

### Verification

- **Kernel proof.** Given the three satellite code pins, the bytecode
  computes the Lean entry point on every calldata. `tarn verify` checked
  462 proof modules and two tamper cases. `tarn audit` matched the runtime
  bytes and replayed the proof with axioms `[propext, Quot.sound]`.
- **Differential tests.** `scripts/stage_b_rvm.py replay` matches all 28
  Rust probes on each fixture. Rust, Lean (`scripts/stage_b_rvm.py parity`)
  and the EVM (`StageBRvmE2E.t.sol`) reject the same 104 mutations.
- **Open refinement.** The I-4 soundness theorem concerns the abstract
  `BeepRvm.accept` game. Proving that `StageBRvm.run` implements it remains
  separate from bytecode verification.

### Packed subtraction bounds

The three 80-bit limbs of each register share a 256-bit EVM word. For each
limb the implementation forms `a + k·p − b`. A sufficient invariant is
`0 ≤ a < (65536 − k)·p` and `0 ≤ b ≤ k·p`. The intermediate sum and result
are below `65536·p < 2^80`, with no borrow from a neighbouring limb.
For `a < A·p` the following bounds apply independently to each limb.

| Operation | k | Bound on b | Bound on A | Result |
|---|---:|---:|---:|---:|
| `less` | 1 | < p (canonical) | ≤ 65,535 | < (A + 1)·p |
| `sub` | 256 | ≤ 256·p | ≤ 65,280 | < (A + 256)·p |
| `wsub` | 16,384 | ≤ 16,384·p | ≤ 49,152 | < (A + 16,384)·p |

Products reduced by `pack` restart at A = 1. In the 13-step RVM cutoff,
`less w hit` adds at most one unit to A per step and the misses sum
to at most 104 units. In the Stage B chain, `fe = sub one (fa+fb)` has
limbs below 257·p, so the subtrahend `opens[50] + 11·fe` needs `wsub`
(< 2,828·p). In `Functional.queries`, the two accumulated differences
stay below 514·p and the terminal sum has 20 reduced products.

`python3 scripts/stage_b_rvm.py arithmetic` compares the batch and public
sum of `Rvm.Bus.evaluate`, both AIR evaluations, `Value.run`,
`Functional.project` and `Fin.final` with Rust. It uses all-zero limbs,
all p − 1 limbs and 256 seeded random records, including all 14 final
polynomial checks and the residual sum. These probes complement the
fixture replay and do not prove a bound on every intermediate.

### Gas

**Both cold Osaka transactions pass the 7,000,000 gas Gate G2.** Replacing
the generated 40-bit interpreter with structured Tarn loops saves 1,876,090
gas on each fixture. The proof bytes, key and BEEP schedule are unchanged.

The optimized [Foundry test](../tarn/stage-b-rvm/contracts/test/StageBRvmE2E.t.sol)
calls the registry as a fresh transaction would, with cold storage and cold
core and satellite accounts. The EIP-7623 floor is below the standard cost
on both calls.

| | `production.bin` | `counter.bin` |
|---|---:|---:|
| Proof | 39,360 B | 39,776 B |
| Calldata of `registry.verify` | 39,524 B | 39,940 B |
| Execution, `registry.verify` | 5,653,641 | 5,646,732 |
| Calldata gas | 628,952 | 635,764 |
| Base | 21,000 | 21,000 |
| **Transaction** | **6,303,593** | **6,303,496** |
| Previous transaction (`795d5fa`) | 8,179,683 | 8,179,586 |
| Margin to Gate G2 | 696,407 | 696,504 |
| EIP-7623 floor | 1,593,380 | 1,610,410 |
| Margin to the 2^24 transaction limit | 10,473,623 | 10,473,720 |

The production trace attributes the shared Poseidon2 driver and first
permutation interval to Stage B AIR, and the second interval to RVM replay.
The satellite intervals include dispatch. The registry row is the difference
between Foundry's `registry.verify` measurement and the direct Tarn profile.

| Production gas | Interpreter (`795d5fa`) | Structured loops | Change |
|---|---:|---:|---:|
| Transcript, publics and DEEP rows | 194,772 | 172,758 | −22,014 |
| RVM replay | 1,461,287 | 974,821 | −486,466 |
| Stage B AIR | 1,416,725 | 837,913 | −578,812 |
| Claimed value and proof copy | 500,998 | 374,296 | −126,702 |
| BEEP opening | 981,183 | 985,194 | +4,011 |
| Final checks and handoff | 690,243 | 689,439 | −804 |
| Claim functional | 2,221,526 | 1,571,712 | −649,814 |
| Remaining Main work | 25,511 | 10,022 | −15,489 |
| **Direct core** | **7,492,245** | **5,616,155** | **−1,876,090** |
| Registry and call overhead | 37,486 | 37,486 | 0 |
| **Registry execution** | **7,529,731** | **5,653,641** | **−1,876,090** |

For `counter.bin` the BEEP opening costs 977,875 gas. The other core
intervals are identical, giving 5,608,836 direct core gas and 37,896 gas
of registry and call overhead.

Tarn estimates **18,425,013 gas** to deploy through the CREATE2 proxy in
four transactions. This includes 17,052,953 execution gas and 1,372,060
intrinsic gas. Foundry measures **17,399,133 execution gas** for the
Solidity deployment library, down from 31,858,888 for eight contracts.
That measurement excludes transaction intrinsic gas. Cold `register`
costs 548,725 gas at depth 2 and 784,979 at depth 3.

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

## Freeze manifest v2

Round 4 (`c45bc3f`) adds the deployment pins below to every v1 entry.
The registry interface is `registry/v2`. The compiler revision
`TARN_REV` is `7dfdba89cf34b5ce9296c695442741264a1a5208`.
Satellite rows follow the deployment library's installation order.

| Target | Runtime Keccak-256 |
|---|---|
| Main (`coreHash`) | `0xd308c3e6180952fae6bf52d8c8dfe837c027af70cf94eacc479d95f924931a8a` |
| `0x5deFBbe745A7194144a529221C04587C1391d8FA` | `0x6d2cbb6b2d9081f79bdc9b3465822c25bab1e1683821d0cd1609c23718969bcc` |
| `0x620Dd7eBFd5EFD6243D93Cd1583fd2eF10Eca19c` | `0x8cd2bf15c671803f453846cd86114b45170044b1f3921ba7f75e7db395a95f23` |
| `0x11BbEFff9BE820885d527613b52E17Ac1C02931C` | `0xb690daad592f6be6e7f1efcccb1e13426c6759c94c7249903f906239467a6d6a` |

The generated manifest also pins SHA-256
`0be9a66bc6876d6b0a5ba409b623f6064ba7803f9efd872a9ff414bc5778fdac`.
The input records are `TARN_REV` (ASCII revision), `Tarn.toml`, then
`src/*.lean` in sorted path order. Each record is the package-relative
name in UTF-8, a zero byte, an eight-byte big-endian length and that many
raw bytes. CI reconstructs both the source digest and runtime pins.
A re-pin requires a verified build to establish correspondence.

## I-7 Bridge

The n26 leanVM AIR has two dual openings and exceeds the transcript
capacity of the frozen `Layout::SHRINK_N20`. Its verifier is compiled
as a **generic RVM program at adapter height** (policy
`ADAPTER_N24`, 2^18 rows). Its proof then takes the generic path, which
`SHRINK_N20` verifies by construction. The cost is one extra n24 proof and
one more program in the chain (I-5). The core key, Stage B key and L1
verifier stay fixed.

`case_a_chain_verifies` replays the [real Case A chain](track2-leanvm-air-design.md#case-a-registration-and-replay).
Its bridge needs 30,731 rows, including 537 transcript permutations.
The cold `verifyFor` call on the 39,680-byte proof costs 6,315,506 gas
including calldata and base gas.

`a_dedicated_air_bridges_through_a_generic_adapter` runs this path with the
example `Counter` AIR: bridge → `SHRINK_N20` → `Key::CORE_SHRINK`.

## Prerequisites for a dedicated zkVM circuit (Tracks 3 and 4)

The [Track 3](track3-zisk.md) and [Track 4](track4-sp1.md) reports
record these prerequisites for the pinned verifier shapes.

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
