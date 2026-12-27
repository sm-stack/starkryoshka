# Track 3 · ZisK Poseidon2 leaf

## What is proved

The registered guest is the release `fib_mod` ROM. It commits 100, 233 and
2 (the Fibonacci residue) in the first little-endian output word, with
the remaining 63 words zero. The statement allows any 64 u32 outputs
proved for this ROM. The native oracle requires an expected four-lane ROM
root and a canonical saved leaf. The AIR fixes the flag to one and the
ROM to registration constants. The statement hash is the first four
words of the PIL2 linear hash of `0x5a49534b00010040 || outputs[64]`
in field words, encoded big-endian per I-6. This domain and encoding are
local policy.

The [upstream proof](https://github.com/0xPolygonHermez/zisk/blob/85d48027effaac7df07f9f9fb57cbe95e2c3b704/verifier/tests/real_proof.rs)
and ROM key come from ZisK 1.4.0-alpha, revision
`85d48027effaac7df07f9f9fb57cbe95e2c3b704`. The release includes
Poseidon2. The 1.5.0-alpha release dropped that family. The native oracle
uses `zisk-verifier`, `proofman-verifier` and `proofman-fields`, all pinned
to `=1.4.0-alpha`. The latter two are PIL2 proofman
`5eb6d1acd0778390e2676fbb98697aff4c94a9e3`. No upstream patches.
The upstream regeneration command is `tools/release-artifacts/regen.sh --prove`
in ZisK. The release fixture was downloaded, not reproved from a guest ELF
on this Mac. All five wrapper proofs were generated here.

| Pinned input | SHA-256 |
|---|---|
| poseidon2_leaf.bin | `0691be56b6b73738d799296b431a938238e142fe56b0d9922afe6435b7f2f9b9` |
| poseidon2_program_vk.json | `5c694df7600516a0a39b0d6fbd76329c2b4e0d0b6909f0884b8dfc42d242570c` |
| src/poseidon2/vadcop_final.rs | `e7858ae18cce50e198819c4d892c29e3719e31e9afe72f7f725e1305903c9dd9` |

The generator verifies register banks before flattening addresses,
including the sole `zi[0]` register, and checks all five FRI groups
and their 130 references. Rust validates instruction destinations,
source initialization, canonical constants and leaf slices before
building a trace. Missing grinding constants return an encoding error.
The circuit tests change each proof region without the native oracle,
rebuild the lookup witness and require a nonzero AIR residual.

| Fixed table | SHA-256 |
|---|---|
| `constants.bin` | `8d24a2d89a675e5d555fdaa0a6f7235e5ad6c30d4566f84ec380a94e2cfef64e` |
| `quotient.bin` | `179c85d80eebc797f770191d436a861d975fa0d7df615d55654f88567f03e76a` |
| `openings.bin` | `d1e517e12c6672786045a9e658d4f2a7d1243471a8693f1cc4e5bdc49925abc5` |

To refresh or compare the upstream inputs, run from this repository.

```sh
guard="$PWD/.context/tmp/global_h.sh"
rev=85d48027effaac7df07f9f9fb57cbe95e2c3b704
url=https://raw.githubusercontent.com/0xPolygonHermez/zisk/$rev/verifier
for name in poseidon2_leaf.bin poseidon2_program_vk.json
do
    curl -fsSL "$url/tests/fixtures/$name" -o ".context/tmp/$name"
    cmp ".context/tmp/$name" "crates/zisk-verifier/fixtures/$name"
done
curl -fsSL "$url/src/poseidon2/vadcop_final.rs" -o .context/tmp/vadcop_final.rs
"$guard" 3.5 python3 scripts/zisk_air.py .context/tmp/vadcop_final.rs
"$guard" 3.5 python3 scripts/zisk_air.py --check
```

## Protocol and circuit

The transport is 369,976 bytes of little-endian u64 words. Require
uncompressed, 69 publics, leaf, four ROM words, 64 checked outputs,
the exact proof body, the published constant-tree root and hash tag 1.
Refuse trailing metadata, noncanonical words and nonzero spare cap nodes.
The seed trailer is outside this relation. The bridge binds the VM ID,
the guest key and its I-5 step. The generic late-key framing is shared
with Track 2. The distinct AIR shape tag includes the ZisK release and
stage, the bytecode field holds the ROM root and the IV field holds the
constant-tree root. The fixed commitment binds the ROM, wiring and all
parameters. Admit a new chain for each guest.

* The cubic basis satisfies `u³ = u + 1`. The 2^16 trace has an extended
  domain of 2^20, shift 7 and the roots from proofman's `Goldilocks::W`.
  The four stage trees have widths 47, 48, 12 and 21. Authenticate
  quaternary paths, two cap levels and all eight roots. The last tree
  uses eight real cap nodes and explicit zero padding.
* The transcript uses the PIL2 width-16 Poseidon2 linear layer, 8 full
  and 22 partial rounds, 12 rate words and a carry from the first four
  output words. Hash the publics, 130 cubic evaluations and terminal
  polynomial separately. Check the width-8 grinding permutation's first
  lane below 2^42. Derive 54 positions from low 63-bit chunks of 18
  lanes, LSB first. The AIR excludes a high half of all ones for those
  draws, as on Track 2. The native verifier can accept the exceptional
  canonical value p−1.
* The fixed quotient program contains 3,378 instructions from all 34
  generated chunks. Each six-byte record gives destination, operation
  and two little-endian u16 source registers. The last operation divides
  by the trace vanishing polynomial through a checked inverse. Compare
  against all seven quotient pieces from evaluation 102. The five groups
  at offsets −2 through 2 use the exported column powers, dimensions and
  offsets. The DEEP scaling is the inverse of the shifted denominator as
  implemented in proofman's `deep_denominators_inv`.
* Each query checks the DEEP value at its index, authenticates FRI
  cosets of sizes 16, 16, 16 and 8, runs inverse NTT and evaluates the
  coefficients at the sampled challenge divided by the coset base.
  The domains are 20, 16, 12, 8 and 5 bits. The terminal inverse NTT
  constrains coefficients 2 through 31 to zero.
* The fixed table assigns addresses and signed multiplicities. The first
  occurrence sends the cell to all remaining occurrences. The bus uses
  `gamma + beta value + beta² address`. Twelve pairs and one running sum
  occupy late-1, with a zero start and zero-extended endpoint. Native
  cubic operations need no binary lifting. The existing four-table
  transcript retains the zero quotient message and unused late-2 table.
  Both dual openings are verified and charged. Each cubic gate checks
  a single extension identity whose inputs are three committed base
  coefficients. Poseidon2 intermediate S-box results are committed, so
  a seventh power under a fixed selector has degree eight.

| Instruction | Rows |
|---|---:|
| Constants | 64 |
| Six base multiply-adds | 4,595 |
| Two cubic multiply-adds | 18,530 |
| Four-way digest selection | 6,156 |
| Public hash | 1 |
| 3,882 width-16 permutations, four rows each | 15,528 |
| Total | 44,874 / 65,536 |

The n22 proof uses four WHIR folds of four with queries 58/39/30/24,
work 24/24/22/20 and initial log inverse rate 4. Two dual openings use
the I-7 bridge, which consumes 24,901 rows and 15,296 cells. The compiler
compares the fixed commitment with a blank witness and compares the
bridge and shrink programs against their blank builds. The fixed core
materializes the verified n20 proof under the unchanged image.

## Measured chain

The [registry inputs](../crates/zisk-verifier/fixtures/zisk.json) list the
three programs in I-5 order, the guest key, output hash, chained key and
fixed commitment. The checked-in Rust test also pins their derivation
independently of the JSON.

| Layer | Bytes |
|---|---:|
| Upstream leaf | 369,976 |
| Dedicated verifier n22 | 407,380 |
| I-7 n24 | 223,016 |
| Frozen shrink n20 | 120,648 |
| Fixed core n19 | 60,784 |
| Stage B n17 | **38,784** |

The final wire has SHA-256
`cc5ec09deab3b9fff678d63342d6b72d58d53579ce81c2ce43ed742e364f96d8`.
Generation with one worker took approximately 192, 171, 120, 138 and
31 seconds for the five proof layers. The process tree peaked at
0.73 GiB in one-second RSS samples.

On a private Foundry Anvil Osaka deployment, `addChain(0, programs)`
returned index 0. A separate `register(0, 0, vk)` transaction returned
the pinned chained key. A fresh `verifyFor(0, 0, vk, pvh, proof)`
transaction succeeded with 38,980 bytes of calldata, 641,128 intrinsic
gas and 3,937,921 execution gas, for **4,579,049 gas**. The same registry
accepted leanVM Case A at id 3 with 4,573,828 gas. Its index was zero
here, accounting for 12 gas less than index two in the backbone report.

The runner checks the deployed code against the pinned bundle in an
isolated scratch tree. It requires `InvalidProof()` for a registered
wrong key, a changed output hash, four changed proof positions, replay
under another guest and identical chain parameters registered under the
wrong VM. The original Track 3 run used ID 1 only as a rejection
control. The [three-route replay](track4-sp1.md#measured-chain)
registered SP1 v2, ZisK and leanVM together and repeated all cross-ID
checks on that deployment. The unchanged manifest has SHA-256
`f73b01abacd8844a55b9ca7cd611ed5a4f7824bb0c9b26ea25cda2849d8eb262`.

## Soundness scope

The roughly 128.89-bit I-4 figures cover the **wrapper only**. Each
route inherits its inner zkVM security as-is. None of these figures
certifies 128-bit end-to-end execution security.

| ID | VM | I-4 wrapper bits | Inner execution security |
|---:|---|---:|---|
| 0 | ZisK | 128.896643 | 123.764230 bits for a single conditional query and work event. Full bound unestablished. |
| 1 | SP1 | 128.892033 | 100-bit upstream target. 99.890801 bits for a single conditional query and work event. Full bound unestablished. |
| 3 | leanVM Case A | 128.888265 | 119.397250 bits under the conditional execution model. |

**Production `addChain(1, …)` requires an explicit governance exception**
accepting SP1's inner security for the proposed chain. The I-4 wrapper
threshold still applies. A successful local Osaka replay grants no
production approval.

The [calculator](../soundcalc/soundcalc_wrapper/track3.py) uses exact
fractions throughout. Both dual WHIR openings use explicit JBR bounds
with m = 6. The AIR charges up to 24 address/value terms per row at
degree two, 78 batched checks, 16 degree-eight zerocheck rounds, 336
opening coefficients and both terminal checks. It inflates the error
for the Goldilocks work draws. The four outer costs come from the fixed
backbone calculation. Each layer below Stage B must fit 2⁻¹³¹ and
`2 * union**2 <= (2**-128)**2` is checked before rounding to
**128.896643 wrapper bits**. This uses zero conjectural proximity
bounds and the same Merkle binding and Fiat–Shamir assumptions as I-4.
The calculation is separate from Tarn translation validation.

The upstream proof has 54 queries and 22 work bits. Conditional on
agreement at most 13/48 and independent uniform field draws, the
single-trial probability of missing every disagreement and passing
the work test is at most `(13/48)^54 (2^64/p)^18 (2^42/p)`, or
123.764230 bits. The middle factor accounts for taking the low 63
bits of 18 lanes. This event alone does not cover the upstream AIR,
recursive guest reduction, DEEP batching, folding errors or repeated
trials. A full upstream execution bound remains unestablished. No
inner security is credited to the wrapper.

## Replay and regenerate

Run from the workspace root. The example verifies every existing
layer. For fresh local wrapper generation, replace the fixtures
directory argument with a new directory under `.context/tmp`.
The Osaka runner accepts that directory as an optional argument.
It requires the pinned Tarn outputs or the local
`.context/tmp/stage-b-vmless-osaka.zip` replay bundle.

```sh
guard="$PWD/.context/tmp/global_h.sh"
"$guard" 3.5 cargo run --release -j 1 -p starkryoshka-zisk-verifier \
    --features prover --example zisk -- crates/zisk-verifier/fixtures
"$guard" 3.5 cargo test --release -j 1 -p starkryoshka-zisk-verifier \
    --all-features -- --test-threads=1
"$guard" 3.5 env PYTHONPATH=soundcalc python3 -m soundcalc_wrapper.track3
"$guard" 3.5 .venv/bin/python -m pytest -q soundcalc/tests
"$guard" 3.5 python3 scripts/track_osaka.py
shasum -a 256 tarn/stage-b-vmless/MANIFEST.json
```
