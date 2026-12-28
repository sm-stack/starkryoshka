# Track 4 · SP1 shrink

**SP1 v1 is retired and must never be added to a production registry.**
It omitted the `x1` booleanity check. Only the v2 registration is eligible
for the governance exception described in the [L1 interface](l1-backbone-interface.md).

## Statement and provenance

ID 1 verifies a successful, complete SP1 execution through one pinned
shrink machine and shard shape. The guest is identified by SP1's eight
KoalaBear VK words. Its committed values digest passes through as 32 bytes
in SP1 order. The example uses the guest and digest in the upstream
[recorded recursion input](https://github.com/succinctlabs/sp1/blob/d83ed91f96701209613720708f36ffce0e98ed33/sp1-gpu/crates/perf/recursion_records/shrink_input.bin).
The record supplies the compressed proof. This run started from that proof
without executing the original guest ELF. The CPU shrink STARK and all
five wrapper proofs were generated locally. A second CPU run in an
empty output directory reproduced the STARK, canonical witness, verifier
program and constants byte for byte.

The [exporter](../scripts/sp1-export) pins SP1 v6.10.0, circuit v6.1.0,
revision `d83ed91f96701209613720708f36ffce0e98ed33`. Its separate
workspace and lockfile isolate the upstream prover from the wrapper.
It checks the compressed input with `SP1CompressedVerifier`, compiles
the [shrink program](https://github.com/succinctlabs/sp1/blob/d83ed91f96701209613720708f36ffce0e98ed33/crates/prover/src/recursion.rs)
with VK verification and `PublicValuesOutputDigest::Reduce`, validates
the instruction stream and executes it. This program contains SP1's
complete-proof boundary assertions. Its verifying key is derived from
the program and checked against the published recursion key tree. The
exporter requires the configured tree root and VK verification enabled.
A cached proof also goes through setup, membership checks, public input
comparison, native shard verification and recursive verifier execution.

| File | SHA-256 |
|---|---|
| Upstream `shrink_input.bin` | `bd7e605eddb49bda995880c02a790241ca41253fff52f14d796db605694201b6` |
| Upstream `vk_map.bin` | `24cd296179e3490509cdb770a7af5c09470ee2f9232296c1033aed336565bb12` |
| Local SP1 `shrink.bin` | `ca9a869a44bd8ae78f08ae52981759c002f98bfc2ada383b44daa279a713619d` |
| Local `shrink.words` | `d10f99171b60b67d608c7bfcb40aa260400a4cc73b070e2e89e631e97365f022` |
| Local `verifier.z` | `405ccda2644d186c32168e53c5eea4bc78acd6369c06d945245ba235a98ed3b9` |
| Local `constants.bin` | `d694c9e8cf29c52cbefa60fd91502eea2c840044d391265e45cc270d54ac14d7` |

## Verifier

The upstream encoding in `shrink.bin` is a bincode `SP1RecursionProof`.
The dedicated verifier takes `shrink.words`, the same shard in
`Witnessable<InnerConfig>` order. Each coefficient is a canonical
little-endian u32. The verifier rejects missing, extra and noncanonical
words. The shrink key is constant in the verifier. Its membership proof
is checked during generation and contributes no private inputs. The
policy binds the shrink verifier's wiring through the fixed WHIR
commitment and binds the shrink VK digest in the IV. Each pair of SP1
words is packed most significant word first. The guest digest is the
bytecode field of the I-5 registration. Changing the guest changes the
fixed table. New verifier shapes require their own chain registration.

The upstream [shard verification circuit](https://github.com/succinctlabs/sp1/blob/d83ed91f96701209613720708f36ffce0e98ed33/crates/recursion/circuit/src/shard.rs)
runs over KoalaBear with modulus K = 2³¹ − 2²⁴ + 1 and extension
X⁴ = 3. The transcript absorbs the preprocessed commitment, start PC,
initial cumulative sum, untrusted-program flag and six zero pads. The
verifier checks LogUp GKR, the Hypercube zerocheck and AIR evaluation,
Jagged PCS sumcheck, stacked multilinear openings, Basefold batching,
Merkle authentication, FRI folds, work and final polynomial. The
[FRI parameters](https://github.com/succinctlabs/sp1/blob/d83ed91f96701209613720708f36ffce0e98ed33/crates/primitives/src/fri_params.rs)
give log blowup 3, 94 queries and 22 work bits. The stacking height
log is 18 and maximum row log is 19. This SP1 protocol uses multilinear
evaluation claims. Its opening checks differ from the PIL2 DEEP quotient
in Track 3.

The circuit requires a complete proof, exit code zero, the published
recursion root and a matching Poseidon2 digest of the recursion public
values. It binds the guest key and the 32 committed bytes to I-1.
Each byte and 256 times that byte must fit in 16 bits. Each group of
eight bytes is packed big-endian per I-6. A group beginning with four
0xff bytes is excluded by a nonzero check, including the exceptional
canonical lane p−1. This is a local admission restriction.

The compiler produced 104,923 base and 155,893 quartic operations,
27,708 Poseidon2 permutations, 187,248 selects and 17,056 prefix checks.
The [lowering](../scripts/sp1-export/src/plan.rs) converts all instructions
to a zlib-compressed sequence of opcodes with little-endian u32 operands.
Outputs receive consecutive scalar IDs, starting with zero and one.
The 1,999,041 cells include the key constants and assertion operands.
Unsupported instructions stop export. Input bit hints retain upstream
boolean, reconstruction and modulus checks. Literal division by zero
encodes an assertion of a zero numerator with result one. For variable
divisors the circuit requires an inverse, excluding the exceptional
zero-over-zero case.

### Prefix checks in verifier v2

The [pinned chip's preprocessing](https://github.com/succinctlabs/sp1/blob/d83ed91f96701209613720708f36ffce0e98ed33/crates/recursion/machine/src/chips/prefix_sum_checks.rs#L128-L151)
reads extension one and base zero for the first accumulators and then
reads the prior outputs. The exporter checks the constant wire IDs for
both seeds and the lengths of all four vectors. Each emitted step is
real by construction. The [chip constraints](https://github.com/succinctlabs/sp1/blob/d83ed91f96701209613720708f36ffce0e98ed33/crates/recursion/machine/src/chips/prefix_sum_checks.rs#L239-L273)
include booleanity of `is_real` and `x1`, the accumulator recurrences
and memory reads and writes. The fixed program has no prover-controlled
real-row flag. Version 2 constrains `x1 (1 − x1) = 0` at every one of the
17,056 steps, then computes `acc' = acc (1 − x1 + (2 x1 − 1) x2)` and
`field' = x1 + 2 field`. The wiring bus binds the reads and writes.
The added assertions change the fixed commitment and all wrapper
proofs. The upstream shrink proof and canonical witness remain
byte-identical. Use the v2 registration data. If a registry already
contains a v1 entry, adding v2 appends a new chain. Consumers must
select the v2 index because the old entry remains available.

## Non-native AIR

Each KoalaBear residue has a centered representative in [−H,H] with
H = 1,065,353,216. A reduced cell equals `lo + 65536 hi − H`. Tagged
lookups require 0 ≤ lo ≤ 65535 and 0 ≤ hi ≤ 32512. The additional
equation `(hi − 32512) inv = lo` forces lo = 0 at the top endpoint.
This also applies to the intermediate squares of the cubic S-box.
Quotients are offset signed integers with checked 16-bit digits.

* A base product and each group of up to four quartic products are
  reduced via an integer equality `sum = K q + remainder`. Repeated
  products implement X⁴ = 3. The absolute difference of the two sides
  is at most `4 H² + 2 H + K 2³¹`, below the Goldilocks modulus.
* Poseidon2 uses 8 full and 20 partial rounds. Each permutation takes
  27 rows. The two ten-round partial sections use matrices generated
  from the upstream linear layers on basis vectors. Current and future
  S-box outputs have zero coefficient in each nonlinear input.
  For a 26-term dot product, split each coefficient at B = 65536.
  Enforce `lo_sum = r + K q_lo + B carry` and
  `hi_sum + carry = K q_hi` with unsigned 16-bit low quotient, signed
  32-bit high quotient and signed 48-bit carry. The first difference is
  bounded by `26 B H + 2 H + B K + 2⁶³` and the second by
  `26 B H + 2⁴⁷ + K 2³¹`. Both fit strictly below the modulus.
* Main and late-1 commit all arithmetic operands, reductions and lookup
  frequencies before the independent bus coins. The fixed table binds
  selectors, constants, addresses and signed multiplicities. Tags 0 and
  1 are the range tables. Wire tags start at 2. A wire's first occurrence
  sends to all other uses. Late-2 carries one cumulative sum, 18 groups
  of at most seven fractions, and seven square boundary witnesses.
  The accumulator starts at zero and the final transition uses zero
  extension. Cross-multiplication has degree at most eight.
* The original four-table protocol retains the unused zero quotient
  message. Two dual WHIR openings use the Track 2 n26 schedule with
  initial log inverse rate 4, five folds of four, queries 58/39/30/24/21
  and work 24/24/22/20/20. The AIR fills 933,524 of 1,048,576 rows.
  The blank and populated fixed tables agree. The I-7 bridge uses
  32,133 rows and 21,344 memory cells. The wrapper enforces the frozen
  `Layout::SHRINK_N20` and uses the fixed n19 core and n17 Stage B.

## Measured chain

The [registration data](../crates/sp1-verifier/fixtures/sp1.json) give
the three I-5 programs, guest key, committed digest, chained key, fixed
root and first coefficient. The [Rust replay](../crates/sp1-verifier/tests/chain.rs)
pins the expected commitments independently of that file and verifies
all layers. It derives the blank registration, independently commits
the populated fixed table and compares both commitments. The registry
JSON must agree with the derived values. A separate all-rows test
checks every padded row, wiring equality, limb and quotient mutations,
signed fan-out, range multiplicity and every operation family. The
exporter test derives the mutation offsets from typed upstream fields.

| Layer | Bytes | Baseline 1T (s) | Optimized 8T median (s) |
|---|---:|---:|---:|
| SP1 shrink STARK with key and path | 891,790 | | |
| Canonical shard witness | 919,016 | | |
| Dedicated n26 | 531,988 | 2,335.666 | 499.167 |
| I-7 n24 | 225,032 | 305.459 | 42.746 |
| Frozen shrink n20 | 120,840 | 207.272 | 30.560 |
| Fixed core n19 | 60,688 | 264.426 | 34.447 |
| Stage B n17 | **38,848** | 42.536 | 9.165 |
| Whole chain | | 3,338.816 | 656.443 |

Layer timers cover proof generation, verification and writing. Whole-chain
times include key derivation and circuit construction. The guard stopped the
initial baseline attempt at 3.52 GiB. The completed single-worker retry
peaked at 2.845 GiB and the highest sample across three eight-worker runs
was 2.839 GiB. See the [benchmark methodology](prover-optimization.md)
for allocator settings and individual trials. The final wire has SHA-256
`084c08088331a9bed3c09c737d0daa5b3e32872c8546dab68ac6bb897f80a89a`.

The [Osaka runner](../scripts/track_osaka.py) checked the manifest and
all five runtime pins before calling the S-31 contracts. On one
private Foundry Anvil deployment, registry
`0x5fc8d32690cc91d4c39d9d3abcbd16989f875707`, the first three `addChain`
calls returned index zero within their respective IDs. Each separate
`register` transaction returned the expected I-5 chained key. Each
`verifyFor` measurement used a fresh transaction after registration.

| VM | ID | Proof bytes | Calldata bytes | Intrinsic gas | Execution gas | Cold receipt gas |
|---|---:|---:|---:|---:|---:|---:|
| leanVM Case A | 3 | 38,752 | 38,948 | 640,424 | 3,933,438 | 4,573,862 |
| ZisK | 0 | 38,784 | 38,980 | 641,128 | 3,937,955 | 4,579,083 |
| SP1 | 1 | 38,848 | 39,044 | 642,344 | 3,931,579 | **4,573,923** |

The same deployment then added Production and Counter at ID 3,
indices 1 and 2. Their cold receipts were 4,589,194 and 4,575,637 gas.
The dispatcher check adds 34 execution gas to each route.

For each of the three VM proofs the runner required `InvalidProof()` with a registered
wrong key, a changed public digest, four individual byte flips and
each other guest's header. It then registered the same chain and key
under both other VM IDs to isolate the ID check. All 30 rejection
calls passed. The reference leanVM receipt used chain index two.
Index zero saves 12 intrinsic gas. The frozen S-31 manifest SHA-256 is
`aef966119b197a366a18b997e6df1f0e1944dafab4ecd0971c34a277d88fd7e8`.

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

The [calculator](../soundcalc/soundcalc_wrapper/track4.py) uses exact
fractions and explicit JBR with m = 6, zero conjectural proximity bounds
and the existing I-4 Merkle binding and Fiat–Shamir assumptions. It
charges two dual WHIR openings, 125 lookup terms per row with degree-two
fingerprinting, up to 64 checks for the selected operation, 16 canonical
boundaries, start and end checks, 18 fraction groups, 20 zerocheck
rounds, 336 opening coefficients, both terminal checks and Goldilocks
work bias. The remaining layers use the unchanged backbone calculation.
Each layer below Stage B must fit 2⁻¹³¹. The admission test requires
`2 * union**2 <= LIMIT**2` with `LIMIT = 2**-128` before display rounding.

| Wrapper cost | Bits |
|---|---:|
| SP1 AIR n26 | 131.995917 |
| Bridge n24 | 133.032198 |
| Shrink n20 | 133.680796 |
| Fixed circuit n19 | 131.088369 |
| Stage B n17 | 129.696427 |
| **Union** | **128.892033** |

SP1's published target is **100 bits**. Conditional on agreement at most
9/16 and independent uniform KoalaBear draws, a single trial missing
all disagreements and passing the work test has probability at most
`(9/16 × 1017 × 2²¹/K)⁹⁴ × 509/K`, or **99.890801 bits**.
The factors allow for the low-bit sampling of up to 21 query bits and
22 work bits. This one event excludes sumchecks, folding, batching,
the recursive execution reduction and repeated trials. A complete
upstream execution bound remains unestablished. I-4 credits no inner
security. This calculation is separate from Tarn translation validation.

## Reproduce

Run these commands from the repository root. The example rederives the
fixed commitment, compiles the bridge both with and without the witness
and verifies all cached layers. Give it an empty directory under
`.context/tmp` to generate all five proofs. The Osaka runner takes
optional ZisK and SP1 fixture directories in that order and uses the
pinned local Tarn outputs or the `.context/tmp/stage-b-vmless-osaka.zip`
replay bundle. It runs Forge in a scratch copy.

```sh
guard="$PWD/.context/tmp/global_h.sh"
"$guard" 3.5 cargo test --release -j 1 -p starkryoshka-sp1-verifier \
    --all-features -- --test-threads=1
"$guard" 3.5 env CARGO_TARGET_DIR="$PWD/.context/tmp/sp1-export-target" \
    cargo test --release --locked -j 1 \
    --manifest-path scripts/sp1-export/Cargo.toml -- --test-threads=1
"$guard" 3.5 cargo run --release -j 1 -p starkryoshka-sp1-verifier \
    --features prover --example sp1 -- crates/sp1-verifier/fixtures
"$guard" 3.5 env PYTHONPATH=soundcalc python3 -m soundcalc_wrapper.track4
"$guard" 3.5 .venv/bin/python -m pytest -q soundcalc/tests
"$guard" 3.5 python3 scripts/track_osaka.py
shasum -a 256 tarn/stage-b-vmless/MANIFEST.json
```

To independently regenerate the SP1 verifier from the pinned upstream
inputs, compare the two downloaded hashes to the table above before
using them. The following procedure verifies the saved CPU proof.
Omit the `cp` command in a fresh directory to prove again. The shape and
key determine the program. A different valid proof can change the
witness and all subsequent proof bytes.

```sh
root="$PWD"
guard="$root/.context/tmp/global_h.sh"
work=$(mktemp -d "$root/.context/tmp/sp1-replay.XXXXXX")
rev=d83ed91f96701209613720708f36ffce0e98ed33
url=https://raw.githubusercontent.com/succinctlabs/sp1/$rev
curl -fsSL "$url/sp1-gpu/crates/perf/recursion_records/shrink_input.bin" \
    -o "$work/shrink_input.bin"
curl -fsSL "$url/crates/prover/src/vk_map.bin" -o "$work/vk_map.bin"
shasum -a 256 "$work/shrink_input.bin" "$work/vk_map.bin"
cp crates/sp1-verifier/fixtures/shrink.bin "$work/"
(
    cd "$work" || exit 1
    "$guard" 3.5 env CARGO_TARGET_DIR="$root/.context/tmp/sp1-export-target" \
        cargo run --release --locked -j 1 --manifest-path "$root/scripts/sp1-export/Cargo.toml"
)
cmp "$work/verifier.z" crates/sp1-verifier/src/verifier.z
cmp "$work/constants.bin" crates/sp1-verifier/src/constants.bin
cmp "$work/shrink.bin" crates/sp1-verifier/fixtures/shrink.bin
cmp "$work/shrink.words" crates/sp1-verifier/fixtures/shrink.words
```
