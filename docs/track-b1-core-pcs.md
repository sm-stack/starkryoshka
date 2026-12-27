# B1 · Poseidon2 BEEP for the universal core

Prototype based on 8446d5a. The shrink policy, program-chain rule, n20
layout and n19 machine stay fixed. Only the proof of that machine and the
proof it passes to L1 change. Both transcript contexts are specific to B1.

## Decision

**No-go for the 4.0M target and the 4.2M fallback.** Depth-three Case A
costs **5,586,116 gas**, down 729,390 (11.55%) from the
[frozen 6,315,506 receipt](l1-backbone-interface.md#i-7-bridge).
The remaining gap is 1,586,116 gas. The proof shrank from 39,680 to
37,744 bytes. B1 fits n17 with two spare rows, but L1 still evaluates the
RVM relation, the core PCS reduction and a sizeable linear functional.

One B1 deployment verified all three routes. The implementation uses
`Policy::SHRINK_N20`, `Layout::SHRINK_N20`, each existing shrink program
digest and the fixed `Key::CORE_SHRINK`. This revision represents a shrink
key by its policy, layout and program digest. It has no separate
`Key::SHRINK` constant. The n20 fixtures, registry source and both frozen
Tarn packages are unchanged. Installing B1 itself would require a fresh
verifier bundle and matching registry code pins. Adding a guest still
requires only the existing registration procedure.

### Cold Osaka measurements

Foundry Anvil ran one cold `ProgramChainRegistry.verifyFor` transaction
per fixture per build. Deployment, chain addition and key registration
each ran in separate transactions. The two builds used identical proofs.
The receipt includes intrinsic gas and the registry call. All receipts
exceeded the calldata floor.

| Fixture | Depth | Proof B | Calldata B | Fast gas | Optimized gas | Over 4.0M |
|---|---:|---:|---:|---:|---:|---:|
| Production | 2 | 38,224 | 38,436 | 6,247,735 | 5,571,643 | 1,571,643 |
| Counter | 2 | 38,768 | 38,980 | 6,257,671 | 5,581,544 | 1,581,544 |
| Case A | 3 | 37,744 | 37,956 | 6,262,680 | 5,586,116 | 1,586,116 |

The first seven rows below are inclusive satellite calls from Anvil's
`callTracer`, in the order of `Verify.lean`. Main's remaining cost is
its inclusive gas less those calls. The registry cost is execution gas
outside Main. This separates call overhead from the base and calldata.

| Optimized component | Production gas | Counter gas | Case A gas |
|---|---:|---:|---:|
| Inner PCS reduction | 451,141 | 451,141 | 451,141 |
| Both Poseidon2 permutation checks | 791,536 | 791,536 | 791,536 |
| RVM bus | 336,530 | 336,530 | 336,530 |
| RVM chips | 244,624 | 244,624 | 244,624 |
| Remaining Stage B AIR | 211,142 | 211,142 | 211,142 |
| Final BEEP checks | 630,861 | 630,861 | 630,861 |
| Batched functional | 1,246,862 | 1,246,862 | 1,246,862 |
| Remaining Main execution | 994,021 | 994,607 | 1,015,843 |
| **Tarn subtotal** | **4,906,717** | **4,907,303** | **4,928,539** |
| Registry overhead | 33,354 | 33,881 | 32,893 |
| Intrinsic base and calldata | 631,572 | 640,360 | 624,684 |
| **Total receipt** | **5,571,643** | **5,581,544** | **5,586,116** |

At fixed calldata and registry cost, Case A needs a 32.18% cut in Tarn
execution. As a sensitivity check, setting the entire batched functional
to zero would still leave 4,339,254 gas. The target requires savings
across several components. The earlier 3,654,414-gas n17 reference
checks a different Stage A relation. Its cost does not carry over to an
n17 verifier of the universal core.

### Proving on Apple M4 Pro

Release builds used one Rayon thread. Core timing includes trace
materialization. Stage B timing includes the private tape check. Peak
RSS is the guard's sampled process-tree value for a full proving run.

| Fixture | Raw core B | Core s | Stage B s | Peak RSS GB |
|---|---:|---:|---:|---:|
| Production | 60,400 | 117.37 | 29.62 | 0.67 |
| Counter | 60,688 | 121.55 | 31.63 | 0.64 |
| Case A | 60,880 | 114.78 | 29.36 | 0.61 |

Production and Case A used the original n20 fixtures. Their core times
and peaks are from the first complete runs. After changing the outer
transcript to bind a digest of the reduction, both final Stage B timings
used the same cached raw cores (0.47 GB peak each). Counter ran end to
end with that final transcript. Preparing its missing n20 input from the
Counter n24 program took another 230.70 s at 1.01 GB peak. No n26 proof
was regenerated.

### Validation

The optimized runtime sizes are 20,263 B for Main, 14,520 / 24,524 /
16,280 B for satellites 0–2 and 6,111 B for the registry. The largest
contract has 52 bytes of EIP-170 headroom. A fresh fast build peaked at
4.29 GB. The optimized build reused the export and peaked at 1.62 GB.
Tarn accepted 15 of 21 layout trials. Six failed internally in
`CheckLayout/arrayRewrite`. The 4,713,404-gas trial did not yield the
deployed bundle. Only the selected bundle contributes to the optimized
receipts above.

- Rust formatting and Clippy passed. The B1 tests passed with and without
  the prover feature. The original BEEP and RVM library tests passed, as
  did five RVM regression tests covering the frozen key, statements,
  one-tree proving and the production chain.
- Both Foundry tests passed. Rust and Foundry accepted all three routes
  and rejected modified proofs, wrong program keys and wrong
  public-values hashes. The Foundry wrong-key case registers the other
  key first so that the verifier sees the mismatched statement.
- All 14 tests in the B1, Stage B RVM and BEEP Python suites passed.
- Both `tarn build --fast` and `tarn build` completed. The gas condition
  for `tarn verify` was not reached. Translation validation remains
  outstanding. This experiment adds no end-to-end Lean proof.

## Selection

The existing four-way WHIR verifier uses 3,471 rows. Even dropping the
first two levels of every path for free saves only 300 rows. An eight-way
node cannot hold eight four-lane digests in a width-16 permutation. The G0
19/15 WHIR option at 26 work bits still costs 2,853 rows. A fixed verifier
would need to receive the n20 machine's two commitments and replay its
relation. B1 instead reuses both random RS codes, with the first
interleaving widened to 128 base rows. The second has 32 cubic rows.
The evaluation points are the existing 63-bit Keccak samples in Goldilocks.
The four DEEP points and sumcheck challenges per code use the cubic field.

| Work in the 64-column circuit | Blocks of three rows |
|---|---:|
| Statement and commitment seed | 6 |
| Lookup transcript | 90 |
| Zerocheck and main openings | 26 + 21 |
| Final 128 cubic coefficients | 32 |
| 14 paths of 11 leaf blocks and 11 nodes | 308 |
| 10 paths of 8 leaf blocks and 11 nodes | 190 |
| Nine lookup layer checks | 9 |
| Total | 682 |

The second domain uses 21 random bits. Its unused high half is padded to
make an eleven-level quaternary tree. Keccak drives the public PCS draws,
so the verifier knows each index and evaluation point. The two weighted
leaf sums are linear claims directly on the input cells of the leaf
sponges. No query rows are needed. The first leaf's last four padding
lanes are pinned to zero. Duplicate indices keep their original weights.

After the second five folds, bind the final coefficients by continuing
the machine transcript. Sample the last queries, batch their answers and
the DEEP evaluations into the current claim with a fresh coin, and reduce
the resulting inner product in seven quadratic rounds. Stage B pins the
last multilinear evaluation against the private coefficients. The second
batch costs 14/|F| and the seven folds cost another 14/|F|. This trades
336 public bytes, a digest and a scalar for the 3,072-byte polynomial.

Run `PYTHONPATH=soundcalc python3 -m soundcalc_wrapper.core_pcs` for the
exact rational accounting. The model treats commitments as binding,
transcripts as ideal, and the shared domains as random as in the frozen
BEEP game. The union charges the domain errors twice. The remaining
terms use the existing arbitrary-interleaving certificates and check the
seven-fold constant. The wrapper figure excludes guest execution and is
not a concrete QROM reduction or a formal proof of the new implementation.

Both instances use 14 and 10 queries. Inner work is 24 and 21 bits,
outer work is 22 and 21 bits. The worst-case proof is **39,088 bytes**.

| Algebraic error budget | Bits |
|---|---:|
| leanVM AIR n26 including the bytecode opening | 131.963840 |
| Generic n24 adapter or bridge | 133.032198 |
| Shrink n20 | 133.680796 |
| B1 core n19 | 131.088369 |
| Stage B n17 | 129.696427 |
| Generic four-layer union | 129.070429 |
| Case A five-layer union | 128.888265 |

The generic union omits the n26 term. Both sum the layer errors as exact
fractions before taking the negative base-two logarithm.

## Wire and checks

The registry call and statement encoding are unchanged. Both B1 contexts
absorb the raw 65-byte statement. The machine uses the existing nine
Goldilocks words. The inner Keccak state after the first DEEP answers is
reduced to four seed lanes for the machine, followed by the B1 tag
0x4231. The outer transcript absorbs the Keccak-256 digest of the complete
5,008-byte reduction under the label `opening` before sampling its own
DEEP points. All offsets below are relative to the first
byte after the outer commitment.

| Offset | Core reduction |
|---:|---|
| 0 | First root and four DEEP answers |
| 128 | 107 machine challenges and openings |
| 2,696 | Seven folds with four split answers each |
| 3,704 | Second root and four DEEP answers |
| 3,832 | First work nonce and authenticated sum |
| 3,864 | Five folds with split answers |
| 4,584 | Digest of 128 closing coefficients |
| 4,616 | Second work nonce and authenticated sum |
| 4,648 | Seven quadratic messages |
| 4,984 | Final evaluation |

The raw core also carries private machine messages, the two Poseidon2
multiproofs and the closing coefficients. Only the public reduction goes
on chain. The n17 proof then supplies the outer DEEP answers, eleven
octic rounds, 90 openings and the standard BEEP opening. The claim
functional has 1,252 powers including the openings. The total bound
assumes maximal binary sibling counts, so no short-path nonce search is
needed.

The security estimate counts the same n26 link, n24 bridge and n20 shrink
as Track 2. It inherits their hypotheses, including the conditional
additive-domain model for the bytecode opening. It uses the BEEP
random-domain bounds for the two codes, the existing one-tree RVM
zerocheck, lookup and LogUp degrees, and 200 outer AIR constraints. It
credits the prescribed work checks in the interactive model. Binding of
the two Poseidon2 trees, the closing sponge and Keccak trees, and ideal
Fiat–Shamir draws are assumptions. This calculation alone does not certify
128-bit post-quantum security of the deployed hash functions or the
non-interactive composition.

## Reproduction

Run from the repository root on the shared Mac. The shell variable
`guard` below names the shared lock. Every heavy invocation, including
those launched by the Python driver, runs inside the lock.

```sh
guard=/Users/smstack/conductor/workspaces/starkryoshka/sydney/.context/tmp/global_h.sh
export UV_CACHE_DIR="$PWD/.context/tmp/uv-cache"
PYTHONPATH=soundcalc python3 -m soundcalc_wrapper.core_pcs
"$guard" 3.5 cargo test -j 1 --release -p starkryoshka-stage-b-core-pcs
"$guard" 3.5 uv run --with pytest python -m pytest -q \
    soundcalc/tests/test_core_pcs.py soundcalc/tests/test_stage_b_rvm.py \
    soundcalc/tests/test_beep.py
```

The production shrink input and the depth-three Case A n20 proof are
checked in. Counter has a checked-in final statement but no separately
stored n20 proof. The example can regenerate its n24 and n20 inputs.
The example verifies each n20 proof, compiles the fixed core and checks
the resulting key, layout and statement. It caches raw cores under
`.context/tmp`. Set `B1_REBUILD=1` to force fresh proving.

```sh
for name in prepare-counter production counter case_a
do
    "$guard" 3.5 cargo run --release -j 1 -p starkryoshka-stage-b-core-pcs \
        --features prover --example b1 -- "$name" || break
done
```

Use the pinned Tarn CLI and library. Build the CLI once in the disposable
checkout below. The driver seeds the Lake dependency from that checkout.
It generates temporary Solidity copies of the frozen registry, interface
and Poseidon2 code with local verifier code pins inside the sibling
package. The measured calls use one deployment and separate transactions
for chain addition, key registration and verification. The `fast` action
uses `tarn build --fast`. Use `build` for the optimized bundle. Run
`foundry` after either build to collect receipts in
`.context/tmp/b1-gas.json`.

```sh
git clone --filter=blob:none https://github.com/sm-stack/tarn .context/tmp/tarn
git -C .context/tmp/tarn checkout --detach 7dfdba89cf34b5ce9296c695442741264a1a5208
(cd .context/tmp/tarn && "$guard" 3.5 cargo build --release --locked -j 1 -p tarn-lang)
"$guard" 4.5 python3 scripts/core_pcs.py build
"$guard" 3.5 python3 scripts/core_pcs.py foundry
```
