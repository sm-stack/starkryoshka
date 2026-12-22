# Goldilocks³ schedule checks

From the repository root, run `make soundcalc PYTHON=python3` with Python 3.10+
and pytest. The calculator itself uses the standard library. The live tests
load the official `ethereum/soundcalc` checkout from `.context/tmp/soundcalc-ref`
(reference commit `aa654545cf8ce168d08a585a0e05876580e8bb21`). Without that
checkout the live tests skip and the offline vectors still run.

From this directory, run

```sh
python3 -m soundcalc_wrapper --details
python3 -m soundcalc_wrapper.search
python3 -m soundcalc_wrapper.compare_projection
python3 -m soundcalc_wrapper.codegen --check
```

The search compares first folds of five and six with fixed initial rates,
one-bit domain shrink and two or three iterations. It minimizes expanded
dual-tree bytes, then public dual-tree bytes, then error. The JSON files
pin the selected profiles. The fast profile is insecure and test-only.
Codegen validates profiles and emits the field permutation tables, the
Stage A schedule constants, `WrapperParams.sol` and the compiled Stage B
maps. The [projection compiler](soundcalc_wrapper/projection.py) runs the
Rust `export_wiring` example, so it needs Cargo and Foundry's `cast`.
The Proth191 deployment measurements are archived at `b66be7f`. The
Solidity and Tarn ports are Step G3.

## Accounting

The official comparison uses the upstream batched binary tree and
checks individual WHIR errors at relative tolerance below `1e-12`.
Local transport counts a separate setup opening to depth nine when
requested and all nonzero grinding nonces. Round 0 costs eight bytes
per element. Later leaves, OOD responses, sumcheck messages and the
terminal polynomial cost 24 bytes per element. Every digest costs 32
bytes. Expected sizes charge a payload per draw as upstream does.
`stages.exact_size` deduplicates both payloads and siblings for actual
draws. One-stage gas figures are planning estimates pending G3.

The one-stage budget retains a generic lookup. Stage A uses a native
degree-eight gate reduction without a 12-bit range lookup. The algebraic
union uses the cubic field size, outward rational bounds and conservative
OOD denominators. Hash collision work is separate. The blinding count
measures base-field coordinates and cannot establish privacy by itself.

## Two-stage candidates

Each schedule halves the domain and uses folds [5, 4], one OOD sample
and zero fold grinding. Stage A has logical degree log 16, increased
to 17 for Zk. The 4-ary Poseidon2 tree heights are 11 and 11 in NonZk,
12 and 12 in Zk. Stage B uses one binary Keccak-256 tree per iteration
and the estimates charge all 256 terminal coefficients, 17 degree-eight
rounds and four terminal values. L1 proof sizes exclude the ABI envelope.
The production proofs are 39,168 bytes in NonZk, which sends a
223-coefficient prefix, and 39,800 bytes in Zk.

| Profile | b0 | m | Queries | Work | Stage bits | Composed NonZk / Zk | Expected / max B |
|---|---:|---:|---|---|---:|---|---|
| A NonZk | 11 | 4 | 20,15 | 26,24 | 131.589943 | — | — |
| A Zk | 12 | 3 | 18,14 | 26,24 | 129.445877 | — | — |
| B CPU | 12 | 3 | 18,14 | 26,24 | 129.445877 | 129.151634 / 128.445877 | 39628 / 40440 |
| B GPU | 13 | 2 | 16,12 | 34,32 | 129.518354 | 129.210463 / 128.481660 | 36969 / 37688 |
| B GPU | 14 | 1 | 15,12 | 34,32 | 129.817216 | 129.446879 / 128.619632 | 36978 / 37656 |

### Capacity assumptions

The fixed-path model in `stages.circuit` allocates one cell per
nonlinear result, with linear combinations folded into gate inputs.
Cubic multiplication evaluates the quadratic factors at 0, 1, −1, 2
and infinity, then interpolates the product and reduces linearly.
The native Rust implementation uses six products. Using six products
in the circuit would take 131,910 Zk cells, exceeding n17.

Each parent receives three sibling digests. Start the current child
in slot zero and conditionally swap slots 0 and 1 on the low index bit,
then 0 and 2 plus 1 and 3 on the high bit. Each swap costs one product
per lane. Query samples and work outputs exclude the all-ones high
word with an inverse witness. The layout assumes first-try samples
and short fold labels. See `transcript_permutations` for the planned
frame groups.

| Mode | Permutations | Seventh powers | Products | Bits | Other inputs | Cells | Rows |
|---|---:|---:|---:|---:|---:|---:|---:|
| NonZk | 627 | 94,050 | 21,425 | 2,446 | 6,851 | 124,772 | 118,232 |
| Zk | 651 | 97,650 | 22,048 | 2,254 | 7,120 | 129,072 | 122,248 |

These are exact totals for the specified model, which is an upper bound
for the compiled G2 circuit. That circuit uses 111,785 and 117,410 cells
with 105,907 and 111,170 rows. It saves cells by stopping each path at a
sixteen-digest cap per tree, evaluating constant permutations during
compilation and using a two-level DFT for the round-0 fold. Extension
products keep the five-point quotient form above. The expanded Merkle
paths alone rule out n16 in this layout.
