# Wrapper parameter checks

From the repository root, install pytest once with `python3 -m venv .venv`
and `.venv/bin/python -m pip install pytest`. Run `make soundcalc` for
the report, tests and generated-file comparison. Runtime calculations use
the Python 3.10+ standard library. From this directory run

```sh
python3 -m soundcalc_wrapper --details
python3 -m soundcalc_wrapper.search
python3 -m soundcalc_wrapper.codegen
python3 -m soundcalc_wrapper.codegen --check
```

The standalone search prints both legacy n14 comparison schedules without changing files. Code generation
reads the reviewed JSON files. Rust uses byte arrays and Solidity uses packed
`bytes` constants with one byte per round in chronological order. Only Rust
unit tests can access the `fast` module. A production caller cannot override
the verifier's minimum security level or hash width.

## Two-stage profiles

The report checks both modes of `params/stage_a_n16_poseidon2.json` against
`params/stage_b_n17_keccak.json`. The [specification](../docs/phase0-spec.md#stage-a-inner-wrapper)
gives measured counts and Stage B proof sizes. The single-tree outer
uses one degree-six Zerocheck, four terminal responses and no lookup.
The inner budget includes a final batch of shifts and the residual
quadratic sumcheck. Code generation also verifies the Poseidon2
parameters and emits the Grain keys and all three Rust schedules.
Generation and drift checking require Cargo and Foundry's `cast`.
[projection.py](soundcalc_wrapper/projection.py) compiles the Rust affine
basis into the two binary maps shared by Rust, Wasm and Solidity and pins
their ordered page digests in `WrapperParams.sol`. Keep the generated
maps in the checkout when rebuilding the verifier. The build reports
live and padded multiply-add counts and rejects register or page overflow.
Run `python -m soundcalc_wrapper.compare_projection` here to compare the
pure S3-B map with 128-slot and 512-slot tagged S3-A buses on both
Rust exports. This charges lookup error and terminal batching in the bus
estimate. Only the smaller bus fits 50.5 KiB at maximum spread. Both
need more projection operations than S3-B. Add `--families` to measure
the effect of each wiring band on the pure map. This diagnostic omits one
band at a time from the cost model, retains the shared S-box template and
recompiles. The marginal savings overlap.

| Wiring band | NonZk marginal FMAs | Zk marginal FMAs |
| --- | ---: | ---: |
| Control | 1,334 | 2,186 |
| Equality and masks | 458 | 944 |
| Cubic rounds | 232 | 256 |
| Powers and bits | 93 | 87 |
| Checkpoints and terminal | 389 | 560 |
| Linear functional | 983 | 1,254 |
| Query bands | 1,861 | 1,714 |
| Assertions | 422 | 561 |
| Transcript inputs | 1,062 | 1,230 |
| Leaf inputs | 567 | 612 |
| Path inputs | 275 | 309 |

Run `pytest tests/test_stages.py` here to check
`stages.exact_size` against both production vectors and `stages.calldata`
against the measured ABI gas floors. Execution gas comes from Foundry.

All outer profiles use n17, two folds of widths 16 and 32, domain halving
and full Keccak-256. Each pair below gives NonZk then Zk. Expected sizes
include the 233 or 249 terminal coefficients selected by the circuit layout.
The report adds the two rational interactive errors before rounding.
Keccak limits the separate generic collision bound to 128 bits.

| Profile | m | Queries | Query work | Work per fold | Outer bits | Composed bits | Expected proof B | Maximum proof B |
| --- | ---: | --- | --- | ---: | ---: | --- | --- | --- |
| CPU b₀ = 12 | 3 | 18, 15 | 26, 24 | 0 | 129.461255 | 128.602930 / 128.204018 | 47,374 / 47,758 | 48,224 / 48,608 |
| GPU b₀ = 13 | 3 | 16, 14 | 34, 32 | 0 | 129.025949 | 128.346802 / 128.005725 | 45,071 / 45,455 | 45,856 / 46,240 |
| GPU b₀ = 14 | 5 | 14, 12 | 34, 32 | 12 | 129.772374 | 128.766198 / 128.326120 | 41,256 / 41,640 | 41,896 / 42,280 |

The GPU files `params/stage_b_n17_gpu_b13.json` and
`params/stage_b_n17_gpu_b14.json` are projections only. Only the CPU
profile generates verifier schedules. Optional `grinding_bits_folding`
has one array per round and one work factor per folded variable. At
b₀ = 14 the model includes nine additional eight-byte nonces.

`stages.search` minimizes fixed witness cells, including full paths per draw,
bit decompositions, products, proof fields and fifth powers. The separate
compact replay estimate uses maximal path spread without retries. Pytest compares its result with
both pinned profiles. It searches two or three rounds with $7 \le b_0
\le 12$, one shared multiplicity from 1 to 32, folds from 1 to 5, domain
halving, even index widths, at most 32 draws per round and at most 256
final coefficients. Query-only lower bounds and monotone costs prune
the search. The composed rational union must pass before cost comparison.
Supply the original per-round draws to `stages.permutations` for an exact
deduplicated tree count. Rust replay counts actual transcript retries.

## Bound and scope

The reference is [ethereum/soundcalc at aa654545cf8c](https://github.com/ethereum/soundcalc/tree/aa654545cf8ce168d08a585a0e05876580e8bb21).
Pytest imports the optional checkout at `.context/tmp/soundcalc-ref` read-only.
Hardcoded vectors cover both JBR multiplicity modes and the reference bit
counts even when the checkout is absent.

- WHIR uses one polynomial for DirectEval and a power batch of two for
  CommittedTree. Both use constraint degree 3, one OOD
  sample per transition and query-only grinding in deployed profiles. Work is the reference
  $\log_2\sum 2^w$, including zero-bit phases. A shift uses the preceding
  query count and work factor. The final check uses the last query set.
- The official calculation uses binary64, including the default-gap ceiling
  behavior. The production union independently rounds $1/\sqrt{\rho}$ upward
  to 96 fractional bits and uses rational arithmetic. It substitutes the
  conservative OODS term $\ell_i^2 (N_i/(p-N_i-|D_i|))^{s_i}/2$ once per
  transition. Each official term, each conservative OODS term and the full
  sum including PIOP must be at most $2^{-128}$ before display rounding.
- Shrinking by $\Delta$ shifts the domain log down by $\Delta$, the degree log
  down by $k$ and the inverse-rate log up by $k-\Delta$. All selected schedules
  use the upstream $\Delta=1$. Generalized $\Delta=2$ is a modeling extension.
  Its protocol reduction needs separate justification before deployment.
- One quadratic gate batch of width $w$ and one scalar lookup use
  $R=n+n(n+1)/2$ cubic rounds on $N=2^n$ logical rows. Public GKR costs
  $24(3R+w+2+4(n+1))$ bytes. Private GKR adds two scalars per nonempty
  instance, or $48(n+1)$ bytes. At row log 16 and width three this gives
  12,696 and 13,512 bytes. The wide n16 projection budgets 16 gate
  terminals and 4096 rows, giving 8160 and 8784 bytes. The synthetic
  parity vectors use three gate terminals, so their GKR portions are
  312 bytes shorter. The circuit must reserve mask slots within its
  logical capacity and may use directly evaluated fixed columns.
  The Phase 1D-2 mini-circuit uses 28 periodic gate terminals and thus
  8448 and 9072 GKR bytes, 288 more than the 16-terminal projection.
- Both reductions defer their mask claims to one shared witness opening.
  Reserve $(255+4n+64+1)/p$ for gate batching, row checking, cubic rounds,
  up to 64 point claims followed by the sparse claim, and setup batching.
  Retain the conservative $16N^2/p$ collision allowance and add $2N/p$
  for poles, $3n(n+1)/(2p)$ for lookup sumchecks and $2(n+1)/p$ for layer
  batching and interpolation. Budget $(2n+1)/(p-1)$ for both local mask
  aggregations and their nonzero merge challenge, even in public mode.
  Include $688/(p-1)$ for the mini-circuit wiring polynomial and $180/p$
  for up to twelve padding evaluations of degree at most 15.
- These are interactive algebraic bounds with the reference grinding model.
  Quantum Fiat–Shamir losses, the inner proof and noninteractive composition still
  require analysis under the [security invariants](../docs/security-invariants.md).

## Size and gas assumptions

The reference size uses 191-bit elements and a single batched initial tree.
The L1 model uses 24-byte elements, 32-byte digests, one 8-byte nonce per
nonzero grinding step, one witness root and the PIOP budget above.
A sparse claim in CommittedTree adds a 24-byte setup inner product before
the first fold. The model includes it in Zk and assumes no sparse claim
in NonZk. Pass `linear=True` to `proof_size` for public sparse proofs.
In dual mode the two initial trees share query indices. The setup root is
pinned and its paths stop at level 9.
The single-tree comparison omits setup openings. Later rounds use one tree.
The model budgets a leaf per draw, conservatively counting repeats. The wire
format shares both the payload and authentication path of a repeated index.
Expected sizes use independent uniform draws with replacement and round
sibling bits up per tree, then the total to bytes. Worst sizes maximize the
sibling sum over spread paths. Level-9 savings compare against a full setup tree.

The standalone n14 comparison search minimizes worst dual bytes among passing, floor-absorbed
schedules, breaking ties by expected bytes and then union error. It checks
$b_0\in\{10,12\}$, two to five iterations, $k_i\in[2,5]$, final log degree
4–7, $\Delta_i\in\{1,2\}$ (last fixed at 1), one shared multiplicity 1–32,
and zero to two queries above each round's query-only minimum. This is a
bounded optimum. The larger initial domain at $b_0=12$ costs four times the
evaluation points of $b_0=10$.

Gas uses the worst proof for each layout, the ABI selector, four head
words, dynamic length and 32-byte tail padding. All bytes are priced as nonzero. Execution includes
canonical parsing, peak quadratic memory, unshared Keccak paths, framed
transcript messages, eight attempts per field draw, and cold then warm
frontier access. The 16,384-byte frontier payload fits EIP-170. Any code
prefix still counts toward the deployed limit. Arithmetic budgets 40 gas per
modular operation including stack and loop overhead. See [gas_model.py](soundcalc_wrapper/gas_model.py)
for operation counts and dispatcher allowances. For each fork, the charged estimate is the
larger of the floor and standard gas (21,000 plus 16 per byte plus execution).
The margin is floor minus standard gas. A nonnegative margin means the
model predicts absorption. Pectra EIP-7623 uses 21,000 plus 40 per nonzero
byte. Actual zero bytes reduce the Pectra margin. The Glamsterdam EIP-7976
scenario uses 21,000 plus 64 per byte for either byte value. These are
planning estimates for optimized execution. The current n16 unified
Foundry harness exceeds both floors. Measure it with
`forge test --match-contract UnifiedTest -vv` from the repository root.

## Private wrapper sizing

The report and generated constants include the conservative WHIR mask
minimum from [the dual mode specification](../docs/phase0-spec.md#dual-wrap-mode).
`zk_dof_requirement(whir, blinding_dof=m)` rejects an insufficient budget.
`check_mask_rank(A, B)` checks the span for one supplied linear view over
the exact field. Profile checks do not instantiate the full circuit, certify
hiding or price the final wrapper. The gas model includes the mode
digest and seven-part initialization in both modes.

`verify(profile, expanded=True)` reruns the interactive bounds with one
extra low WHIR variable, including larger OOD exclusions. The GKR row
log remains fixed. The CLI checks both dimensions and both tree counts
and reports each separately. Use `EXPANDED_MIN_BLINDING_DOF` for private
proofs. The shared WHIR commitment uses an independent paired mask for
each logical entry, including the reserved GKR coefficients.
