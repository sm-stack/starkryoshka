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

The search prints both Stage B schedules without changing files. Code generation
reads the reviewed JSON files. Rust uses byte arrays and Solidity uses packed
`bytes` constants with one byte per round in chronological order. Only Rust
unit tests can access the `fast` module. A production caller cannot override
the verifier's minimum security level or hash width.

## Bound and scope

The reference is [ethereum/soundcalc at aa654545cf8c](https://github.com/ethereum/soundcalc/tree/aa654545cf8ce168d08a585a0e05876580e8bb21).
Pytest imports the optional checkout at `.context/tmp/soundcalc-ref` read-only.
Hardcoded vectors cover both JBR multiplicity modes and the reference bit
counts even when the checkout is absent.

- WHIR uses a power batch of two polynomials, constraint degree 3, one OOD
  sample per transition and query-only grinding. Work is the reference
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
- The Phase 1C-2 budget covers one width-three quadratic gate batch and
  one scalar lookup at $N=2^n$. There are $R=n+n(n+1)/2$ cubic rounds,
  three gate terminals, two root fields and four fields per lookup layer.
  Public GKR costs $24(3R+5+4(n+1))$ bytes. Private GKR adds two roots
  and two scalars per nonempty instance, plus two WHIR tails. At n16
  this is 12,696 or 13,576 bytes before the tails. The separate 64-claim
  WHIR cap remains in force. Recompute for the final circuit's actual
  column packing, instance count and number of PCS openings.
- Reserve $(255+4n+64)/p$ for gate batching, row checking, cubic rounds
  and claim batching. Retain the conservative $16N^2/p$ collision allowance
  and add $2N/p$ for poles, $3n(n+1)/(2p)$ for lookup sumchecks and
  $2(n+1)/p$ for layer batching and interpolation. Reserve $2n/(p-1)$
  for the two mask aggregations. The expanded report conservatively uses
  $n+1$ for these terms and adds two witness-only packed-mask WHIR unions
  at physical log dimension 11, log blowup 9 and explicit JBR $m=3$.
  The [schedule](soundcalc_wrapper/profiles.py) is checked before codegen.
- These are interactive algebraic bounds with the reference grinding model.
  Quantum Fiat–Shamir losses, the inner proof and two-stage composition still
  require analysis under the [security invariants](../docs/security-invariants.md).

## Size and gas assumptions

The reference size uses 191-bit elements and a single batched initial tree.
The L1 model uses 24-byte elements, 32-byte digests, one 8-byte nonce per
nonzero grinding step and the PIOP budget above. Two separate initial trees
share query indices. The setup root is pinned and its paths stop at level 9.
The single-tree comparison omits setup openings. Later rounds use one tree.
The model budgets a leaf per draw, conservatively counting repeats. The wire
format shares both the payload and authentication path of a repeated index.
Expected sizes use independent uniform draws with replacement and round
sibling bits up per tree, then the total to bytes. Worst sizes maximize the
sibling sum over spread paths. Level-9 savings compare against a full setup tree.

The Stage B search minimizes worst dual bytes among passing, floor-absorbed
schedules, breaking ties by expected bytes and then union error. It checks
$b_0\in\{10,12\}$, two to five iterations, $k_i\in[2,5]$, final log degree
4–7, $\Delta_i\in\{1,2\}$ (last fixed at 1), one shared multiplicity 1–32,
and zero to two queries above each round's query-only minimum. This is a
bounded optimum. The larger initial domain at $b_0=12$ costs four times the
evaluation points of $b_0=10$.

Gas uses the worst dual proof, ABI selector, four head words, dynamic length
and 32-byte tail padding. All bytes are priced as nonzero. Execution includes
canonical parsing, peak quadratic memory, unshared Keccak paths, framed
transcript messages, eight attempts per field draw, and cold then warm
frontier access. The 16,384-byte frontier payload fits EIP-170. Any code
prefix still counts toward the deployed limit. Arithmetic budgets 40 gas per
modular operation including stack and loop overhead. See [gas_model.py](soundcalc_wrapper/gas_model.py)
for operation counts and dispatcher allowances. The charged estimate is the
larger of the EIP-7623 floor and standard calldata plus execution. The margin
is floor minus standard. Actual zero bytes may reduce that margin. These are
planning estimates for an optimized implementation. The Phase 1C-1
Solidity verifier exceeds the model's execution budget, including the n16
calldata floor. Use the Foundry measurements for the current implementation.
The model does not certify EIP-7623 absorption on the deployed bytecode.

## Private wrapper sizing

The report and generated constants include the conservative WHIR mask
minimum from [the dual mode specification](../docs/phase0-spec.md#dual-wrap-mode).
`zk_dof_requirement(whir, blinding_dof=m)` rejects an insufficient budget.
`check_mask_rank(A, B)` checks the span for one supplied linear view over
the exact field. Profile checks do not instantiate the full circuit, certify
hiding or price additional ZK commitments and linkage proofs. The gas model
includes the mode digest and seven-part initialization in both modes.


`verify(profile, expanded=True)` reruns the interactive bounds with one
extra low variable, including the larger OOD exclusions and a conservatively
resized PIOP envelope. Code generation checks both dimensions before writing
production constants. Use `EXPANDED_MIN_BLINDING_DOF` for private proofs.
The proof size and gas tables describe the unexpanded case.
