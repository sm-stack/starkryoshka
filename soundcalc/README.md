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
python3 -m soundcalc_wrapper.codegen --check
```

The search compares first folds of five and six with fixed initial rates,
one-bit domain shrink and two or three iterations. It minimizes expanded
dual-tree bytes, then public dual-tree bytes, then error. The JSON files
pin the selected profiles. The fast profile is insecure and test-only.
Codegen validates profiles and emits the field permutation tables, the
Stage A schedule constants and `WrapperParams.sol`.

## Accounting

The official comparison uses the upstream batched binary tree and
checks individual WHIR errors at relative tolerance below `1e-12`.
Local transport counts a separate setup opening to depth nine when
requested and all nonzero grinding nonces. Round 0 costs eight bytes
per element. Later leaves, OOD responses, sumcheck messages and the
terminal polynomial cost 24 bytes per element. Every digest costs 32
bytes. Expected sizes charge a payload per draw as upstream does.
`stages.exact_size` deduplicates both payloads and siblings for actual
draws. One-stage gas figures are planning estimates.

The one-stage budget retains a generic lookup. Stage A uses a native
degree-eight gate reduction without a 12-bit range lookup. The algebraic
union uses the cubic field size, outward rational bounds and conservative
OOD denominators. Hash collision work is separate. The blinding count
measures base-field coordinates and cannot establish privacy by itself.

## Two-stage candidates

Each schedule halves the domain and uses folds [5, 4], one OOD sample
and zero fold grinding. Stage A has logical degree log 16, increased
to 17 for Zk. The 4-ary Poseidon2 tree heights are 11 and 11 in NonZk,
12 and 12 in Zk. Stage B uses one binary Keccak-256 tree per iteration.
The estimates charge the published Stage A values, eleven degree-eight
Zerocheck rounds without the constant term, 89 openings and all 256
final coefficients. L1 proof sizes exclude the ABI envelope. The
production proofs are 41,552 bytes in NonZk and 42,200 in Zk.

| Profile | b0 | m | Queries | Work | Stage bits | Composed NonZk / Zk | Expected / max B |
|---|---:|---:|---|---|---:|---|---|
| A NonZk | 11 | 4 | 21,16 | 18,16 | 129.673234 | — | — |
| A Zk | 12 | 3 | 19,14 | 22,22 | 129.780749 | — | — |
| B CPU | 12 | 3 | 18,14 | 26,24 | 129.445877 | 128.555081 / 128.603618 | 41924–41996 / 42736–42808 |
| B GPU | 13 | 2 | 16,12 | 34,32 | 129.518354 | 128.593717 / 128.643594 | 39265–39337 / 39984–40056 |
| B GPU | 14 | 1 | 15,12 | 34,32 | 129.817216 | 128.743430 / 128.798867 | 39274–39346 / 39952–40024 |

The B rows are the WHIR Stage B schedules of the G3 release, kept for
comparison. Production Stage B is now BEEP.

### BEEP Stage B

[`beep.py`](soundcalc_wrapper/beep.py) reads the constants of
`tarn/stage-b/src/Params.lean` and recomputes `epsTotal` of the Lean
proof term by term, so codegen cannot drift from the kernel-checked
bound. The bound is unconditional: it averages over the random domains
and includes the bad-domain fractions (`Domain0`, `Domain1`), and the
list size $L=2^{96}$ at agreements 20,000 and 942 (about $4.88\rho$ and
$7.36\rho$, 1% above the worst certified band budgets) is proved from
the Dual-LP band certificates of `scripts/beep_dual`. Each DEEP point
enters as one combined answer over the 32 rows, split once per fold, so
the DEEP and fold terms carry $(K-1+k)^m$ in place of $K^m$. Codegen emits the `BEEP_*` constants into `WrapperParams.sol`
and refuses a schedule whose union with Stage A is below 128 bits.
`tests/test_beep.py` checks the Lean bounds, that the Stage A constants
in `BeepSoundness.lean` are soundcalc's exact unions, and that Rust and
Solidity use the same schedule.

| Domains | Folds | DEEP | Queries | Work | Stage B bits | Composed NonZk / Zk | Proof B |
|---|---|---:|---|---|---:|---|---|
| 2^22, 2^21 | 5, 5 | 4 | 14, 10 | 21, 21 | 128.828112 | 128.189655 / 128.227189 | 34,728 / 34,640 |

### Trace capacity

`stages.layout` counts the rows of the narrow Stage B trace. Each
Poseidon2 permutation takes three rows of 64 columns. The transcript
comes first, then one authentication chain per draw with three or four
leaf blocks and one permutation per four-way level, then one fold and
term row pair per draw and per work check. `stages.compose` rejects a
schedule whose trace exceeds 2,048 rows. The Zerocheck term charges 251
batching powers, the row equality and eleven rounds of degree eight.
The functional term charges the largest power of the opening and claim
batching coin.

| Mode | Transcript | Permutations | Rows of 2,048 | Claim powers |
|---|---:|---:|---:|---:|
| NonZk | 105 | 639 | 1,995 | 1,679 |
| Zk | 137 | 646 | 2,008 | 1,506 |
