# Exact error accounting

Run `python3 -m pytest -q soundcalc/tests` from the repository root.
Use `PYTHONPATH=soundcalc python3 -m soundcalc_wrapper` to print WHIR
comparisons and the live wrapper budgets. The WHIR search and comparison
profiles are research vectors. Live admission uses `vmless_core.compose`,
`track3.compose` and `track4.compose`.

The optional reference suite reads ethereum/soundcalc at
`aa654545cf8ce168d08a585a0e05876580e8bb21` in `.context/tmp/soundcalc-ref`.
The Lean budget tests compare exact fractions even without that checkout.
`tests/test_aggregate.py` also writes the inputs of
[`formal/rvm`](../formal/rvm/README.md) when `UPDATE_LEAN_EXPORTS=1` is set.
See [security](../docs/security.md) for assumptions and interpretation.
