# Dual-LP band certificates for BEEP L1 verifier

This directory generates the kernel-checked list-decoding certificates that
make the BEEP L1 verifier soundness proof unconditional
(`tarn/l1-verifier/soundness/BeepVmless/Domains.lean`).

The method is the finite multi-band Dual-LP occupancy argument for random
Reed–Solomon codes from
[Layr-Labs/recursion.fast](https://github.com/Layr-Labs/recursion.fast)
@ `caad977dff7448c1f47666e4ec805e03b40a9a8f` (ePrint 2026/2930, by the BEEP
authors). The Lean checker and occupancy theorems are vendored under
`tarn/l1-verifier/soundness/Recmo/` under their Apache-2.0 license, with one
change: the input alphabet is `2^63` words instead of `2^64`. The Python
here is our own implementation of a certificate generator for that checker;
no code from recursion.fast is copied into it.

| File | Role |
| --- | --- |
| `lp.py` | Float column generation per band: trial tests, cutting planes on the fine grid, at most six trials per band. |
| `exact.py` | Exact (integer) mirror of the Lean checker: `RawTrial`, `Entry.check`, `RawBand` cells, `bandsOK`. |
| `certify.py` | Rounds a float solution to an exact certificate that passes `exact.py`. |
| `emit.py` | Writes the Lean modules `Beep/Certs/Round{0,1}.lean`. |
| `gen.py` | Driver. Reads and checks the layer constants against `Params.lean`. |

```sh
# float solutions (numpy, scipy; at most two worker processes)
OMP_NUM_THREADS=1 python gen.py solve 1
OMP_NUM_THREADS=1 python gen.py solve 0
# exact certificates and Lean modules (stdlib, gmpy2 optional for speed)
python gen.py emit
# re-derive the certificates from solutions/ and compare with the modules
python gen.py check
```

`solutions/round{0,1}.json` are checked in, so `emit` and `check` are
reproducible without the float solver. The Lean side re-checks everything:
the band certificates with `decide +kernel`, and the witness side conditions
(`margin`, `suff`, `keep`) in `BeepVmless/Domains.lean`.
Each band has its own synchronous kernel check to bound peak memory.
