import Bridge.Trace
import Bridge.Bytecode

/-!
# The local EVM bytecode bridge

This package imports the generated Tarn project (`../.tarn`, built by
`make tarn-check`, gitignored) and recompiles the Mathlib-free refinement
modules of `../soundness` against that project's own `Sources`, so every
theorem here is about the very `verify` that `Verified.bytecode` is proved
for. It reuses `../.tarn/.lake/packages`, so nothing of the artifact is
rebuilt.

* `Bridge.verify_trace`: an accepting run of `verify` is the ABI checks,
  every stage run in order with its arrays, every `require!` of the entry,
  the array handed to `finalStage` (count, round-one points and leaves,
  final polynomial) and the result `[1]`.
* `Bridge.bytecode_verify`: a call on which the shipped bytecode
  `Verified.code` returns, with the satellites at their pinned addresses,
  is an accepting `verify` with result `[1]`.
-/

#print axioms Verified.bytecode
#print axioms Bridge.verify_trace
#print axioms Bridge.bytecode_verify
