import Bridge.Trace
import Bridge.Bytecode
import Bridge.Merkle
import Bridge.Refines
import Bridge.Run
import Bridge.Accept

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
* `Bridge.verify_merkle` (`Bridge/Merkle.lean`): the Merkle facts of both
  rounds (`MerkleFacts`): every query draw is a distinct index whose leaf
  hash (`leafHash0`/`leafHash1` of the calldata at `lpos`) climbs, by
  `upS`, to the stored root (`cd proofAt` for round zero,
  the round-one root slot of `terminal` for round one), over `22 - round`
  levels as soon as two indices are distinct.
* `Bridge.verify_final` (`Bridge/Refines.lean`): the final check
  (`FinalFacts`): the packed final polynomial evaluated by `evW` at the
  domain point of each distinct round-one index is its folded leaf.
* `Bridge.bytecode_refines`: all of it for a call on which `Verified.code`
  returns.
* `Bridge.verify_run` (`Bridge/Run.lean`): an accepting `verify` is a
  `Refine.Decode.Run`: every stage in order, every check, and the whole array
  handed to `finalStage`, tracked slot by slot through the entry's copy loops.
* `Bridge.bytecode_refines_beep` (`Bridge/Accept.lean`): **end to end in the
  game**: a call on which `Verified.code` returns (satellites pinned, any
  `Chain.hash`) returns `[1]`, is an accepting `verify`, and the statement,
  prover, round-zero word and coins decoded from its transcript satisfy
  `Beep.accept` for `withDomains (concreteModel S) embed63 (x0 cd) (x1 cd)`.
  `Bridge.run_det`: the decoded objects are determined by the call. The
  probability bound on that event is `Refine.Acc.run_sound` in
  `../soundness` (Fiat–Shamir, i.e. the random-oracle model, is the one
  step not proved).
-/

#print axioms Verified.bytecode
#print axioms Bridge.verify_trace
#print axioms Bridge.bytecode_verify
#print axioms Bridge.paths
#print axioms Bridge.verify_merkle
#print axioms Bridge.verify_final
#print axioms Bridge.verify_refines_raw
#print axioms Bridge.bytecode_refines
#print axioms Bridge.verify_run
#print axioms Bridge.run_det
#print axioms Bridge.bytecode_refines_beep
