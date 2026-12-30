# GKR-Keccak proofs

This package uses Lean 4.36.0 and Std with no Lake dependencies. Run
`lake build` and `lake env lean Audit.lean` here. The root prints the
axioms of each exported theorem. The standalone audit uses the toolchain's
elaborator API to check the dependencies even on cache hits. It rejects
incomplete declarations and custom axioms. Lean 4.36 names the standard
native LRAT checks `_native.bv_decide.ax_…`. The audit checks their type
(`verifyBVExpr expression certificate = true`) and restricts them to the
gadget and entry proofs. These checks trust Lean's native evaluator.

From the repository root, run
`cargo test --locked --release -p starkryoshka-gkr-keccak lean_export_in_sync`
to compile the EDSL fixtures and compare the constraints and cell addresses
byte for byte. Set `UPDATE_LEAN_EXPORTS=1` on that command to regenerate
`GkrKeccak/Compiled` after an intentional change. Review the diff and rerun
both Lean commands.

- `Blueprint` models all eleven word constraints. `GadgetProofs` checks
  arithmetic, comparisons, both selector layouts and the four write bits
  of a depth-four append against the exported lists.
- `Frontier` pairs adjacent leaves and pads missing subtrees with their
  level's empty digest. The induction allows stale unused slots. The
  count-binding theorem assumes an injective tagged hash.
- `Layout` checks both entry encodings, field recovery, padding exclusion,
  output addressing and the product widths used for sumcheck.
- `ZkLayout` proves address separation and equality-weight cancellation.
  At log batch 6 the rounded mask prefix is 2,080 and the limb size is
  2,048. The model follows the minimum in `binding.rs`. The raw prefix
  fits at every larger supported batch.

The exporter pins the selected compiled fixtures. The constraint semantics,
frontier algorithm and memory formulas are hand-written models. These proofs
do not establish hash collision resistance or zero knowledge of the protocol.
