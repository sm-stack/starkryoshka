import Refine.Model
import Refine.ModelSound

/-!
# The concrete Stage B model (Phase B7c, Leg B)

Aggregator of the model modules, kept apart from `Refine` and `RefineGlue`
so that every module builds in a small memory budget.

* `Refine.Deg`: per-variable degree combinators for `Beep.Deg`, and the
  multilinear extension of a table has degree one.
* `Refine.AirF`: the batched AIR of `Air.lean` over `F`, in push order.
* `Refine.AirDeg`: `term_deg`, the batch has degree at most eight in every
  variable when selectors and openings are multilinear.
* `Refine.Multi`: affine functions are the multilinear extensions of their
  Boolean values, have degree one, and folding their tables evaluates them.
* `Refine.Sel`: selectors, row kernels, opening tables and the flattening,
  all affine in the point.
* `Refine.FunF`: the claim part of `Functional.project` over any `F`-algebra.
* `Refine.Model`: `concreteModel S`, with `hBool` and `hDeg` proved, and the
  concrete Stage B theorems instantiated (`concrete_sound`,
  `concrete_nonzk`, `concrete_zk`).
-/

#print axioms Refine.Deg.mle
#print axioms Refine.AirF.horner_eq_sum
#print axioms Refine.AirF.term_deg
#print axioms Refine.Multi.aff_mle
#print axioms Refine.Multi.foldAll_aff
#print axioms Refine.Sel.selF_aff
#print axioms Refine.Sel.ipOp_aff
#print axioms Refine.Model.concreteModel
#print axioms Refine.Model.concrete_sound
#print axioms Refine.Model.concrete_nonzk
#print axioms Refine.Model.concrete_zk
