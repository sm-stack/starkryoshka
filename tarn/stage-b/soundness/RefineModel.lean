import Refine.AirDeg

/-!
# The concrete Stage B model (Phase B7c, Leg B)

Aggregator of the model modules, kept apart from `Refine` and `RefineGlue`
so that every module builds in a small memory budget.

* `Refine.Deg`: per-variable degree combinators for `Beep.Deg`, and the
  multilinear extension of a table has degree one.
* `Refine.AirF`: the batched AIR of `Air.lean` over `F`, in push order.
* `Refine.AirDeg`: `term_deg`, the batch has degree at most eight in every
  variable when selectors and openings are multilinear.
-/

#print axioms Refine.Deg.mle
#print axioms Refine.AirF.horner_eq_sum
#print axioms Refine.AirF.term_deg
