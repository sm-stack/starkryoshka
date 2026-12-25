import Refine.Glue
import Refine.EvalF
import Refine.LeafF
import Refine.Pcs1
import Refine.FinalF

/-!
# Phase B7b glue: the raw stages read in `F`

The Mathlib-free stage specifications (`RefineRaw.lean`) state their results
over `ℕ` words. These modules read them in `F = Goldilocks³`:

* `Refine.Glue`: `toF_slotOf` (the last claim power `δ^1768`), `eqF_prod`
  and `lim_eqE` (the multilinear `eq` table), `weights_eq` (the weight
  registers of `weights` are `∏_t (if bit t then c_t else 1 - c_t)`).
* `Refine.Lane` (Mathlib-free) and `Refine.EvalF`: `evW_eq` (the packed final
  polynomial evaluation of `Remote.evW` is three Horner chains) and
  `toF_evW` (`evW` is `∑_{q<128} c_q x^q` in `F`).
* `Refine.LeafF`: `toF_rowVal` (the folded round-zero leaf
  `∑_q a_q e_q`, from the weight lanes) and `toF_row1Val` (the folded
  round-one leaf `∑_k e_k b_k`).

Phase B7c composes the stages over `F`, every limb and cursor bound of the
stage specs discharged:

* `Refine.Horner2`, `Refine.Claim0`, `Refine.Zero`, `Refine.Publics`,
  `Refine.Reduce`, `Refine.ClaimRaw`: the claim Horner sums, the openings
  sum, the zerocheck rounds (`reduceRows_F`: the final zerocheck claim is
  `zcFinal` of the transcript messages and coins), the publics bounds.
* `Refine.Pcs0`: `round0_F`, from `publics` to the round-zero sumcheck.
* `Refine.Cursor` (Mathlib-free): `ascend_cursor`, the cursor bound of
  `ascend`.
* `Refine.Pcs1`: `round1_F`, from `round1` to the round-one sumcheck: the
  round-one claim is the round-zero claim, answers and `eq`-folded leaves
  batched by `γ`.
* `Refine.FinalF`: `final_F`, the final polynomial at the round-one points
  and at the round-one domain points.
-/

#print axioms Refine.toF_slotOf
#print axioms Refine.eqF_prod
#print axioms Refine.lim_eqE
#print axioms Refine.weights_eq
#print axioms Refine.Raw.group_eq
#print axioms Refine.Raw.evW_eq
#print axioms Refine.toF_evW
#print axioms Refine.toF_rowVal
#print axioms Refine.toF_row1Val
#print axioms Refine.octic_spec
#print axioms Refine.reduceRows_F
#print axioms Refine.openingSum_spec
#print axioms Refine.pinSum_spec
#print axioms Refine.round0_F
#print axioms Refine.Raw.ascend_cursor
#print axioms Refine.round1_F
#print axioms Refine.final_F
