import Refine.AirR3
import Refine.AirR4

/-!
# Phase B7c, Leg C: `airCheck` over words and over `F`

* `Refine.AirW`, `Refine.AirW2` (Mathlib-free): every frame of `airPerm`
  and `airChain` as an explicit word function (`ext_word`, `round_word`,
  `partials_word`, `match4_word`, `powN_word`, `close_word`,
  `airPerm_word` with `permW`, `airChain_word` with `chainW`).
* `Refine.Rep`: `Rep B a x`, a word with limbs below `B` that is `x` in
  `F`, through every word operation the AIR uses.
* `Refine.AirR`: `perm_F`, the permutation rows are the first four
  selector groups of `AirF.airList`.
* `Refine.AirR2`: `chain_F`, the chain rows (groups 4, 5, 5, 7).
* `Refine.AirW3` (Mathlib-free): `airQuery` over words (`foldStage_word`,
  `eqPowers_word`, `airQuery_word` with `queryW`).
* `Refine.AirR3`: `query_F`, the query rows (groups 8, `e8`, 9, `e9`).
* `Refine.AirW4` (Mathlib-free): `selectors` over words (`residues_word`,
  `prefixSums_word`, `selectors_word` with `selW`).
* `Refine.AirR4`: `sel_F`, the selector words are `Sel.selF mode R`.
-/

#print axioms Refine.AirW.airPerm_word
#print axioms Refine.AirW.airChain_word
#print axioms Refine.perm_F
#print axioms Refine.chain_F
#print axioms Refine.AirW.airQuery_word
#print axioms Refine.query_F
#print axioms Refine.AirW.selectors_word
#print axioms Refine.sel_F
