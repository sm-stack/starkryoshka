import Refine.Prime
import Refine.Field
import Refine.Packed
import Refine.Concrete

/-!
# Phase B7a: the concrete field and the packed arithmetic

* `Refine.Prime`: `goldilocks_prime` (Lucas, kernel-checked powers).
* `Refine.Field`: `poly_irreducible`, `F = F_p[u]/(u^3 - u - 1)`, `card_F`.
* `Refine.Packed`: the packed Goldilocks³ operations of `src/` refine `F`.
* `Refine.Concrete`: `beep_stage_b_sound_concrete` and the composed bounds
  over `F`, with `hF` discharged.

The axioms of the main theorems are printed below: each is
`[propext, Classical.choice, Quot.sound]` at most.
-/

#print axioms Refine.goldilocks_prime
#print axioms Refine.frobenius_residue
#print axioms Refine.no_root
#print axioms Refine.poly_irreducible
#print axioms Refine.u_cube
#print axioms Refine.card_F
#print axioms Refine.embed63
#print axioms Refine.toF_reg
#print axioms Refine.reg_limbs
#print axioms Refine.toF_pack
#print axioms Refine.toF_times
#print axioms Refine.toF_mul
#print axioms Refine.toF_final_mul
#print axioms Refine.toF_sum2
#print axioms Refine.square_exact
#print axioms Refine.toF_square
#print axioms Refine.toF_times1
#print axioms Refine.toF_wadd
#print axioms Refine.toF_wmul
#print axioms Refine.toF_sub
#print axioms Refine.toF_wsub
#print axioms Refine.toF_less
#print axioms Refine.toF_one
#print axioms Refine.toF_less_one
#print axioms Refine.toF_mulU
#print axioms Refine.toF_triple
#print axioms Refine.toF_join
#print axioms Refine.toF_wide
#print axioms Refine.canon_eq_one
#print axioms Refine.thin_eq
#print axioms Refine.toF_unthin_thin
#print axioms Refine.toF_ofBase
#print axioms Refine.clean_or
#print axioms Refine.clean_carry
#print axioms Refine.toF_foldY
#print axioms Refine.squareN_eq
#print axioms Refine.toF_squareN
#print axioms Refine.toFp_wmulmod
#print axioms Refine.horner_step
#print axioms Refine.beep_stage_b_sound_F
#print axioms Refine.beep_stage_b_sound_concrete
#print axioms Refine.beep_composed_nonzk_concrete
#print axioms Refine.beep_composed_zk_concrete
