import Refine.Prime
import Refine.Field
import Refine.Packed
import Refine.Concrete
import Refine.Exec
import Refine.Lim
import Refine.Transcript
import Refine.Seq
import Refine.Chain
import Refine.Sumcheck
import Refine.Round
import Refine.Combine
import Refine.Round1
import Refine.Horner
import Refine.Domain
import Refine.Draw
import Refine.Lanes
import Refine.Perm
import Refine.Sample
import Refine.Weights
import Refine.Leaves
import Refine.Merkle
import Refine.Open

/-!
# Phase B7a: the concrete field and the packed arithmetic

* `Refine.Prime`: `goldilocks_prime` (Lucas, kernel-checked powers).
* `Refine.Field`: `poly_irreducible`, `F = F_p[u]/(u^3 - u - 1)`, `card_F`.
* `Refine.Packed`: the packed Goldilocks³ operations of `src/` refine `F`.
* `Refine.Concrete`: `beep_stage_b_sound_concrete` and the composed bounds
  over `F`, with `hF` discharged.

# Phase B7b (partial): stages of the BEEP verifier, for any `Chain.hash`

* `Refine.Exec`: `tarn_do` stages applied to a call (`run_*`, `forLoop_run`),
  loop invariants for `Tarn.loopExc` (`loopExc_inv`, `loopExc_inv'`), array
  slots under `set!` (`get_set`).
* `Refine.Lim`: limb bounds through the packed operations (`Lim`).
* `Refine.Transcript`: `drawHash_ok`, `challenge_spec`/`challenge_coin`
  (an accepted coin is canonical, `toF r = ofWire h`), `point_spec`.
* `Refine.Domain`: `point_embed`, a domain point is `embed63` of its word.
* `Refine.Seq`, `Refine.Chain`: forward fold sequences `vSeq`, `ySeq`;
  `runOk_sumMsgs` (derived `c1` passes every `Beep.runOk` check, `runV` is
  `vSeq`), `runY_ySeq`.
* `Refine.Sumcheck`: `sumcheck_spec`, the five-fold loop of either round.
* `Refine.Round`: `sumcheck_refines`, its `Beep.runOk`/`runV`/`runY` form.
* `Refine.Combine`: `combine_spec`, the round-one batching `γ`, claim.
* `Refine.Round1`: `round1_spec`, the round-one points, row coins, answers.
* `Refine.Horner`: `at3_spec` (`∑ c_j z^j`) and `checks_z1`.

# Phase B7b part 2: the query, Merkle and final stages, Mathlib-free

These modules import only `Refine.Exec` and the sources, and take each stage
apart one bind at a time (`run_bind_ok`), so no loop is unfolded with the
others.

* `Refine.Draw`: `dh`, the value of a draw (`drawHash_eq`).
* `Refine.Lanes`: `rank_eq`, the 30-bit lane rank of the query sort.
* `Refine.Perm`: `surj_of_inj` and the ranks of distinct keys.
* `Refine.Sample`: `sampleQueries_spec`, the proof of work, the draws, the
  sort and the dedup of either round.
* `Refine.Weights`: `weights_spec`, the `eq` table `eqE` by doubling and its
  lane words.
* `Refine.Leaves`: `foldRow_spec`/`fold1_spec` (exact sums of limb products
  under word bounds), `leaves0_spec`/`leaves1_spec` (leaf hashes, domain
  points, folded leaves, cursor, canonicity flag).
* `Refine.Merkle`: `upS`, a Merkle path over any siblings; `logTwo_spec`,
  `climb_spec`, and `ascend_spec`: when the flag holds, every queried path
  ends, over some siblings, at the one node left. The height reached is
  `alone + ((height - alone) &&& 31)`, the height itself whenever two
  queries differ (with a single query `alone` is 24 and the wrapped count
  gives 54 levels; the statement says so rather than assuming it away).
* `Refine.Open`: `challenge_ok` (an accepted challenge is a canonical draw,
  coin `wide` of it), `deep0_spec` (the 24-challenge chain `dchain` and the
  absorbed answers), `opening_spec` (the seeded query state, slot power
  `slotOf`), `terminal_spec` (the absorbed final polynomial) and
  `load_spec` (its 128 coefficients and their carries).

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

-- Phase B7b.
#print axioms Refine.Exec.forLoop_run
#print axioms Refine.Exec.run_forIn
#print axioms Refine.Exec.loopExc_inv
#print axioms Refine.Exec.loopExc_inv'
#print axioms Refine.Exec.get_set
#print axioms Refine.lim_foldY
#print axioms Refine.lim_sub
#print axioms Refine.drawHash_ok
#print axioms Refine.challenge_spec
#print axioms Refine.challenge_coin
#print axioms Refine.point_spec
#print axioms Refine.point_embed
#print axioms Refine.runOk_sumMsgs
#print axioms Refine.runY_ySeq
#print axioms Refine.sum_step
#print axioms Refine.sumcheck_spec
#print axioms Refine.sumcheck_refines
#print axioms Refine.acc_loop
#print axioms Refine.combine_spec
#print axioms Refine.chal_loop
#print axioms Refine.ymove_loop
#print axioms Refine.round1_spec
#print axioms Refine.at3_spec
#print axioms Refine.checks_z1
#print axioms Refine.Exec.forIn_inv
#print axioms Refine.Exec.run_bind_ok
#print axioms Refine.Raw.drawHash_eq
#print axioms Refine.Raw.rank_eq
#print axioms Refine.Raw.surj_of_inj
#print axioms Refine.Raw.Keys.rk_onto
#print axioms Refine.Raw.dedup_step
#print axioms Refine.Raw.sampleQueries_spec
#print axioms Refine.Raw.weights_spec
#print axioms Refine.Raw.foldRow_spec
#print axioms Refine.Raw.leaves0_spec
#print axioms Refine.Raw.fold1_spec
#print axioms Refine.Raw.leaves1_spec
#print axioms Refine.Raw.logTwo_spec
#print axioms Refine.Raw.climb_spec
#print axioms Refine.Raw.inner_step
#print axioms Refine.Raw.outer_step
#print axioms Refine.Raw.ascend_spec
#print axioms Refine.Raw.challenge_ok
#print axioms Refine.Raw.deep0_spec
#print axioms Refine.Raw.opening_spec
#print axioms Refine.Raw.terminal_spec
#print axioms Refine.Raw.load_spec
