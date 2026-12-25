import Refine.Exec
import Refine.Draw
import Refine.Lanes
import Refine.Perm
import Refine.Sample
import Refine.Weights
import Refine.Leaves
import Refine.Merkle
import Refine.Open
import Refine.Eval

/-!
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
  points, folded leaves, cursor, canonicity flag), and with no bound at
  all `leaves0_shape`/`leaves1_shape` (leaf hashes at the wrapping
  positions `lpos`, round-one points, cursor, the count and indices kept).
* `Refine.Merkle`: `upS`, a Merkle path over any siblings; `logTwo_spec`,
  `climb_spec`/`climb_any` (the latter with no cursor bound, siblings at
  wrapping positions `cpos`), and `ascend_spec` (no cursor bound): when
  the flag holds, every queried path
  ends, over some siblings, at the one node left. The height reached is
  `alone + ((height - alone) &&& 31)`, the height itself whenever two
  queries differ (with a single query `alone` is 24 and the wrapped count
  gives 54 levels; the statement says so rather than assuming it away).
* `Refine.Open`: `challenge_ok` (an accepted challenge is a canonical draw,
  coin `wide` of it), `deep0_spec` (the 24-challenge chain `dchain` and the
  absorbed answers), `opening_spec` (the seeded query state, slot power
  `slotOf`), `terminal_spec` (the absorbed final polynomial) and
  `load_spec` (its 128 coefficients and their carries).
* `Refine.Eval`: `checks_spec` (the flag and the round-zero terms of
  `checks` as folds over `at3`/`eqPowers`/`eqPowers1`), `checks_good` (a set
  flag: the final polynomial meets the folded round-one answers at `z1`
  and, below the count, the folded round-one leaves), `final_spec` and
  `finalStage_spec` (the composition of the final stage), `fields_spec`
  (pack words `pk0`/`pk1` of each coefficient, the points and `x32`),
  `group_congr`/`block_congr` (they read only the pack region),
  `evaluate_spec` (value word `evW` at each point) and `finalStage_leaves`
  (the leaf-value half end to end: a set `P.ok` means the packed
  polynomial's value at each round-one point below the count is the folded
  round-one leaf).

The axioms of the main theorems are printed below: each is
`[propext, Classical.choice, Quot.sound]` at most. Nothing here imports
Mathlib; the field interpretation is in `Refine.lean`.
-/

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
#print axioms Refine.Raw.leaves0_shape
#print axioms Refine.Raw.leaves1_shape
#print axioms Refine.Raw.logTwo_spec
#print axioms Refine.Raw.climb_spec
#print axioms Refine.Raw.climb_any
#print axioms Refine.Raw.inner_step
#print axioms Refine.Raw.outer_step
#print axioms Refine.Raw.ascend_spec
#print axioms Refine.Raw.challenge_ok
#print axioms Refine.Raw.deep0_spec
#print axioms Refine.Raw.opening_spec
#print axioms Refine.Raw.terminal_spec
#print axioms Refine.Raw.load_spec
#print axioms Refine.Raw.checks_spec
#print axioms Refine.Raw.checks_good
#print axioms Refine.Raw.final_spec
#print axioms Refine.Raw.finalStage_spec
#print axioms Refine.Raw.fields_spec
#print axioms Refine.Raw.group_congr
#print axioms Refine.Raw.block_congr
#print axioms Refine.Raw.evaluate_spec
#print axioms Refine.Raw.finalStage_leaves
