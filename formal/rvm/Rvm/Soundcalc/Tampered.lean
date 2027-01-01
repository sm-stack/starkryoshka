import Rvm.Soundcalc.Profiles

/-! Schedules that the checks of `Rvm.Soundcalc` refuse.

Each one changes one thing in a schedule of `RvmLayer` or `Profiles`. The changes of the first
part make `WhirConfig.Valid`, `DualValid` or a check of an opening over `GF(2^192)` false. Those of
the second part still satisfy `WhirConfig.Valid`, so nothing but the sum of the errors refuses
them: it is too large for two children with the worst profile. This module is constructive. -/
namespace Rvm.Soundcalc

open Soundness

/-! ## Conditions of `WhirConfig.Valid` -/

/-- `AGG_BRIDGE_N22` with another rate and multiplicity. -/
private def rated (logInvRate m : Nat) : WhirConfig :=
  { aggBridgeN22Spec.config with logInvRate, johnsonM := m }

/-- The regime is strict. At the rate 1/4, `m = 2` gives `γ = (1 - ρ) / 2` and is refused, and
`m = 3` is accepted. Nothing else changes, so the bound on the radius alone refuses the first. -/
theorem strict_radius_required :
    2 * miss 2 2 (invRoot 2) ≈ 1 + rho 2 ∧ ¬(rated 2 2).Valid ∧ (rated 2 3).Valid := by
  decide +kernel

/-- The other conditions, one at a time: a domain above the two-adicity of the field, an odd
height of a quaternary tree, which a binary one may have, a field without room outside of the
domain, a domain that shrinks by three bits with binary trees, a round without queries, and a
missing entry. -/
theorem invalid_schedules_refused :
    let c := aggBridgeN22Spec.config
    c.Valid ∧
    ¬{ c with twoAdicity := 25 }.Valid ∧
    (¬(rated 5 11).Valid ∧ { rated 5 11 with algebraic := false }.Valid) ∧
    ¬{ c with fieldSize := 2 ^ 26 + 2 ^ 22 }.Valid ∧
    ¬{ c with domainShrink := [3, 2, 2, 1], algebraic := false }.Valid ∧
    ¬{ c with queries := [60, 40, 30, 0] }.Valid ∧
    ¬{ c with queryWork := [24, 22, 22] }.Valid := by
  decide +kernel

/-- A first proof and a level of a binary opening need the strict regime as well. At the rate 1/4,
`m = 2` is refused and `m = 3` is accepted. For the level the bound `3 ≤ m` alone refuses `m = 2`
too, and `multiplicity_two_refused` tells the two conditions apart. An opening of a size without a row in the table is
refused: one below and one above the table, and one with too few variables. The levels of size 15
fit the row of 16, which `Rate.ladder` gives for it. So only the lower bound on the size refuses
this one. -/
theorem invalid_first_proofs_and_openings_refused :
    (¬DualValid (dualN26.withM 2) ∧ DualValid (dualN26.withM 3)) ∧
    ¬DualValid { dualN25 with rowLog := 20 } ∧
    (let level := fun m => (⟨26, 2, 6, 176, 0, 17, m⟩ : BinaryLevel)
     ¬(level 2).Johnson ∧ (level 3).Johnson) ∧
    ∀ rate ∈ [Rate.rate16, Rate.rate4], ∀ n ∈ [6, 15, 29], ¬ValidOpening rate n := by
  decide +kernel

/-- `BinaryLevel.Johnson` has two bounds on the multiplicity, and neither implies the other.
- At the rate `2^(-14)`, `m = 2` is in the strict regime, and only the bound `3 ≤ m` refuses it.
  With `m = 3` this is the last level of a `RATE16` opening with 23 variables, and it is accepted.
- At the rate 1/2, which `Rate` does not have, `m = 3` is not in the strict regime, and only this
  refuses it. The least multiplicity there is 9. -/
theorem multiplicity_two_refused :
    StrictJbr 2 14 (invRoot 14) ∧
    (let level := fun m => (⟨7, 14, 5, 18, 0, 17, m⟩ : BinaryLevel)
     ¬(level 2).Johnson ∧ (level 3).Johnson ∧ (levels .rate16 23).getLast? = some (level 3)) ∧
    (let level := fun m => (⟨26, 1, 6, 345, 0, 17, m⟩ : BinaryLevel)
     (∀ m < 9, ¬(level m).Johnson) ∧ (level 9).Johnson) :=
  ⟨by decide +kernel, ⟨by decide +kernel, by decide +kernel, rfl⟩, by decide +kernel⟩

/-- For `RATE16` the largest supported client does not have the largest error. So a bound for it
alone would not cover the others. -/
theorem largest_client_is_not_worst :
    indexedClient .rate16 16 26 < fullHeightClient .rate16 := by decide +kernel

/-! ## Work -/

/-- `AGG_BRIDGE_N22` with two bits less work in every round. -/
private def weakBridge (m : Nat) : RvmLayerSpec :=
  { aggBridgeN22Spec with
    schedule := { Compiled.Verifier.Bridge.schedule with workBits := [22, 20, 20, 20] }
    johnsonM := m }

/-- `AGG_SHRINK_N20` with two bits less work in every round. -/
private def weakShrink (m : Nat) : RvmLayerSpec :=
  { aggShrinkN20Spec with
    schedule := { Compiled.Verifier.Child.schedule with workBits := [22, 22, 18] }
    johnsonM := m }

/-- Two bits less in every round of the bridges, or of the children, and twice the worst profile
is above `2^(-129)`. This holds for every multiplicity up to 32, so a better analysis of the same
schedule with this formula does not help. All of these schedules satisfy `WhirConfig.Valid`. -/
theorem weaker_work_refused :
    let worst := Compiled.Budget.worst2
    let pair := fun bridge child : Q => tail aggregateLayerError2 +
      (2 : Nat) * Q.sum [worst.first, bridge, child, worst.client]
    2 * pair (rvmLayerError aggBridgeN22Spec) (rvmLayerError aggShrinkN20Spec) ≤ limit ∧
    ∀ m < 32, ((weakBridge (m + 1)).config.Valid ∧ (weakShrink (m + 1)).config.Valid) ∧
      limit < 2 * pair (rvmLayerError (weakBridge (m + 1))) Compiled.Budget.aggShrinkN20 ∧
      limit < 2 * pair Compiled.Budget.aggBridgeN22 (rvmLayerError (weakShrink (m + 1))) := by
  have bridge (m : Nat) : rvmLayerError (weakBridge m) = rvmLayerWith (weakBridge 1) m :=
    rvmLayerError_with (weakBridge 1) m
  have shrink (m : Nat) : rvmLayerError (weakShrink m) = rvmLayerWith (weakShrink 1) m :=
    rvmLayerError_with (weakShrink 1) m
  simp only [bridge, shrink]
  decide +kernel

end Rvm.Soundcalc
