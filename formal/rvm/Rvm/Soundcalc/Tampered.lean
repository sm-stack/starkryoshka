import Rvm.Soundcalc.RvmLayer

/-! Schedules that the checks of `Rvm.Soundcalc` refuse.

Each one changes one thing in `AGG_BRIDGE_N22` or `AGG_SHRINK_N20`. The changes of the first part
make `WhirConfig.Valid` false. Those of the second part are valid, but their error is too large
for two children with the worst profile. This module is constructive. -/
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
schedule with this formula does not help. -/
theorem weaker_work_refused :
    let worst := Compiled.Budget.worst2
    let pair := fun bridge child : Q => tail aggregateLayerError2 +
      (2 : Nat) * Q.sum [worst.first, bridge, child, worst.client]
    2 * pair (rvmLayerError aggBridgeN22Spec) (rvmLayerError aggShrinkN20Spec) ≤ limit ∧
    ∀ m < 32, limit < 2 * pair (rvmLayerError (weakBridge (m + 1))) Compiled.Budget.aggShrinkN20 ∧
      limit < 2 * pair Compiled.Budget.aggBridgeN22 (rvmLayerError (weakShrink (m + 1))) := by
  decide +kernel

end Rvm.Soundcalc
