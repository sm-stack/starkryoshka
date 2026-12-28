import BeepVmless.Pins
import BeepVmless.Schedules

/-! Exact wrapper budgets. The two BEEP games are proved here.
The lower-layer bounds are inputs to the composition. -/
open BeepVmless.Params
open BeepVmless.Domains (listSize e0 e1 domainErr)

namespace BeepVmless

set_option maxRecDepth 32000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1000

def limit : ℚ := 1 / 2 ^ 128

/-- The additional fixed-verifier events are the GKR rounds, the
LogUp pole event and the cleared multiset identity. -/
def fixedCost : ℕ := 72 * 4 + 9 * 3 + 2 * 18 * (40 * 8192)

def coreError := gameError .core + (fixedCost : ℚ) / extSize

/-- The soundcalc convention reserves one additional field error in
the outer functional beyond the group coin and degree 320. -/
def outerError := gameError .outer + 1 / (extSize : ℚ)

theorem exact_core : coreError = Pins.core := by
  norm_num [coreError, fixedCost, gameError, good, epsB, BeepRvm.epsB, closingError,
    shape, listSize, e0, e1, domainErr, extSize, goldilocks, extDegree, width0, width1,
    rowLog0, rowLog1, logDegree, fold0, fold1, domain0, domain1, domainLog0, domainLog1,
    invRate0, invRate1, agree0, agree1, deep, listLog, collisions, domainBits, Pins.core]

theorem exact_outer : outerError = Pins.outer := by
  norm_num [outerError, gameError, good, epsB, BeepRvm.epsB, closingError,
    shape, listSize, e0, e1, domainErr, extSize, goldilocks, extDegree, width0, width1,
    rowLog0, rowLog1, logDegree, fold0, fold1, domain0, domain1, domainLog0, domainLog1,
    invRate0, invRate1, agree0, agree1, deep, listLog, collisions, domainBits, Pins.outer]

def union (air : ℚ) := air + Pins.bridge + Pins.shrink + coreError + outerError

theorem sharp :
    coreError < 117574 / 1000000 * limit ∧ outerError < 308550 / 1000000 * limit ∧
    union Pins.leanVM < limit / 2 ∧ union Pins.zisk < limit / 2 ∧
    union Pins.sp1 < limit / 2 := by
  unfold union
  rw [exact_core, exact_outer]
  norm_num [Pins.core, Pins.outer, Pins.leanVM, Pins.zisk, Pins.sp1, Pins.bridge, Pins.shrink, limit]

def admitted (air : ℚ) : Prop :=
  air ≤ limit / 8 ∧ Pins.bridge ≤ limit / 8 ∧ Pins.shrink ≤ limit / 8 ∧
  coreError ≤ limit / 8 ∧ outerError ≤ limit ∧ 2 * union air ^ 2 ≤ limit ^ 2

theorem i4 : admitted Pins.leanVM ∧ admitted Pins.zisk ∧ admitted Pins.sp1 := by
  unfold admitted union
  rw [exact_core, exact_outer]
  norm_num [Pins.core, Pins.outer, Pins.leanVM, Pins.zisk, Pins.sp1, Pins.bridge, Pins.shrink, limit]

end BeepVmless
