import Layout

/-! The verifier's pin table is the layout's `pinCell`. -/

namespace Refine

set_option maxRecDepth 100000 in
theorem pins_eq : ∀ k, k < 174 → StageB.pins[k]! = StageB.pinCell k := by decide

end Refine

namespace Refine

set_option maxRecDepth 100000 in
/-- Every pin cell sits in a column below 59. -/
theorem pinCol_le : ∀ k, k < 174 → StageB.pinCell k / 512 ≤ 58 := by decide

end Refine
