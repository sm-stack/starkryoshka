import Layout

/-! The verifier's pin table is the layout's `pinCell`. -/

namespace Refine

set_option maxRecDepth 100000 in
theorem pins_eq : ∀ k, k < 174 → StageB.pins[k]! = StageB.pinCell k := by decide

end Refine
