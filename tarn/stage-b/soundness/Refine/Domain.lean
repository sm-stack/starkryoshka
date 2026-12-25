import Refine.Concrete
import Refine.Transcript

/-!
# Domain points are `embed63` of 63-bit words (Phase B7b)

`StageB.point round index` returns the top 63 bits of one hash
(`point_spec`); `point_embed` names that word as a `Word63` and identifies
the base element the verifier computes with by `embed63`, the injection
`beep_stage_b_sound_concrete` is stated for.
-/

namespace Refine

open Tarn StageB.Params

/-- The domain word of `index` in round `round`. -/
def pointWord (round index : ℕ) (cd : Call) : Word63 :=
  ⟨pointHash round index cd / 2 ^ 193, (point_spec round index cd).2⟩

/-- **`Queries.point` is `embed63` of a 63-bit word.** -/
theorem point_embed (round index : ℕ) (cd : Call) :
    StageB.point round index cd = .ok (pointWord round index cd : ℕ) ∧
      (((pointWord round index cd : ℕ) : ℕ) : F) = embed63 (pointWord round index cd) :=
  ⟨(point_spec round index cd).1, rfl⟩

end Refine
