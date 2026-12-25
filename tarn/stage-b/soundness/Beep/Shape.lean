import Beep.Protocol
import Params

/-!
# The Stage B shape and the domain substitution

`BeepSoundness.shape` (the Stage B parameters of `Params`) and
`BeepSoundness.withDomains` (a model with its evaluation domains replaced),
split out of `BeepSoundness.lean` so that the game's concrete instance can be
used without the Dual-LP certificates the soundness bound needs: the EVM
bridge imports the concrete model, not the bound.
-/

open StageB.Params Beep

namespace BeepSoundness

/-- The Stage B shape, read from `Params`. Both rounds fold `fold0 = fold1`
row bits, so the row count is `2 ^ fold0` in both. -/
def shape : Shape where
  n0 := domain0
  n1 := domain1
  K0 := width0
  K1 := width1
  m := deep
  k := fold0
  q0 := queries0
  q1 := queries1
  w0 := work0
  w1 := work1
  a0 := agree0
  a1 := agree1
  ℓ := airRowLog
  C := airConstraints
  Dz := airDegree
  No := openings
  Nc := functionalDegree + 2 - openings

/-- The model whose evaluation domains are `embed ∘ x0` and `embed ∘ x1`. -/
def withDomains {F I : Type} [Field F] (M : Model F shape) (embed : I ↪ F)
    (x0 : Fin shape.n0 → I) (x1 : Fin shape.n1 → I) : Model F shape :=
  { M with D0 := fun i => embed (x0 i), D1 := fun i => embed (x1 i) }

end BeepSoundness
