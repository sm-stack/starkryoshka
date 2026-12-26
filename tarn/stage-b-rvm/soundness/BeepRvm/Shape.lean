import BeepRvm.Protocol
import RvmParams

/-!
# The Stage B RVM shape and the domain substitution

`BeepRvmSoundness.shape` (the parameters of `RvmParams`) and
`BeepRvmSoundness.withDomains` (a model with its evaluation domains
replaced). Round 0 folds `fold0 = 6` row bits (64 rows), round 1 folds
`fold1 = 5` (32 rows).
-/

open StageBRvm.Params BeepRvm

namespace BeepRvmSoundness

/-- The Stage B RVM shape, read from `RvmParams`. -/
def shape : Shape where
  n0 := domain0
  n1 := domain1
  K0 := width0
  K1 := width1
  m := deep
  k0 := fold0
  k1 := fold1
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

end BeepRvmSoundness
