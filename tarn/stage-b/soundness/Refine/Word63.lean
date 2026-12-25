import Refine.Field
import Params

/-!
# Domain words and their embedding into `F`

`Word63`, the 63-bit domain words, and `embed63 : w ↦ w ∈ F_p ⊂ F`, the map
the verifier applies to a domain word (`Queries.point`), split out of
`Refine.Concrete` so that the concrete model does not import the soundness
bound.
-/

namespace Refine

open StageB.Params

/-- Domain words: the top 63 bits of a Keccak word. -/
abbrev Word63 := Fin (2 ^ domainBits)

theorem word63_lt (w : Word63) : (w : ℕ) < goldilocks :=
  lt_trans w.isLt (by decide +kernel)

/-- The verifier's embedding of a domain word: `w ↦ w ∈ F_p ⊂ F`. -/
noncomputable def embed63 : Word63 ↪ F where
  toFun w := ((w : ℕ) : F)
  inj' a b h := by
    have h' : ((a : ℕ) : Fp) = ((b : ℕ) : Fp) := by
      apply (algebraMap Fp F).injective
      simpa only [map_natCast] using h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (word63_lt a),
      Nat.mod_eq_of_lt (word63_lt b)] at h'
    exact Fin.ext h'

end Refine
