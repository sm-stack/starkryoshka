import BeepSoundness
import Refine.Field

/-!
# Stage B soundness over the concrete field

`BeepSoundness` proves the Stage B bound for any finite field with `p^3`
elements and any injection of the 63-bit domain words into it. Here both are
fixed to what the verifier computes with:

* `F = F_p[u] / (u^3 - u - 1)` (`Refine.Field`), whose cardinality `card_F` is
  proved in Lean. The hypothesis `hF` of `beep_stage_b_sound` is discharged,
  and the field is no longer checked outside Lean (soundcalc `verify_field`).
* `I = Fin (2^63)` with `embed63 : w ↦ w ∈ F_p ⊂ F`, the map the verifier
  applies to a domain word (`Queries.point`: the top 63 bits of a Keccak
  word, below `p`).

`beep_stage_b_sound_concrete` keeps only `hM`, that the model has no valid
trace: the AIR, the prover and the committed word stay universally
quantified, as in `beep_stage_b_sound`.
-/

namespace Refine

open Finset Beep BeepSoundness StageB.Params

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

/-- **Stage B soundness over `F`**, for any domain words and embedding. -/
theorem beep_stage_b_sound_F {I : Type} [Fintype I] [DecidableEq I]
    (hI : Fintype.card I = 2 ^ domainBits) (embed : I ↪ F) (M : Model F shape)
    (hM : ∀ c, ¬ Valid M c)
    (Pr : (Fin shape.n0 → I) → (Fin shape.n1 → I) → Prover F shape)
    (U : (Fin shape.n0 → I) → (Fin shape.n1 → I) → Fin shape.n0 → Rows shape.k → F) :
    (∑ x0 : Fin shape.n0 → I, ∑ x1 : Fin shape.n1 → I,
        ((univ.filter (accept (withDomains M embed x0 x1) (Pr x0 x1) (U x0 x1))).card : ℚ)) /
      ((Fintype.card (Fin shape.n0 → I) : ℚ) * Fintype.card (Fin shape.n1 → I) *
        Fintype.card (Coins F shape)) ≤ epsTotal :=
  beep_stage_b_sound card_F hI embed M hM Pr U

/-- **Concrete unconditional Stage B soundness.** Over `F = F_p[u]/(u^3-u-1)`,
with the domains `embed63 ∘ x0` and `embed63 ∘ x1` for uniform 63-bit words,
for every model without a valid trace and every committed word and prover that
may depend on the domains, the accepting fraction over domains and verifier
coins is at most `epsTotal` (`< 2^-128 / 1.41`, `stage_b_bits`). -/
theorem beep_stage_b_sound_concrete (M : Model F shape) (hM : ∀ c, ¬ Valid M c)
    (Pr : (Fin shape.n0 → Word63) → (Fin shape.n1 → Word63) → Prover F shape)
    (U : (Fin shape.n0 → Word63) → (Fin shape.n1 → Word63) → Fin shape.n0 → Rows shape.k → F) :
    (∑ x0 : Fin shape.n0 → Word63, ∑ x1 : Fin shape.n1 → Word63,
        ((univ.filter (accept (withDomains M embed63 x0 x1) (Pr x0 x1) (U x0 x1))).card : ℚ)) /
      ((Fintype.card (Fin shape.n0 → Word63) : ℚ) * Fintype.card (Fin shape.n1 → Word63) *
        Fintype.card (Coins F shape)) ≤ epsTotal :=
  beep_stage_b_sound card_F (Fintype.card_fin _) embed63 M hM Pr U

/-- **End to end over `F`**, non-ZK profile: below `0.89 · 2^-128`. -/
theorem beep_composed_nonzk_concrete (M : Model F shape) (hM : ∀ c, ¬ Valid M c)
    (Pr : (Fin shape.n0 → Word63) → (Fin shape.n1 → Word63) → Prover F shape)
    (U : (Fin shape.n0 → Word63) → (Fin shape.n1 → Word63) → Fin shape.n0 → Rows shape.k → F) :
    epsStageANonZk +
      (∑ x0 : Fin shape.n0 → Word63, ∑ x1 : Fin shape.n1 → Word63,
        ((univ.filter (accept (withDomains M embed63 x0 x1) (Pr x0 x1) (U x0 x1))).card : ℚ)) /
      ((Fintype.card (Fin shape.n0 → Word63) : ℚ) * Fintype.card (Fin shape.n1 → Word63) *
        Fintype.card (Coins F shape)) < 89 / (100 * 2 ^ 128) :=
  beep_composed_nonzk card_F (Fintype.card_fin _) embed63 M hM Pr U

/-- **End to end over `F`**, ZK profile: below `0.89 · 2^-128`. -/
theorem beep_composed_zk_concrete (M : Model F shape) (hM : ∀ c, ¬ Valid M c)
    (Pr : (Fin shape.n0 → Word63) → (Fin shape.n1 → Word63) → Prover F shape)
    (U : (Fin shape.n0 → Word63) → (Fin shape.n1 → Word63) → Fin shape.n0 → Rows shape.k → F) :
    epsStageAZk +
      (∑ x0 : Fin shape.n0 → Word63, ∑ x1 : Fin shape.n1 → Word63,
        ((univ.filter (accept (withDomains M embed63 x0 x1) (Pr x0 x1) (U x0 x1))).card : ℚ)) /
      ((Fintype.card (Fin shape.n0 → Word63) : ℚ) * Fintype.card (Fin shape.n1 → Word63) *
        Fintype.card (Coins F shape)) < 89 / (100 * 2 ^ 128) :=
  beep_composed_zk card_F (Fintype.card_fin _) embed63 M hM Pr U

end Refine
