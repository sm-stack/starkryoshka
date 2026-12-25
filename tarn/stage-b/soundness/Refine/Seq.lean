import Refine.Field

/-!
# Fold sequences (Phase B7b)

The claim and the combined answers of one BEEP round, run forward one fold
per index as the verifier's loops do. `Refine.Chain` equates them with
`Beep.runV`, `Beep.runOk` and `Beep.runY`; this file needs no part of `Beep`,
so stage proofs that use it stay light.
-/

noncomputable section

namespace Refine

variable {m : ℕ}

/-- The claims along the folds: fold `i` evaluates `c0 + c1 X + c2 X^2` with
`c1 = v - 2 c0 - c2` at `ρ i`. -/
def vSeq (c0 c2 ρ : ℕ → F) (v : F) : ℕ → F
  | 0 => v
  | i + 1 => c0 i + (vSeq c0 c2 ρ v i - 2 * c0 i - c2 i) * ρ i + c2 i * ρ i ^ 2

/-- The combined answers along the folds: answer `t` splits as
`y - b s` and `s` with coin `b i t` and folds at `ρ i`. -/
def ySeq (b ss : ℕ → Fin m → F) (ρ : ℕ → F) (y : Fin m → F) : ℕ → Fin m → F
  | 0 => y
  | i + 1 => fun t => (1 - ρ i) * (ySeq b ss ρ y i t - b i t * ss i t) + ρ i * ss i t

def shift {α : Type} (f : ℕ → α) : ℕ → α := fun i => f (i + 1)

theorem vSeq_shift (c0 c2 ρ : ℕ → F) (v : F) : ∀ i,
    vSeq c0 c2 ρ v (i + 1) =
      vSeq (shift c0) (shift c2) (shift ρ) (c0 0 + (v - 2 * c0 0 - c2 0) * ρ 0 + c2 0 * ρ 0 ^ 2) i
  | 0 => rfl
  | i + 1 => by
    rw [vSeq, vSeq_shift c0 c2 ρ v i]; rfl

theorem vSeq_congr {c0 c2 ρ ρ' : ℕ → F} {v : F} : ∀ i, (∀ j < i, ρ j = ρ' j) →
    vSeq c0 c2 ρ v i = vSeq c0 c2 ρ' v i
  | 0, _ => rfl
  | i + 1, h => by
    simp only [vSeq]
    rw [vSeq_congr i (fun j hj => h j (by omega)), h i (by omega)]

theorem ySeq_shift (b ss : ℕ → Fin m → F) (ρ : ℕ → F) (y : Fin m → F) : ∀ i,
    ySeq b ss ρ y (i + 1) = ySeq (shift b) (shift ss) (shift ρ)
      (fun t => (1 - ρ 0) * (y t - b 0 t * ss 0 t) + ρ 0 * ss 0 t) i
  | 0 => rfl
  | i + 1 => by
    rw [ySeq, ySeq_shift b ss ρ y i]; rfl

theorem ySeq_congr {b ss : ℕ → Fin m → F} {ρ ρ' : ℕ → F} {y : Fin m → F} : ∀ i,
    (∀ j < i, ρ j = ρ' j) → ySeq b ss ρ y i = ySeq b ss ρ' y i
  | 0, _ => rfl
  | i + 1, h => by
    simp only [ySeq]
    rw [ySeq_congr i (fun j hj => h j (by omega)), h i (by omega)]

end Refine

end
