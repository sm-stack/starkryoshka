import Refine.AirDeg
import Refine.Sel
import Refine.FunF
import Refine.Concrete
import Mathlib.Algebra.Polynomial.Coeff

/-!
# The concrete Stage B model (Phase B7c, Leg B)

`concreteModel S : Beep.Model F shape` for a statement `S`, built from what
the verifier evaluates:

* `Term`: the batched AIR of `Air.lean` (`AirF.term`) at the selectors of
  `Air.selectors` (`Sel.selF`), with the Stage A coins and roots of `S`;
* `Op`: the opening tables of `Functional.kernels` (`Sel.Op`): column
  `colOf i`, weighted by the row kernel of shift `kOf i`;
* `Cons c x j`: constraint `251 - j` in push order at the Boolean row `x`, so
  that `hBool` holds by Horner's rule;
* `ClaimW j`: the weight of claim `j` is the coefficient of `δ^(89 + j)` of
  the claim part of `Functional.project` (`FunF.claimsF` over `F[X]`) on the
  unit row and unit coefficient of the slot;
* `claimVal j`: the coefficient of `δ^(89 + j)` of the claim value of
  `Claims.claimValues` and `Opening.opening`: the pins by Horner steps from
  the Stage A zerocheck value, the WHIR chain value and `v`, and the
  slot-zero claim at `δ^1768`;
* `fl`: `(i, j) ↦ rowNum i + 32 j`.

The statement `S` holds the field values the verifier reads from the
context: mode, publics, roots, pinned words and the two Stage A claim values
of `Claims.lean` (`zeroValue` and the WHIR chain). The domains `D0`, `D1`
are placeholders that `BeepSoundness.withDomains` replaces.

`hBool` holds by construction and `hDeg` from `AirF.term_deg`: selectors and
openings are affine in the point (`Sel.selF_aff`, `Sel.ipOp_aff`).
`concrete_sound`, `concrete_nonzk`, `concrete_zk` instantiate the concrete
Stage B theorems.
-/

namespace Refine.Model

open Finset Beep BeepSoundness Polynomial

noncomputable section

/-- The statement: what the verifier reads from the context, as field
elements. -/
structure Stmt where
  mode : ℕ
  hmode : mode ≤ 1
  pub : ℕ → F
  root : ℕ → F
  pin : ℕ → F
  slot0 : F
  zv : F
  chain : F

/-- The AIR constants of a statement: mode, Stage A coins, roots. -/
def airSt (S : Stmt) : AirF.St := ⟨S.mode, fun i => S.pub (30 + i), S.root⟩

/-- Openings as a function on `ℕ`, zero past 89. -/
def oN (o : Fin 89 → F) (i : ℕ) : F := if h : i < 89 then o ⟨i, h⟩ else 0

/-- The claim value polynomial in `δ`: pins by Horner steps from
`v δ^2 + chain δ + zv`, from `δ^89`, and the slot-zero claim. -/
def valPoly (S : Stmt) : F[X] :=
  (List.range 87).foldl (fun acc i =>
      if StageB.pinCell (87 * S.mode + (86 - i)) = 0 then acc else acc * X + C (S.pin (86 - i)))
    (C (S.pub 68) * X ^ 2 + C S.chain * X + C S.zv) * X ^ 89 + C S.slot0 * X ^ 1768

/-- Unit vectors. -/
def unit (a b : ℕ) : F[X] := if a = b then 1 else 0

/-- The slot of a table entry. -/
def slotOf (b : Rows 5) (j : ℕ) : ℕ := Sel.rowNum b + 32 * j

/-- **The concrete model.** -/
def concreteModel (S : Stmt) : Model F shape where
  D0 := fun _ => 0
  D1 := fun _ => 0
  fl := Sel.fl
  Cons c x j := (AirF.airList (airSt S) (Sel.selF S.mode (boolPt x))
    (oN fun i => ip (Sel.Op (boolPt x) i) c)).getD (251 - j) 0
  Op r i := Sel.Op r i
  Term α r o := AirF.term (airSt S) α (Sel.selF S.mode r) (oN o)
  ClaimW j b k :=
    (FunF.claimsF S.mode S.pub (X : F[X]) (unit (slotOf b k % 1024)) (unit (slotOf b k / 1024))).coeff
      (89 + j)
  claimVal j := (valPoly S).coeff (89 + j)
  hBool c α x := by
    show AirF.term _ α _ _ = ∑ j : Fin 252, α ^ (j : ℕ) * (AirF.airList _ _ _).getD (251 - j) 0
    unfold AirF.term
    rw [AirF.horner_eq_sum, AirF.airList_length,
      Fin.sum_univ_eq_sum_range (fun j => α ^ j * (AirF.airList _ _ _).getD (251 - j) 0) 252]
    conv_rhs => rw [← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    have : j < 252 := mem_range.1 hj
    congr 2 <;> omega
  hDeg c α := by
    show Deg 11 (fun r => AirF.term (airSt S) α (Sel.selF S.mode r) (oN fun i => ip (Sel.Op r i) c)) 8
    refine AirF.term_deg (airSt S) S.hmode α (fun i => ?_) (fun k => (Sel.selF_aff S.mode k).deg)
    by_cases h : i < 89
    · simp only [oN, h, dif_pos]
      exact (Sel.ipOp_aff i c).deg
    · simp only [oN, h, dif_neg, not_false_eq_true]
      exact Deg.const 0 _ 1

end

end Refine.Model

namespace Refine.Model

open Finset Beep BeepSoundness

/-- **Concrete Stage B soundness for the concrete model.** For a statement
whose model has no valid trace, the accepting fraction over domains and coins
is at most `epsTotal`. -/
theorem concrete_sound (S : Stmt) (hM : ∀ c, ¬ Valid (concreteModel S) c)
    (Pr : (Fin shape.n0 → Word63) → (Fin shape.n1 → Word63) → Prover F shape)
    (U : (Fin shape.n0 → Word63) → (Fin shape.n1 → Word63) → Fin shape.n0 → Rows shape.k → F) :
    (∑ x0 : Fin shape.n0 → Word63, ∑ x1 : Fin shape.n1 → Word63,
        ((univ.filter (accept (withDomains (concreteModel S) embed63 x0 x1) (Pr x0 x1) (U x0 x1))).card : ℚ)) /
      ((Fintype.card (Fin shape.n0 → Word63) : ℚ) * Fintype.card (Fin shape.n1 → Word63) *
        Fintype.card (Coins F shape)) ≤ epsTotal :=
  beep_stage_b_sound_concrete (concreteModel S) hM Pr U

/-- **End to end for the concrete model**, non-ZK profile. -/
theorem concrete_nonzk (S : Stmt) (hM : ∀ c, ¬ Valid (concreteModel S) c)
    (Pr : (Fin shape.n0 → Word63) → (Fin shape.n1 → Word63) → Prover F shape)
    (U : (Fin shape.n0 → Word63) → (Fin shape.n1 → Word63) → Fin shape.n0 → Rows shape.k → F) :
    epsStageANonZk +
      (∑ x0 : Fin shape.n0 → Word63, ∑ x1 : Fin shape.n1 → Word63,
        ((univ.filter (accept (withDomains (concreteModel S) embed63 x0 x1) (Pr x0 x1) (U x0 x1))).card : ℚ)) /
      ((Fintype.card (Fin shape.n0 → Word63) : ℚ) * Fintype.card (Fin shape.n1 → Word63) *
        Fintype.card (Coins F shape)) < 89 / (100 * 2 ^ 128) :=
  beep_composed_nonzk_concrete (concreteModel S) hM Pr U

/-- **End to end for the concrete model**, ZK profile. -/
theorem concrete_zk (S : Stmt) (hM : ∀ c, ¬ Valid (concreteModel S) c)
    (Pr : (Fin shape.n0 → Word63) → (Fin shape.n1 → Word63) → Prover F shape)
    (U : (Fin shape.n0 → Word63) → (Fin shape.n1 → Word63) → Fin shape.n0 → Rows shape.k → F) :
    epsStageAZk +
      (∑ x0 : Fin shape.n0 → Word63, ∑ x1 : Fin shape.n1 → Word63,
        ((univ.filter (accept (withDomains (concreteModel S) embed63 x0 x1) (Pr x0 x1) (U x0 x1))).card : ℚ)) /
      ((Fintype.card (Fin shape.n0 → Word63) : ℚ) * Fintype.card (Fin shape.n1 → Word63) *
        Fintype.card (Coins F shape)) < 89 / (100 * 2 ^ 128) :=
  beep_composed_zk_concrete (concreteModel S) hM Pr U

end Refine.Model
