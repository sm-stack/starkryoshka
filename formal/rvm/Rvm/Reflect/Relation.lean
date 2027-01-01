import Rvm.Reflect.Row

/-! Replaying the public side of the lookup argument, `Relation::new` and `public_sum` of
`core/rvm/src/air.rs`. The fingerprint of every public word has an inverse among the cells. -/
noncomputable section

namespace Rvm.Reflect

open Replay
open Lean.Grind (Semiring)

/-! ## Fingerprints -/

/-- The first `n` entries of a tuple, batched. -/
def listBatch (beta : Ef) : Nat → List Ef → Ef
  | 0, _ => 0
  | _ + 1, [] => 0
  | n + 1, x :: xs => x + beta * listBatch beta n xs

theorem list_batch (beta : Ef) : ∀ (n : Nat) (xs : List Ef),
    batch beta n (Bus.tuple xs) = listBatch beta n xs
  | 0, _ => rfl
  | _ + 1, [] => batch_zero fun _ _ => rfl
  | n + 1, x :: xs => by
    rw [listBatch, ← list_batch beta n xs]
    rfl

theorem fingerprint_tuple (beta : Ef) (xs : List Ef) :
    Bus.fingerprint beta (Bus.tuple xs) = listBatch beta 8 xs := list_batch beta 8 xs

section
variable {a : Assignment}

/-- The cells of the powers of `beta`. -/
theorem Powers.beta {cs : List Nat} {beta : Ef} (h : Powers a cs beta 8) :
    a (nth 0 cs 0) = 1 ∧ a (nth 0 cs 1) = beta ∧ a (nth 0 cs 2) = beta ^ 2 ∧
      a (nth 0 cs 3) = beta ^ 3 ∧ a (nth 0 cs 4) = beta ^ 4 ∧ a (nth 0 cs 5) = beta ^ 5 ∧
      a (nth 0 cs 6) = beta ^ 6 ∧ a (nth 0 cs 7) = beta ^ 7 := by
  have one : beta ^ 1 = beta := by rw [Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul]
  exact ⟨(h.all 0 (by decide)).trans (Semiring.pow_zero beta), (h.all 1 (by decide)).trans one,
    h.all 2 (by decide), h.all 3 (by decide), h.all 4 (by decide), h.all 5 (by decide),
    h.all 6 (by decide), h.all 7 (by decide)⟩

end

/-! ## Public words -/

section
variable (p : FullProgram) (l : Layout)

/-- The denominator of public word `i`, in the cell `x`. -/
def checkPublicDen (beta : List Nat) (gamma x i : Nat) : Replay Nat := do
  let less ← checkConst p l 18446744069414584320
  let place ← checkConst p l (minus (4 + i))
  let value ← checkMul p l (nth 0 beta 2) x
  let den ← checkDot p l [(place, nth 0 beta 1), (less, value)] gamma
  checkFma p l less (nth 0 beta 0) den

/-- Its inverse. -/
def checkPublicTerm (beta : List Nat) (gamma x i : Nat) : Replay Nat := do
  let den ← checkPublicDen p l beta gamma x i
  checkInverse p l den

/-- `public_sum`: the nine inverses and their sum. -/
def checkPublicSum (beta : List Nat) (gamma : Nat) (words : Nat → Nat) :
    Replay (List Nat × Nat) := do
  let inverses ← checkList (fun i => checkPublicTerm p l beta gamma (words i) i) 9 0
  let sum ← checkSum p l inverses
  pure (inverses, sum)

end

section
variable {p : FullProgram} {l : Layout} {words : Nat → Fp} {a : Assignment}

theorem checkPublicDen_sound (h : p.Realizes l words a) {beta : List Nat} {b : Ef}
    (powers : Powers a beta b 8) (gamma : Nat) (cells : Nat → Nat) (i : Nat) :
    (checkPublicDen p l beta gamma (cells i) i).Ensures fun c =>
      (Bus.publicTerm (fun i => a (cells i)) i).den b (a gamma) = a c := by
  obtain ⟨b₀, b₁, b₂, _⟩ := powers.beta
  refine (checkConst_sound h _).bind fun less e₁ => ?_
  refine (checkConst_sound h _).bind fun place e₂ => ?_
  refine (checkMul_sound h _ _).bind fun value e₃ => ?_
  refine (checkDot_sound h _ _).bind fun den e₄ => ?_
  refine (checkFma_sound h _ _ _).mono fun den' e₅ => ?_
  unfold Denotes at *
  rw [value_minus_one] at e₁
  rw [value_minus] at e₂
  rw [Bus.Term.den, Bus.publicTerm, fingerprint_tuple]
  simp only [listBatch, e₅, e₄, e₃, e₂, e₁, pairSum, b₀, b₁, b₂, Bus.PUBLIC_CELL]
  generalize ((4 + i : Nat) : Ef) = k
  grobner

theorem checkPublicSum_sound (h : p.Realizes l words a) {beta : List Nat} {b : Ef}
    (powers : Powers a beta b 8) (gamma : Nat) (cells : Nat → Nat) :
    (checkPublicSum p l beta gamma cells).Ensures fun r => ∃ inverse : Nat → Ef,
      (∀ i < 9, (Bus.publicTerm (fun i => a (cells i)) i).den b (a gamma) * inverse i = 1) ∧
      a r.2 = sumTo inverse 9 := by
  refine (checkList_each (Q := fun i c => (Bus.publicTerm (fun i => a (cells i)) i).den b (a gamma) *
    a c = 1) 9 0 fun i hi => ?_).bind fun inverses ⟨size, all⟩ => (checkSum_sound h _).bind
      fun sum e => .pure ⟨at' a inverses, fun i hi => ?_, ?_⟩
  · refine (checkPublicDen_sound h powers gamma cells _).bind fun den same => ?_
    rw [same]
    exact checkInverse_sound h _
  · have := all i hi
    rwa [Nat.zero_add] at this
  · unfold Denotes at e
    rw [e, cell_sum_eq, size]

end

end Rvm.Reflect
