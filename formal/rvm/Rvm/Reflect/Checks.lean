import Rvm.Reflect.Combinators

/-! Replaying the rows that only the verifier of a proof with a policy `AGG_*` has.

`Checks::base` of `core/rvm/src/recursion.rs` constrains a cell to the base field, with three
digit rows or with 64 squarings. `Checks::outside` squares a point up to two exponents and
inverts two differences. `checkRegular` replays both for all cells that Rust treats so, and
gives `RecursiveVerifier.CheckRows` in either mode. The squarings are a loop over one cell, so
no power is ever evaluated: the induction is on `pow2`. -/
noncomputable section

namespace Rvm.Reflect

open Replay
open Lean.Grind (Semiring)
open WhirSchedule (FOLD_LOG)

section
variable (p : FullProgram) (l : Layout)

/-- `Circuit::limb`: a digit row whose output is its input. The result is this cell. -/
def checkLimb (width : Nat) : Replay Nat :=
  takeDigit p l fun d => Nat.beq d.input d.output && Nat.beq d.width width

/-- `Circuit::base_element`. -/
def checkBaseElement (x : Nat) : Replay Unit := do
  let low ← checkLimb p l 14
  let middle ← checkLimb p l 14
  let high ← checkLimb p l 8
  let sum ← checkLinear p l [(1, low), (268435456, middle), (72057594037927936, high)] 0
  checkEq p l x sum

/-- `Circuit::base_power`. -/
def checkBasePower (x : Nat) : Replay Unit := do
  let half ← checkSquarings p l 32 x
  let full ← checkSquarings p l 32 half
  checkEq p l half full

/-- `Checks::base`. -/
def checkBase (check : BaseCheck) (x : Nat) : Replay Unit :=
  force x fun x =>
    match check with
    | .digits => checkBaseElement p l x
    | .powers => checkBasePower p l x

/-- `Checks::base` for every cell of a list. -/
def checkBases (check : BaseCheck) : List Nat → Replay Unit
  | [] => pure ()
  | x :: xs => do
    checkBase p l check x
    checkBases check xs

/-- `7^(2^log)`, as a numeral. -/
def shiftPower (log : Nat) : Nat := powMod 64 7 (2 ^ log) 1

/-- `Checks::outside`. -/
def checkOutside (point degree domain : Nat) : Replay Unit := do
  require (Nat.ble degree domain && Nat.blt domain 64)
  let low ← force point (checkSquarings p l degree)
  let high ← checkSquarings p l (domain - degree) low
  let shift ← checkConst p l (shiftPower domain)
  let other ← checkSub p l low 1
  let _ ← checkInverse p l other
  let other ← checkSub p l high shift
  let _ ← checkInverse p l other

/-- These rows for `n` rounds from round `i` on: the root and the point that the round draws,
which the last one does not have, and its nonce. -/
def checkRegularFrom (check : BaseCheck) (s : WhirSchedule) (π : ProofCells) (run : RunCells) :
    Nat → Nat → Replay Unit
  | 0, _ => pure ()
  | n + 1, i => do
    bif Nat.blt (i + 1) s.rounds then do
      checkBase p l check (π.root (i + 1)).2
      force (s.logDegree - FOLD_LOG * (i + 1)) fun degree =>
        force (s.domain (i + 1)) (checkOutside p l (run.ood i) degree)
    else pure ()
    checkBase p l check (π.nonce i)
    force (i + 1) (checkRegularFrom check s π run n)

/-- All rows of `verify` and `whir` that depend on `Checks`, for a proof with a policy `AGG_*`. -/
def checkRegular (check : BaseCheck) (s : WhirSchedule) (π : ProofCells) (run : RunCells) :
    Replay Unit := do
  checkBases p l check [π.mainRoot.2, π.mainFirst, π.auxRoot.2, π.auxFirst]
  checkRegularFrom p l check s π run s.rounds 0

end

section
variable {p : FullProgram} {l : Layout} {words : Nat → Fp} {a : Assignment}

private theorem beq_iff {m n : Nat} : Nat.beq m n = true ↔ m = n :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl m⟩

theorem pow2_add (x : Ef) (m : Nat) : ∀ n, pow2 (pow2 x m) n = pow2 x (m + n)
  | 0 => rfl
  | n + 1 => by rw [pow2, pow2_add x m n, ← Nat.add_assoc, pow2]

theorem checkLimb_sound (h : p.Realizes l words a) (width : Nat) :
    (checkLimb p l width).Ensures fun c => Digits.Limb (a c) width :=
  (takeDigit_sound h _).mono fun c ⟨d, holds, ok, out⟩ => by
    simp only [Bool.and_eq_true, beq_iff] at ok
    have holds : Digits.Check _ _ _ := holds
    rw [ok.1, ok.2, ← out] at holds
    exact holds

theorem checkBaseElement_sound (h : p.Realizes l words a) (x : Nat) :
    (checkBaseElement p l x).Ensures fun _ => Digits.BaseElement (a x) := by
  refine (checkLimb_sound h _).bind fun low e₀ => ?_
  refine (checkLimb_sound h _).bind fun middle e₁ => ?_
  refine (checkLimb_sound h _).bind fun high e₂ => ?_
  refine (checkLinear_sound h _ _).bind fun sum s => (checkEq_sound h _ _).mono fun _ e => ?_
  refine ⟨a low, a middle, a high, e₀, e₁, e₂, ?_⟩
  unfold Denotes at s
  rw [e, s]
  simp only [termSum, value_one, realizes_zero h]
  show _ = a low + value 268435456 * a middle + value 72057594037927936 * a high
  grobner

theorem checkBasePower_sound (h : p.Realizes l words a) (x : Nat) :
    (checkBasePower p l x).Ensures fun _ => pow2 (a x) 64 = pow2 (a x) 32 := by
  refine (checkSquarings_sound h 32 x).bind fun half e => ?_
  refine (checkSquarings_sound h 32 half).bind fun full f => (checkEq_sound h _ _).mono fun _ g => ?_
  unfold Denotes at e f
  rw [e, pow2_add] at f
  rw [← e, g, f]

theorem checkBase_sound (h : p.Realizes l words a) (check : BaseCheck) (x : Nat) :
    (checkBase p l check x).Ensures fun _ => check.Holds (a x) := by
  unfold checkBase
  rw [force_eq]
  cases check
  · exact checkBaseElement_sound h x
  · exact checkBasePower_sound h x

theorem checkBases_sound (h : p.Realizes l words a) (check : BaseCheck) : ∀ xs,
    (checkBases p l check xs).Ensures fun _ => ∀ x ∈ xs, check.Holds (a x)
  | [] => .pure fun _ m => absurd m List.not_mem_nil
  | x :: xs => (checkBase_sound h check x).bind fun _ e => (checkBases_sound h check xs).mono
    fun _ all y m => by
      rcases List.mem_cons.1 m with rfl | m
      · exact e
      · exact all y m

theorem checkOutside_sound (h : p.Realizes l words a) (point degree domain : Nat) :
    (checkOutside p l point degree domain).Ensures fun _ =>
      RecursiveVerifier.Outside degree domain (a point) := by
  simp only [checkOutside, force_eq]
  refine (ensures_require _).bind fun _ size => ?_
  rw [Bool.and_eq_true] at size
  have order := Nat.le_of_ble_eq_true size.1
  have top : domain < 64 := Nat.le_of_ble_eq_true size.2
  refine (checkSquarings_sound h _ _).bind fun low e₁ => ?_
  refine (checkSquarings_sound h _ _).bind fun high e₂ => ?_
  refine (checkConst_sound h _).bind fun shift e₃ => ?_
  refine (checkSub_sound h _ _).bind fun other e₄ => ?_
  refine (checkInverse_sound h _).bind fun inverse e₅ => ?_
  refine (checkSub_sound h _ _).bind fun other' e₆ => ?_
  refine (checkInverse_sound h _).bind fun inverse' e₇ => .pure ?_
  unfold Denotes at *
  have shifted : value (shiftPower domain) = Ef.ofBase (7 ^ 2 ^ domain) := by
    rw [value, shiftPower, powMod_eq 64 _ _ _ (Nat.pow_lt_pow_right (by decide) top)]
    show Ef.ofBase (1 * 7 ^ 2 ^ domain) = _
    rw [Semiring.one_mul]
  rw [e₄, e₁, realizes_one h] at e₅
  rw [e₆, e₂, e₁, e₃, shifted] at e₇
  exact ⟨order, ⟨_, e₅⟩, ⟨_, e₇⟩⟩

private theorem check_regular_from (h : p.Realizes l words a) (check : BaseCheck) (s : WhirSchedule)
    (π : ProofCells) (run : RunCells) : ∀ n i, (checkRegularFrom p l check s π run n i).Ensures
      fun _ => ∀ j < n, (i + j + 1 < s.rounds → check.Holds (a (π.root (i + j + 1)).2) ∧
        RecursiveVerifier.Outside (s.logDegree - FOLD_LOG * (i + j + 1)) (s.domain (i + j + 1))
          (a (run.ood (i + j)))) ∧ check.Holds (a (π.nonce (i + j)))
  | 0, _ => .pure fun _ hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, i => by
    simp only [checkRegularFrom, force_eq]
    refine Ensures.bind (Q := fun _ => i + 1 < s.rounds → check.Holds (a (π.root (i + 1)).2) ∧
      RecursiveVerifier.Outside (s.logDegree - FOLD_LOG * (i + 1)) (s.domain (i + 1))
        (a (run.ood i))) ?_ fun _ first => ?_
    · by_cases more : i + 1 < s.rounds
      · rw [show Nat.blt (i + 1) s.rounds = true from Nat.ble_eq_true_of_le more, Bool.cond_true]
        exact (checkBase_sound h check _).bind fun _ e => (checkOutside_sound h _ _ _).mono
          fun _ f _ => ⟨e, f⟩
      · rw [show Nat.blt (i + 1) s.rounds = false from
          Bool.eq_false_iff.2 fun e => more (Nat.le_of_ble_eq_true e), Bool.cond_false]
        exact .pure fun lt => absurd lt more
    · refine (checkBase_sound h check _).bind fun _ nonce =>
        (check_regular_from h check s π run n (i + 1)).mono fun _ all j hj => ?_
      cases j with
      | zero => exact ⟨first, nonce⟩
      | succ j =>
        have := all j (Nat.lt_of_succ_lt_succ hj)
        rw [show i + 1 + j = i + (j + 1) by omega] at this
        exact this

/-- The rows of `RecursiveVerifier.CheckRows`, with digit rows and with squarings. -/
theorem checkRegular_sound (h : p.Realizes l words a) (check : BaseCheck) (s : WhirSchedule)
    (π : ProofCells) (run : RunCells) (o : Openings) :
    (checkRegular p l check s π run).Ensures fun _ =>
      RecursiveVerifier.CheckRows check s (π.proof a o) (run.run a) := by
  refine (checkBases_sound h check _).bind fun _ tables =>
    (check_regular_from h check s π run s.rounds 0).mono fun _ all => ?_
  have all (i : Nat) (hi : i < s.rounds) := Nat.zero_add i ▸ all i hi
  refine ⟨tables _ (.head _), tables _ (.tail _ (.head _)), tables _ (.tail _ (.tail _ (.head _))),
    tables _ (.tail _ (.tail _ (.tail _ (.head _)))), fun i hi pos => ?_, fun i hi => (all i hi).2,
    fun i hi => ((all i (by omega)).1 hi).2⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt pos
  rw [Nat.zero_add] at hi ⊢
  exact ((all i (by omega)).1 hi).1

end

end Rvm.Reflect
