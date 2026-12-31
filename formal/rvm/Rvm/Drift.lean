import Rvm.Compiled.Drift
import Rvm.Compiled.Machines
import Rvm.Digits

/-! The hand-written formulas against values that the Rust crate computes.

`Compiled/Drift` has the values of the digit equations, the capacity equation,
`hash_end` and the selectors at one arbitrary row and point. The kernel
evaluates the models at the same arguments. A formula that changes on one side
only then differs there, unless the point happens to be a zero of the
difference. This module is constructive. -/
namespace Rvm

/-- An element from its exported limbs. -/
def element (x : Nat × Nat × Nat) : Ef := ⟨Fp.ofNat x.1, Fp.ofNat x.2.1, Fp.ofNat x.2.2⟩

/-- An exported list as a function of the position. -/
def elements (xs : List (Nat × Nat × Nat)) (i : Nat) : Ef := element (xs.getD i (0, 0, 0))

/-! ## Strict evaluation

The kernel evaluates lazily. In the loop of `residues` every value enters the
next step several times, and its unevaluated terms would fill the memory. The
functions below pass on numerals. -/

section
variable {α : Type}

/-- `k n` after the reduction of `n` to a numeral. -/
private def force (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | n + 1 => k (n + 1)

private theorem force_eq (n : Nat) (k : Nat → α) : force n k = k n := by
  cases n <;> rfl

private def forceEf (x : Ef) (k : Ef → α) : α :=
  force x.c0.val fun a => force x.c1.val fun b => force x.c2.val fun c =>
    k ⟨Fp.ofNat a, Fp.ofNat b, Fp.ofNat c⟩

private theorem forceEf_eq (x : Ef) (k : Ef → α) : forceEf x k = k x := by
  unfold forceEf
  rw [force_eq, force_eq, force_eq, Fp.ofNat_val, Fp.ofNat_val, Fp.ofNat_val]

/-- The three residues. -/
private def three (a b c : Ef) : Nat → Ef
  | 0 => a
  | 1 => b
  | _ => c

private theorem three_eq (f : Nat → Ef) {i : Nat} (hi : i < 3) : three (f 0) (f 1) (f 2) i = f i :=
  match i, hi with
  | 0, _ | 1, _ | 2, _ => rfl
  | _ + 3, h => absurd h (by omega)

private def forceThree (f : Nat → Ef) (k : (Nat → Ef) → α) : α :=
  forceEf (f 0) fun a => forceEf (f 1) fun b => forceEf (f 2) fun c => k (three a b c)

private theorem forceThree_eq (f : Nat → Ef) (k : (Nat → Ef) → α) :
    forceThree f k = k (three (f 0) (f 1) (f 2)) := by
  unfold forceThree
  rw [forceEf_eq, forceEf_eq, forceEf_eq]

/-- `residues` for one of the ends: `k all below`. -/
private def residues (r : Nat → Ef) (ends : List Nat) (e : Nat) :
    Nat → ((Nat → Ef) → (Nat → Ef) → α) → α
  | 0, k => k (three 1 0 0) (three 0 0 0)
  | b + 1, k => residues r ends e b fun all below =>
    forceThree (fun i =>
      if ends.any fun e => e / 2 ^ b / 2 ≠ 0 then
        (1 - r b) * all i + r b * all ((i + 3 - weight b) % 3)
      else all i) fun all' =>
    forceThree (fun i =>
      if e / 2 ^ b % 2 = 1 then (1 - r b) * all i + r b * below ((i + 3 - weight b) % 3)
      else if e % 2 ^ b ≠ 0 then (1 - r b) * below i
      else below i) fun below' => k all' below'

private theorem residues_eq (r : Nat → Ef) (ends : List Nat) (e : Nat) :
    ∀ (b : Nat) (k : (Nat → Ef) → (Nat → Ef) → α), residues r ends e b k =
      k (three (allMod r ends b 0) (allMod r ends b 1) (allMod r ends b 2))
        (three (belowMod r ends e b 0) (belowMod r ends e b 1) (belowMod r ends e b 2))
  | 0, _ => rfl
  | b + 1, k => by
    have shift (i : Nat) : (i + 3 - weight b) % 3 < 3 := Nat.mod_lt _ (by decide)
    rw [residues, residues_eq r ends e b, forceThree_eq, forceThree_eq]
    simp only [three_eq (allMod r ends b) (shift _), three_eq (belowMod r ends e b) (shift _)]
    rfl

end

/-- `belowMod`, evaluated strictly. -/
private def below (r : Nat → Ef) (ends : List Nat) (e n i : Nat) : Ef :=
  residues r ends e n fun _ below => below i

private theorem below_eq (r : Nat → Ef) (ends : List Nat) (e n : Nat) {i : Nat} (hi : i < 3) :
    below r ends e n i = belowMod r ends e n i := by
  unfold below
  rw [residues_eq, three_eq _ hi]

/-- `markedAtPoint` with the strict loop in the selectors that use it. -/
private def strictSelectors (l : Layout) (restarts : List Nat) (r : Nat → Ef) (i : Nat) : Ef :=
  let n := l.rowLog
  let start := l.hash + l.transcript
  let ends := [3 * l.hash, 3 * start, 3 * (start + l.chain)]
  let rows := below r [3 * l.permutations] (3 * l.permutations) n
  match i with
  | 0 | 1 | 2 => rows i
  | 3 => below r ends (3 * l.hash) n 2
  | 4 => below r ends (3 * start) n 2 - below r ends (3 * l.hash) n 2
  | 5 => below r ends (3 * (start + l.chain)) n 2 - below r ends (3 * start) n 2
  | 6 => rows 2 - (below r ends (3 * start) n 2 + rowAtPoint r (3 * start + 2) n)
  | i => markedAtPoint l restarts r i

private theorem strict_selectors_eq (l : Layout) (restarts : List Nat) (r : Nat → Ef) (i : Nat) :
    strictSelectors l restarts r i = markedAtPoint l restarts r i := by
  have two : 2 < 3 := by decide
  unfold strictSelectors
  split
  · exact below_eq _ _ _ _ (by decide)
  · exact below_eq _ _ _ _ (by decide)
  · exact below_eq _ _ _ _ (by decide)
  · exact below_eq _ _ _ _ two
  · dsimp only
    rw [below_eq _ _ _ _ two, below_eq _ _ _ _ two]
    rfl
  · dsimp only
    rw [below_eq _ _ _ _ two, below_eq _ _ _ _ two]
    rfl
  · dsimp only
    rw [below_eq _ _ _ _ two, below_eq _ _ _ _ two]
    rfl
  · rfl

/-! ## Agreement -/

open Compiled (Drift.main Drift.next Drift.point Drift.alpha Drift.digits Drift.selectors)

/-- Each of the 47 digit equations has the value of the Rust constraint. -/
theorem compiled_digits_agree : Drift.digits.length = 47 ∧
    ∀ i < 47, Digits.equation (elements Drift.main) i = elements Drift.digits i := by
  decide +kernel

/-- The cells of the exported row that a third permutation row reads. -/
def driftRow : ThirdRow where
  next := elements Drift.next
  out i := elements Drift.main (36 + i)
  nextGenerator := elements Drift.main 59
  absorb := elements Drift.main 60
  node := elements Drift.main 61

/-- The capacity equation of both relations. -/
theorem compiled_capacity_agrees :
    ∀ value ∈ [Compiled.Drift.Two.capacity, Compiled.Drift.Four.capacity],
      capacity (elements Drift.selectors) driftRow (element Drift.alpha) = element value := by
  decide +kernel

/-- The end of the program hash of both relations. -/
theorem compiled_hash_end_agrees :
    hashEnd Compiled.Two.machine.layout Compiled.Two.machine.restarts (elements Drift.selectors) =
      element Compiled.Drift.Two.hashEnd ∧
    hashEnd Compiled.Four.machine.layout Compiled.Four.machine.restarts (elements Drift.selectors) =
      element Compiled.Drift.Four.hashEnd := by
  decide +kernel

/-- All selectors of both keys at a point that is not on the hypercube. -/
theorem compiled_selectors_agree :
    (∀ i < Sel.COUNT, markedAtPoint Compiled.Two.machine.layout Compiled.Two.machine.restarts
      (elements Drift.point) i = elements Compiled.Drift.Two.selectors i) ∧
    (∀ i < Sel.COUNT, markedAtPoint Compiled.Four.machine.layout Compiled.Four.machine.restarts
      (elements Drift.point) i = elements Compiled.Drift.Four.selectors i) := by
  simp only [← strict_selectors_eq]
  decide +kernel

end Rvm
