import Rvm.Memory
import Rvm.Spec.Inputs

/-! The hand-written formulas against values that the Rust crate computes.

`Compiled/Drift` has the values of the selectors, of every chip, of the lookup terms and
of the whole constraint at one arbitrary row and point, and one Poseidon2 permutation. The
kernel evaluates the models at the same arguments. A formula that changes on one side
only then differs there, unless the point happens to be a zero of the
difference. This module is constructive. -/
namespace Rvm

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

namespace Poseidon2
variable {α : Type}

private def forceList : List Ef → (List Ef → α) → α
  | [], k => k []
  | x :: xs, k => forceEf x fun x => forceList xs fun xs => k (x :: xs)

private theorem forceList_eq : ∀ (xs : List Ef) (k : List Ef → α), forceList xs k = k xs
  | [], _ => rfl
  | x :: xs, k => by rw [forceList, forceEf_eq, forceList_eq xs]

/-- `k s` after the reduction of all sixteen lanes. -/
private def forceState (s : State) (k : State → α) : α :=
  forceList ((List.range 16).map (get s)) fun xs => k fun i => xs.getD i 0

private theorem forceState_eq (s : State) (k : State → α) : forceState s k = k s := by
  unfold forceState
  rw [forceList_eq]
  refine congrArg k (funext fun ⟨i, hi⟩ => ?_)
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _
  | 13, _ | 14, _ | 15, _ => rfl
  | _ + 16, h => exact absurd h (by omega)

/-- `external` with each block evaluated once. -/
private def strictExternal (s : State) (k : State → α) : α :=
  forceState (fun i => mixed s i) fun m => forceState (fun i =>
    let j := i.val % 4
    get m i + (get m j + get m (j + 4) + get m (j + 8) + get m (j + 12))) k

private theorem strictExternal_eq (s : State) (k : State → α) :
    strictExternal s k = k (external s) := by
  have lane (j : Nat) (hj : j < 16) : get (fun i => mixed s i) j = mixed s j :=
    congrArg (mixed s) (Nat.mod_eq_of_lt hj)
  unfold strictExternal
  rw [forceState_eq, forceState_eq]
  refine congrArg k (funext fun i => ?_)
  dsimp only
  rw [lane _ i.isLt, lane _ (by omega), lane _ (by omega), lane _ (by omega), lane _ (by omega)]
  rfl

/-- `k` of the state after the full rounds `rs`. -/
private def fullRounds : List Nat → State → (State → α) → α
  | [], s, k => k s
  | r :: rs, s, k => forceState (fun i => (s i + fullKey r i) ^ 7) fun s =>
    strictExternal s fun s => fullRounds rs s k

private theorem fullRounds_eq : ∀ (rs : List Nat) (s : State) (k : State → α),
    fullRounds rs s k = k (rs.foldl (fun s r => full r s) s)
  | [], _, _ => rfl
  | r :: rs, s, k => by
    rw [fullRounds, forceState_eq, strictExternal_eq, fullRounds_eq rs, List.foldl_cons]
    rfl

/-- `k` of the state after `n` partial rounds, with one sum of the lanes in each. -/
private def firstRounds (s : State) : Nat → (State → α) → α
  | 0, k => k s
  | n + 1, k => firstRounds s n fun s => forceEf ((s 0 + partialKey n) ^ 7) fun x =>
    forceEf (sumTo (get (replace s x)) 16) fun sum =>
      forceState (fun i => sum + replace s x i * diag i) k

private theorem firstRounds_eq (s : State) : ∀ (n : Nat) (k : State → α),
    firstRounds s n k = k (partialRounds s n)
  | 0, _ => rfl
  | n + 1, k => by
    rw [firstRounds, firstRounds_eq s n, forceEf_eq, forceEf_eq, forceState_eq]
    rfl

/-- The lanes of `permute s`, evaluated strictly. -/
private def strictPermute (s : State) : List Ef :=
  strictExternal s fun s => fullRounds [0, 1, 2, 3] s fun s => firstRounds s 22 fun s =>
    fullRounds [4, 5, 6, 7] s fun s => (List.range 16).map (get s)

private theorem strict_permute_eq (s : State) :
    strictPermute s = (List.range 16).map (get (permute s)) := by
  unfold strictPermute permute
  rw [strictExternal_eq, fullRounds_eq, firstRounds_eq, fullRounds_eq]
  simp only [List.foldl_cons, List.foldl_nil]

end Poseidon2

/-! ## Agreement -/

open Compiled (Drift.main Drift.point Drift.alpha Drift.digits Drift.selectors)

/-- Each of the 47 digit equations has the value of the Rust constraint. -/
theorem compiled_digits_agree : Drift.digits.length = 47 ∧
    ∀ i < 47, Digits.equation (elements Drift.main) i = elements Drift.digits i := by
  decide +kernel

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

/-- Every chip but the digits: its equations at the exported row. The rows of a fold are
sampled together with arbitrary selectors, and a third permutation row without its rounds
and its capacity. -/
theorem compiled_chips_agree :
    (∀ i < 4, Chips.gate (elements Drift.main) i = elements Compiled.Drift.gate i) ∧
    (∀ i < 2, Chips.dot (elements Drift.main) i = elements Compiled.Drift.dot i) ∧
    (∀ i < 8, Chips.sbox (elements Drift.main) i = elements Compiled.Drift.sbox i) ∧
    (∀ i < 8, Chips.equality (elements Drift.main) i = elements Compiled.Drift.equality i) ∧
    (∀ i < 4, Chips.fixed (elements Drift.main) i = elements Compiled.Drift.fixed i) ∧
    (∀ i < 16, Chips.constant (elements Drift.main) i = elements Compiled.Drift.constant i) ∧
    (∀ i < 11, Chips.folds driftSelectors (elements Drift.main) (elements Compiled.Drift.next) i =
      elements Compiled.Drift.folds i) ∧
    (∀ i < 4, Chips.placed (elements Drift.main) (elements Compiled.Drift.next) i =
      elements Compiled.Drift.placed i) ∧
    ∀ i < 12, Chips.flags driftSelectors (elements Drift.main) i =
      elements Compiled.Drift.flags i := by
  decide +kernel

/-- The constraints of the three permutation rows. -/
theorem compiled_permutation_rows_agree :
    Poseidon2.first (element Drift.alpha) (elements Drift.main) (elements Compiled.Drift.next) =
      elements Compiled.Drift.permutationRows 0 ∧
    Poseidon2.second (element Drift.alpha) (elements Drift.main) (elements Compiled.Drift.next) =
      elements Compiled.Drift.permutationRows 1 ∧
    Poseidon2.third (element Drift.alpha) (elements Drift.main) =
      elements Compiled.Drift.permutationRows 2 := by
  decide +kernel

/-- One permutation of base elements. -/
theorem compiled_permutation_agrees :
    (List.range 16).map (Poseidon2.get (Poseidon2.permute driftState)) =
      Compiled.Drift.permuted.map fun x => Ef.ofBase (Fp.ofNat x) := by
  rw [← Poseidon2.strict_permute_eq]
  decide +kernel

/-- The public side of the bus. -/
theorem compiled_public_sum_agrees :
    Bus.publicSum (element Compiled.Drift.Bus.beta) (element Compiled.Drift.Bus.gamma)
      (elements Compiled.Drift.Bus.words) = element Compiled.Drift.Bus.publicSum := by
  decide +kernel

/-- All lookup terms of both keys, with every selector on. -/
theorem compiled_terms_agree :
    (∀ k < Bus.TERMS, (driftTerm Compiled.Two.machine.layout k).num =
        elements Compiled.Drift.Bus.Two.nums k ∧
      (driftTerm Compiled.Two.machine.layout k).den (element Compiled.Drift.Bus.beta)
        (element Compiled.Drift.Bus.gamma) = elements Compiled.Drift.Bus.Two.dens k) ∧
    ∀ k < Bus.TERMS, (driftTerm Compiled.Four.machine.layout k).num =
        elements Compiled.Drift.Bus.Four.nums k ∧
      (driftTerm Compiled.Four.machine.layout k).den (element Compiled.Drift.Bus.beta)
        (element Compiled.Drift.Bus.gamma) = elements Compiled.Drift.Bus.Four.dens k := by
  decide +kernel

/-- The twelve pairs, the running sum and its start. -/
theorem compiled_lookups_agree :
    (∀ i < Bus.LOOKUPS, driftLookup (elements Compiled.Drift.Bus.Two.nums)
      (elements Compiled.Drift.Bus.Two.dens) i = elements Compiled.Drift.Bus.Two.lookups i) ∧
    ∀ i < Bus.LOOKUPS, driftLookup (elements Compiled.Drift.Bus.Four.nums)
      (elements Compiled.Drift.Bus.Four.dens) i = elements Compiled.Drift.Bus.Four.lookups i := by
  decide +kernel

/-- The whole constraint of both keys with every selector on: the chips, and after them
the lookups. `driftConstraint` and `Trace.constraint` are both `Bus.rowConstraint`, so this
compares the function that the soundness theorems use. By `Bus.row_constraint_eq_batch` it
is a batch of 82 equations. That proof needs `Classical.choice`, so it is not used here. -/
theorem compiled_constraint_agrees :
    driftConstraint Compiled.Two.machine.layout Compiled.Two.machine.restarts
      (elements Compiled.Drift.Bus.Two.lookups) = element Compiled.Drift.Bus.Two.constraint ∧
    driftConstraint Compiled.Four.machine.layout Compiled.Four.machine.restarts
      (elements Compiled.Drift.Bus.Four.lookups) = element Compiled.Drift.Bus.Four.constraint := by
  simp only [driftConstraint, Bus.rowConstraint, Chips.evaluate, compiled_permutation_rows_agree.1,
    compiled_permutation_rows_agree.2.1, compiled_permutation_rows_agree.2.2]
  decide +kernel

end Rvm
