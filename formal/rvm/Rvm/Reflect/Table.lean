/-! Lookup tables for data that the kernel reads many times.

`List.getD` walks the list from its head, so reading every entry of a program of `n` chunks
takes about `n² / 2` steps. A `Table` has its entries in pages under a binary tree, and a
lookup descends the tree and then walks one page. The exporter chooses the pages. No
theorem needs the tree to be balanced.

The kernel also evaluates lazily. `force` passes a numeral on, so that a value which is used
several times is computed once. This module imports nothing and is constructive. -/
namespace Rvm.Reflect

/-! ## Strict evaluation -/

section
variable {α : Type}

/-- `k n`, after the reduction of `n` to a numeral. -/
def force (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | n + 1 => k (n + 1)

theorem force_eq (n : Nat) (k : Nat → α) : force n k = k n := by
  cases n <;> rfl

end

/-! ## Bounded checks -/

/-- `f i` for every `i < n`, from the largest one down. The kernel needs no stack for it. -/
def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => f n && allBelow f n

theorem allBelow_sound {f : Nat → Bool} : ∀ {n : Nat}, allBelow f n = true → ∀ i < n, f i = true
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, all, i, h => by
    have ⟨last, rest⟩ := Bool.and_eq_true _ _ ▸ all
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · exact allBelow_sound rest i h
    · exact last

/-! ## Tables -/

/-- Entries in pages. A node stores how many entries its first part has. -/
inductive Table (α : Type) where
  | page (entries : List α)
  | node (left : Nat) (low high : Table α)

namespace Table
variable {α : Type} {default : α}

/-- Entry `i` of a page. -/
def entry (default : α) : List α → Nat → α
  | [], _ => default
  | x :: _, 0 => x
  | _ :: xs, i + 1 => entry default xs i

/-- Entry `i`. Past the end it is `default`, if the sizes in the nodes are right. -/
def get (default : α) : Table α → Nat → α
  | page xs, i => entry default xs i
  | node left low high, i =>
    bif Nat.blt i left then low.get default i else force (i - left) (high.get default)

/-- The table has exactly `n` entries, and the sizes in its nodes are right. -/
def fits : Table α → Nat → Bool
  | page xs, n => Nat.beq xs.length n
  | node left low high, n => Nat.ble left n && (low.fits left && force (n - left) high.fits)

/-- `f i x` for the entries `x` of a page, which starts at position `i`. -/
def allEntries (f : Nat → α → Bool) : List α → Nat → Bool
  | [], _ => true
  | x :: xs, i => f i x && force (i + 1) (allEntries f xs)

/-- `f i x` for all entries `x`, where `i` counts from the given position. -/
def all (f : Nat → α → Bool) : Table α → Nat → Bool
  | page xs, i => allEntries f xs i
  | node left low high, i => low.all f i && force (i + left) (high.all f)

/-- Entries of a page are those of the list. -/
theorem entry_eq : ∀ (xs : List α) (i : Nat), entry default xs i = xs.getD i default
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => entry_eq xs i

private theorem blt_iff {m n : Nat} : Nat.blt m n = true ↔ m < n :=
  ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

private theorem all_entries {f : Nat → α → Bool} : ∀ {xs : List α} {s : Nat},
    allEntries f xs s = true → ∀ i < xs.length, f (s + i) (entry default xs i) = true
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | x :: xs, s, all, i, h => by
    rw [allEntries, force_eq, Bool.and_eq_true] at all
    cases i with
    | zero => exact all.1
    | succ i =>
      have := all_entries all.2 i (Nat.lt_of_succ_lt_succ h)
      rwa [Nat.add_assoc, Nat.add_comm 1 i] at this

/-- A check of all entries holds for what `get` returns. -/
theorem all_get {f : Nat → α → Bool} : ∀ {t : Table α} {n s : Nat}, t.fits n = true →
    t.all f s = true → ∀ i < n, f (s + i) (t.get default i) = true
  | page xs, n, s, size, all, i, h => by
    rw [fits] at size
    exact all_entries all i (Nat.eq_of_beq_eq_true size ▸ h)
  | node left low high, n, s, size, all, i, h => by
    rw [fits, force_eq, Bool.and_eq_true, Bool.and_eq_true] at size
    rw [Table.all, force_eq, Bool.and_eq_true] at all
    have le := Nat.le_of_ble_eq_true size.1
    rw [get, force_eq]
    by_cases first : i < left
    · rw [blt_iff.2 first]
      exact all_get size.2.1 all.1 i first
    · rw [Bool.eq_false_iff.2 fun c => first (blt_iff.1 c)]
      have := all_get size.2.2 all.2 (i - left) (by omega)
      rwa [show s + left + (i - left) = s + i by omega] at this

/-- The two parts of a table can be checked in two declarations, so that the kernel frees its
memory between them. -/
theorem all_node {f : Nat → α → Bool} {left s : Nat} {low high : Table α}
    (first : low.all f s = true) (second : high.all f (s + left) = true) :
    (node left low high).all f s = true := by
  rw [all, force_eq, first, second]
  rfl

end Table

end Rvm.Reflect
