/-! Lookup tables for data that the kernel reads many times.

`List.getD` walks the list from its head, so reading every entry of a program of `n` chunks
takes about `n² / 2` steps. A `Table` has its chunks in pages under a binary tree, and a page is
one numeral. The kernel has fast arithmetic for numerals, so a lookup descends the tree and then
takes one shift. The exporter chooses the pages. No theorem needs the tree to be balanced.

The kernel also evaluates lazily. `force` passes a numeral on, so that a value which is used
several times is computed once. The functions that a lookup or a loop runs through are written
with recursors. A `match`, and a recursive definition even more, takes the kernel several steps
where a recursor takes one. Lean compiles no recursor to code, hence `noncomputable`. This module
imports nothing and is constructive. -/
noncomputable section

namespace Rvm.Reflect

/-! ## Strict evaluation -/

section
variable {α : Type}

/-- `k n`, after the reduction of `n` to a numeral. -/
def force (n : Nat) (k : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (k 0) (fun n _ => k (Nat.succ n)) n

theorem force_eq (n : Nat) (k : Nat → α) : force n k = k n := by
  cases n <;> rfl

end

/-! ## Conditions -/

/-- `x` if `b` holds, and else `y`. -/
def select {α : Type} (b : Bool) (x y : α) : α := Bool.rec (motive := fun _ => α) y x b

/-- `x` and then `y`. -/
def andThen (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false y x

/-- `x` or else `y`. -/
def orElse (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x

theorem select_eq {α : Type} (b : Bool) (x y : α) : select b x y = bif b then x else y := by
  cases b <;> rfl

theorem andThen_eq (x y : Bool) : andThen x y = (x && y) := by
  cases x <;> rfl

theorem orElse_eq (x y : Bool) : orElse x y = (x || y) := by
  cases x <;> rfl

theorem andThen_iff {x y : Bool} : andThen x y = true ↔ x = true ∧ y = true := by
  rw [andThen_eq, Bool.and_eq_true]

/-! ## Entries of a list -/

section
variable {α : Type} (d : α)

/-- Entry `i`, or `d` past the end. -/
def nth (xs : List α) : Nat → α :=
  List.rec (motive := fun _ => Nat → α) (fun _ => d)
    (fun x _ rest i => Nat.rec (motive := fun _ => α) x (fun j _ => rest j) i) xs

theorem nth_eq : ∀ (xs : List α) (i : Nat), nth d xs i = xs.getD i d
  | [], _ | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => nth_eq xs i

theorem nth_eq_get (xs : List α) (i : Nat) : nth d xs i = xs[i]?.getD d := by
  rw [nth_eq, List.getD_eq_getElem?_getD]

/-- Entry `m + i`, for a list that is used without its first `m` entries. -/
theorem nth_drop (xs : List α) (m i : Nat) : nth d (xs.drop m) i = xs.getD (m + i) d := by
  rw [nth_eq_get, List.getElem?_drop, List.getD_eq_getElem?_getD]

end

/-! ## Bounded checks -/

/-- `f i` for every `i < n`, from the largest one down. The kernel needs no stack for it, because
it returns to its main loop to unfold `andThen`. -/
def allBelow (f : Nat → Bool) (n : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i rest => andThen (f i) rest) n

theorem allBelow_sound {f : Nat → Bool} : ∀ {n : Nat}, allBelow f n = true → ∀ i < n, f i = true
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, all, i, h => by
    have step := andThen_iff.1 (show andThen (f n) (allBelow f n) = true from all)
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · exact allBelow_sound step.2 i h
    · exact step.1

theorem allBelow_of {f : Nat → Bool} : ∀ {n : Nat}, (∀ i < n, f i = true) → allBelow f n = true
  | 0, _ => rfl
  | n + 1, all => andThen_iff.2 ⟨all n (Nat.lt_succ_self n),
      allBelow_of fun i h => all i (Nat.lt_succ_of_lt h)⟩

/-! ## Tables -/

/-- Chunks of four words in pages. A page has `size` chunks in one numeral, with 64 bits for each
word and the first word in the lowest ones (`Table.pack`). A node stores how many chunks its first
part has. -/
inductive Table where
  | page (size bits : Nat)
  | node (left : Nat) (low high : Table)

namespace Table

/-- The numeral of a page with these chunks. -/
def pack : List (Nat × Nat × Nat × Nat) → Nat
  | [] => 0
  | x :: xs => x.1 + 18446744073709551616 * (x.2.1 + 18446744073709551616 * (x.2.2.1 +
      18446744073709551616 * (x.2.2.2 + 18446744073709551616 * pack xs)))

/-- The four words of a chunk. -/
def split (c : Nat) : Nat × Nat × Nat × Nat :=
  (Nat.mod c 18446744073709551616, Nat.mod (Nat.shiftRight c 64) 18446744073709551616,
    Nat.mod (Nat.shiftRight c 128) 18446744073709551616, Nat.shiftRight c 192)

/-- The numeral of chunk `i` of a page. -/
def cut (page i : Nat) : Nat := Nat.mod (Nat.shiftRight page (Nat.mul 256 i)) (Nat.pow 2 256)

/-- Chunk `i` of a page. -/
def entry (page i : Nat) : Nat × Nat × Nat × Nat := force (cut page i) split

/-- The numeral of chunk `i`, where `i` is a numeral. -/
def bits (t : Table) : Nat → Nat :=
  Table.rec (motive := fun _ => Nat → Nat) (fun _ page => cut page)
    (fun left _ _ low high i => Bool.rec (motive := fun _ => Nat) (low i)
      (force (Nat.sub i left) high) (Nat.ble left i)) t

/-- Chunk `i`. Past the end it is zero, if the table `fits`. -/
def get (t : Table) (i : Nat) : Nat × Nat × Nat × Nat := force i fun i => force (t.bits i) split

/-- Word `j` of chunk `i`, for `j < 4`. This reads no other word. -/
def word (t : Table) (i j : Nat) : Nat :=
  Nat.mod (Nat.shiftRight (force i t.bits) (Nat.mul 64 j)) 18446744073709551616

/-- The table has exactly `n` chunks, and the sizes in its nodes are right. -/
def fits : Table → Nat → Bool
  | page size bits, n => Nat.beq size n && Nat.blt bits (Nat.pow 2 (Nat.mul 256 size))
  | node left low high, n => Nat.ble left n && (low.fits left && force (n - left) high.fits)

/-- `f i x` for all chunks `x`, where `i` counts from the given position. -/
def all (f : Nat → Nat × Nat × Nat × Nat → Bool) : Table → Nat → Bool
  | page size bits, s => allBelow (fun i => force (s + i) fun k => f k (entry bits i)) size
  | node left low high, s => low.all f s && force (s + left) (high.all f)

/-- The chunks of a page are those of the list that it packs. -/
theorem entry_eq : ∀ (xs : List (Nat × Nat × Nat × Nat)) (i : Nat),
    (∀ x ∈ xs, x.1 < 2 ^ 64 ∧ x.2.1 < 2 ^ 64 ∧ x.2.2.1 < 2 ^ 64 ∧ x.2.2.2 < 2 ^ 64) →
      entry (pack xs) i = xs.getD i (0, 0, 0, 0)
  | [], i, _ => by
    have zero : cut 0 i = 0 := by
      show (0 >>> (256 * i)) % 2 ^ 256 = 0
      rw [Nat.zero_shiftRight, Nat.zero_mod]
    rw [pack, entry, force_eq, zero]
    rfl
  | x :: xs, 0, small => by
    have ⟨h₀, h₁, h₂, h₃⟩ := small x (.head _)
    have low : cut (pack (x :: xs)) 0 =
        x.1 + 18446744073709551616 * (x.2.1 + 18446744073709551616 * (x.2.2.1 +
          18446744073709551616 * x.2.2.2)) := by
      show (pack (x :: xs) >>> 0) % 2 ^ 256 = _
      rw [Nat.shiftRight_zero, pack]
      omega
    rw [entry, force_eq, low]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · show _ % 18446744073709551616 = x.1
      omega
    · show (_ >>> 64) % 18446744073709551616 = x.2.1
      rw [Nat.shiftRight_eq_div_pow]
      omega
    · show (_ >>> 128) % 18446744073709551616 = x.2.2.1
      rw [Nat.shiftRight_eq_div_pow]
      omega
    · show _ >>> 192 = x.2.2.2
      rw [Nat.shiftRight_eq_div_pow]
      omega
  | x :: xs, i + 1, small => by
    have ⟨h₀, h₁, h₂, h₃⟩ := small x (.head _)
    have rest : pack (x :: xs) / 2 ^ 256 = pack xs := by
      rw [pack]
      omega
    have next : cut (pack (x :: xs)) (i + 1) = cut (pack xs) i := by
      show pack (x :: xs) >>> (256 * (i + 1)) % 2 ^ 256 = pack xs >>> (256 * i) % 2 ^ 256
      rw [Nat.mul_succ, Nat.add_comm, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ 256, rest]
    rw [entry, next]
    exact entry_eq xs i fun y m => small y (.tail _ m)

private theorem blt_iff {m n : Nat} : Nat.blt m n = true ↔ m < n :=
  ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

private theorem bits_node (left : Nat) (low high : Table) (i : Nat) :
    (node left low high).bits i = if i < left then low.bits i else high.bits (i - left) := by
  show Bool.rec (motive := fun _ => Nat) (low.bits i) (force (Nat.sub i left) high.bits)
    (Nat.ble left i) = _
  by_cases first : i < left
  · rw [Bool.eq_false_iff.2 fun c => Nat.not_le_of_lt first (Nat.le_of_ble_eq_true c),
      ite_eq_left first]
  · rw [Nat.ble_eq_true_of_le (Nat.le_of_not_lt first), ite_eq_right first, force_eq]
    rfl

private theorem all_bits {f : Nat → Nat × Nat × Nat × Nat → Bool} : ∀ {t : Table} {n s : Nat},
    t.fits n = true → t.all f s = true → ∀ i < n, f (s + i) (split (t.bits i)) = true
  | page size bits, n, s, fit, all, i, h => by
    rw [fits, Bool.and_eq_true] at fit
    have := allBelow_sound all i (Nat.eq_of_beq_eq_true fit.1 ▸ h)
    rwa [force_eq, entry, force_eq] at this
  | node left low high, n, s, fit, all, i, h => by
    rw [fits, force_eq, Bool.and_eq_true, Bool.and_eq_true] at fit
    rw [Table.all, force_eq, Bool.and_eq_true] at all
    have le := Nat.le_of_ble_eq_true fit.1
    rw [bits_node]
    split
    · next first => exact all_bits fit.2.1 all.1 i first
    · next first =>
      have := all_bits fit.2.2 all.2 (i - left) (by omega)
      rwa [show s + left + (i - left) = s + i by omega] at this

/-- A check of all chunks holds for what `get` returns. -/
theorem all_get {f : Nat → Nat × Nat × Nat × Nat → Bool} {t : Table} {n s : Nat}
    (fit : t.fits n = true) (all : t.all f s = true) : ∀ i < n, f (s + i) (t.get i) = true := by
  intro i h
  rw [get, force_eq, force_eq]
  exact all_bits fit all i h

private theorem bits_lt : ∀ (t : Table) (i : Nat), t.bits i < 2 ^ 256
  | page _ _, _ => Nat.mod_lt _ (by decide)
  | node left low high, i => by
    rw [bits_node]
    split
    · exact bits_lt low i
    · exact bits_lt high _

/-- A single word is that of the chunk. -/
theorem word_eq (t : Table) (i : Nat) : t.word i 0 = (t.get i).1 ∧ t.word i 1 = (t.get i).2.1 ∧
    t.word i 2 = (t.get i).2.2.1 ∧ t.word i 3 = (t.get i).2.2.2 := by
  have top := bits_lt t i
  rw [word, word, word, word, get]
  repeat rw [force_eq]
  refine ⟨rfl, rfl, rfl, Nat.mod_eq_of_lt ?_⟩
  show _ >>> 192 < 2 ^ 64
  rw [Nat.shiftRight_eq_div_pow]
  omega

/-- The two parts of a table can be checked in two declarations, so that the kernel frees its
memory between them. -/
theorem all_node {f : Nat → Nat × Nat × Nat × Nat → Bool} {left s : Nat} {low high : Table}
    (first : low.all f s = true) (second : high.all f (s + left) = true) :
    (node left low high).all f s = true := by
  rw [all, force_eq, first, second]
  rfl

end Table

end Rvm.Reflect
