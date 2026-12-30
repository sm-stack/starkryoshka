import Std

namespace GkrKeccak
variable {D : Type} (H : D → D → D)

/-- Pair adjacent children from left to right, retaining any unmatched left child. -/
def push : List D × Option D → D → List D × Option D
  | (ys, none), x => (ys, some x)
  | (ys, some a), x => (ys ++ [H a x], none)

def pairs (xs : List D) := xs.foldl (push H) ([], none)

/-- Canonical sparse tree. Each level pads its last partial pair with the empty
subtree of the same height, then hashes the remaining empty subtrees implicitly. -/
def tree : Nat → D → List D → D
  | 0, z, xs => xs.headD z
  | d+1, z, xs =>
    let (ys, last) := pairs H xs
    tree d (H z z) (match last with | none => ys | some a => ys ++ [H a z])

/-- The low slot holds precisely the unmatched child when the low bit is set.
Unused slots may contain arbitrary stale digests. -/
def Shape : List D → Nat → List D → Prop
  | [], n, xs => n = 0 ∧ xs = []
  | a :: f, n, xs => ∃ ys, pairs H xs = (ys, if n.testBit 0 then some a else none) ∧
      Shape f (n / 2) ys

def FrontierInv (d : Nat) (f : List D) (n : Nat) (xs : List D) :=
  f.length = d ∧ xs.length = n ∧ n < 2^d ∧ Shape H f n xs

/-- A zero count authenticates no occupied subtrees. Every initial slot is free. -/
theorem empty_frontier (f : List D) : FrontierInv H f.length f 0 [] := by
  refine ⟨rfl, rfl, Nat.two_pow_pos _, ?_⟩
  induction f with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih => exact ⟨[], rfl, ih⟩

def foldRoot : List D → Nat → D → D → D
  | [], _, _, node => node
  | a :: f, n, z, node =>
    foldRoot f (n/2) (H z z) (if n.testBit 0 then H a node else H node z)

def update : List D → Nat → Nat → D → List D
  | [], _, _, _ => []
  | a :: f, old, new, node =>
    (if !old.testBit 0 && new.testBit 0 then node else a) ::
      update f (old/2) (new/2) (H a node)

def close : List D → D → D
  | [], x => x
  | a :: f, x => close f (H a x)

private theorem snoc (xs : List D) (x : D) :
    pairs H (xs ++ [x]) = push H (pairs H xs) x := by
  simp [pairs]

private theorem fold_node (f : List D) (n : Nat) (xs : List D)
    (h : Shape H f n xs) (z x : D) :
    foldRoot H f n z x = tree H f.length z (xs ++ [x]) := by
  induction f generalizing n xs z x with
  | nil => simp [Shape] at h; simp [h.2, foldRoot, tree]
  | cons a f ih =>
    obtain ⟨ys, hp, hs⟩ := h
    cases he : n.testBit 0 <;>
      simp [foldRoot, tree, snoc, hp, he, push, ih _ _ hs]

private theorem root (f : List D) (n : Nat) (xs : List D)
    (h : Shape H f n xs) (z : D) :
    foldRoot H f n z z = tree H f.length z xs := by
  induction f generalizing n xs z with
  | nil => simp [Shape] at h; simp [h.2, foldRoot, tree]
  | cons a f ih =>
    obtain ⟨ys, hp, hs⟩ := h
    cases he : n.testBit 0 <;>
      simp [foldRoot, tree, hp, he, ih _ _ hs, fold_node H _ _ _ hs]

theorem merkle_frontier_root_eq_tree_root (z : D) {d n : Nat} {f xs : List D}
    (_depth : d ≤ 64) (h : FrontierInv H d f n xs) :
    foldRoot H f n z z = tree H d z xs := by
  rw [← h.1]
  exact root H f n xs h.2.2.2 z

private theorem unchanged (f : List D) (n : Nat) (x : D) : update H f n n x = f := by
  induction f generalizing n x with
  | nil => rfl
  | cons a f ih => cases he : n.testBit 0 <;> simp [update, he, ih]

private theorem append_shape (f : List D) (n : Nat) (xs : List D) (x : D)
    (h : Shape H f n xs) (room : n+1 < 2^f.length) :
    Shape H (update H f n (n+1) x) (n+1) (xs ++ [x]) := by
  induction f generalizing n xs x with
  | nil => simp at room
  | cons a f ih =>
    obtain ⟨ys, hp, hs⟩ := h
    simp only [List.length_cons, Nat.pow_succ] at room
    by_cases he : n % 2 = 1
    · have hn : (n+1)%2 ≠ 1 := by omega
      have hd : (n+1)/2 = n/2+1 := by omega
      simp [Shape, update, snoc, hp, Nat.testBit_zero, he, hn, hd, push]
      exact ih _ _ _ hs (by omega)
    · have hn : (n+1)%2 = 1 := by omega
      have hd : (n+1)/2 = n/2 := by omega
      simp [Shape, update, snoc, hp, Nat.testBit_zero, he, hn, hd, push, unchanged, hs]

theorem merkle_frontier_append_preserves (x : D) {d n : Nat} {f xs : List D}
    (_depth : d ≤ 64) (h : FrontierInv H d f n xs) (room : n+1 < 2^d) :
    FrontierInv H d (update H f n (n+1) x) (n+1) (xs ++ [x]) := by
  have len (g : List D) (i j : Nat) (y : D) : (update H g i j y).length = g.length := by
    induction g generalizing i j y <;> simp_all only [update, List.length_nil, List.length_cons]
  exact ⟨(len ..).trans h.1, by simp [h.2.1], room,
    append_shape H f n xs x h.2.2.2 (by rw [h.1]; exact room)⟩

theorem merkle_frontier_close_eq_full_tree (z x : D) {d n : Nat} {f xs : List D}
    (_depth : d ≤ 64) (h : FrontierInv H d f n xs) (last : n = 2^d - 1) :
    close H f x = tree H d z (xs ++ [x]) := by
  rw [← h.1, ← fold_node H _ _ _ h.2.2.2]
  rw [← h.1] at last
  clear h _depth
  induction f generalizing n z x with
  | nil => rfl
  | cons a f ih =>
    simp only [List.length_cons, Nat.pow_succ] at last
    have pos := Nat.two_pow_pos f.length
    have odd : n % 2 = 1 := by omega
    simp only [close, foldRoot, Nat.testBit_zero, odd, decide_true, ite_true]
    exact ih (n := n/2) _ _ (by omega)

def bound (B : D → BitVec 64 → D) (z : D) (f : List D) (n : Nat) :=
  B (foldRoot H f n z z) (BitVec.ofNat 64 n)

theorem merkle_frontier_root_bound_no_inflation (B : D → BitVec 64 → D)
    (inj : ∀ a b i j, B a i = B b j → a = b ∧ i = j)
    (z : D) {d n m : Nat} {f g xs ys : List D} (depth : d ≤ 64)
    (hf : FrontierInv H d f n xs) (hg : FrontierInv H d g m ys)
    (eq : bound H B z f n = bound H B z g m) :
    tree H d z xs = tree H d z ys ∧ n = m := by
  obtain ⟨r,c⟩ := inj _ _ _ _ eq
  rw [merkle_frontier_root_eq_tree_root H z depth hf,
      merkle_frontier_root_eq_tree_root H z depth hg] at r
  have cap := Nat.pow_le_pow_right (by decide : 0 < 2) depth
  have e := congrArg BitVec.toNat c
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hf.2.2.1 cap),
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hg.2.2.1 cap)] at e
  exact ⟨r,e⟩

end GkrKeccak
