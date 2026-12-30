import GkrKeccak.Collision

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

/-- One level up: hash adjacent pairs and pad an odd tail with `z`. -/
def level (z : D) : List D → List D
  | [] => []
  | [a] => [H a z]
  | a :: b :: rest => H a b :: level z rest

private def pad (z : D) : List D × Option D → List D
  | (ys, none) => ys
  | (ys, some a) => ys ++ [H a z]

private theorem fold_pad (z : D) : ∀ xs acc : List D,
    pad H z (xs.foldl (push H) (acc, none)) = acc ++ level H z xs
  | [], _ => by simp [pad, level]
  | [_], _ => by simp [pad, level, push]
  | a :: b :: rest, acc => by
    simp only [List.foldl, push, level]
    rw [fold_pad z rest]
    simp

private theorem tree_succ (d : Nat) (z : D) (xs : List D) :
    tree H (d+1) z xs = tree H d (H z z) (level H z xs) := by
  have h : level H z xs = pad H z (pairs H xs) := by
    show _ = pad H z (xs.foldl (push H) ([], none))
    simpa using (fold_pad H z xs []).symm
  rw [h]
  rcases hp : pairs H xs with ⟨ys, _ | a⟩ <;> simp [tree, hp, pad]

private theorem level_length (z : D) : ∀ xs : List D,
    (level H z xs).length = (xs.length + 1) / 2
  | [] => by simp [level]
  | [_] => by simp [level]
  | _ :: _ :: rest => by
    simp only [level, List.length_cons, level_length z rest]
    omega

/-- The first adjacent child pair of two leaf lists that differs, padding an
odd tail with `z`. -/
def levelCollision [DecidableEq D] (z : D) : List D → List D → Option ((D × D) × (D × D))
  | [a], [b] => distinctPair (a, z) (b, z)
  | a :: a' :: r, b :: b' :: s =>
    match distinctPair (a, a') (b, b') with
    | none => levelCollision z r s
    | some w => some w
  | _, _ => none

private theorem level_collision_sound [DecidableEq D] (z : D) : ∀ xs ys : List D,
    xs.length = ys.length → level H z xs = level H z ys →
      Extracted (IsCollision (Function.uncurry H)) (xs = ys) (levelCollision z xs ys)
  | [], [], _, _ => rfl
  | [a], [b], _, e => by
    simp only [level, List.cons.injEq, and_true] at e
    exact (distinct_pair_sound (f := Function.uncurry H) (x := (a, z)) (y := (b, z)) e).imp
      fun p => congrArg (fun x => [x]) (Prod.mk.inj p).1
  | a :: a' :: r, b :: b' :: s, l, e => by
    simp only [level, List.cons.injEq] at e
    have head := distinct_pair_sound (f := Function.uncurry H) (x := (a, a')) (y := (b, b')) e.1
    simp only [levelCollision]
    split
    · rename_i hn
      rw [hn] at head
      obtain ⟨h1, h2⟩ := Prod.mk.inj head
      subst h1 h2
      exact (level_collision_sound z r s (by simpa using l) e.2).imp fun q => by rw [q]
    · rename_i w hw
      rw [hw] at head
      exact head
  | [], [_], l, _ | [], _ :: _ :: _, l, _ | [_], [], l, _ | [_], _ :: _ :: _, l, _
  | _ :: _ :: _, [], l, _ | _ :: _ :: _, [_], l, _ => by
    exfalso; simp only [List.length_cons, List.length_nil] at l <;> omega

/-- Compare two leaf lists level by level from the root down and return the
first child pair whose parents agree. -/
def extractTreeCollision [DecidableEq D] : Nat → D → List D → List D →
    Option ((D × D) × (D × D))
  | 0, _, _, _ => none
  | d+1, z, xs, ys =>
    match extractTreeCollision d (H z z) (level H z xs) (level H z ys) with
    | none => levelCollision z xs ys
    | some w => some w

/-- Equal-length leaf lists that fit the depth and share a root: the
extractor returns a collision of the node compression unless they agree. -/
theorem extract_tree_collision_sound [DecidableEq D] : ∀ (d : Nat) (z : D) (xs ys : List D),
    xs.length = ys.length → xs.length ≤ 2^d → tree H d z xs = tree H d z ys →
      Extracted (IsCollision (Function.uncurry H)) (xs = ys) (extractTreeCollision H d z xs ys)
  | 0, _, [], [], _, _, _ => rfl
  | 0, _, [_], [_], _, _, e => by
    simp only [tree, List.headD_cons] at e
    exact congrArg (fun x => [x]) e
  | 0, _, [], _ :: _, l, _, _ | 0, _, _ :: _, [], l, _, _ => by
    exfalso; simp only [List.length_cons, List.length_nil] at l <;> omega
  | 0, _, [_], _ :: _ :: _, l, _, _ => by
    exfalso; simp only [List.length_cons, List.length_nil] at l <;> omega
  | 0, _, _ :: _ :: _, _, _, cap, _ => by
    exfalso; simp only [List.length_cons, Nat.pow_zero] at cap <;> omega
  | d+1, z, xs, ys, l, cap, e => by
    rw [tree_succ H, tree_succ H] at e
    have cap' : (level H z xs).length ≤ 2^d := by
      rw [level_length]
      rw [Nat.pow_succ] at cap
      omega
    have up := extract_tree_collision_sound d (H z z) _ _
      (by rw [level_length, level_length, l]) cap' e
    simp only [extractTreeCollision]
    split
    · rename_i hn
      rw [hn] at up
      exact level_collision_sound H z xs ys l up
    · rename_i w hw
      rw [hw] at up
      exact up

/-- `Prop` corollary of `extract_tree_collision_sound`. For bit-vector digests
`Collision` always holds (`node_collision`), so the non-vacuous guarantee is the
extractor's: it names the colliding pair. -/
theorem merkle_tree_binding [DecidableEq D] (d : Nat) (z : D) (xs ys : List D)
    (l : xs.length = ys.length) (cap : xs.length ≤ 2^d)
    (e : tree H d z xs = tree H d z ys) : xs = ys ∨ Collision (Function.uncurry H) :=
  (extract_tree_collision_sound H d z xs ys l cap e).elim

/-- The two committed root-count pairs, unless they agree. -/
def extractBoundCollision [DecidableEq D] (z : D) (f : List D) (n : Nat) (g : List D)
    (m : Nat) : Option ((D × BitVec 64) × (D × BitVec 64)) :=
  distinctPair (foldRoot H f n z z, BitVec.ofNat 64 n) (foldRoot H g m z z, BitVec.ofNat 64 m)

/-- Equal count commitments over valid frontiers: the extractor returns a
collision of the commitment hash `B` unless the roots and counts agree. -/
theorem extract_bound_collision_sound [DecidableEq D] (B : D → BitVec 64 → D)
    (z : D) {d n m : Nat} {f g xs ys : List D} (depth : d ≤ 64)
    (hf : FrontierInv H d f n xs) (hg : FrontierInv H d g m ys)
    (eq : bound H B z f n = bound H B z g m) :
    Extracted (IsCollision (Function.uncurry B)) (tree H d z xs = tree H d z ys ∧ n = m)
      (extractBoundCollision H z f n g m) :=
  (distinct_pair_sound (f := Function.uncurry B) (x := (foldRoot H f n z z, BitVec.ofNat 64 n))
    (y := (foldRoot H g m z z, BitVec.ofNat 64 m)) eq).imp fun p => by
    obtain ⟨r, c⟩ := Prod.mk.inj p
    rw [merkle_frontier_root_eq_tree_root H z depth hf,
        merkle_frontier_root_eq_tree_root H z depth hg] at r
    have cap := Nat.pow_le_pow_right (by decide : 0 < 2) depth
    have e := congrArg BitVec.toNat c
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hf.2.2.1 cap),
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hg.2.2.1 cap)] at e
    exact ⟨r, e⟩

/-- `Prop` corollary of `extract_bound_collision_sound`. For bit-vector digests
`Collision` always holds (`bound_collision`), so the non-vacuous guarantee is the
extractor's: it names the colliding pair. -/
theorem merkle_frontier_root_bound_no_inflation [DecidableEq D] (B : D → BitVec 64 → D)
    (z : D) {d n m : Nat} {f g xs ys : List D} (depth : d ≤ 64)
    (hf : FrontierInv H d f n xs) (hg : FrontierInv H d g m ys)
    (eq : bound H B z f n = bound H B z g m) :
    (tree H d z xs = tree H d z ys ∧ n = m) ∨ Collision (Function.uncurry B) :=
  (extract_bound_collision_sound H B z depth hf hg eq).elim

/-- Compare two frontier openings: a collision of the count hash (`inl`) when
the committed root-count pairs differ, else a collision of the node
compression (`inr`) when the leaves differ. -/
def extractFrontierCollision [DecidableEq D] (d : Nat) (z : D) (f : List D) (n : Nat)
    (xs g : List D) (m : Nat) (ys : List D) :
    Option (((D × BitVec 64) × (D × BitVec 64)) ⊕ ((D × D) × (D × D))) :=
  match extractBoundCollision H z f n g m with
  | some w => some (.inl w)
  | none => (extractTreeCollision H d z xs ys).map .inr

theorem extract_frontier_collision_sound [DecidableEq D] (B : D → BitVec 64 → D)
    (z : D) {d n m : Nat} {f g xs ys : List D} (depth : d ≤ 64)
    (hf : FrontierInv H d f n xs) (hg : FrontierInv H d g m ys)
    (eq : bound H B z f n = bound H B z g m) :
    Extracted (Sum.elim (IsCollision (Function.uncurry B)) (IsCollision (Function.uncurry H)))
      (n = m ∧ xs = ys) (extractFrontierCollision H d z f n xs g m ys) := by
  have hb := extract_bound_collision_sound H B z depth hf hg eq
  unfold extractFrontierCollision
  split
  · rename_i w hw
    rw [hw] at hb
    exact hb
  · rename_i hn
    rw [hn] at hb
    have ⟨r, nm⟩ : _ ∧ _ := hb
    subst nm
    have fits : xs.length ≤ 2^d := by
      rw [hf.2.1]
      exact Nat.le_of_lt hf.2.2.1
    have ht := extract_tree_collision_sound H d z xs ys (hf.2.1.trans hg.2.1.symm) fits r
    revert ht
    cases extractTreeCollision H d z xs ys with
    | none => exact fun e => And.intro rfl e
    | some w => exact fun e => e

/-- Equal count commitments bind the count and every leaf, unless `B` or the
node compression `H` has a collision. `Prop` corollary of
`extract_frontier_collision_sound`. For bit-vector digests both collisions
always exist, so the non-vacuous guarantee is the extractor's: it names the
colliding pair. -/
theorem merkle_frontier_root_bound_binding [DecidableEq D] (B : D → BitVec 64 → D)
    (z : D) {d n m : Nat} {f g xs ys : List D} (depth : d ≤ 64)
    (hf : FrontierInv H d f n xs) (hg : FrontierInv H d g m ys)
    (eq : bound H B z f n = bound H B z g m) :
    (n = m ∧ xs = ys) ∨ Collision (Function.uncurry B) ∨ Collision (Function.uncurry H) :=
  (extract_frontier_collision_sound H B z depth hf hg eq).elim.imp_right fun
    | ⟨.inl p, h⟩ => .inl ⟨p, h⟩
    | ⟨.inr p, h⟩ => .inr ⟨p, h⟩

private theorem uncurry_injective {B : D → BitVec 64 → D}
    (inj : ∀ a b i j, B a i = B b j → a = b ∧ i = j) :
    ∀ p q, Function.uncurry B p = Function.uncurry B q → p = q
  | (a, i), (b, j), e => by
    obtain ⟨h1, h2⟩ := inj a b i j e
    rw [h1, h2]

/-- The ideal-hash form, which `bound_not_injective` shows is vacuous for
bit-vector digests. -/
theorem merkle_frontier_root_bound_no_inflation_of_injective [DecidableEq D]
    (B : D → BitVec 64 → D) (inj : ∀ a b i j, B a i = B b j → a = b ∧ i = j)
    (z : D) {d n m : Nat} {f g xs ys : List D} (depth : d ≤ 64)
    (hf : FrontierInv H d f n xs) (hg : FrontierInv H d g m ys)
    (eq : bound H B z f n = bound H B z g m) :
    tree H d z xs = tree H d z ys ∧ n = m :=
  (merkle_frontier_root_bound_no_inflation H B z depth hf hg eq).resolve_right
    (not_collision_of_injective (uncurry_injective inj))

/-- No count commitment on `n`-bit digests, including the 256-bit `Digest32`,
satisfies the injective hypothesis. -/
theorem bound_not_injective {n : Nat} (B : BitVec n → BitVec 64 → BitVec n) :
    ¬ ∀ a b i j, B a i = B b j → a = b ∧ i = j :=
  fun inj => not_collision_of_injective (uncurry_injective inj) (bound_collision B)

end GkrKeccak
