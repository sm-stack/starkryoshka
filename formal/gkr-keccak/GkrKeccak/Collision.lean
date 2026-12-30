import Std

/-! Distinct inputs with equal outputs. Every compressing function on a finite
type has such a pair, so no finite digest satisfies an injectivity hypothesis.
The binding statements are therefore computable extractors: given two
openings with equal commitments, they return a concrete colliding pair taken
from the two evaluations, or certify that the openings agree. -/
namespace GkrKeccak

/-- The pair has distinct inputs and equal outputs. -/
def IsCollision {α β : Type} (f : α → β) (p : α × α) : Prop := p.1 ≠ p.2 ∧ f p.1 = f p.2

/-- Some pair collides. As a proposition this holds for every compressing
function on a finite type (`node_collision`); the extractors name the pair. -/
def Collision {α β : Type} (f : α → β) : Prop := ∃ p, IsCollision f p

/-- The guarantee of one extractor run: `none` certifies `ok`, and `some w`
passes the witness check `valid`. -/
def Extracted {W : Type} (valid : W → Prop) (ok : Prop) : Option W → Prop
  | none => ok
  | some w => valid w

theorem Extracted.imp {W : Type} {valid : W → Prop} {ok ok' : Prop} (h : ok → ok') :
    ∀ {o : Option W}, Extracted valid ok o → Extracted valid ok' o
  | none, e => h e
  | some _, e => e

theorem Extracted.elim {W : Type} {valid : W → Prop} {ok : Prop} :
    ∀ {o : Option W}, Extracted valid ok o → ok ∨ ∃ w, valid w
  | none, e => .inl e
  | some w, e => .inr ⟨w, e⟩

/-- The one-step extractor: both inputs, unless they agree. -/
def distinctPair {α : Type} [DecidableEq α] (x y : α) : Option (α × α) :=
  if x = y then none else some (x, y)

theorem distinct_pair_sound {α β : Type} [DecidableEq α] {f : α → β} {x y : α}
    (h : f x = f y) : Extracted (IsCollision f) (x = y) (distinctPair x y) := by
  unfold distinctPair
  split
  · assumption
  · exact And.intro ‹_› h

/-- The first `some` among `g 0, …, g (n-1)`. -/
def firstSome {W : Type} : {n : Nat} → (Fin n → Option W) → Option W
  | 0, _ => none
  | _+1, g =>
    match g 0 with
    | some w => some w
    | none => firstSome fun i => g i.succ

theorem first_some_sound {W : Type} {valid : W → Prop} : ∀ {n : Nat} {P : Fin n → Prop}
    {g : Fin n → Option W}, (∀ i, Extracted valid (P i) (g i)) →
      Extracted valid (∀ i, P i) (firstSome g)
  | 0, _, _, _ => fun i => Fin.elim0 i
  | _+1, P, g, h => by
    have head := h 0
    simp only [firstSome]
    split
    · rename_i w e
      rw [e] at head
      exact head
    · rename_i e
      rw [e] at head
      exact (first_some_sound (P := fun i => P i.succ) fun i => h i.succ).imp
        fun tail i => Fin.cases head tail i

theorem eq_or_collision {α β : Type} [DecidableEq α] {f : α → β} {x y : α}
    (h : f x = f y) : x = y ∨ Collision f :=
  (distinct_pair_sound h).elim

theorem not_collision_of_injective {α β : Type} {f : α → β}
    (inj : ∀ x y, f x = f y → x = y) : ¬ Collision f :=
  fun ⟨_, ne, eq⟩ => ne (inj _ _ eq)

-- Core's `List.erase` lemmas use classical reasoning; this copy does not.
private def remove {β : Type} [DecidableEq β] (b : β) : List β → List β
  | [] => []
  | c :: cs => if c = b then cs else c :: remove b cs

private theorem mem_remove {β : Type} [DecidableEq β] {a b : β} (ne : a ≠ b) :
    ∀ {l : List β}, a ∈ l → a ∈ remove b l
  | c :: cs, h => by
    unfold remove
    split
    · cases h with
      | head => exact absurd ‹a = b› ne
      | tail _ h => exact h
    · cases h with
      | head => exact List.mem_cons_self
      | tail _ h => exact List.mem_cons_of_mem _ (mem_remove ne h)

private theorem length_remove {β : Type} [DecidableEq β] {b : β} :
    ∀ {l : List β}, b ∈ l → (remove b l).length + 1 = l.length
  | c :: cs, h => by
    unfold remove
    split
    · rfl
    · cases h with
      | head => exact absurd rfl ‹¬b = b›
      | tail _ h => exact congrArg (· + 1) (length_remove h)

/-- Pigeonhole: more distinct inputs than listed outputs. -/
theorem collision_of_length_lt {α β : Type} [DecidableEq β] (f : α → β) :
    ∀ (xs : List α) (ys : List β), xs.Nodup → (∀ x ∈ xs, f x ∈ ys) →
      ys.length < xs.length → Collision f
  | [], _, _, _, lt => absurd lt (Nat.not_lt_zero _)
  | x :: rest, ys, nd, mem, lt =>
    have ⟨fresh, nd'⟩ := List.nodup_cons.1 nd
    if h : ∃ y ∈ rest, f y = f x then
      have ⟨y, hy, e⟩ := h
      ⟨(x, y), show x ≠ y from fun xy => fresh (xy ▸ hy), e.symm⟩
    else
      have len := length_remove (mem x List.mem_cons_self)
      collision_of_length_lt f rest (remove (f x) ys) nd'
        (fun y hy => mem_remove (fun e => h ⟨y, hy, e⟩) (mem y (List.mem_cons_of_mem _ hy)))
        (by simp only [List.length_cons] at lt; omega)

/-- A map from two tagged copies of a finite nonempty `D` back into `D`. -/
theorem collision_of_enum {D E : Type} [DecidableEq D] (g : D × E → D) (all : List D)
    (nd : all.Nodup) (mem : ∀ x, x ∈ all) (x₀ : D) {e₀ e₁ : E} (ne : e₀ ≠ e₁) :
    Collision g := by
  have row (e : E) : (all.map (·, e)).Nodup :=
    List.pairwise_map.2 (nd.imp fun h p => h (Prod.mk.inj p).1)
  refine collision_of_length_lt g (all.map (·, e₀) ++ all.map (·, e₁)) all
    (List.nodup_append.2 ⟨row e₀, row e₁, ?_⟩) (fun p _ => mem (g p)) ?_
  · intro a ha b hb ab
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 ha
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 hb
    exact ne (Prod.mk.inj ab).2
  · have := List.length_pos_of_mem (mem x₀)
    rw [List.length_append, List.length_map, List.length_map]
    omega

private def bitvecs (n : Nat) : List (BitVec n) := (List.finRange (2^n)).map BitVec.ofFin

private theorem bitvecs_nodup (n : Nat) : (bitvecs n).Nodup :=
  List.pairwise_map.2 ((List.nodup_finRange _).imp fun h e => h (BitVec.ofFin.inj e))

private theorem mem_bitvecs {n : Nat} (x : BitVec n) : x ∈ bitvecs n :=
  List.mem_map.2 ⟨x.toFin, List.mem_finRange _, rfl⟩

/-- Every count commitment on `n`-bit digests, including 256-bit ones, has a
collision. -/
theorem bound_collision {n : Nat} (B : BitVec n → BitVec 64 → BitVec n) :
    Collision (Function.uncurry B) :=
  collision_of_enum _ _ (bitvecs_nodup n) mem_bitvecs 0 (e₀ := 0#64) (e₁ := 1#64) (by decide)

/-- Every compression of two nonempty bit vectors into one has a collision. -/
theorem node_collision {n : Nat} (H : BitVec (n+1) → BitVec (n+1) → BitVec (n+1)) :
    Collision (Function.uncurry H) :=
  collision_of_enum _ _ (bitvecs_nodup _) mem_bitvecs 0 (e₀ := 0#(n+1)) (e₁ := 1#(n+1))
    fun e => by
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.zero_mod,
        Nat.mod_eq_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero n))] at this
      exact Nat.noConfusion this

end GkrKeccak
