import Std

namespace GkrKeccak.ZK

/-- The additive fragment also applies to vectors of mask coefficients. -/
class BinarySpace (V : Type) extends Zero V, Add V where
  zero_add (a : V) : 0 + a = a
  add_comm (a b : V) : a + b = b + a
  add_assoc (a b c : V) : (a + b) + c = a + (b + c)
  add_self (a : V) : a + a = 0

class Char2Field (F : Type) extends BinarySpace F, One F, Mul F, Inv F, Neg F, Sub F where
  zero_ne_one : (0 : F) ≠ 1
  mul_comm (a b : F) : a * b = b * a
  mul_assoc (a b c : F) : (a * b) * c = a * (b * c)
  one_mul (a : F) : 1 * a = a
  mul_add (a b c : F) : a * (b + c) = a * b + a * c
  inv_zero : (0 : F)⁻¹ = 0
  mul_inv_cancel (a : F) : a ≠ 0 → a * a⁻¹ = 1
  add_neg (a : F) : a + -a = 0
  sub_def (a b : F) : a - b = a + -b

open BinarySpace Char2Field

attribute [simp] zero_add add_self one_mul

section
variable {V : Type} [BinarySpace V]

scoped instance : Std.Associative (α := V) (· + ·) := ⟨add_assoc⟩
scoped instance : Std.Commutative (α := V) (· + ·) := ⟨add_comm⟩

@[simp] theorem add_zero (a : V) : a + 0 = a := by rw [add_comm, zero_add]

@[simp] theorem add_cancel (a b : V) : a + b + b = a := by rw [add_assoc, add_self, add_zero]

theorem add_left_cancel {x a b : V} (h : x + a = x + b) : a = b := by
  rw [add_comm x a, add_comm x b] at h
  exact (add_cancel a x).symm.trans ((congrArg (· + x) h).trans (add_cancel b x))

theorem translate_eq (a b p : V) : b + (p + (a + b)) = a + p := by
  calc
    _ = a + p + b + b := by ac_rfl
    _ = _ := add_cancel ..

scoped instance functionSpace {I : Type} : BinarySpace (I → V) where
  zero := fun _ => 0
  add f g i := f i + g i
  zero_add f := funext fun i => zero_add (f i)
  add_comm f g := funext fun i => add_comm (f i) (g i)
  add_assoc f g h := funext fun i => add_assoc (f i) (g i) (h i)
  add_self f := funext fun i => add_self (f i)

scoped instance pairSpace {U : Type} [BinarySpace U] : BinarySpace (U × V) where
  zero := (0,0)
  add x y := (x.1 + y.1, x.2 + y.2)
  zero_add x := Prod.ext (zero_add x.1) (zero_add x.2)
  add_comm x y := Prod.ext (add_comm x.1 y.1) (add_comm x.2 y.2)
  add_assoc x y z := Prod.ext (add_assoc x.1 y.1 z.1) (add_assoc x.2 y.2 z.2)
  add_self x := Prod.ext (add_self x.1) (add_self x.2)

@[simp] theorem add_apply {I : Type} (f g : I → V) (i : I) : (f + g) i = f i + g i := rfl
@[simp] theorem zero_apply {I : Type} (i : I) : (0 : I → V) i = 0 := rfl
end

section
variable {F : Type} [Char2Field F]

scoped instance : Std.Associative (α := F) (· * ·) := ⟨mul_assoc⟩
scoped instance : Std.Commutative (α := F) (· * ·) := ⟨mul_comm⟩

@[simp] theorem neg_eq (x : F) : -x = x := add_left_cancel ((add_neg x).trans (add_self x).symm)
theorem sub_eq_add (x y : F) : x - y = x + y := by rw [sub_def, neg_eq]

@[simp] theorem mul_zero (x : F) : x * 0 = 0 := by
  have h := mul_add x 0 0
  rwa [zero_add, add_self] at h

@[simp] theorem zero_mul (x : F) : 0 * x = 0 := by rw [mul_comm, mul_zero]
@[simp] theorem mul_one (x : F) : x * 1 = x := by rw [mul_comm, one_mul]

theorem add_mul (x y z : F) : (x+y)*z = x*z + y*z := by
  rw [mul_comm, mul_add, mul_comm z x, mul_comm z y]

theorem scale_inv (r x : F) (hr : r ≠ 0) : r * (x * r⁻¹) = x := by
  rw [← mul_assoc, mul_comm r x, mul_assoc, mul_inv_cancel r hr, mul_one]
end

/-- Coordinates in a fixed basis for a cubic extension. -/
class Ext3 (K E : Type) [Char2Field K] [Char2Field E] where
  smul : K → E → E
  limbs : E → Fin 3 → K
  fromLimbs : (Fin 3 → K) → E
  limbs_add (a b : E) : limbs (a+b) = limbs a + limbs b
  limbs_smul (k : K) (a : E) : limbs (smul k a) = fun i => k * limbs a i
  limbs_from (v : Fin 3 → K) : limbs (fromLimbs v) = v
  from_limbs (a : E) : fromLimbs (limbs a) = a

/-! Two small fields show that the classes above have instances, so no statement about them is
vacuous for lack of one. Neither is the field of the protocol, which has 2^192 elements and is built
in `ProtocolField`. Both are new types, so `Bool` gets no arithmetic. -/

/-- GF(2), with xor and and. -/
structure GF2 where
  bit : Bool
  deriving DecidableEq

scoped instance : Char2Field GF2 where
  zero := ⟨false⟩
  one := ⟨true⟩
  add a b := ⟨a.bit ^^ b.bit⟩
  mul a b := ⟨a.bit && b.bit⟩
  inv a := a
  neg a := a
  sub a b := ⟨a.bit ^^ b.bit⟩
  zero_add := by rintro ⟨_ | _⟩ <;> rfl
  add_comm := by rintro ⟨_ | _⟩ ⟨_ | _⟩ <;> rfl
  add_assoc := by rintro ⟨_ | _⟩ ⟨_ | _⟩ ⟨_ | _⟩ <;> rfl
  add_self := by rintro ⟨_ | _⟩ <;> rfl
  zero_ne_one := by decide
  mul_comm := by rintro ⟨_ | _⟩ ⟨_ | _⟩ <;> rfl
  mul_assoc := by rintro ⟨_ | _⟩ ⟨_ | _⟩ ⟨_ | _⟩ <;> rfl
  one_mul := by rintro ⟨_ | _⟩ <;> rfl
  mul_add := by rintro ⟨_ | _⟩ ⟨_ | _⟩ ⟨_ | _⟩ <;> rfl
  inv_zero := rfl
  mul_inv_cancel := by rintro ⟨_ | _⟩ h <;> first | rfl | exact (h rfl).elim
  add_neg := by rintro ⟨_ | _⟩ <;> rfl
  sub_def := by rintro ⟨_ | _⟩ ⟨_ | _⟩ <;> rfl

/-- GF(8) as GF(2)[x] / (x^3 + x + 1). The element is `c0 + c1 x + c2 x^2`. -/
structure GF8 where
  c0 : GF2
  c1 : GF2
  c2 : GF2
  deriving DecidableEq

namespace GF8

/-- The product of two polynomials, with `x^3 = x + 1` and `x^4 = x^2 + x`. -/
protected def mul (a b : GF8) : GF8 :=
  let x3 := a.c1 * b.c2 + a.c2 * b.c1
  let x4 := a.c2 * b.c2
  ⟨a.c0 * b.c0 + x3, a.c0 * b.c1 + a.c1 * b.c0 + x3 + x4,
    a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 + x4⟩

/-- `a^6`, because `a^7 = 1` for a nonzero `a`. -/
protected def inv (a : GF8) : GF8 :=
  let square := a.mul a
  square.mul (square.mul square)

-- Each law below is a check of all elements.
private theorem all {p : GF8 → Prop} (h : ∀ a b c : Bool, p ⟨⟨a⟩, ⟨b⟩, ⟨c⟩⟩) : ∀ a, p a
  | ⟨⟨a⟩, ⟨b⟩, ⟨c⟩⟩ => h a b c

end GF8

scoped instance : Char2Field GF8 where
  zero := ⟨0, 0, 0⟩
  one := ⟨1, 0, 0⟩
  add a b := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩
  mul := GF8.mul
  inv := GF8.inv
  neg a := a
  sub a b := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩
  zero_add := GF8.all (by decide +kernel)
  add_comm := GF8.all fun a b c => GF8.all (by revert a b c; decide +kernel)
  add_assoc := GF8.all fun a b c => GF8.all fun d e f => GF8.all (by
    revert a b c d e f; decide +kernel)
  add_self := GF8.all (by decide +kernel)
  zero_ne_one := by decide
  mul_comm := GF8.all fun a b c => GF8.all (by revert a b c; decide +kernel)
  mul_assoc := GF8.all fun a b c => GF8.all fun d e f => GF8.all (by
    revert a b c d e f; decide +kernel)
  one_mul := GF8.all (by decide +kernel)
  mul_add := GF8.all fun a b c => GF8.all fun d e f => GF8.all (by
    revert a b c d e f; decide +kernel)
  inv_zero := by decide
  mul_inv_cancel := GF8.all (by decide +kernel)
  add_neg := GF8.all (by decide +kernel)
  sub_def _ _ := rfl

scoped instance : Ext3 GF2 GF8 where
  smul k a := ⟨k * a.c0, k * a.c1, k * a.c2⟩
  limbs a := fun | 0 => a.c0 | 1 => a.c1 | 2 => a.c2
  fromLimbs v := ⟨v 0, v 1, v 2⟩
  limbs_add _ _ := funext fun | 0 | 1 | 2 => rfl
  limbs_smul _ _ := funext fun | 0 | 1 | 2 => rfl
  limbs_from _ := funext fun | 0 | 1 | 2 => rfl
  from_limbs _ := rfl

/-- `x` is a root of `x^3 + x + 1`, and a scalar acts as the element `k` of the subfield. So `GF8`
is an extension of `GF2` and not just a space of three limbs. -/
theorem GF8.extension : (⟨0, 1, 0⟩ * ⟨0, 1, 0⟩ * ⟨0, 1, 0⟩ : GF8) = ⟨0, 1, 0⟩ + 1 ∧
    ∀ (k : GF2) (a : GF8), Ext3.smul k a = ⟨k, 0, 0⟩ * a :=
  ⟨by decide, fun ⟨k⟩ => GF8.all (by revert k; decide +kernel)⟩

/-- Some pair of fields has all classes that Phase 2 assumes of `K` and `E`. -/
theorem char2_ext3_nonvacuous :
    ∃ (K E : Type) (_ : Char2Field K) (_ : Char2Field E), Nonempty (Ext3 K E) :=
  ⟨GF2, GF8, inferInstance, inferInstance, ⟨inferInstance⟩⟩

structure Bijection (A B : Type) where
  toFun : A → B
  invFun : B → A
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

namespace Bijection
variable {A B C : Type}

def symm (f : Bijection A B) : Bijection B A :=
  ⟨f.invFun, f.toFun, f.right_inv, f.left_inv⟩

def trans (f : Bijection A B) (g : Bijection B C) : Bijection A C :=
  ⟨g.toFun ∘ f.toFun, f.invFun ∘ g.invFun,
    fun x => by simp [g.left_inv, f.left_inv], fun y => by simp [g.right_inv, f.right_inv]⟩

def translate [BinarySpace A] (d : A) : Bijection A A :=
  ⟨(· + d), (· + d), fun x => add_cancel x d, fun x => add_cancel x d⟩

/-- The second permutation can depend on the original first draw. -/
def skew (f : Bijection A B) (g : A → Bijection C C) : Bijection (A × C) (B × C) where
  toFun x := (f.toFun x.1, (g x.1).toFun x.2)
  invFun y := (f.invFun y.1, (g (f.invFun y.1)).invFun y.2)
  left_inv x := by simp [f.left_inv, Bijection.left_inv]
  right_inv y := by simp [f.right_inv, Bijection.right_inv]
end Bijection

def Complete {M : Type} (domain : List M) := ∀ m, m ∈ domain

/-- Two duplicate-free lists with the same members are permutations of each other. The general
library lemma uses classical decidable equality, so this one splits at a supplied membership proof
instead. -/
theorem perm_unique {M : Type} {xs ys : List M} (nx : xs.Nodup) (ny : ys.Nodup)
    (mem : ∀ a, a ∈ xs ↔ a ∈ ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons a ys => exact False.elim (List.not_mem_nil ((mem a).mpr List.mem_cons_self))
  | cons a xs ih =>
    obtain ⟨left, right, rfl⟩ := List.mem_iff_append.mp ((mem a).mp List.mem_cons_self)
    have move : (left ++ a :: right).Perm (a :: (left ++ right)) := List.perm_middle
    have ⟨ax, nx'⟩ := List.nodup_cons.mp nx
    have ⟨ay, ny'⟩ := List.nodup_cons.mp (move.nodup ny)
    refine (List.Perm.cons a (ih nx' ny' ?_)).trans move.symm
    intro b
    have e := (mem b).trans move.mem_iff
    rw [List.mem_cons, List.mem_cons] at e
    constructor
    · intro h
      exact (e.mp (.inr h)).resolve_left (fun eq => ax (eq ▸ h))
    · intro h
      exact (e.mpr (.inr h)).resolve_left (fun eq => ay (eq ▸ h))

/-- Exact multiplicities for every observable event. No decidable equality on masks is needed. -/
theorem bijection_preserves_count {M T : Type} (domain : List M)
    (unique : domain.Nodup) (all : Complete domain)
    (v w : M → T) (f : Bijection M M) (matchView : ∀ m, v m = w (f.toFun m))
    (event : T → Bool) :
    domain.countP (event ∘ v) = domain.countP (event ∘ w) := by
  have nd : (domain.map f.toFun).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun {a b} ne e =>
      ne (by simpa only [f.left_inv] using congrArg f.invFun e)) unique
  have perm := perm_unique nd unique fun a =>
    ⟨fun _ => all a, fun _ => List.mem_map.mpr ⟨_, all _, f.right_inv a⟩⟩
  rw [← List.Perm.countP_eq (event ∘ w) perm, List.countP_map]
  exact List.countP_congr fun x _ => by simp [matchView]

theorem transcript_count_eq {M T : Type} [DecidableEq T] (domain : List M)
    (unique : domain.Nodup) (all : Complete domain)
    (v w : M → T) (f : Bijection M M) (matchView : ∀ m, v m = w (f.toFun m)) (t : T) :
    domain.countP (fun m => decide (v m = t)) =
    domain.countP (fun m => decide (w m = t)) :=
  bijection_preserves_count domain unique all v w f matchView (fun x => decide (x = t))

end GkrKeccak.ZK
