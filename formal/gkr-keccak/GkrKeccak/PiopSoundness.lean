import GkrKeccak.Char2Field
import GkrKeccak.Layout

/-!
Finite counting interface for the wrapper reduction in BeepVmlessSoundness.
Each challenge can have a different history and a different splitting of
the same sample space. The reduction to root events is a hypothesis.
-/
namespace GkrKeccak.Piop
open ZK ZK.BinarySpace ZK.Char2Field

variable {E Ω : Type} [Char2Field E]

/-- Coefficients in increasing order, including any leading zeroes. -/
def eval (x : E) : List E → E
  | [] => 0
  | a :: p => a + x * eval x p

-- Synthetic division by X + a. The constant remainder is eval a p.
private def quotient (a : E) : List E → List E
  | [] => []
  | _ :: p => if p.isEmpty then [] else eval a p :: quotient a p

private theorem divide (a x : E) (p : List E) :
    eval x p = eval a p + (x+a) * eval x (quotient a p) := by
  induction p with
  | nil => simp [quotient, eval]
  | cons c p ih =>
    cases p with
    | nil => simp [quotient, eval]
    | cons b t =>
      change c + x * eval x (b::t) = c + a * eval a (b::t) +
        (x+a) * (eval a (b::t) + x * eval x (quotient a (b::t)))
      rw [ih, mul_add, mul_add (x+a), add_mul x a (eval a _)]
      generalize eval a (b :: t) = y
      generalize eval x (quotient a (b :: t)) = z
      calc
        _ = c + (x*y + x*((x+a)*z)) + a*y + a*y := by rw [add_cancel]
        _ = _ := by ac_rfl

private theorem quotient_zero (a : E) (p : List E) (root : eval a p = 0)
    (hz : ∀ b ∈ quotient a p, b = 0) : ∀ b ∈ p, b = 0 := by
  induction p with
  | nil => simp
  | cons c p ih =>
    cases p with
    | nil => simpa [eval] using root
    | cons b t =>
      rw [quotient, ite_eq_right (by simp)] at hz
      have h := hz _ List.mem_cons_self
      rw [eval, h, mul_zero, add_zero] at root
      exact List.forall_mem_cons.mpr ⟨root, ih h (List.forall_mem_cons.mp hz).2⟩

private theorem quotient_length (a : E) (p : List E) :
    (quotient a p).length = p.length - 1 := by
  induction p with
  | nil => rfl
  | cons c t ih =>
    cases t with
    | nil => rfl
    | cons b t => rw [quotient, ite_eq_right (by simp), List.length_cons, ih]; simp

/-- A nonzero coefficient list vanishes at fewer distinct points than it has coefficients. This
form needs no decidable equality. -/
theorem distinct_roots (xs p : List E) (nd : xs.Nodup)
    (nz : ¬ ∀ c ∈ p, c = 0) (roots : ∀ x ∈ xs, eval x p = 0) :
    xs.length < p.length := by
  induction xs generalizing p with
  | nil =>
    cases p with
    | nil => exact (nz (by simp)).elim
    | cons => exact Nat.zero_lt_succ _
  | cons a xs ih =>
    obtain ⟨notMem, tail⟩ := List.nodup_cons.mp nd
    have h := roots a List.mem_cons_self
    have smaller := ih (quotient a p) tail (fun z => nz (quotient_zero a p h z)) (by
      intro x hx
      have ne : x+a ≠ 0 := by
        intro e
        have ax : a = x := add_left_cancel (e.trans (add_self x).symm)
        exact notMem (ax.symm ▸ hx)
      have e := roots x (List.mem_cons_of_mem _ hx)
      rw [divide a x, h, zero_add] at e
      have t := congrArg ((x+a)⁻¹ * ·) e
      rwa [← mul_assoc, mul_comm _ (x+a), mul_inv_cancel _ ne, one_mul, mul_zero] at t)
    rw [quotient_length] at smaller
    exact Nat.lt_sub_iff_add_lt.mp smaller

variable [DecidableEq E]

theorem polynomial_root_count (field p : List E) (nd : field.Nodup)
    (nz : ¬ ∀ c ∈ p, c = 0) :
    field.countP (fun x => decide (eval x p = 0)) ≤ p.length - 1 := by
  rw [List.countP_eq_length_filter]
  exact Nat.le_sub_one_of_lt (distinct_roots _ p (List.filter_sublist.nodup nd) nz
    fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)

structure Space (A : Type) where
  points : List A
  unique : points.Nodup
  complete : Complete points

/-- The enumeration certificate says exactly that each history is paired
once with every possible fresh draw, in arbitrary order. -/
structure RootEvent (space : Space Ω) (field : Space E) where
  degree : Nat
  History : Type
  histories : Space History
  split : Bijection Ω (History × E)
  uniform : (space.points.map split.toFun).Perm
    (histories.points.flatMap fun h => field.points.map (Prod.mk h))
  coeff : History → List E
  size : ∀ h, (coeff h).length ≤ degree + 1
  nonzero : ∀ h, ¬ ∀ c ∈ coeff h, c = 0

variable {space : Space Ω} {field : Space E}

def RootEvent.bad (e : RootEvent space field) (x : Ω) : Bool :=
  let (h, r) := e.split.toFun x
  decide (eval r (e.coeff h) = 0)

theorem root_event_bound (e : RootEvent space field) :
    space.points.countP e.bad * field.points.length ≤ e.degree * space.points.length := by
  let test := fun t : e.History × E => decide (eval t.2 (e.coeff t.1) = 0)
  have bound (hs : List e.History) :
      let pairs := hs.flatMap fun h => field.points.map (Prod.mk h)
      pairs.countP test * field.points.length ≤ e.degree * pairs.length := by
    induction hs with
    | nil => simp
    | cons h hs ih =>
      have b := polynomial_root_count field.points _ field.unique (e.nonzero h)
      have le := Nat.le_trans b (Nat.sub_le_iff_le_add.mpr (e.size h))
      simp only [List.flatMap_cons, List.countP_append, List.countP_map, Nat.add_mul,
        List.length_append, List.length_map, Nat.mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ le) ih
  have b := bound e.histories.points
  dsimp only at b
  rw [← e.uniform.length_eq, ← e.uniform.countP_eq test, List.countP_map, List.length_map] at b
  exact b

/-- A union has at most the sum of the counts. -/
theorem count_or (p q : Ω → Bool) (xs : List Ω) :
    xs.countP (fun x => p x || q x) ≤ xs.countP p + xs.countP q := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.countP_cons]
    rw [Nat.add_add_add_comm (xs.countP p)]
    apply Nat.add_le_add ih
    cases p x <;> cases q x <;> decide

theorem roots_union_bound (events : List (RootEvent space field)) :
    space.points.countP (fun x => events.any (fun e => e.bad x)) * field.points.length ≤
      (events.map RootEvent.degree).sum * space.points.length := by
  induction events with
  | nil =>
    have empty (xs : List Ω) : xs.countP (fun _ => false) = 0 := by
      induction xs with
      | nil => rfl
      | cons x xs ih => rw [List.countP_cons, ih]; rfl
    change space.points.countP (fun _ => false) * _ ≤ 0 * _
    rw [empty, Nat.zero_mul, Nat.zero_mul]; exact Nat.le_refl _
  | cons e es ih =>
    simp only [List.any_cons, List.map_cons, List.sum_cons, Nat.add_mul]
    refine Nat.le_trans (Nat.mul_le_mul_right _ (count_or e.bad (fun x => es.any
      (fun a => a.bad x)) space.points)) ?_
    rw [Nat.add_mul]
    exact Nat.add_le_add (root_event_bound e) ih

/-! Spaces built from smaller ones, and root events with one or two fresh draws. A bijection
onto a product space gives the enumeration certificate of `RootEvent` for free. -/

section Build
variable {A B H R : Type}

private theorem nodup_map_of_inv {f : A → B} {g : B → A} (inv : ∀ x, g (f x) = x)
    {xs : List A} (nd : xs.Nodup) : (xs.map f).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp (fun {a b} ne e => ne (by
    simpa only [inv] using congrArg g e)) nd)

private theorem nodup_pairs {xs : List A} {ys : List B} (nx : xs.Nodup) (ny : ys.Nodup) :
    (xs.flatMap fun x => ys.map (Prod.mk x)).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨notMem, tail⟩ := List.nodup_cons.mp nx
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨nodup_map_of_inv (g := Prod.snd) (fun _ => rfl) ny, ih tail, ?_⟩
    intro a ha c hc e
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨x', hx', hc'⟩ := List.mem_flatMap.mp hc
    obtain ⟨y', -, rfl⟩ := List.mem_map.mp hc'
    have same : x = x' := congrArg Prod.fst e
    exact notMem (same ▸ hx')

private theorem length_pairs (xs : List A) (ys : List B) :
    (xs.flatMap fun x => ys.map (Prod.mk x)).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
      Nat.add_mul, Nat.one_mul, Nat.add_comm]

namespace Space

/-- The image of a space under a bijection. -/
def map (f : Bijection A B) (s : Space A) : Space B where
  points := s.points.map f.toFun
  unique := nodup_map_of_inv f.left_inv s.unique
  complete y := List.mem_map.mpr ⟨f.invFun y, s.complete _, f.right_inv y⟩

/-- All pairs, with the first coordinate outermost. -/
def prod (a : Space A) (b : Space B) : Space (A × B) where
  points := a.points.flatMap fun x => b.points.map (Prod.mk x)
  unique := nodup_pairs a.unique b.unique
  complete y := List.mem_flatMap.mpr ⟨y.1, a.complete _, List.mem_map.mpr ⟨y.2, b.complete _, rfl⟩⟩

/-- The space with one point. -/
def unit : Space Unit where
  points := [()]
  unique := List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  complete _ := List.mem_singleton.mpr rfl

/-- A head and a tail make a vector. -/
def consBijection (n : Nat) : Bijection (A × (Fin n → A)) (Fin (n+1) → A) where
  toFun y := Fin.cases y.1 y.2
  invFun v := (v 0, fun i => v i.succ)
  left_inv _ := rfl
  right_inv v := funext fun i => by cases i using Fin.cases <;> rfl

/-- All vectors of length `n`. -/
def pi (a : Space A) : (n : Nat) → Space (Fin n → A)
  | 0 => ⟨[Fin.elim0], List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
      fun _ => List.mem_singleton.mpr (funext fun i => i.elim0)⟩
  | n+1 => map (consBijection n) (prod a (pi a n))

theorem length_prod (a : Space A) (b : Space B) :
    (prod a b).points.length = a.points.length * b.points.length :=
  length_pairs a.points b.points

theorem length_pi (a : Space A) (n : Nat) : (pi a n).points.length = a.points.length ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (List.map _ (prod a (pi a n)).points).length = _
    rw [List.length_map, length_prod, ih, Nat.pow_succ, Nat.mul_comm]

/-- Counting over a space is counting over the image of any bijection. -/
theorem countP_bijection (s : Space A) (t : Space B) (f : Bijection A B) (p : A → Bool) :
    s.points.countP p = t.points.countP (fun y => p (f.invFun y)) := by
  have perm := perm_unique (map f s).unique t.unique fun y =>
    ⟨fun _ => t.complete y, fun _ => (map f s).complete y⟩
  rw [← perm.countP_eq, show (map f s).points = s.points.map f.toFun from rfl, List.countP_map]
  exact List.countP_congr fun x _ => by simp only [Function.comp, f.left_inv]

/-- An event of the first coordinate alone. -/
theorem countP_fst (a : Space A) (b : Space B) (p : A → Bool) :
    (prod a b).points.countP (fun y => p y.1) = a.points.countP p * b.points.length := by
  have constant (c : Bool) (ys : List B) :
      ys.countP (fun _ => c) = if c = true then ys.length else 0 := by
    induction ys with
    | nil => cases c <;> rfl
    | cons y ys ih => cases c <;> (rw [List.countP_cons, ih]; rfl)
  show (a.points.flatMap _).countP _ = _
  induction a.points with
  | nil => exact (Nat.zero_mul _).symm
  | cons x xs ih =>
    rw [List.flatMap_cons, List.countP_append, ih, List.countP_map, List.countP_cons,
      show ((fun y => p y.1) ∘ Prod.mk x) = fun _ => p x from rfl, constant]
    cases p x
    · show 0 + xs.countP p * b.points.length = (xs.countP p + 0) * b.points.length
      rw [Nat.zero_add, Nat.add_zero]
    · show b.points.length + xs.countP p * b.points.length = (xs.countP p + 1) * b.points.length
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

end Space

/-- A root event from any bijection onto histories and a fresh draw. -/
def RootEvent.ofSplit (space : Space Ω) (field : Space E) (histories : Space H)
    (split : Bijection Ω (H × E)) (degree : Nat) (coeff : H → List E)
    (size : ∀ h, (coeff h).length ≤ degree + 1) (nonzero : ∀ h, ¬ ∀ c ∈ coeff h, c = 0) :
    RootEvent space field where
  degree := degree
  History := H
  histories := histories
  split := split
  uniform := perm_unique (Space.map split space).unique (Space.prod histories field).unique
    fun y => ⟨fun _ => (Space.prod histories field).complete y,
      fun _ => (Space.map split space).complete y⟩
  coeff := coeff
  size := size
  nonzero := nonzero

/-- The same event on a larger space, with the other coordinate in the history. -/
def RootEvent.lift (rest : Space R) (e : RootEvent space field) :
    RootEvent (Space.prod space rest) field :=
  RootEvent.ofSplit _ _ (Space.prod e.histories rest)
    ⟨fun y => (((e.split.toFun y.1).1, y.2), (e.split.toFun y.1).2),
      fun z => (e.split.invFun (z.1.1, z.2), z.1.2),
      fun y => by
        show (e.split.invFun (e.split.toFun y.1), y.2) = y
        rw [e.split.left_inv],
      fun z => by simp only [e.split.right_inv]⟩
    e.degree (fun h => e.coeff h.1) (fun h => e.size h.1) (fun h => e.nonzero h.1)

theorem RootEvent.lift_bad (rest : Space R) (e : RootEvent space field) (y : Ω × R) :
    (e.lift rest).bad y = e.bad y.1 := rfl

/-- Two fresh draws after a history. The first list has degree at most one in the first draw and is
never zero. The second has degree at most one in the second draw and is nonzero wherever the first
does not vanish. -/
structure TwoStage (space : Space Ω) (field : Space E) where
  History : Type
  histories : Space History
  split : Bijection Ω (History × (E × E))
  first : History → List E
  second : History → E → List E
  first_size : ∀ h, (first h).length ≤ 2
  first_nonzero : ∀ h, ¬ ∀ c ∈ first h, c = 0
  second_size : ∀ h a, (second h a).length ≤ 2
  second_nonzero : ∀ h a, eval a (first h) ≠ 0 → ¬ ∀ c ∈ second h a, c = 0

namespace TwoStage
variable (t : TwoStage space field)

/-- Every bad point is a root of the first list or of the second. -/
def Covers (bad : Ω → Bool) : Prop :=
  ∀ h a b, bad (t.split.invFun (h, a, b)) = true →
    eval a (t.first h) = 0 ∨ eval b (t.second h a) = 0

private theorem count_blocks {X Y : Type} (xs : List X) (f : X → List Y) (p : Y → Bool) (k : Nat)
    (bound : ∀ x ∈ xs, (f x).countP p ≤ k) : (xs.flatMap f).countP p ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.countP_append, List.length_cons, Nat.add_mul, Nat.one_mul,
      Nat.add_comm _ k]
    exact Nat.add_le_add (bound x List.mem_cons_self)
      (ih fun y hy => bound y (List.mem_cons_of_mem _ hy))

private theorem count_rows {X Y : Type} (xs : List X) (f : X → List Y) (p : Y → Bool)
    (q : X → Bool) (n : Nat) (hq : ∀ x ∈ xs, q x = true → (f x).countP p ≤ n)
    (hn : ∀ x ∈ xs, q x = false → (f x).countP p ≤ 1) :
    (xs.flatMap f).countP p ≤ xs.countP q * n + (xs.length - xs.countP q) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have le := List.countP_le_length (p := q) (l := xs)
    have rest := ih (fun y hy => hq y (List.mem_cons_of_mem _ hy))
      (fun y hy => hn y (List.mem_cons_of_mem _ hy))
    rw [List.flatMap_cons, List.countP_append, List.countP_cons, List.length_cons]
    cases hx : q x
    · have := hn x List.mem_cons_self hx
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      omega
    · have := hq x List.mem_cons_self hx
      simp only [↓reduceIte, Nat.add_mul, Nat.one_mul]
      omega

/-- At most `2 |E| - 1` of the `|E|^2` pairs of draws are bad after each history. -/
theorem count_le (bad : Ω → Bool) (cover : t.Covers bad) :
    space.points.countP bad ≤ t.histories.points.length * (2 * field.points.length - 1) := by
  rw [Space.countP_bijection space (Space.prod t.histories (Space.prod field field)) t.split]
  apply count_blocks
  intro h _
  rw [List.countP_map]
  let zero := fun a => decide (eval a (t.first h) = 0)
  have roots := polynomial_root_count field.points _ field.unique (t.first_nonzero h)
  have z : field.points.countP zero ≤ 1 := Nat.le_trans roots (by have := t.first_size h; omega)
  have total := count_rows field.points (fun a => field.points.map (Prod.mk a))
    ((fun y => bad (t.split.invFun y)) ∘ Prod.mk h) zero field.points.length
    (fun a _ _ => Nat.le_trans (List.countP_le_length) (by simp))
    (fun a _ ne => by
      rw [List.countP_map]
      have nz : eval a (t.first h) ≠ 0 := fun e => by simp [zero, e] at ne
      refine Nat.le_trans (List.countP_mono_left (q := fun b => decide (eval b (t.second h a) = 0))
        fun b _ hb => ?_) ?_
      · exact decide_eq_true ((cover h a b hb).resolve_left nz)
      · exact Nat.le_trans (polynomial_root_count field.points _ field.unique
          (t.second_nonzero h a nz)) (by have := t.second_size h a; omega))
  refine Nat.le_trans total ?_
  have le := List.countP_le_length (p := zero) (l := field.points)
  generalize field.points.countP zero = c at z le
  generalize field.points.length = n at le
  rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> omega

/-- The reassociation that keeps the second draw in the history. -/
private def keepSecond : Bijection (H × (E × E)) ((H × E) × E) :=
  ⟨fun y => ((y.1, y.2.2), y.2.1), fun y => (y.1.1, (y.2, y.1.2)), fun _ => rfl, fun _ => rfl⟩

/-- The reassociation that keeps the first draw in the history. -/
private def keepFirst : Bijection (H × (E × E)) ((H × E) × E) :=
  ⟨fun y => ((y.1, y.2.1), y.2.2), fun y => (y.1.1, (y.1.2, y.2)), fun _ => rfl, fun _ => rfl⟩

/-- The test of the first draw, with the second draw in the history. -/
def firstEvent : RootEvent space field :=
  RootEvent.ofSplit _ _ (Space.prod t.histories field) (t.split.trans keepSecond) 1
    (fun h => t.first h.1) (fun h => t.first_size h.1) (fun h => t.first_nonzero h.1)

/-- The test of the second draw, with the first draw in the history. Where the first list
vanishes, the first event already holds, and this list is the constant one. -/
def secondEvent : RootEvent space field :=
  RootEvent.ofSplit _ _ (Space.prod t.histories field) (t.split.trans keepFirst) 1
    (fun h => if eval h.2 (t.first h.1) = 0 then [1] else t.second h.1 h.2)
    (fun h => by
      split
      · exact Nat.le_succ _
      · exact t.second_size h.1 h.2)
    (fun h => by
      split
      · exact fun all => zero_ne_one (all 1 List.mem_cons_self).symm
      · next e => exact t.second_nonzero h.1 h.2 e)

def events : List (RootEvent space field) := [t.firstEvent, t.secondEvent]

theorem events_degree : t.events.map RootEvent.degree = [1, 1] := rfl

theorem events_cover (bad : Ω → Bool) (cover : t.Covers bad) (x : Ω) (hx : bad x = true) :
    t.events.any (fun e => e.bad x) = true := by
  let y := t.split.toFun x
  have back : t.split.invFun (y.1, y.2.1, y.2.2) = x := t.split.left_inv x
  have c := cover y.1 y.2.1 y.2.2 (back ▸ hx)
  have first : t.firstEvent.bad x = decide (eval y.2.1 (t.first y.1) = 0) := rfl
  have second : t.secondEvent.bad x = decide (eval y.2.2
      (if eval y.2.1 (t.first y.1) = 0 then [1] else t.second y.1 y.2.1) = 0) := rfl
  simp only [events, List.any_cons, List.any_nil, Bool.or_false, first, second]
  by_cases e : eval y.2.1 (t.first y.1) = 0
  · simp [e]
  · simp [e, c.resolve_left e]

/-- The same bound through `roots_union_bound`: two roots in units of `1/|E|`. -/
theorem union_bound (bad : Ω → Bool) (cover : t.Covers bad) :
    space.points.countP bad * field.points.length ≤ 2 * space.points.length := by
  refine Nat.le_trans (Nat.mul_le_mul_right _ (List.countP_mono_left fun x _ hx =>
    t.events_cover bad cover x hx)) ?_
  exact roots_union_bound t.events

end TwoStage
end Build

/-! Algebraic charges in units of 1/|E|, in soundcalc order. -/

def extSize : Nat := 2^192

private def charges (n digest wiring constraints lanes words committed : Nat) : List Nat :=
  [digest, 24*3*(n+3), 2*6, 24*4, 5,  -- digest, chi, linear, column powers, input lane
   wiring, constraints, 3*n, lanes, 2, 2*words, -- wiring, claims, witness
   8, 3*8, 31-1, 2, 1, 2*(committed-2)] -- products, masks, ring switch, combined

def depth32_piop_degree (depth : Nat) :=
  let n := max 2 ((depth+1).log2 + 1) + 6
  (charges n (n+2) n 72 29 12 16).sum

private def circuitCharges (b extra : Nat) :=
  let n := b + 6
  let w := b + if b < 8 then 6 else 5
  let committed := w + if w < 15 then 4 else 3
  let powers := (32+32+64+extra+3) * 2^b - 1
  charges n (n+5) 6 powers 31 w committed ++ [1] -- output batching

def blueprint_piop_degree (log_batch : Nat) := (circuitCharges log_batch 0).sum

/-- Reassign the two additive roots in gamma and eta from paired_opening
to the algebraic charge. The line exception 2^depth stays in WHIR.
The degrees of the address and incidence sumchecks are those of the entry layout. -/
def indexed_piop_degree (log_batch index_n : Nat) :=
  let (addr, inc) := Layout.degrees (Layout.layout log_batch)
  (circuitCharges log_batch 12 ++
    [1, log_batch, 79-1, 1, -- public pin scale, zero slot, endpoints, literal
     inc * index_n, 23-1, addr * index_n, -- incidence, factors, address
     2, 2 * index_n, 2]).sum -- index ring switch, ring sumcheck, pairing

private theorem depthCheck : ∀ d : Fin 33, depth32_piop_degree d.val * 2^170 ≤ extSize := by
  decide +kernel

theorem depth32_piop_below_2_neg_170 (d : Nat) (hi : d ≤ 32) :
    depth32_piop_degree d * 2^170 ≤ 2^192 :=
  depthCheck ⟨d, Nat.lt_succ_of_le hi⟩

private theorem blueprintCheck : ∀ b : Fin 11,
    blueprint_piop_degree (b.val+6) * 2^150 ≤ extSize := by decide +kernel

private theorem indexedCheck : ∀ b i : Fin 11,
    indexed_piop_degree (b.val+6) (i.val+16) * 2^150 ≤ extSize := by decide +kernel

private def offset (n start : Nat) (hi : n ≤ start + 10) : Fin 11 :=
  ⟨n-start, Nat.lt_succ_of_le (Nat.sub_le_iff_le_add.mpr (by rw [Nat.add_comm]; exact hi))⟩

theorem blueprint_piop_below_2_neg_150 (b : Nat) (lo : 6 ≤ b) (hi : b ≤ 16) :
    blueprint_piop_degree b * 2^150 ≤ 2^192 := by
  simpa only [extSize, offset, Nat.sub_add_cancel lo] using blueprintCheck (offset b 6 hi)

theorem indexed_piop_below_2_neg_150 (b i : Nat) (lo : 6 ≤ b) (hi : b ≤ 16)
    (il : 16 ≤ i) (ih : i ≤ 26) : indexed_piop_degree b i * 2^150 ≤ 2^192 := by
  simpa only [extSize, offset, Nat.sub_add_cancel lo, Nat.sub_add_cancel il] using
    indexedCheck (offset b 6 hi) (offset i 16 ih)

/-- All error numerators use a common positive denominator. This is the
integer version of the additive wrapper interface. -/
theorem composed_gkr_keccak_l1_bound (failure wrapper piop opening degree den : Nat)
    (_positive : 0 < den)
    (reduction : failure ≤ wrapper + piop + opening)
    (roots : piop * extSize ≤ degree * den)
    (budget : ((wrapper + opening) * extSize + degree * den) * 2^129 ≤ den * extSize) :
    failure * 2^129 ≤ den := by
  have h := Nat.mul_le_mul_right extSize reduction
  rw [Nat.add_right_comm wrapper, Nat.add_mul] at h
  have bound := Nat.le_trans h (Nat.add_le_add_left roots _)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < extSize from by decide)
  rw [Nat.mul_right_comm]
  exact Nat.le_trans (Nat.mul_le_mul_right _ bound) budget

/-- Upward round each external fraction independently in units of 2^-192.
The Python test recomputes both ceilings from the pinned exact fractions. -/
structure Budget where
  wrapper : Nat
  opening : Nat
  degree : Nat

def pinned : List Budget :=
  [⟨8537045653210334666, 160906681133843230, depth32_piop_degree 32⟩,
   ⟨8537045653711787363, 134973093715450487, depth32_piop_degree 32⟩,
   ⟨8537045655118538040, 192946640065457414, indexed_piop_degree 12 18⟩,
   ⟨8537045655999175071, 115610901775139461, indexed_piop_degree 12 18⟩]

theorem pinned_l1_bound (p : Budget) (hp : p ∈ pinned) (failure den : Nat)
    (positive : 0 < den)
    (reduction : failure * extSize ≤ (p.wrapper + p.degree + p.opening) * den) :
    failure * 2^129 ≤ den := by
  have cap : (p.wrapper + p.degree + p.opening) * 2^129 ≤ extSize := by
    simp only [pinned, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> decide +kernel
  have pos : 0 < extSize := by decide
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_right_comm]
  rw [Nat.add_mul, Nat.add_mul] at reduction
  apply composed_gkr_keccak_l1_bound _ _ _ _ p.degree (den*extSize)
    (Nat.mul_pos positive pos) reduction
  · exact Nat.le_of_eq (Nat.mul_assoc ..)
  · rw [← Nat.add_mul, ← Nat.mul_assoc p.degree, ← Nat.add_mul, ← Nat.add_mul,
      Nat.add_right_comm p.wrapper, Nat.mul_right_comm _ extSize, Nat.mul_right_comm _ den]
    exact Nat.mul_le_mul_right _ (by rw [Nat.mul_comm den]; exact Nat.mul_le_mul_right _ cap)

/-- Instantiate the pinned interface on actual event counts. The wrapper
and opening estimates and the reduction from verifier failure are external. -/
theorem root_events_l1_bound (p : Budget) (hp : p ∈ pinned)
    (events : List (RootEvent space field)) (card : field.points.length = extSize)
    (positive : 0 < space.points.length)
    (charge : (events.map RootEvent.degree).sum ≤ p.degree)
    (failure wrapper opening : Nat)
    (reduction : failure ≤ wrapper + space.points.countP
      (fun x => events.any (fun e => e.bad x)) + opening)
    (hw : wrapper * extSize ≤ p.wrapper * space.points.length)
    (ho : opening * extSize ≤ p.opening * space.points.length) :
    failure * 2^129 ≤ space.points.length := by
  have union := roots_union_bound events
  rw [card] at union
  have roots := Nat.le_trans union (Nat.mul_le_mul_right space.points.length charge)
  apply pinned_l1_bound p hp failure _ positive
  apply Nat.le_trans (Nat.mul_le_mul_right extSize reduction)
  simp only [Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add hw roots) ho

-- Shared with pytest. Lean checks the complete grid by kernel reduction.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem degree_grid :
    (List.range 33).map depth32_piop_degree =
      [1167, 1167, 1167, 1244, 1244, 1244, 1244, 1321, 1321, 1321, 1321, 1321, 1321, 1321, 1321, 1398, 1398, 1398, 1398, 1398, 1398, 1398, 1398, 1398, 1398, 1398, 1398, 1398, 1398, 1398, 1398, 1475, 1475] ∧
    (List.range 11).map (fun b => blueprint_piop_degree (b+6)) =
      [9786, 18250, 35094, 68710, 135860, 270084, 538452, 1075108, 2148340, 4294724, 8587412] ∧
    (List.range 11).map (fun b => (List.range 11).map (fun i => indexed_piop_degree (b+6) (i+16))) =
      [[11002, 11023, 11044, 11065, 11086, 11107, 11128, 11149, 11170, 11191, 11212],
       [20235, 20256, 20277, 20298, 20319, 20340, 20361, 20382, 20403, 20424, 20445],
       [38616, 38637, 38658, 38679, 38700, 38721, 38742, 38763, 38784, 38805, 38826],
       [75305, 75326, 75347, 75368, 75389, 75410, 75431, 75452, 75473, 75494, 75515],
       [148600, 148621, 148642, 148663, 148684, 148705, 148726, 148747, 148768, 148789, 148810],
       [295113, 295134, 295155, 295176, 295197, 295218, 295239, 295260, 295281, 295302, 295323],
       [588058, 588079, 588100, 588121, 588142, 588163, 588184, 588205, 588226, 588247, 588268],
       [1173899, 1173922, 1173945, 1173968, 1173991, 1174014, 1174037, 1174060, 1174083, 1174106, 1174129],
       [2345436, 2345459, 2345482, 2345505, 2345528, 2345551, 2345574, 2345597, 2345620, 2345643, 2345666],
       [4688429, 4688452, 4688475, 4688498, 4688521, 4688544, 4688567, 4688590, 4688613, 4688636, 4688659],
       [9374334, 9374357, 9374380, 9374403, 9374426, 9374449, 9374472, 9374495, 9374518, 9374541, 9374564]] := by
  decide +kernel

end GkrKeccak.Piop
