import Rvm.Digits
import Rvm.Layout

/-! Constraints batched by powers of one challenge, and sums of fractions.

`batch` is `Chips::batch` of `core/rvm/src/air.rs`. A batch of `n` values that
vanishes at `n` distinct points has only zero values. So for values that are not
all zero, fewer than `n` challenges make the batch vanish. The same count is
behind the two other facts here. Two distinct tuples of width `n` have the same batch
at fewer than `n` points. A sum of `n` fractions with distinct poles that vanishes at `n`
distinct points, none of them a pole, has only zero numerators. If poles are equal, their
numerators are first added, and then these sums are zero (`multiplicities_vanish`). -/
namespace Rvm

open Lean.Grind (Semiring)

theorem Ef.zero_add (x : Ef) : 0 + x = x := by
  rw [Semiring.add_comm, Semiring.add_zero]

theorem Ef.sub_self (x : Ef) : x - x = 0 := by grobner

theorem Ef.sub_eq_zero {x y : Ef} (h : x - y = 0) : x = y := by grobner

/-- `sum_(i < n) x^i e_i`, by Horner's rule. -/
def batch (x : Ef) : Nat → (Nat → Ef) → Ef
  | 0, _ => 0
  | n + 1, e => e 0 + x * batch x n fun i => e (i + 1)

theorem batch_congr {x : Ef} : ∀ {n : Nat} {e f : Nat → Ef}, (∀ i < n, e i = f i) →
    batch x n e = batch x n f
  | 0, _, _, _ => rfl
  | n + 1, e, f, h => by
    rw [batch, batch, h 0 (by omega), batch_congr fun i hi => h (i + 1) (by omega)]

theorem batch_zero {x : Ef} : ∀ {n : Nat} {e : Nat → Ef}, (∀ i < n, e i = 0) → batch x n e = 0
  | 0, _, _ => rfl
  | n + 1, e, h => by
    rw [batch, h 0 (by omega), batch_zero fun i hi => h (i + 1) (by omega), Semiring.mul_zero,
      Semiring.add_zero]

theorem batch_add (x : Ef) : ∀ (n : Nat) (e f : Nat → Ef),
    batch x n (fun i => e i + f i) = batch x n e + batch x n f
  | 0, _, _ => (Semiring.add_zero 0).symm
  | n + 1, e, f => by
    rw [batch, batch, batch, batch_add x n]
    grobner

theorem batch_mul (x c : Ef) : ∀ (n : Nat) (e : Nat → Ef),
    batch x n (fun i => c * e i) = c * batch x n e
  | 0, _ => (Semiring.mul_zero c).symm
  | n + 1, e => by
    rw [batch, batch, batch_mul x c n]
    grobner

theorem batch_sub (x : Ef) (n : Nat) (e f : Nat → Ef) :
    batch x n (fun i => e i - f i) = batch x n e - batch x n f := by
  have : batch x n (fun i => e i - f i) = batch x n fun i => e i + -1 * f i :=
    batch_congr fun i _ => by grobner
  rw [this, batch_add, batch_mul]
  grobner

theorem batch_append (x : Ef) (m : Nat) : ∀ (n : Nat) (e : Nat → Ef),
    batch x (n + m) e = batch x n e + x ^ n * batch x m fun i => e (n + i)
  | 0, e => by
    simp only [Nat.zero_add, batch, Semiring.pow_zero]
    grobner
  | n + 1, e => by
    rw [show n + 1 + m = n + m + 1 by omega, batch, batch, batch_append x m n, Semiring.pow_succ]
    simp only [Nat.add_right_comm n _ 1]
    grobner

/-- The powers written out. -/
theorem batch_eq_sum (x : Ef) (n : Nat) (e : Nat → Ef) :
    batch x n e = sumTo (fun i => x ^ i * e i) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [batch_append x 1 n, ih, sumTo, batch, batch, Semiring.mul_zero, Semiring.add_zero]
    rfl

/-- The values `e` at the positions from `start`, and zero at all others. -/
def piece (start n : Nat) (e : Nat → Ef) (i : Nat) : Ef :=
  if start ≤ i ∧ i < start + n then e (i - start) else 0

theorem piece_at {start n i : Nat} (e : Nat → Ef) (h : i < n) : piece start n e (start + i) = e i := by
  rw [piece, ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem piece_off {start n i : Nat} (e : Nat → Ef) (h : i < start ∨ start + n ≤ i) :
    piece start n e i = 0 := by
  rw [piece, ite_eq_right (by omega)]

theorem piece_zero {start n i : Nat} {e : Nat → Ef} (h : ∀ j < n, e j = 0) :
    piece start n e i = 0 := by
  by_cases c : start ≤ i ∧ i < start + n
  · rw [piece, ite_eq_left c, h _ (by omega)]
  · rw [piece, ite_eq_right c]

/-- A batch with a power of the challenge in front. -/
theorem batch_piece (x : Ef) {start n k : Nat} (e : Nat → Ef) (h : start + n ≤ k) :
    batch x k (piece start n e) = x ^ start * batch x n e := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_assoc, batch_append, batch_append,
    batch_zero fun i hi => piece_off e (.inl hi), batch_congr fun i hi => piece_at e hi,
    batch_zero (n := r) fun i _ => piece_off e (.inr (by omega)), Semiring.mul_zero,
    Semiring.add_zero, Ef.zero_add]

/-! ## Finite sums -/

theorem sumTo_congr {f g : Nat → Ef} : ∀ {n : Nat}, (∀ i < n, f i = g i) → sumTo f n = sumTo g n
  | 0, _ => rfl
  | n + 1, h => by
    rw [sumTo, sumTo, sumTo_congr fun i hi => h i (by omega), h n (by omega)]

theorem sumTo_add (f g : Nat → Ef) : ∀ n, sumTo (fun i => f i + g i) n = sumTo f n + sumTo g n
  | 0 => (Semiring.add_zero 0).symm
  | n + 1 => by
    rw [sumTo, sumTo, sumTo, sumTo_add f g n]
    grobner

theorem sumTo_mul (c : Ef) (f : Nat → Ef) : ∀ n, sumTo (fun i => c * f i) n = c * sumTo f n
  | 0 => (Semiring.mul_zero c).symm
  | n + 1 => by
    rw [sumTo, sumTo, sumTo_mul c f n]
    grobner

theorem sumTo_front (f : Nat → Ef) : ∀ n, sumTo f (n + 1) = f 0 + sumTo (fun i => f (i + 1)) n
  | 0 => by simp only [sumTo]; grobner
  | n + 1 => by rw [sumTo, sumTo_front f n, sumTo]; grobner

/-! ## Roots -/

/-- Division by `x - a`. The quotient has one coefficient less, and it is zero
only if all coefficients after the first are. -/
private theorem batch_divide (a : Ef) : ∀ (n : Nat) (e : Nat → Ef), ∃ q : Nat → Ef,
    (∀ x, batch x (n + 1) e = batch a (n + 1) e + (x - a) * batch x n q) ∧
    ((∀ i < n, q i = 0) → ∀ i < n, e (i + 1) = 0)
  | 0, e => ⟨fun _ => 0, fun x => by simp only [batch]; grobner, fun _ _ h => absurd h (by omega)⟩
  | n + 1, e => by
    obtain ⟨q, split, zero⟩ := batch_divide a n fun i => e (i + 1)
    refine ⟨fun i => if i = 0 then batch a (n + 1) fun i => e (i + 1) else q (i - 1),
      fun x => ?_, fun h => ?_⟩
    · have s := split x
      rw [batch.eq_2 x e, s, batch.eq_2 a e, batch.eq_2 x _ n]
      simp only [Nat.add_one_ne_zero, ite_true, ite_false, Nat.add_sub_cancel]
      grobner
    · have rest : ∀ i < n, e (i + 1 + 1) = 0 := zero fun i hi => by
        have := h (i + 1) (by omega)
        simpa only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel] using this
      have first := h 0 (by omega)
      simp only [ite_true] at first
      rw [batch, batch_zero rest, Semiring.mul_zero, Semiring.add_zero] at first
      intro i hi
      match i with
      | 0 => exact first
      | i + 1 => exact rest i (by omega)

/-- `n` values are zero if their batch vanishes at `n` distinct points. -/
theorem batch_roots : ∀ {n : Nat} {e : Nat → Ef} {points : List Ef}, points.Nodup →
    n ≤ points.length → (∀ x ∈ points, batch x n e = 0) → ∀ i < n, e i = 0
  | 0, _, _, _, _, _ => fun _ h => absurd h (by omega)
  | n + 1, e, a :: points, nodup, enough, h => by
    have ⟨fresh, nodup⟩ := List.nodup_cons.1 nodup
    obtain ⟨q, split, zero⟩ := batch_divide a n e
    have root := h a List.mem_cons_self
    have rest := zero (batch_roots nodup (Nat.le_of_succ_le_succ enough) fun x hx => by
      have hx' := h x (List.mem_cons_of_mem _ hx)
      rw [split x, root, Ef.zero_add] at hx'
      exact (Ef.mul_eq_zero hx').resolve_left fun e => fresh (by
        have : x = a := by grobner
        exact this ▸ hx))
    rw [batch, batch_zero rest, Semiring.mul_zero, Semiring.add_zero] at root
    intro i hi
    match i with
    | 0 => exact root
    | i + 1 => exact rest i (by omega)

/-- The points `0, …, n - 1`. -/
def naturals (n : Nat) : List Ef := (List.range n).map fun i : Nat => (i : Ef)

theorem naturals_nodup {n : Nat} (h : n ≤ P) : (naturals n).Nodup := by
  refine List.pairwise_map.2 (List.nodup_range.imp_of_mem fun ha hb ne e => ne ?_)
  have := List.mem_range.1 ha
  have := List.mem_range.1 hb
  exact (Ef.natCast_inj (by omega) (by omega)).1 e

theorem naturals_length (n : Nat) : (naturals n).length = n := by
  rw [naturals, List.length_map, List.length_range]

/-- A batch vanishes at enough distinct points exactly if all its values do. -/
theorem batch_zero_iff {n : Nat} {e : Nat → Ef} {points : List Ef} (nodup : points.Nodup)
    (enough : n ≤ points.length) : (∀ x ∈ points, batch x n e = 0) ↔ ∀ i < n, e i = 0 :=
  ⟨batch_roots nodup enough, fun h _ _ => batch_zero h⟩

/-- The same for all points. -/
theorem batch_zero_forall {n : Nat} {e : Nat → Ef} (h : n ≤ P) :
    (∀ x, batch x n e = 0) ↔ ∀ i < n, e i = 0 :=
  ⟨fun all => batch_roots (naturals_nodup h) (Nat.le_of_eq (naturals_length n).symm)
    fun x _ => all x, fun h _ => batch_zero h⟩

/-! ## Sums of fractions -/

/-- `sum c / (x - f)` over pairs of a numerator and a pole. -/
def fractions (x : Ef) : List (Ef × Ef) → Ef
  | [] => 0
  | t :: ts => t.1 * (x - t.2).inv + fractions x ts

theorem fractions_append (x : Ef) (ts : List (Ef × Ef)) :
    ∀ ss, fractions x (ss ++ ts) = fractions x ss + fractions x ts
  | [] => (Ef.zero_add _).symm
  | s :: ss => by
    rw [List.cons_append, fractions, fractions, fractions_append x ts ss]
    grobner

private theorem fractions_zero {x : Ef} : ∀ {ts : List (Ef × Ef)}, (∀ t ∈ ts, t.1 = 0) →
    fractions x ts = 0
  | [], _ => rfl
  | t :: ts, h => by
    rw [fractions, h t List.mem_cons_self, Semiring.zero_mul, Ef.zero_add]
    exact fractions_zero fun t m => h t (List.mem_cons_of_mem _ m)

private theorem sub_inv {x y : Ef} (ne : x ≠ y) : (x - y) * (x - y).inv = 1 :=
  Ef.mul_inv_cancel fun e => ne (by grobner)

/-- The difference of two values, each multiplied by `x - f`. A term with the pole
`f` leaves nothing in it. -/
private theorem clear_pole (f : Ef) {a x : Ef} : ∀ {ts : List (Ef × Ef)}, (∀ t ∈ ts, a ≠ t.2) →
    (∀ t ∈ ts, x ≠ t.2) → (x - f) * fractions x ts - (a - f) * fractions a ts =
      (a - x) * fractions x (ts.map fun t => (t.1 * (t.2 - f) * (a - t.2).inv, t.2))
  | [], _, _ => by simp only [List.map_nil, fractions]; grobner
  | t :: ts, ha, hx => by
    have ih := clear_pole f (fun t m => ha t (List.mem_cons_of_mem _ m))
      fun t m => hx t (List.mem_cons_of_mem _ m)
    have ua := sub_inv (ha t List.mem_cons_self)
    have ux := sub_inv (hx t List.mem_cons_self)
    simp only [List.map_cons, fractions]
    generalize (a - t.2).inv = u at *
    generalize (x - t.2).inv = v at *
    grobner

/-- A sum of fractions with distinct poles that vanishes at as many distinct points, none
of them a pole, has only zero numerators. -/
theorem partial_fraction_zero_implies_zero_mult : ∀ {terms : List (Ef × Ef)} {points : List Ef},
    (terms.map (·.2)).Nodup → points.Nodup → terms.length ≤ points.length →
    (∀ x ∈ points, (∀ t ∈ terms, x ≠ t.2) ∧ fractions x terms = 0) → ∀ t ∈ terms, t.1 = 0
  | [], _, _, _, _, _ => fun _ h => absurd h List.not_mem_nil
  | (c, f) :: terms, a :: points, poles, nodup, enough, h => by
    have ⟨other, poles⟩ := List.nodup_cons.1 poles
    have ⟨fresh, nodup⟩ := List.nodup_cons.1 nodup
    have ⟨apart, zero⟩ := h a List.mem_cons_self
    -- By `clear_pole` one pole and one point are gone.
    let scaled := terms.map fun t => (t.1 * (t.2 - f) * (a - t.2).inv, t.2)
    have later : ∀ t ∈ scaled, t.1 = 0 := by
      refine partial_fraction_zero_implies_zero_mult (points := points) ?_ nodup ?_ fun x hx => ?_
      · rw [List.map_map]
        exact poles
      · rw [List.length_map]
        exact Nat.le_of_succ_le_succ enough
      · have ⟨apart', zero'⟩ := h x (List.mem_cons_of_mem _ hx)
        have away : ∀ t ∈ terms, x ≠ t.2 := fun t m => apart' t (List.mem_cons_of_mem _ m)
        refine ⟨fun t m => ?_, ?_⟩
        · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 m
          exact away s hs
        · have key := clear_pole f (fun t m => apart t (List.mem_cons_of_mem _ m)) away
          have ua := sub_inv (apart _ List.mem_cons_self)
          have ux := sub_inv (apart' _ List.mem_cons_self)
          simp only [fractions] at zero zero' ua ux
          refine (Ef.mul_eq_zero (x := a - x) ?_).resolve_left fun e => fresh ?_
          · rw [← key]
            grobner
          · have : a = x := by grobner
            exact this ▸ hx
    have rest : ∀ t ∈ terms, t.1 = 0 := fun t m => by
      have z := later _ (List.mem_map_of_mem m)
      rcases Ef.mul_eq_zero z with z | z
      · refine (Ef.mul_eq_zero z).resolve_right fun e => other ?_
        have : t.2 = f := by grobner
        exact List.mem_map.2 ⟨t, m, this⟩
      · have u := sub_inv (apart t (List.mem_cons_of_mem _ m))
        rw [z, Semiring.mul_zero] at u
        exact absurd u Ef.zero_ne_one
    intro t m
    rcases List.mem_cons.1 m with rfl | m
    · rw [fractions, fractions_zero rest, Semiring.add_zero] at zero
      refine (Ef.mul_eq_zero zero).resolve_right fun e => ?_
      have u := sub_inv (apart _ List.mem_cons_self)
      rw [e, Semiring.mul_zero] at u
      exact Ef.zero_ne_one u
    · exact rest t m

/-! ## Equal poles -/

/-- Sum of the numerators at one pole. -/
def multiplicity (f : Ef) : List (Ef × Ef) → Ef
  | [] => 0
  | t :: ts => (if t.2 = f then t.1 else 0) + multiplicity f ts

private theorem multiplicity_absent {f : Ef} : ∀ {ts : List (Ef × Ef)}, (∀ t ∈ ts, t.2 ≠ f) →
    multiplicity f ts = 0
  | [], _ => rfl
  | t :: ts, h => by
    rw [multiplicity, ite_eq_right (h t List.mem_cons_self), Ef.zero_add]
    exact multiplicity_absent fun t m => h t (List.mem_cons_of_mem _ m)

/-- The distinct elements of a list. -/
private theorem distinct : ∀ xs : List Ef, ∃ ys : List Ef, ys.Nodup ∧ ys.length ≤ xs.length ∧
    ∀ y, y ∈ ys ↔ y ∈ xs
  | [] => ⟨[], List.nodup_nil, Nat.le_refl _, fun _ => Iff.rfl⟩
  | x :: xs => by
    obtain ⟨ys, nodup, length, mem⟩ := distinct xs
    by_cases h : x ∈ ys
    · refine ⟨ys, nodup, Nat.le_succ_of_le length, fun y => ⟨fun m => .tail _ ((mem y).1 m), ?_⟩⟩
      intro m
      rcases List.mem_cons.1 m with rfl | m
      · exact h
      · exact (mem y).2 m
    · refine ⟨x :: ys, List.nodup_cons.2 ⟨h, nodup⟩, Nat.succ_le_succ length, fun y => ?_⟩
      rw [List.mem_cons, List.mem_cons, mem]

private theorem fractions_single (x : Ef) (t : Ef × Ef) : ∀ {ys : List Ef}, ys.Nodup →
    fractions x (ys.map fun f => (if t.2 = f then t.1 else 0, f)) =
      if t.2 ∈ ys then t.1 * (x - t.2).inv else 0
  | [], _ => (ite_eq_right List.not_mem_nil).symm
  | y :: ys, nodup => by
    have ⟨fresh, nodup⟩ := List.nodup_cons.1 nodup
    rw [List.map_cons, fractions, fractions_single x t nodup]
    by_cases h : t.2 = y
    · subst h
      rw [ite_eq_left rfl, ite_eq_right fresh, ite_eq_left List.mem_cons_self, Semiring.add_zero]
    · have same : t.2 ∈ y :: ys ↔ t.2 ∈ ys :=
        ⟨fun m => (List.mem_cons.1 m).resolve_left h, List.mem_cons_of_mem _⟩
      simp only [ite_eq_right h, same, Semiring.zero_mul, Ef.zero_add]

private theorem fractions_collect (x : Ef) {ys : List Ef} (nodup : ys.Nodup) :
    ∀ {ts : List (Ef × Ef)}, (∀ t ∈ ts, t.2 ∈ ys) →
      fractions x (ys.map fun f => (multiplicity f ts, f)) = fractions x ts
  | [], _ => by
    clear nodup
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.map_cons, fractions, multiplicity, Semiring.zero_mul, Ef.zero_add] at ih ⊢
      exact ih fun t m => absurd m List.not_mem_nil
  | t :: ts, h => by
    have ih := fractions_collect x nodup fun t m => h t (List.mem_cons_of_mem _ m)
    have one := fractions_single x t nodup
    rw [ite_eq_left (h t List.mem_cons_self)] at one
    rw [fractions, ← ih, ← one]
    clear nodup ih one h
    induction ys with
    | nil => exact (Semiring.add_zero 0).symm
    | cons y ys ih =>
      simp only [List.map_cons, fractions, multiplicity] at ih ⊢
      rw [ih]
      grobner

/-- If a sum of fractions vanishes at as many distinct points as it has terms, none of them
a pole, then the numerators at every pole cancel. Poles may be equal: `multiplicity`
collects the numerators of each. -/
theorem multiplicities_vanish {terms : List (Ef × Ef)} {points : List Ef} (nodup : points.Nodup)
    (enough : terms.length ≤ points.length)
    (h : ∀ x ∈ points, (∀ t ∈ terms, x ≠ t.2) ∧ fractions x terms = 0) (f : Ef) :
    multiplicity f terms = 0 := by
  obtain ⟨ys, distinct, length, mem⟩ := distinct (terms.map (·.2))
  rw [List.length_map] at length
  by_cases hf : f ∈ ys
  · refine partial_fraction_zero_implies_zero_mult
      (terms := ys.map fun f => (multiplicity f terms, f)) ?_ nodup ?_ (fun x hx => ⟨fun t m => ?_, ?_⟩)
      _ (List.mem_map_of_mem hf)
    · rw [List.map_map]
      exact (List.map_id ys).symm ▸ distinct
    · rw [List.length_map]
      exact Nat.le_trans length enough
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 m
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ((mem y).1 hy)
      exact (h x hx).1 t ht
    · rw [fractions_collect x distinct fun t m => (mem _).2 (List.mem_map_of_mem m)]
      exact (h x hx).2
  · exact multiplicity_absent fun t m e => hf ((mem f).2 (e ▸ List.mem_map_of_mem m))

end Rvm
