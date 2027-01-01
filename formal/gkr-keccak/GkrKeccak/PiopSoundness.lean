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

private theorem distinct_roots (xs p : List E) (nd : xs.Nodup)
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

private theorem count_or (p q : Ω → Bool) (xs : List Ω) :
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
