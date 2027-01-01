import GkrKeccak.PiopSoundness

/-!
The ring switch of `adapters/leanvm-verifier/src/ring_switch.rs`. Its 64 slice claims become one
claim on the committed column. Over any field of characteristic two, with a point `x` whose 64
Frobenius conjugates are distinct and whose 64th conjugate is `x` again:

* the target and the weight expand as in the Rust test `target_and_coefficients_expand_the_map`;
* the weight `W(u) = Φ(eq(r, u))` pairs with the packed column to give the target;
* a nonzero difference of slices survives in some Frobenius row, because a nonzero polynomial of
  degree below 64 has no 64 distinct roots (the Moore matrix argument);
* a false slice vector passes for at most `2 |E| - 1` of every `|E|^2` draws of `g_b` and `f_p`,
  which are two root events of degree one.

The orbit of the Rust generator `x = 2` in `GF(2)[x] / (x^64 + x^4 + x^3 + x + 1)` is checked by
kernel evaluation. This module is constructive.
-/
namespace GkrKeccak.RingSwitch
open ZK ZK.BinarySpace ZK.Char2Field Piop

variable {E : Type} [Char2Field E]

/-! ## Sums, products and the Frobenius map -/

/-- `∑_{i < n} h i`. -/
def sum : Nat → (Nat → E) → E
  | 0, _ => 0
  | n+1, h => sum n h + h n

/-- `∏_{i < n} h i`. -/
def prod : Nat → (Nat → E) → E
  | 0, _ => 1
  | n+1, h => prod n h * h n

/-- The sum over a list of points, such as a Boolean cube. -/
def lsum {U : Type} : List U → (U → E) → E
  | [], _ => 0
  | u :: us, h => h u + lsum us h

/-- Entry `i` of a vector, and zero past its end. -/
def get {n : Nat} (v : Fin n → E) (i : Nat) : E := if h : i < n then v ⟨i, h⟩ else 0

def sq (a : E) : E := a * a

/-- `a^(2^k)`, by `k` squarings as in `frobenius_8`. -/
def frob : Nat → E → E
  | 0, a => a
  | k+1, a => sq (frob k a)

/-- `a^i`. -/
def pow (a : E) : Nat → E
  | 0 => 1
  | i+1 => pow a i * a

/-- `poly_eval` of `multilinear.rs`: Horner's rule from the last coefficient. -/
def polyEval (coefficients : List E) (point : E) : E :=
  coefficients.reverse.foldl (fun acc c => acc * point + c) 0

section Algebra

theorem eq_iff_add_eq_zero (a b : E) : a = b ↔ a + b = 0 :=
  ⟨fun e => e ▸ add_self a, fun e => add_left_cancel (a := a) (x := b)
    (by rw [add_comm b a, e, add_self])⟩

theorem sum_congr {n : Nat} {h k : Nat → E} (e : ∀ i < n, h i = k i) : sum n h = sum n k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sum n h + h n = sum n k + k n
    rw [ih (fun i hi => e i (Nat.lt_succ_of_lt hi)), e n (Nat.lt_succ_self n)]

theorem sum_zero (n : Nat) : sum n (fun _ => (0 : E)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => show sum n _ + 0 = 0; rw [ih, add_zero]

theorem sum_add (n : Nat) (h k : Nat → E) :
    sum n (fun i => h i + k i) = sum n h + sum n k := by
  induction n with
  | zero => exact (add_zero 0).symm
  | succ n ih =>
    show sum n (fun i => h i + k i) + (h n + k n) = (sum n h + h n) + (sum n k + k n)
    rw [ih]; ac_rfl

theorem mul_sum (c : E) (n : Nat) (h : Nat → E) : c * sum n h = sum n (fun i => c * h i) := by
  induction n with
  | zero => exact mul_zero c
  | succ n ih => show c * (sum n h + h n) = sum n _ + c * h n; rw [mul_add, ih]

theorem sum_comm (m n : Nat) (h : Nat → Nat → E) :
    sum m (fun i => sum n (h i)) = sum n (fun j => sum m (fun i => h i j)) := by
  induction m with
  | zero => exact (sum_zero n).symm
  | succ m ih =>
    show sum m _ + sum n (h m) = _
    rw [ih, ← sum_add]
    rfl

theorem sum_append (m n : Nat) (h : Nat → E) :
    sum (m + n) h = sum m h + sum n (fun q => h (m + q)) := by
  induction n with
  | zero => exact (add_zero _).symm
  | succ n ih =>
    show sum (m + n) h + h (m + n) = sum m h + (sum n _ + h (m + n))
    rw [ih, add_assoc]

/-- The index `b p + q`, as in `ring_coefficients`. -/
theorem sum_mul_index (a b : Nat) (h : Nat → E) :
    sum (a * b) h = sum a (fun p => sum b (fun q => h (b * p + q))) := by
  induction a with
  | zero => rw [Nat.zero_mul]; rfl
  | succ a ih =>
    rw [Nat.add_mul, Nat.one_mul, sum_append, ih, Nat.mul_comm a b]
    rfl

/-- Take term `j` out of a sum. -/
theorem sum_single (n j : Nat) (hj : j < n) (h : Nat → E) :
    sum n h = sum n (fun i => if i = j then 0 else h i) + h j := by
  induction n with
  | zero => exact absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
    show sum n h + h n = (sum n _ + (if n = j then 0 else h n)) + h j
    by_cases e : n = j
    · subst e
      rw [ite_eq_left rfl, add_zero, sum_congr (fun i hi => ite_eq_right (Nat.ne_of_lt hi))]
    · rw [ite_eq_right e, ih (by omega), add_assoc, add_comm (h j), ← add_assoc]

theorem lsum_add {U : Type} (us : List U) (h k : U → E) :
    lsum us (fun u => h u + k u) = lsum us h + lsum us k := by
  induction us with
  | nil => exact (add_zero 0).symm
  | cons u us ih =>
    show (h u + k u) + lsum us (fun u => h u + k u) = (h u + lsum us h) + (k u + lsum us k)
    rw [ih]; ac_rfl

theorem mul_lsum {U : Type} (c : E) (us : List U) (h : U → E) :
    c * lsum us h = lsum us (fun u => c * h u) := by
  induction us with
  | nil => exact mul_zero c
  | cons u us ih => show c * (h u + _) = _ + _; rw [mul_add, ih]

theorem sum_lsum {U : Type} (n : Nat) (us : List U) (h : Nat → U → E) :
    sum n (fun i => lsum us (h i)) = lsum us (fun u => sum n (fun i => h i u)) := by
  induction n with
  | zero =>
    show (0 : E) = lsum us (fun _ => 0)
    induction us with
    | nil => rfl
    | cons u us ih => show _ = 0 + _; rw [← ih, add_zero]
  | succ n ih =>
    show sum n _ + lsum us (h n) = _
    rw [ih, ← lsum_add]
    rfl

theorem sq_add (a b : E) : sq (a + b) = sq a + sq b := by
  unfold sq
  rw [add_mul, mul_add, mul_add, mul_comm b a]
  calc a * a + a * b + (a * b + b * b) = a * a + b * b + (a * b + a * b) := by ac_rfl
    _ = _ := by rw [add_self, add_zero]

theorem sq_mul (a b : E) : sq (a * b) = sq a * sq b := by unfold sq; ac_rfl

/-- A square of a nonzero element is nonzero. This needs no decidable equality. -/
theorem sq_ne_zero {a : E} (ha : a ≠ 0) : sq a ≠ 0 := fun h => ha (by
  calc a = a * (a * a⁻¹) := by rw [mul_inv_cancel a ha, mul_one]
    _ = sq a * a⁻¹ := by rw [← mul_assoc]; rfl
    _ = 0 := by rw [h, zero_mul])

theorem frob_zero (k : Nat) : frob k (0 : E) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => show sq _ = 0; rw [ih]; exact mul_zero 0

theorem frob_one (k : Nat) : frob k (1 : E) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => show sq _ = 1; rw [ih]; exact one_mul 1

theorem frob_add (k : Nat) (a b : E) : frob k (a + b) = frob k a + frob k b := by
  induction k with
  | zero => rfl
  | succ k ih => show sq _ = sq _ + sq _; rw [ih, sq_add]

theorem frob_mul (k : Nat) (a b : E) : frob k (a * b) = frob k a * frob k b := by
  induction k with
  | zero => rfl
  | succ k ih => show sq _ = sq _ * sq _; rw [ih, sq_mul]

theorem frob_pow (k : Nat) (a : E) (i : Nat) : frob k (pow a i) = pow (frob k a) i := by
  induction i with
  | zero => exact frob_one k
  | succ i ih => show frob k (pow a i * a) = pow _ i * _; rw [frob_mul, ih]

theorem frob_add_exp (j k : Nat) (a : E) : frob (j + k) a = frob j (frob k a) := by
  induction j with
  | zero => rw [Nat.zero_add]; rfl
  | succ j ih => rw [Nat.add_right_comm]; show sq _ = sq _; rw [ih]

theorem frob_sum (k n : Nat) (h : Nat → E) : frob k (sum n h) = sum n (fun i => frob k (h i)) := by
  induction n with
  | zero => exact frob_zero k
  | succ n ih => show frob k (sum n h + h n) = _ + _; rw [frob_add, ih]

theorem frob_prod (k n : Nat) (h : Nat → E) :
    frob k (prod n h) = prod n (fun i => frob k (h i)) := by
  induction n with
  | zero => exact frob_one k
  | succ n ih => show frob k (prod n h * h n) = _ * _; rw [frob_mul, ih]

theorem frob_lsum {U : Type} (k : Nat) (us : List U) (h : U → E) :
    frob k (lsum us h) = lsum us (fun u => frob k (h u)) := by
  induction us with
  | nil => exact frob_zero k
  | cons u us ih => show frob k (h u + _) = _ + _; rw [frob_add, ih]

theorem frob_ne_zero (k : Nat) {a : E} (ha : a ≠ 0) : frob k a ≠ 0 := by
  induction k with
  | zero => exact ha
  | succ k ih => exact sq_ne_zero ih

/-- Distinct elements have distinct Frobenius images, with no decidable equality. -/
theorem frob_ne (k : Nat) {a b : E} (h : a ≠ b) : frob k a ≠ frob k b := fun e =>
  frob_ne_zero k (fun s => h ((eq_iff_add_eq_zero a b).mpr s))
    (by rw [frob_add, e, add_self])

theorem frob_injective [DecidableEq E] (k : Nat) {a b : E} (e : frob k a = frob k b) : a = b :=
  if h : a = b then h else absurd e (frob_ne k h)

/-- The conjugate `frob (64 - k) x` returns to `x` after `k` more squarings. -/
theorem frob_conj {x : E} (hx : frob 64 x = x) {k : Nat} (hk : k ≤ 64) :
    frob k (frob (64 - k) x) = x := by
  rw [← frob_add_exp, Nat.add_sub_cancel' hk, hx]

theorem eval_append (y : E) (l m : List E) :
    eval y (l ++ m) = eval y l + pow y l.length * eval y m := by
  induction l with
  | nil => show eval y m = 0 + 1 * eval y m; rw [zero_add, one_mul]
  | cons c l ih =>
    show c + y * eval y (l ++ m) = c + y * eval y l + pow y l.length * y * eval y m
    rw [ih, mul_add, add_assoc]
    ac_rfl

/-- Coefficients in increasing order are `∑_i y^i a_i`. -/
theorem eval_range (y : E) (n : Nat) (h : Nat → E) :
    eval y ((List.range n).map h) = sum n (fun i => pow y i * h i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, eval_append, ih, List.length_map, List.length_range]
    show _ + pow y n * (h n + y * 0) = _ + _
    rw [mul_zero, add_zero]

/-- The Rust `poly_eval` is `Piop.eval`. -/
theorem polyEval_eq_eval (coefficients : List E) (point : E) :
    polyEval coefficients point = eval point coefficients := by
  induction coefficients with
  | nil => rfl
  | cons c cs ih =>
    unfold polyEval at ih ⊢
    rw [List.reverse_cons, List.foldl_append, ih]
    show eval point cs * point + c = c + point * eval point cs
    rw [add_comm, mul_comm]

end Algebra

/-! ## The map of `ring_switch.rs` -/

/-- `ring_psi`: `Ψ(v) = ∑_b g_b v^(2^b)`. -/
def ringPsi (g : Fin 8 → E) (v : E) : E := sum 8 fun b => get g b * frob b v

/-- `Φ(v) = ∑_p f_p Ψ(v)^(2^(8p))`. -/
def phi (f g : Fin 8 → E) (v : E) : E := sum 8 fun p => get f p * frob (8 * p) (ringPsi g v)

/-- `ring_target`: `∑_p f_p (∑_i z_p^i Ψ(s_i))^(2^(8p))` with `z_p = x^(2^(64 - 8p))`. The Rust
loop runs `p` from 7 down to 0 and squares `z` eight times before each step. -/
def ringTarget (x : E) (s : Fin 64 → E) (f g : Fin 8 → E) : E :=
  sum 8 fun p => get f p * frob (8 * p)
    (polyEval ((List.range 64).map fun i => ringPsi g (get s i)) (frob (64 - 8 * p) x))

/-- `ring_coefficients`: `c_(8p+b) = f_p g_b^(2^(8p))`. -/
def ringCoefficients (f g : Fin 8 → E) (k : Nat) : E :=
  get f (k / 8) * frob (8 * (k / 8)) (get g (k % 8))

/-- `ring_weight`: `∑_k c_k ∏_n (1 + r_n^(2^k) + r'_n)`. -/
def ringWeight {m : Nat} (r r' : Fin m → E) (c : Nat → E) : E :=
  sum 64 fun k => c k * prod m fun n => 1 + frob k (get r n) + get r' n

theorem phi_eq_coefficients (f g : Fin 8 → E) (v : E) :
    phi f g v = sum 64 fun k => ringCoefficients f g k * frob k v := by
  show _ = sum (8 * 8) _
  rw [sum_mul_index]
  apply sum_congr
  intro p hp
  rw [ringPsi, frob_sum, mul_sum]
  apply sum_congr
  intro b hb
  have hd : (8 * p + b) / 8 = p := by omega
  have hm : (8 * p + b) % 8 = b := by omega
  rw [ringCoefficients, hd, hm, frob_mul, ← frob_add_exp, mul_assoc]

/-- Squaring `k` times a polynomial in `frob (64 - k) x` gives the same polynomial in `x`. -/
theorem frob_inner {x : E} (hx : frob 64 x = x) {k : Nat} (hk : k ≤ 64) (n : Nat) (h : Nat → E) :
    frob k (sum n fun i => pow (frob (64 - k) x) i * h i) =
      sum n fun i => pow x i * frob k (h i) := by
  rw [frob_sum]
  apply sum_congr
  intro i _
  rw [frob_mul, frob_pow, frob_conj hx hk]

private theorem target_terms (x : E) (s : Fin 64 → E) (g : Fin 8 → E) (p : Nat) :
    polyEval ((List.range 64).map fun i => ringPsi g (get s i)) (frob (64 - 8 * p) x) =
      sum 64 fun i => pow (frob (64 - 8 * p) x) i * ringPsi g (get s i) := by
  rw [polyEval_eq_eval, eval_range]

/-- The expansions of `target_and_coefficients_expand_the_map`: the target is `∑_i x^i Φ(s_i)`,
a sum of Frobenius rows, and the Rust `poly_eval` of the expanded images at `x`. -/
theorem ringTarget_eq_expanded {x : E} (hx : frob 64 x = x) (s : Fin 64 → E) (f g : Fin 8 → E) :
    ringTarget x s f g = sum 64 (fun i => pow x i * phi f g (get s i)) ∧
    ringTarget x s f g = sum 8 (fun p => get f p * sum 8 fun b => frob (8 * p) (get g b) *
      sum 64 fun i => pow x i * frob (8 * p + b) (get s i)) ∧
    ringTarget x s f g = polyEval ((List.range 64).map fun i =>
      sum 64 fun k => ringCoefficients f g k * frob k (get s i)) x := by
  have rows : ∀ p < 8, frob (8 * p) (polyEval ((List.range 64).map fun i => ringPsi g (get s i))
      (frob (64 - 8 * p) x)) = sum 64 fun i => pow x i * frob (8 * p) (ringPsi g (get s i)) :=
    fun p hp => by rw [target_terms, frob_inner hx (by omega)]
  have first : ringTarget x s f g = sum 64 (fun i => pow x i * phi f g (get s i)) := by
    rw [ringTarget, sum_congr (fun p hp => by rw [rows p hp, mul_sum]), sum_comm]
    apply sum_congr
    intro i _
    rw [phi, mul_sum]
    apply sum_congr
    intro p _
    ac_rfl
  refine ⟨first, ?_, ?_⟩
  · rw [ringTarget]
    apply sum_congr
    intro p hp
    rw [rows p hp]
    congr 1
    rw [sum_congr (fun i _ => by rw [ringPsi, frob_sum, mul_sum]), sum_comm]
    apply sum_congr
    intro b _
    rw [mul_sum]
    apply sum_congr
    intro i _
    rw [frob_mul, ← frob_add_exp]
    ac_rfl
  · rw [first, polyEval_eq_eval, eval_range]
    apply sum_congr
    intro i _
    rw [phi_eq_coefficients]

private theorem get_add {n : Nat} (s s' : Fin n → E) (i : Nat) :
    get (fun j => s j + s' j) i = get s i + get s' i := by
  unfold get
  split
  · rfl
  · exact (add_zero 0).symm

private theorem ringPsi_add (g : Fin 8 → E) (a b : E) :
    ringPsi g (a + b) = ringPsi g a + ringPsi g b := by
  rw [ringPsi, ringPsi, ringPsi, ← sum_add]
  apply sum_congr
  intro b _
  rw [frob_add, mul_add]

/-- The target is additive in the slices. -/
theorem ringTarget_add (x : E) (s s' : Fin 64 → E) (f g : Fin 8 → E) :
    ringTarget x (fun i => s i + s' i) f g = ringTarget x s f g + ringTarget x s' f g := by
  rw [ringTarget, ringTarget, ringTarget, ← sum_add]
  apply sum_congr
  intro p _
  rw [target_terms, target_terms, target_terms, ← mul_add, ← frob_add, ← sum_add]
  congr 2
  apply sum_congr
  intro i _
  rw [get_add, ringPsi_add, mul_add]

/-- Two slice vectors give the same target exactly when their difference gives zero. -/
theorem ringTarget_eq_iff (x : E) (s s' : Fin 64 → E) (f g : Fin 8 → E) :
    ringTarget x s f g = ringTarget x s' f g ↔ ringTarget x (fun i => s i + s' i) f g = 0 := by
  rw [ringTarget_add, eq_iff_add_eq_zero]

/-! ## The Moore matrix: a nonzero difference survives in some Frobenius row -/

/-- The Frobenius row `R_k(Δ) = ∑_i x^i Δ_i^(2^k)`. -/
def row (x : E) (Δ : Fin 64 → E) (k : Nat) : E := sum 64 fun i => pow x i * frob k (get Δ i)

/-- The inner coefficient `w_(p,b) = ∑_i z_p^i Δ_i^(2^b)` of `g_b` in block `p` of the target. -/
def block (x : E) (Δ : Fin 64 → E) (p b : Nat) : E :=
  sum 64 fun i => pow (frob (64 - 8 * p) x) i * frob b (get Δ i)

/-- Block `p` of the target, `L_p(g) = ∑_b g_b w_(p,b)`, before its Frobenius. -/
def inner (x : E) (Δ : Fin 64 → E) (p : Nat) (g : Fin 8 → E) : E :=
  sum 8 fun b => get g b * block x Δ p b

/-- The coefficient `L_p(g)^(2^(8p))` of `f_p` in the target. -/
def outer (x : E) (Δ : Fin 64 → E) (p : Nat) (g : Fin 8 → E) : E := frob (8 * p) (inner x Δ p g)

/-- The target is linear in `f`, and block `p` is linear in `g`. This holds for any `x`. -/
theorem ringTarget_blocks (x : E) (Δ : Fin 64 → E) (f g : Fin 8 → E) :
    ringTarget x Δ f g = sum 8 fun p => get f p * outer x Δ p g := by
  rw [ringTarget]
  apply sum_congr
  intro p _
  rw [target_terms, outer, inner]
  congr 2
  rw [sum_congr (fun i _ => by rw [ringPsi, mul_sum]), sum_comm]
  apply sum_congr
  intro b _
  rw [block, mul_sum]
  apply sum_congr
  intro i _
  ac_rfl

theorem frob_block {x : E} (hx : frob 64 x = x) (Δ : Fin 64 → E) {p : Nat} (hp : p < 8) (b : Nat) :
    frob (8 * p) (block x Δ p b) = row x Δ (8 * p + b) := by
  rw [block, frob_inner hx (by omega)]
  apply sum_congr
  intro i _
  rw [← frob_add_exp]

/-- `R_k(Δ) = (∑_i (x^(2^(64 - k)))^i Δ_i)^(2^k)`: a Frobenius image of an evaluation. -/
theorem row_eq_frob_eval {x : E} (hx : frob 64 x = x) (Δ : Fin 64 → E) {k : Nat} (hk : k ≤ 64) :
    row x Δ k = frob k (eval (frob (64 - k) x) ((List.range 64).map (get Δ))) := by
  rw [eval_range, frob_inner hx hk]
  rfl

private theorem not_not_forall {α : Type} {P : α → Prop} :
    ∀ ys : List α, (∀ y ∈ ys, ¬¬ P y) → ¬¬ ∀ y ∈ ys, P y
  | [], _, neg => neg fun _ h => nomatch h
  | y :: ys, h, neg => h y List.mem_cons_self fun py =>
    not_not_forall ys (fun z hz => h z (List.mem_cons_of_mem _ hz)) fun rest =>
      neg fun z hz => (List.mem_cons.mp hz).elim (fun e => e ▸ py) (rest z)

/-- The 64 rows of a nonzero difference do not all vanish. Without decidable equality this is
the strongest form: each vanishing row only says that an evaluation is not nonzero. -/
theorem moore_rows_not_all_vanish {x : E} (hx : frob 64 x = x)
    (hd : ((List.range 64).map fun k => frob k x).Nodup) {Δ : Fin 64 → E}
    (hΔ : ∃ i, Δ i ≠ 0) : ¬ ∀ k < 64, row x Δ k = 0 := by
  intro all
  let cs := (List.range 64).map (get Δ)
  have nz : ¬ ∀ c ∈ cs, c = 0 := by
    obtain ⟨i, hi⟩ := hΔ
    intro h
    apply hi
    have := h (get Δ i.val) (List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩)
    simpa [get] using this
  have each : ∀ j < 64, ¬¬ eval (frob j x) cs = 0 := by
    intro j hj ne
    have ⟨k, hk, e⟩ : ∃ k < 64, frob (64 - k) x = frob j x := by
      cases j with
      | zero => exact ⟨0, by decide, hx⟩
      | succ j => exact ⟨63 - j, by omega, by rw [show 64 - (63 - j) = j + 1 by omega]⟩
    have := all k hk
    rw [row_eq_frob_eval hx Δ (Nat.le_of_lt hk), e] at this
    exact frob_ne_zero k ne this
  apply not_not_forall (P := fun y => eval y cs = 0) _ (fun y hy => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
    exact each j (List.mem_range.mp hj))
  intro roots
  have := distinct_roots _ cs hd nz roots
  simp [cs] at this

private theorem exists_ne [DecidableEq E] (h : Nat → E) :
    ∀ n, ¬ (∀ k < n, h k = 0) → ∃ k < n, h k ≠ 0
  | 0, hn => absurd (fun k hk => absurd hk (Nat.not_lt_zero k)) hn
  | n+1, hn =>
    if e : h n = 0 then
      have ⟨k, hk, ne⟩ := exists_ne h n fun all => hn fun k hk =>
        if hkn : k < n then all k hkn else by rw [show k = n by omega]; exact e
      ⟨k, Nat.lt_succ_of_lt hk, ne⟩
    else ⟨n, Nat.lt_succ_self n, e⟩

/-- Some row `8p + b` of a nonzero difference survives, and with it the inner coefficient
`w_(p,b)` of `g_b`, whose Frobenius image it is. -/
theorem moore_row_survives [DecidableEq E] {x : E} (hx : frob 64 x = x)
    (hd : ((List.range 64).map fun k => frob k x).Nodup) {Δ : Fin 64 → E}
    (hΔ : ∃ i, Δ i ≠ 0) :
    ∃ p b : Fin 8, row x Δ (8 * p.val + b.val) ≠ 0 ∧ block x Δ p.val b.val ≠ 0 := by
  obtain ⟨k, hk, ne⟩ := exists_ne (row x Δ) 64 (moore_rows_not_all_vanish hx hd hΔ)
  have split : 8 * (k / 8) + k % 8 = k := Nat.div_add_mod k 8
  refine ⟨⟨k / 8, by omega⟩, ⟨k % 8, by omega⟩, by simpa [split] using ne, fun w => ne ?_⟩
  rw [← split, ← frob_block hx Δ (by omega), w, frob_zero]

/-! ## The concrete field `K` of `field.rs`

Polynomials over `GF(2)` are the bits of a natural number.
`K = GF(2)[x] / (x^64 + x^4 + x^3 + x + 1)` holds the words below `2^64`, and the Rust generator
`E::GEN` is the word 2, the class of `x`. -/

namespace GF64

/-- `x^64 + x^4 + x^3 + x + 1`. -/
def modulus : Nat := 2^64 + 0x1B

/-- Carry-less product of `a` and the low `n` bits of `b`, added to `acc`. -/
def clmulAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | n+1, a, b, acc => clmulAux n (a <<< 1) (b >>> 1) (if b &&& 1 = 1 then acc ^^^ a else acc)

/-- The product of two polynomials of degree below 64. -/
def clmul (a b : Nat) : Nat := clmulAux 64 a b 0

/-- Clear bits `64 + i - 1` down to 64 by adding shifted copies of the modulus. -/
def reduceAux : Nat → Nat → Nat
  | 0, a => a
  | i+1, a => reduceAux i (if (a >>> (i + 64)) &&& 1 = 1 then a ^^^ (modulus <<< i) else a)

/-- The product in `K` of two words below `2^64`, by long division of their product. -/
def mul (a b : Nat) : Nat := reduceAux 64 (clmul a b)

/-- `a^(2^k)` in `K`. -/
def frob : Nat → Nat → Nat
  | 0, a => a
  | k+1, a => let b := frob k a; mul b b

/-- The remainder of `a` modulo a nonzero `p`, with `fuel` steps of long division. -/
def polyMod : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | fuel+1, a, p => if a = 0 ∨ a.log2 < p.log2 then a
    else polyMod fuel (a ^^^ (p <<< (a.log2 - p.log2))) p

/-- Euclid's algorithm for polynomials over `GF(2)`. Each step keeps the common divisors of the
pair, so a result of 1 shows that the inputs are coprime whatever the fuel. -/
def polyGcd : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | fuel+1, a, b => if b = 0 then a else polyGcd fuel b (polyMod (a.log2 + 1) a b)

/-- `spread` of `field.rs`: the carry-less square, bits of `a` moved to even positions. -/
def spread (a : Nat) : Nat :=
  let x := a
  let x := (x ||| x <<< 32) &&& 0x0000_0000_FFFF_FFFF_0000_0000_FFFF_FFFF
  let x := (x ||| x <<< 16) &&& 0x0000_FFFF_0000_FFFF_0000_FFFF_0000_FFFF
  let x := (x ||| x <<< 8) &&& 0x00FF_00FF_00FF_00FF_00FF_00FF_00FF_00FF
  let x := (x ||| x <<< 4) &&& 0x0F0F_0F0F_0F0F_0F0F_0F0F_0F0F_0F0F_0F0F
  let x := (x ||| x <<< 2) &&& 0x3333_3333_3333_3333_3333_3333_3333_3333
  (x ||| x <<< 1) &&& 0x5555_5555_5555_5555_5555_5555_5555_5555

/-- `reduce` of `field.rs`, with the wrapping 64-bit shifts masked. -/
def reduce (p : Nat) : Nat :=
  let word := 2^64 - 1
  let lo := p &&& word
  let hi := (p >>> 64) &&& word
  let spill := (hi >>> 63) ^^^ (hi >>> 61) ^^^ (hi >>> 60)
  let v := hi ^^^ spill
  lo ^^^ v ^^^ ((v <<< 1) &&& word) ^^^ ((v <<< 3) &&& word) ^^^ ((v <<< 4) &&& word)

/-- `K::square` of `field.rs`, iterated. -/
def rustFrob : Nat → Nat → Nat
  | 0, a => a
  | k+1, a => reduce (spread (rustFrob k a))

set_option maxRecDepth 100000 in
private theorem orbit_check :
    frob 64 2 = 2 ∧ ((List.range 64).map fun k => frob k 2).Nodup ∧
      polyGcd 130 modulus (frob 32 2 ^^^ 2) = 1 ∧ (∀ k < 65, frob k 2 < 2^64) := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem rust_check :
    (List.range 65).map (fun k => rustFrob k 2) = (List.range 65).map (fun k => frob k 2) := by
  decide +kernel

/-- In `K`, `x^(2^64) = x`, the 64 conjugates `x^(2^k)` for `k < 64` are distinct, and
`gcd(x^64 + x^4 + x^3 + x + 1, x^(2^32) + x) = 1`, computed from the remainder of `x^(2^32)`.
The first and the third are the two conditions of Rabin's irreducibility test for degree 64.
`ProtocolField.rabin_64` proves that these conditions imply irreducibility, and
`ProtocolField.P64_irreducible` applies it to this modulus. The conjugates stay below `2^64`. -/
theorem gf2_64_orbit_certified :
    frob 64 2 = 2 ∧ ((List.range 64).map fun k => frob k 2).Nodup ∧
      polyGcd 130 modulus (frob 32 2 ^^^ 2) = 1 ∧ (∀ k < 65, frob k 2 < 2^64) :=
  orbit_check

/-- The square of `field.rs`, `reduce ∘ spread`, gives the same orbit as long division. -/
theorem rust_square_orbit :
    (List.range 65).map (fun k => rustFrob k 2) = (List.range 65).map (fun k => frob k 2) :=
  rust_check

end GF64

/-- A multiplicative map from the words of `K` that is injective on them, such as `K ↪ E` with
`E = K[y] / (y^3 + y + 1)`, carries the certified orbit of the generator into `E`. -/
theorem transfer_orbit_hom (ι : Nat → E)
    (hmul : ∀ a b, a < 2^64 → b < 2^64 → ι (GF64.mul a b) = ι a * ι b)
    (hinj : ∀ a b, a < 2^64 → b < 2^64 → ι a = ι b → a = b) :
    frob 64 (ι 2) = ι 2 ∧ ((List.range 64).map fun k => frob k (ι 2)).Nodup := by
  obtain ⟨fix, nd, -, small⟩ := GF64.gf2_64_orbit_certified
  have image : ∀ k < 65, frob k (ι 2) = ι (GF64.frob k 2) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      show sq (frob k (ι 2)) = ι (GF64.mul (GF64.frob k 2) (GF64.frob k 2))
      have b := small k (by omega)
      rw [ih (by omega), hmul _ _ b b]
      rfl
  refine ⟨by rw [image 64 (by decide), fix], ?_⟩
  have same : ((List.range 64).map fun k => frob k (ι 2)) =
      ((List.range 64).map fun k => GF64.frob k 2).map ι := by
    rw [List.map_map]
    exact List.map_congr_left fun k hk => image k (by have := List.mem_range.mp hk; omega)
  rw [same]
  refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun {a b} ha hb ne e => ne ?_) nd)
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
  exact hinj _ _ (small i (by have := List.mem_range.mp hi; omega))
    (small j (by have := List.mem_range.mp hj; omega)) e

/-! ## The weight and completeness -/

/-- The element 0 or 1 of a bit. -/
def bit : Bool → E
  | false => 0
  | true => 1

/-- `eq(r, u) = ∏_n (1 + r_n + u_n)` at a Boolean point, in characteristic two. -/
def eqAt {m : Nat} (r : Fin m → E) (u : Fin m → Bool) : E :=
  prod m fun n => 1 + get r n + get (fun n => bit (u n)) n

/-- The packed word `∑_i x^i w_i` of 64 bits. -/
def pack (x : E) (w : Fin 64 → Bool) : E := sum 64 fun i => pow x i * get (fun i => bit (w i)) i

/-- The slice claims `s_i = ∑_u eq(r, u) w_i(u)` of a Boolean witness over a list of points. -/
def slices {m : Nat} (r : Fin m → E) (cube : List (Fin m → Bool))
    (w : (Fin m → Bool) → Fin 64 → Bool) : Fin 64 → E :=
  fun i => lsum cube fun u => eqAt r u * bit (w u i)

private theorem frob_bit (k : Nat) (c : Bool) : frob k (bit c : E) = bit c := by
  cases c
  · exact frob_zero k
  · exact frob_one k

private theorem frob_get_bit {n : Nat} (k : Nat) (u : Fin n → Bool) (i : Nat) :
    frob k (get (fun j => (bit (u j) : E)) i) = get (fun j => bit (u j)) i := by
  unfold get
  split
  · exact frob_bit k _
  · exact frob_zero k

theorem phi_add (f g : Fin 8 → E) (a b : E) : phi f g (a + b) = phi f g a + phi f g b := by
  rw [phi, phi, phi, ← sum_add]
  apply sum_congr
  intro p _
  rw [ringPsi_add, frob_add, mul_add]

theorem phi_zero (f g : Fin 8 → E) : phi f g 0 = 0 := by
  have psi : ringPsi g 0 = 0 := by
    rw [ringPsi, sum_congr (fun b _ => by rw [frob_zero, mul_zero]), sum_zero]
  rw [phi, sum_congr (fun p _ => by rw [psi, frob_zero, mul_zero]), sum_zero]

theorem phi_lsum {U : Type} (f g : Fin 8 → E) (us : List U) (h : U → E) :
    phi f g (lsum us h) = lsum us fun u => phi f g (h u) := by
  induction us with
  | nil => exact phi_zero f g
  | cons u us ih => show phi f g (h u + _) = _ + _; rw [phi_add, ih]

/-- `Φ` is linear over `GF(2)`. -/
theorem phi_mul_bit (f g : Fin 8 → E) (v : E) (c : Bool) :
    phi f g (v * bit c) = phi f g v * bit c := by
  cases c
  · show phi f g (v * 0) = _ * 0; rw [mul_zero, mul_zero, phi_zero]
  · show phi f g (v * 1) = _ * 1; rw [mul_one, mul_one]

/-- `ring_weight` at a Boolean point is `W(u) = Φ(eq(r, u))`. Only these Boolean values are proved.
The opening evaluates `ring_weight` at other points too. That this is the multilinear extension of
`W` holds because each factor is affine in its own `r'_n`, and is not stated in Lean. -/
theorem ringWeight_eq_phi {m : Nat} (f g : Fin 8 → E) (r : Fin m → E) (u : Fin m → Bool) :
    phi f g (eqAt r u) = ringWeight r (fun n => bit (u n)) (ringCoefficients f g) := by
  rw [phi_eq_coefficients, ringWeight]
  apply sum_congr
  intro k _
  rw [eqAt, frob_prod]
  simp only [frob_add, frob_one, frob_get_bit]

/-- Completeness: the weight `Φ(eq(r, u))` against the packed witness gives the target of the
slices, `∑_u W(u) ∑_i x^i w_i(u) = T`, for any list of points. -/
theorem ringWeight_completeness {x : E} (hx : frob 64 x = x) {m : Nat} (f g : Fin 8 → E)
    (r : Fin m → E) (cube : List (Fin m → Bool)) (w : (Fin m → Bool) → Fin 64 → Bool) :
    lsum cube (fun u => phi f g (eqAt r u) * pack x (w u)) =
      ringTarget x (slices r cube w) f g := by
  rw [(ringTarget_eq_expanded hx _ f g).1]
  have each : ∀ i < 64, pow x i * phi f g (get (slices r cube w) i) =
      lsum cube fun u => pow x i * (phi f g (eqAt r u) * get (fun i => bit (w u i)) i) := by
    intro i hi
    have g' : get (slices r cube w) i =
        lsum cube fun u => eqAt r u * get (fun i => bit (w u i)) i := by
      simp only [get, hi, dite_true, slices]
    rw [g', phi_lsum, mul_lsum]
    congr 1
    funext u
    have : get (fun i => (bit (w u i) : E)) i = bit (w u ⟨i, hi⟩) := by
      simp only [get, hi, dite_true]
    rw [this, phi_mul_bit]
  rw [sum_congr each, sum_lsum]
  congr 1
  funext u
  rw [pack, mul_sum]
  apply sum_congr
  intro i _
  ac_rfl

/-! ## Soundness: two linear tests -/

/-- Swap position `j` with position `0`. -/
def swap {n : Nat} (j i : Fin (n+1)) : Fin (n+1) := if i = j then 0 else if i = 0 then j else i

private theorem swap_self {n : Nat} (j : Fin (n+1)) : swap j j = 0 := ite_eq_left rfl

private theorem swap_zero {n : Nat} (j : Fin (n+1)) : swap j 0 = j := by
  unfold swap
  by_cases h : (0 : Fin (n+1)) = j
  · rw [ite_eq_left h, h]
  · rw [ite_eq_right h, ite_eq_left rfl]

private theorem swap_swap {n : Nat} (j i : Fin (n+1)) : swap j (swap j i) = i := by
  by_cases h1 : i = j
  · subst h1; rw [swap_self, swap_zero]
  · by_cases h2 : i = 0
    · subst h2; rw [swap_zero, swap_self]
    · have : swap j i = i := by unfold swap; rw [ite_eq_right h1, ite_eq_right h2]
      rw [this, this]

/-- Take entry `j` out of a vector: the others in the order of `swap j`, and the entry. -/
def pick {A : Type} {n : Nat} (j : Fin (n+1)) : Bijection (Fin (n+1) → A) ((Fin n → A) × A) where
  toFun v := (fun i => v (swap j i.succ), v j)
  invFun y := fun i => Fin.cases (motive := fun _ => A) y.2 y.1 (swap j i)
  left_inv v := funext fun i => by
    have hi : swap j (swap j i) = i := swap_swap j i
    generalize swap j i = m at hi ⊢
    cases m using Fin.cases with
    | zero => rw [swap_zero] at hi; subst hi; rfl
    | succ k => show v (swap j k.succ) = v i; rw [hi]
  right_inv y := by
    refine Prod.ext (funext fun i => ?_) ?_
    · show Fin.cases (motive := fun _ => A) y.2 y.1 (swap j (swap j i.succ)) = y.1 i
      rw [swap_swap]; rfl
    · show Fin.cases (motive := fun _ => A) y.2 y.1 (swap j j) = y.2
      rw [swap_self]; rfl

private theorem pick_self {A : Type} {n : Nat} (j : Fin (n+1)) (t : Fin n → A) (a : A) :
    (pick j).invFun (t, a) j = a := by
  show Fin.cases (motive := fun _ => A) a t (swap j j) = a
  rw [swap_self]; rfl

private theorem pick_other {A : Type} {n : Nat} {j i : Fin (n+1)} (h : i ≠ j) (t : Fin n → A)
    (a a' : A) :
    (pick j).invFun (t, a) i = (pick j).invFun (t, a') i := by
  show Fin.cases (motive := fun _ => A) a t (swap j i) =
    Fin.cases (motive := fun _ => A) a' t (swap j i)
  have ne : swap j i ≠ 0 := fun e => h (by rw [← swap_swap j i, e, swap_zero])
  generalize swap j i = m at ne ⊢
  cases m using Fin.cases with
  | zero => exact absurd rfl ne
  | succ k => rfl

/-- A linear form in a vector is affine in entry `j`. -/
private theorem sum_pick {n : Nat} (j : Fin (n+1)) (t : Fin n → E) (a : E) (w : Nat → E) :
    sum (n+1) (fun i => get ((pick j).invFun (t, a)) i * w i) =
      sum (n+1) (fun i => get ((pick j).invFun (t, 0)) i * w i) + a * w j.val := by
  have at_j : ∀ c : E, get ((pick j).invFun (t, c)) j.val = c := fun c => by
    simp only [get, j.isLt, dite_true, Fin.eta, pick_self]
  rw [sum_single _ j.val j.isLt, sum_single (n+1) j.val j.isLt (fun i => get _ i * w i),
    at_j, at_j, zero_mul, add_zero]
  congr 1
  apply sum_congr
  intro i hi
  by_cases e : i = j.val
  · rw [ite_eq_left e, ite_eq_left e]
  · rw [ite_eq_right e, ite_eq_right e]
    simp only [get, hi, dite_true]
    rw [pick_other (fun h => e (congrArg Fin.val h)) t a 0]

/-- The challenges `f` and `g` of the ring switch. -/
def challenges (field : Space E) : Space ((Fin 8 → E) × (Fin 8 → E)) :=
  Space.prod (Space.pi field 8) (Space.pi field 8)

omit [Char2Field E] in
private theorem challenges_length (field : Space E) :
    (challenges field).points.length = field.points.length ^ 16 := by
  rw [challenges, Space.length_prod, Space.length_pi, ← Nat.pow_add]

/-- The history of the other 14 challenges, then `g_b` and `f_p`. -/
def ringSplit (p b : Fin 8) :
    Bijection ((Fin 8 → E) × (Fin 8 → E)) (((Fin 7 → E) × (Fin 7 → E)) × (E × E)) where
  toFun y := ((((pick p).toFun y.1).1, ((pick b).toFun y.2).1),
    (((pick b).toFun y.2).2, ((pick p).toFun y.1).2))
  invFun z := ((pick p).invFun (z.1.1, z.2.2), (pick b).invFun (z.1.2, z.2.1))
  left_inv y := by
    show ((pick p).invFun ((pick p).toFun y.1), (pick b).invFun ((pick b).toFun y.2)) = y
    rw [(pick p).left_inv, (pick b).left_inv]
  right_inv z := by
    simp only [(pick p).right_inv, (pick b).right_inv]

theorem eval_pair (y a b : E) : eval y [a, b] = a + y * b := by
  show a + y * (b + y * 0) = _
  rw [mul_zero, add_zero]

/-- Block `p` is affine in `g_b`, with coefficient `w_(p,b)`. -/
private theorem inner_pick (x : E) (Δ : Fin 64 → E) (p : Nat) (b : Fin 8) (t : Fin 7 → E) (a : E) :
    inner x Δ p ((pick b).invFun (t, a)) =
      inner x Δ p ((pick b).invFun (t, 0)) + a * block x Δ p b :=
  sum_pick b t a (fun i => block x Δ p i)

/-- The two tests, once block `p` has a nonzero coefficient of `g_b`. The first is `L_p(g)`, linear
in `g_b`. Where it does not vanish, the target is linear in `f_p` with the nonzero coefficient
`L_p(g)^(2^(8p))`. -/
def ringStage [DecidableEq E] (field : Space E) (x : E) (Δ : Fin 64 → E) (p b : Fin 8)
    (hw : block x Δ p b ≠ 0) : TwoStage (challenges field) field where
  History := (Fin 7 → E) × (Fin 7 → E)
  histories := Space.prod (Space.pi field 7) (Space.pi field 7)
  split := ringSplit p b
  first h := [inner x Δ p ((pick b).invFun (h.2, 0)), block x Δ p b]
  second h a := [ringTarget x Δ ((pick p).invFun (h.1, 0)) ((pick b).invFun (h.2, a)),
    outer x Δ p ((pick b).invFun (h.2, a))]
  first_size _ := Nat.le_refl _
  first_nonzero _ all := hw (all _ (List.mem_cons_of_mem _ List.mem_cons_self))
  second_size _ _ := Nat.le_refl _
  second_nonzero h a ne all := by
    refine frob_ne_zero (8 * p.val) (a := inner x Δ p ((pick b).invFun (h.2, a))) ?_
      (all _ (List.mem_cons_of_mem _ List.mem_cons_self))
    rwa [eval_pair, ← inner_pick] at ne

private theorem ringStage_covers [DecidableEq E] (field : Space E) (x : E) (Δ : Fin 64 → E)
    (p b : Fin 8) (hw : block x Δ p b ≠ 0) :
    (ringStage field x Δ p b hw).Covers (fun fg => decide (ringTarget x Δ fg.1 fg.2 = 0)) := by
  intro h a c bad
  right
  have e := of_decide_eq_true bad
  change ringTarget x Δ ((pick p).invFun (h.1, c)) ((pick b).invFun (h.2, a)) = 0 at e
  rw [ringTarget_blocks] at e
  show eval c [_, _] = 0
  rw [eval_pair, ringTarget_blocks]
  exact (sum_pick p h.1 c (fun q => outer x Δ q ((pick b).invFun (h.2, a)))).symm.trans e

/-- Exact count: a nonzero difference of slices gives a zero target for at most
`(2 |E| - 1) |E|^14` of the `|E|^16` challenge vectors. -/
theorem ring_switch_bad_count [DecidableEq E] (field : Space E) {x : E} (hx : frob 64 x = x)
    (hd : ((List.range 64).map fun k => frob k x).Nodup) {Δ : Fin 64 → E} (hΔ : ∃ i, Δ i ≠ 0) :
    (challenges field).points.countP (fun fg => decide (ringTarget x Δ fg.1 fg.2 = 0)) ≤
      (2 * field.points.length - 1) * field.points.length ^ 14 := by
  obtain ⟨p, b, -, hw⟩ := moore_row_survives hx hd hΔ
  have := (ringStage field x Δ p b hw).count_le _ (ringStage_covers field x Δ p b hw)
  refine Nat.le_trans this (Nat.le_of_eq ?_)
  show (Space.prod (Space.pi field 7) (Space.pi field 7)).points.length * _ = _
  rw [Space.length_prod, Space.length_pi, ← Nat.pow_add, Nat.mul_comm]

/-- The same as a fraction: at most `2 / |E|`. -/
theorem ring_switch_bad_fraction [DecidableEq E] (field : Space E) {x : E} (hx : frob 64 x = x)
    (hd : ((List.range 64).map fun k => frob k x).Nodup) {Δ : Fin 64 → E} (hΔ : ∃ i, Δ i ≠ 0) :
    (challenges field).points.countP (fun fg => decide (ringTarget x Δ fg.1 fg.2 = 0)) *
      field.points.length ≤ 2 * (challenges field).points.length := by
  rw [challenges_length]
  refine Nat.le_trans (Nat.mul_le_mul_right _ (ring_switch_bad_count field hx hd hΔ)) ?_
  generalize field.points.length = n
  have e : n ^ 16 = n * n ^ 14 * n := by
    show n ^ (14 + 1 + 1) = _
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm (n ^ 14) n]
  rw [e, ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))

/-- The root event form: one test of degree one in `g_b`, one in `f_p`. Their union covers every
challenge vector with a zero target, and `roots_union_bound` charges `1 + 1 = 2`, the terms
`"ring switch": 2` and `"index ring switch": 2` of `soundcalc`. -/
theorem ring_switch_root_events [DecidableEq E] (field : Space E) {x : E} (hx : frob 64 x = x)
    (hd : ((List.range 64).map fun k => frob k x).Nodup) {Δ : Fin 64 → E} (hΔ : ∃ i, Δ i ≠ 0) :
    ∃ events : List (RootEvent (challenges field) field),
      events.map RootEvent.degree = [1, 1] ∧
      (∀ fg, ringTarget x Δ fg.1 fg.2 = 0 → events.any (fun e => e.bad fg) = true) ∧
      (challenges field).points.countP (fun fg => decide (ringTarget x Δ fg.1 fg.2 = 0)) *
        field.points.length ≤
          (events.map RootEvent.degree).sum * (challenges field).points.length := by
  obtain ⟨p, b, -, hw⟩ := moore_row_survives hx hd hΔ
  let t := ringStage field x Δ p b hw
  refine ⟨t.events, t.events_degree,
    fun fg e => t.events_cover _ (ringStage_covers field x Δ p b hw)
    fg (decide_eq_true e), ?_⟩
  exact t.union_bound _ (ringStage_covers field x Δ p b hw)

/-- Soundness for false slices: if the claimed slices `s'` differ from the true slices `s`, the
two targets agree for at most `2 / |E|` of the challenges. -/
theorem ring_switch_sound [DecidableEq E] (field : Space E) {x : E} (hx : frob 64 x = x)
    (hd : ((List.range 64).map fun k => frob k x).Nodup) {s s' : Fin 64 → E}
    (hs : ∃ i, s i ≠ s' i) :
    (challenges field).points.countP (fun fg => decide (ringTarget x s' fg.1 fg.2 =
      ringTarget x s fg.1 fg.2)) * field.points.length ≤ 2 * (challenges field).points.length := by
  have hΔ : ∃ i, (fun i => s' i + s i) i ≠ 0 := by
    obtain ⟨i, hi⟩ := hs
    exact ⟨i, fun e => hi ((eq_iff_add_eq_zero _ _).mpr (by rw [add_comm]; exact e))⟩
  have same : ∀ fg : (Fin 8 → E) × (Fin 8 → E),
      decide (ringTarget x s' fg.1 fg.2 = ringTarget x s fg.1 fg.2) =
        decide (ringTarget x (fun i => s' i + s i) fg.1 fg.2 = 0) := fun fg =>
    decide_eq_decide.mpr (ringTarget_eq_iff x s' s fg.1 fg.2)
  rw [show (fun fg : (Fin 8 → E) × (Fin 8 → E) =>
      decide (ringTarget x s' fg.1 fg.2 = ringTarget x s fg.1 fg.2)) =
    (fun fg => decide (ringTarget x (fun i => s' i + s i) fg.1 fg.2 = 0)) from funext same]
  exact ring_switch_bad_fraction field hx hd hΔ

/-- The same at the Rust generator: for any injective multiplicative embedding of the words of
`K` into `E`, with `x` the image of the word 2. -/
theorem ring_switch_sound_gen [DecidableEq E] (field : Space E) (ι : Nat → E)
    (hmul : ∀ a b, a < 2^64 → b < 2^64 → ι (GF64.mul a b) = ι a * ι b)
    (hinj : ∀ a b, a < 2^64 → b < 2^64 → ι a = ι b → a = b) {s s' : Fin 64 → E}
    (hs : ∃ i, s i ≠ s' i) :
    (challenges field).points.countP (fun fg => decide (ringTarget (ι 2) s' fg.1 fg.2 =
      ringTarget (ι 2) s fg.1 fg.2)) * field.points.length ≤
        2 * (challenges field).points.length :=
  let ⟨hx, hd⟩ := transfer_orbit_hom ι hmul hinj
  ring_switch_sound field hx hd hs

end GkrKeccak.RingSwitch
