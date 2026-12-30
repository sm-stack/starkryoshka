import GkrKeccak.Char2Field
import GkrKeccak.ZkLayout

namespace GkrKeccak.ZK
open BinarySpace Char2Field

/-- Additivity suffices for translation. The inverse need not be linear here. -/
theorem linear_surjection_bijection {P Y : Type} [BinarySpace P] [BinarySpace Y]
    (T : P → Y) (add : ∀ x y, T (x+y) = T x + T y)
    (S : Y → P) (right : ∀ y, T (S y) = y) (δ : Y) (p : P) :
    let f := Bijection.translate (S δ)
    f.toFun (f.toFun p) = p ∧ T (f.toFun p) = T p + δ :=
  ⟨add_cancel .., (add p (S δ)).trans (congrArg (T p + ·) (right δ))⟩

variable {K E : Type} [Char2Field K] [Char2Field E]

def vanishingPoly (qs : List K) (x : K) := (qs.map fun q => x+q).foldl (· * ·) 1

theorem pad_polynomials_vanish_on_queries (qs : List K) (q : K) (h : q ∈ qs) :
    let p := vanishingPoly qs q
    p = 0 ∧ q*p = 0 ∧ q*q*p = 0 := by
  have vanish : vanishingPoly qs q = 0 := by
    obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp h
    simp only [vanishingPoly, List.map_append, List.map_cons, List.foldl_append,
      List.foldl_cons, add_self, mul_zero]
    clear h
    induction b <;> simp_all only [List.map_cons, List.foldl_cons, zero_mul, List.map_nil,
      List.foldl_nil]
  simp [vanish]

/-- Linear maps in K coordinates. The intermediate extension-field outputs
are split into three base-field coordinates before applying these maps. -/
structure Linear (K I J : Type) [Char2Field K] where
  run : (I → K) → (J → K)
  add : ∀ x y, run (x+y) = run x + run y
  scale : ∀ (k : K) x, run (fun i => k * x i) = fun j => k * run x j

namespace Linear
variable {I J U : Type}

@[simp] theorem zero (A : Linear K I J) : A.run 0 = 0 := by
  simpa using A.add 0 0

def comp (B : Linear K J U) (A : Linear K I J) : Linear K I U where
  run x := B.run (A.run x)
  add x y := by rw [A.add, B.add]
  scale k x := by rw [A.scale, B.scale]

-- Applying the same linear solver to every row preserves every zero
-- column functional, in particular each query and each index limb.
private theorem preserve_aux {n : Nat} (A : Linear K (Fin n) J) (T : Linear K I U)
    (j : J) (ids : List (Fin n)) (x : Fin n → I → K)
    (support : ∀ a, a ∉ ids → x a = 0) (ker : ∀ a, T.run (x a) = 0) :
    T.run (fun i => A.run (fun a => x a i) j) = 0 := by
  induction ids generalizing x with
  | nil =>
    have h (a) := support a (by simp)
    simp [h]
    change T.run (fun _ => A.run 0 j) = 0
    rw [A.zero]
    exact T.zero
  | cons a ids ih =>
    let rest := fun b => if b = a then (0 : I → K) else x b
    let unit := fun b => if b = a then (1 : K) else 0
    have supp (b) (hb : b ∉ ids) : rest b = 0 := by
      by_cases e : b = a
      · simp [rest,e]
      · simp [rest,e,support b (by simp [hb,e])]
    have kr (b) : T.run (rest b) = 0 := by unfold rest; split <;> simp [ker]
    have decomp (i) : (fun b => x b i) =
        (fun b => x a i * unit b) + (fun b => rest b i) := by
      funext b
      by_cases e : b = a <;> simp [rest, unit, e]
    have eq : (fun i => A.run (fun b => x b i) j) =
        (fun i => A.run unit j * x a i) + (fun i => A.run (fun b => rest b i) j) := by
      funext i
      rw [decomp, A.add, A.scale, add_apply, add_apply, mul_comm]
    rw [eq, T.add, T.scale, ih rest supp kr, ker]
    simp
    rfl

theorem preserve_kernel {n : Nat} (A : Linear K (Fin n) J) (T : Linear K I U)
    (j : J) (x : Fin n → I → K) (ker : ∀ a, T.run (x a) = 0) :
    T.run (fun i => A.run (fun a => x a i) j) = 0 :=
  preserve_aux A T j (List.finRange n) x (fun a h => (h (List.mem_finRange a)).elim) ker

end Linear

abbrev Lane := Fin 32
abbrev Limb := Fin 3
abbrev Coord := Fin 6 × Limb
abbrev Half (n : Nat) := Fin (ZkLayout.width n)
abbrev Row (n : Nat) := Bool × Half n
abbrev Query (qs : List K) := {q : K // q ∈ qs}
abbrev Data (K : Type) (n : Nat) := Lane → Half n → K
abbrev Column (K : Type) (n : Nat) := Row n → K
abbrev Pads (K : Type) (n : Nat) := (Lane → Column K n) × Data K n

variable {n : Nat}

/-- Physical index of a row in column `b` of lane `a`: chunk 4a+2b+h. -/
def chunk (b : Bool) (a : Lane) (row : Row n) : Nat :=
  (4*a.val + 2*b.toNat + row.1.toNat) * ZkLayout.width n + row.2.val

/-- Index of a row within one column. -/
def rowIndex (row : Row n) : Nat := row.1.toNat * ZkLayout.width n + row.2.val

/-- Every cell of a table pair, lane by lane. -/
def cells : List (Bool × Lane × Row n) :=
  (List.finRange 32).flatMap fun a => [false, true].flatMap fun b =>
    [false, true].flatMap fun h => (List.finRange (ZkLayout.width n)).map fun r => (b, a, (h, r))

private theorem chunk_bit (k q r : Nat) (hr : r < 2^k) :
    (q * 2^k + r).testBit k = decide (q % 2 = 1) ∧
      (q * 2^k + r).testBit (k+1) = decide (q / 2 % 2 = 1) := by
  have div : (q * 2^k + r) / 2^k = q := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hr,
      Nat.zero_add]
  constructor
  · rw [Nat.testBit_eq_decide_div_mod_eq, div]
  · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_succ, ← Nat.div_div_eq_div_mul, div]

private theorem quadrant_bits (a : Nat) (b h : Bool) :
    decide ((4*a + 2*b.toNat + h.toNat) % 2 = 1) = h ∧
      decide ((4*a + 2*b.toNat + h.toNat) / 2 % 2 = 1) = b := by
  cases b <;> cases h <;> simp only [Bool.toNat_false, Bool.toNat_true] <;>
    exact ⟨by first | exact decide_eq_true (by omega) | exact decide_eq_false (by omega),
      by first | exact decide_eq_true (by omega) | exact decide_eq_false (by omega)⟩

/-- A zero factor at a bit below `m` zeroes the equality weight. -/
private theorem eq_weight_zero (p : Nat → E) (x j : Nat) : ∀ m, j < m →
    (if x.testBit j then p j else 1 - p j) = 0 → ZkLayout.eqWeight p x m = 0
  | 0, hj, _ => absurd hj (Nat.not_lt_zero _)
  | m+1, hj, h => by
    rw [ZkLayout.eqWeight]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
    · rw [eq_weight_zero p x j m lt h, zero_mul]
    · rw [h, mul_zero]

private theorem eq_weight_congr (p : Nat → E) {x y : Nat} : ∀ m,
    (∀ j, j < m → x.testBit j = y.testBit j) → ZkLayout.eqWeight p x m = ZkLayout.eqWeight p y m
  | 0, _ => rfl
  | m+1, h => by
    rw [ZkLayout.eqWeight, ZkLayout.eqWeight,
      eq_weight_congr p m fun j hj => h j (Nat.lt_succ_of_lt hj), h m (Nat.lt_succ_self m)]

def joinRows (lo hi : Half n → K) : Column K n :=
  fun r => if r.1 then hi r.2 else lo r.2

private theorem join_add (a b c d : Half n → K) :
    joinRows (a+b) (c+d) = joinRows a c + joinRows b d := by
  funext r
  rw [add_apply]
  unfold joinRows
  split <;> rfl

private def dot {I : Type} (ids : List I) (x y : I → K) :=
  ids.foldr (fun a t => x a * y a + t) 0

private theorem dot_add {I : Type} (ids : List I) (x y z : I → K) :
    dot ids (x+y) z = dot ids x z + dot ids y z := by
  induction ids with
  | nil => exact (add_zero _).symm
  | cons a ids ih =>
    change (x+y) a * z a + dot ids (x+y) z =
      (x a * z a + dot ids x z) + (y a * z a + dot ids y z)
    rw [ih, add_apply, add_mul]
    ac_rfl

private theorem dot_scale {I : Type} (ids : List I) (k : K) (x z : I → K) :
    dot ids (fun i => k * x i) z = k * dot ids x z := by
  induction ids with
  | nil => exact (mul_zero _).symm
  | cons a ids ih =>
    change k*x a*z a + dot ids (fun i => k*x i) z = k * (x a*z a + dot ids x z)
    rw [ih, mul_add, mul_assoc]

private theorem dot_append {I : Type} (xs ys : List I) (x y : I → K) :
    dot (xs ++ ys) x y = dot xs x y + dot ys x y := by
  induction xs with
  | nil => exact (zero_add _).symm
  | cons a xs ih =>
    change x a * y a + dot (xs ++ ys) x y = (x a * y a + dot xs x y) + dot ys x y
    rw [ih, add_assoc]

private theorem dot_flatMap {A I : Type} (l : List A) (f : A → List I) (x y : I → K) :
    dot (l.flatMap f) x y = l.foldr (fun a t => dot (f a) x y + t) 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show dot (f a ++ l.flatMap f) x y = dot (f a) x y + l.foldr _ 0
    rw [dot_append, ih]

private theorem dot_map {A I : Type} (l : List A) (g : A → I) (x y : I → K) :
    dot (l.map g) x y = dot l (fun a => x (g a)) (fun a => y (g a)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show x (g a) * y (g a) + dot (l.map g) x y = _
    rw [ih]
    rfl

private theorem dot_zero {I : Type} (l : List I) (x : I → K) : dot l x (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show x a * 0 + dot l x (fun _ => 0) = 0
    rw [ih, mul_zero, add_zero]

private theorem foldr_congr {A : Type} (l : List A) {F G : A → K} (h : ∀ a, F a = G a) :
    l.foldr (fun a t => F a + t) 0 = l.foldr (fun a t => G a + t) 0 := by
  rw [funext h]

def matrix {I J : Type} (ids : List I) (m : I → J → K) : Linear K I J where
  run x j := dot ids x (fun i => m i j)
  add x y := funext fun _ => dot_add ids x y _
  scale k x := funext fun _ => dot_scale ids k x _

/-- State just before a lane fold. The weight array is addressed LSB first. -/
structure LaneState (E : Type) where
  lane : Nat
  scale : E
  weights : Nat → E

def laneState (p : Nat → E) (coins : Fin 6 → E) (lane : Nat) : Nat → LaneState E
  | 0 => ⟨lane, 1, fun a => ZkLayout.eqWeight p a 6⟩
  | j+1 =>
    let s := laneState p coins lane j
    let r := if hj : j < 6 then coins ⟨j,hj⟩ else 0
    ⟨s.lane / 2, s.scale * (if s.lane % 2 = 0 then 1+r else r),
      fun a => s.weights (2*a) + r * (s.weights (2*a) + s.weights (2*a+1))⟩

/-- prover.rs lane_column, including both messages and the final contraction. -/
def laneColumn (p : Nat → E) (coins : Fin 6 → E) (lane : Nat) (j : Fin 13) : E :=
  let s := laneState p coins lane (j.val / 2)
  let a := s.weights (2 * (s.lane / 2))
  let b := s.weights (2 * (s.lane / 2) + 1)
  if j.val = 12 then s.scale
  else if j.val % 2 = 1 then s.scale * (a+b)
  else if s.lane % 2 = 0 then s.scale * a else 0

/-- The first five coordinates are the constants after parity. The sixth
is the complete contraction, all three limbs retained separately per row.
The index contraction uses only low rows. -/
structure Opening (K E : Type) [Char2Field K] [Char2Field E] (l i : Nat) where
  qs : List K
  point : Nat → E
  rs : Linear K (Row (ZkLayout.committed_n l i)) (Query qs)
  maskedPoint : Nat → E
  coins : Fin 6 → E
  η : E

namespace Opening
variable {l i : Nat} (o : Opening K E l i)
local notation "N" => ZkLayout.committed_n l i

def indexPoint := ZkLayout.extend_point o.point i N
def lanePoint (j : Nat) := o.maskedPoint (N-6+j)

variable [Ext3 K E]

private theorem limbs_zero : Ext3.limbs (K := K) (0 : E) = 0 := by
  simpa using Ext3.limbs_add (K := K) (0 : E) 0

def lowWeight : Linear K (Half N) Limb :=
  matrix (List.finRange _) fun r => Ext3.limbs (ZkLayout.eqWeight o.indexPoint r.val (N-7))

/-- Split the six extension coordinates at offsets 2,4,6,8,10,12 into K limbs. -/
def laneMap (parity : Bool) : Linear K Lane Coord :=
  matrix (List.finRange 32) fun a c =>
    let j : Fin 13 := ⟨2*(c.1.val+1), Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 c.1.isLt)⟩
    Ext3.limbs (laneColumn o.lanePoint o.coins (2*a.val + parity.toNat) j) c.2

def even := o.laneMap false
def odd := o.laneMap true

def masked : Linear K (Lane × Half N) Limb :=
  matrix ((List.finRange 32).flatMap fun a => (List.finRange _).map fun r => (a,r)) fun j =>
    Ext3.limbs (ZkLayout.eqWeight o.maskedPoint (chunk false j.1 (true, j.2)) N)

def indexValue (v : Bool × Lane × Limb → K) : E :=
  let term := fun b (a : Lane) =>
    let address := 2*a.val + Bool.toNat b
    let lane := fun j => o.indexPoint (N-6+j)
    Ext3.fromLimbs (fun c => v (b,a,c)) * ZkLayout.eqWeight lane address 6
  (List.finRange 32).foldr (fun a z => term false a + term true a + z) 0

def weight : Linear K (Row N) Limb where
  run v := o.lowWeight.run (fun r => v (false,r))
  add x y := o.lowWeight.add (fun r => x (false,r)) (fun r => y (false,r))
  scale k x := o.lowWeight.scale k (fun r => x (false,r))

def lowQuery (u : Half N → K) := o.rs.run (joinRows u 0)

def combination (basis : Limb → Half N → K) (a : Limb → K) (r : Half N) :=
  a 0 * basis 0 r + a 1 * basis 1 r + a 2 * basis 2 r

/-- Explicit good-event certificates for the fixed challenges. `highRow` and
`evenLane` make the masked point select the witness quadrant (`table_claim`,
`row_sum_upper`), and `minIndex` keeps the index point off it. Interpolation
is on query values, so repeated queries share a coordinate. The two rank
tests are right inverses on three and eighteen K coordinates respectively.
Rust checks the parameter ranges and row budget under which such
certificates exist; the proofs use only the certificates. -/
structure BatchGuard where
  minIndex : 16 ≤ i
  highRow : o.maskedPoint (N-7) = 1
  evenLane : o.lanePoint 0 = 0
  nonzero : ∀ j, o.coins j ≠ 0
  factors : ∀ j : Fin 6, o.lanePoint j.val ≠ 1 ∧ o.lanePoint j.val + o.coins j ≠ 1
  interpolate : (Query o.qs → K) → Half N → K
  rs_right : ∀ y, o.lowQuery (interpolate y) = y
  basis : Limb → Half N → K
  encode_basis : ∀ q : Query o.qs,
    let p := vanishingPoly o.qs q.val
    o.lowQuery (basis 0) q = p ∧ o.lowQuery (basis 1) q = q.val*p ∧
    o.lowQuery (basis 2) q = q.val*q.val*p
  rowSolve : (Limb → K) → Limb → K
  pad_rank : ∀ y, o.lowWeight.run (combination basis (rowSolve y)) = y
  laneSolve : Linear K Coord Lane
  lane_guard : ∀ y, o.odd.run (laneSolve.run y) = y

variable (g : o.BatchGuard)

/-- With the remaining equality weights absorbed into the two endpoints,
the constant is (1+p)u and the quadratic coefficient is u+v. Folding
both factors at r gives (1+p+r)(u+r(u+v)). -/
inductive FoldTrace (c : Fin 6 → E) : List (Fin 6) → E → E → List (E × E) → Prop where
  | done (z) : FoldTrace c [] z z []
  | round {j : Fin 6} {js z rest} (u v : E)
      (constant : c j = (1 + o.lanePoint j.val) * u)
      (next : FoldTrace c js ((1 + o.lanePoint j.val + o.coins j) *
        (u + o.coins j * (u+v))) z rest) :
      FoldTrace c (j :: js) (u + o.lanePoint j.val * (u+v)) z ((c j, u+v) :: rest)

/-- Work backwards from the contracted table. No division by p is used,
so this also recovers the first pair at the parity coordinate p = 0. -/
def recover (c : Fin 6 → E) (z : E) : List (Fin 6) → E × List (E × E)
  | [] => (z, [])
  | j :: js =>
    let (after, rest) := recover c z js
    let p := o.lanePoint j.val
    let r := o.coins j
    let u := (1+p)⁻¹ * c j
    let q := r⁻¹ * (u + (1+p+r)⁻¹ * after)
    (u + p*q, (c j, q) :: rest)

private theorem undoFactor (a b : E) (h : a ≠ 0) : a⁻¹ * (a*b) = b := by
  rw [← mul_assoc, mul_comm _ a, mul_inv_cancel a h, one_mul]

include g in
theorem recover_fold_messages {c : Fin 6 → E} {js start z msgs}
    (trace : o.FoldTrace c js start z msgs) :
    o.recover c z js = (start, msgs) := by
  induction trace with
  | done => rfl
  | @round j js z rest u v hc _ ih =>
    have nz (x : E) (h : x ≠ 1) : 1+x ≠ 0 :=
      fun e => h (add_left_cancel (e.trans (add_self 1).symm))
    have h := nz _ (g.factors j).1
    have k := nz _ (g.factors j).2
    rw [← add_assoc] at k
    rw [recover, ih]
    simp only [hc, undoFactor _ _ h, undoFactor _ _ k, ← add_assoc u u,
      add_self, zero_add, undoFactor _ _ (g.nonzero j)]

omit [Ext3 K E] in
private theorem low_add (x y : Half N → K) :
    o.lowQuery (x+y) = o.lowQuery x + o.lowQuery y := by
  unfold lowQuery
  rw [← o.rs.add, ← join_add, add_zero]

omit [Ext3 K E] in
private theorem low_scale (k : K) (x : Half N → K) :
    o.lowQuery (fun r => k*x r) = fun j => k * o.lowQuery x j := by
  unfold lowQuery
  rw [← o.rs.scale]
  congr 1
  funext r
  simp [joinRows]
  split <;> simp

private theorem combination_zero (a : Limb → K) :
    o.lowQuery (combination g.basis a) = 0 := by
  have z (j : Limb) (hj : j = 0 ∨ j = 1 ∨ j = 2) : o.lowQuery (g.basis j) = 0 := by
    funext q
    have ⟨p,x,y⟩ := pad_polynomials_vanish_on_queries o.qs q.val q.property
    have ⟨u,v,w⟩ := g.encode_basis q
    rcases hj with rfl | rfl | rfl
    · exact u.trans p
    · exact v.trans x
    · exact w.trans y
  change o.lowQuery (((fun r => a 0 * g.basis 0 r) + (fun r => a 1 * g.basis 1 r) :
    Half N → K) + fun r => a 2 * g.basis 2 r) = 0
  rw [low_add, low_add, low_scale, low_scale, low_scale, z 0 (by simp), z 1 (by simp), z 2 (by simp)]
  funext q
  simp

/-- Interpolate the high rows first. Correct the resulting index contraction
by a linear combination of the three vanishing polynomials. -/
def fixRow (w : Half N → K) : Half N → K :=
  let u := g.interpolate (o.rs.run (joinRows 0 w))
  u + combination g.basis (g.rowSolve (o.lowWeight.run u))

theorem row_compensation (w : Half N → K) :
    let v := joinRows (o.fixRow g w) w
    o.rs.run v = 0 ∧ o.weight.run v = 0 := by
  let u := g.interpolate (o.rs.run (joinRows 0 w))
  have eq : joinRows (o.fixRow g w) w =
      joinRows (o.fixRow g w) 0 + joinRows 0 w := by rw [← join_add, add_zero, zero_add]
  constructor
  · rw [eq, o.rs.add]
    change o.lowQuery (o.fixRow g w) + _ = _
    unfold fixRow
    rw [low_add, combination_zero, add_zero, g.rs_right, add_self]
  · change o.lowWeight.run (u + combination g.basis (g.rowSolve (o.lowWeight.run u))) = 0
    rw [o.lowWeight.add, g.pad_rank, add_self]

abbrev TablePair (K : Type) (n : Nat) := Bool → Lane → Column K n

def table (w : Data K n) (p : Pads K n) : TablePair K n
  | false, a => joinRows (p.2 a) (w a)
  | true, a => p.1 a

def laneInput (t : TablePair K n) (b : Bool) (r : Row n) : Lane → K := fun a => t b a r

def folds (t : TablePair K N) (r : Row N) : Coord → K :=
  o.even.run (laneInput t false r) + o.odd.run (laneInput t true r)

/-- Apply one common K-linear solver at every row, including unqueried rows. -/
def repair (d : Data K N) : Pads K N :=
  let even := fun a => joinRows (o.fixRow g (d a)) (d a)
  (fun a r => g.laneSolve.run (o.even.run (fun b => even b r)) a,
   fun a => o.fixRow g (d a))

theorem lane_compensation (d : Data K N) :
    let v := table d (o.repair g d)
    (∀ b a, o.rs.run (v b a) = 0 ∧ o.weight.run (v b a) = 0) ∧
    ∀ r, o.folds v r = 0 := by
  let even := fun a => joinRows (o.fixRow g (d a)) (d a)
  constructor
  · intro b a
    cases b with
    | false => exact o.row_compensation g (d a)
    | true =>
      let lift := g.laneSolve.comp o.even
      exact ⟨lift.preserve_kernel o.rs a even (fun j => (o.row_compensation g (d j)).1),
        lift.preserve_kernel o.weight a even (fun j => (o.row_compensation g (d j)).2)⟩
  · intro r
    let y := o.even.run (fun b => even b r)
    change y + o.odd.run (g.laneSolve.run y) = 0
    rw [g.lane_guard, add_self]

def cross (w : Data K N) (a : Lane) (c : Limb) : K :=
  let p := ZkLayout.extend_point o.point i N
  let term := fun r : Half N =>
    let addr := (4*a.val + 1) * ZkLayout.width N + r.val
    w a r * Ext3.limbs (K := K) (ZkLayout.eqWeight p addr N) c
  (List.finRange (ZkLayout.width N)).foldr (fun r acc => term r + acc) 0

/-- Each secret word is at a physical 4g+1 chunk, even when the public
table uses stride two. This is the actual Phase 1 equality-weight lemma. -/
theorem index_cross_zero (il : 16 ≤ i) (w : Data K N) (a : Lane) : o.cross w a = 0 := by
  have hz : Ext3.limbs (K := K) (0 : E) = 0 := by
    simpa using Ext3.limbs_add (K := K) (0 : E) 0
  have kill (r : Half N) :
      ZkLayout.eqWeight (ZkLayout.extend_point o.point i N)
        ((4*a.val + 1) * ZkLayout.width N + r.val) N = 0 := by
    apply (ZkLayout.extend_point_annihilates_witness_quadrants
      zero_mul mul_zero l i il o.point _ ?_).2
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (show 0 < ZkLayout.width N from Nat.two_pow_pos _), Nat.div_eq_of_lt r.isLt]
    rw [Nat.zero_add, Nat.mul_add_mod]
  funext c
  unfold cross
  induction List.finRange (ZkLayout.width N) <;> simp_all only [List.foldr_nil, List.foldr_cons,
    zero_apply, mul_zero, zero_add]

def claim (w : Data K N) : E := Ext3.fromLimbs (o.masked.run (fun j => w j.1 j.2))

/-- The masked evaluation of every cell of a table pair, in K limbs. -/
def full : Linear K (Bool × Lane × Row N) Limb :=
  matrix cells fun j => Ext3.limbs (ZkLayout.eqWeight o.maskedPoint (chunk j.1 j.2.1 j.2.2) N)

/-- The claim the prover sends: the whole table pair at the masked point. -/
def tableClaim (t : TablePair K N) : E := Ext3.fromLimbs (o.full.run fun j => t j.1 j.2.1 j.2.2)

private theorem committed_ge (il : 16 ≤ i) : 7 ≤ N :=
  Nat.le_trans (by omega) (Nat.le_max_right _ (i+1))

include g in
/-- `highRow` zeroes the pad half of every column and `evenLane` the whole
pad column of every lane, so only the witness quadrant reaches the claim. -/
theorem table_claim (w : Data K N) (p : Pads K N) : o.tableClaim (table w p) = o.claim w := by
  have hN : 7 ≤ N := committed_ge g.minIndex
  have zero (b : Bool) (a : Lane) (h : Bool) (r : Half N) (hb : h = false ∨ b = true) :
      Ext3.limbs (K := K) (ZkLayout.eqWeight o.maskedPoint (chunk b a (h, r)) N) = 0 := by
    have bits := chunk_bit (N-7) (4*a.val + 2*b.toNat + h.toNat) r.val r.isLt
    have ⟨bh, bb⟩ := quadrant_bits a.val b h
    suffices ZkLayout.eqWeight o.maskedPoint (chunk b a (h, r)) N = 0 by rw [this, limbs_zero]
    rcases hb with rfl | rfl
    · have t : (chunk b a (false, r)).testBit (N-7) = false := bits.1.trans bh
      apply eq_weight_zero _ _ (N-7) N (by omega)
      rw [t, g.highRow]
      exact (sub_eq_add 1 1).trans (add_self 1)
    · have t : (chunk true a (h, r)).testBit (N-7+1) = true := bits.2.trans bb
      apply eq_weight_zero _ _ (N-7+1) N (by omega)
      rw [t, show N - 7 + 1 = N - 6 by omega]
      exact g.evenLane
  unfold tableClaim claim
  congr 1
  funext c
  change dot _ _ _ = dot _ _ _
  unfold cells
  rw [dot_flatMap, dot_flatMap]
  apply foldr_congr
  intro a
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, dot_append, dot_map,
    zero _ _ false _ (.inl rfl), zero true _ _ _ (.inr rfl), zero_apply, dot_zero,
    zero_add, add_zero]
  rfl

-- Retain the entire contraction per lane before the public index weighting.
def indexRows (w : Data K N) (p : Pads K N) (j : Bool × Lane × Limb) : K :=
  o.weight.run (table w p j.1 j.2.1) j.2.2 +
    if j.1 then 0 else o.cross w j.2.1 j.2.2

/-- Contract one of the six retained coordinates against the first row
kernel, over both halves of every row. -/
def rowSum (f : Row N → Coord → K) (j : Fin 6) : E :=
  (List.finRange (ZkLayout.width N)).foldr (fun r z =>
    Ext3.fromLimbs (fun c => f (false,r) (j,c)) *
      ZkLayout.eqWeight o.maskedPoint (rowIndex (false, r)) (N-6) +
    Ext3.fromLimbs (fun c => f (true,r) (j,c)) *
      ZkLayout.eqWeight o.maskedPoint (rowIndex (true, r)) (N-6) + z) 0

include g in
/-- `highRow` zeroes the lower half, so only the upper half contributes. -/
theorem row_sum_upper (f : Row N → Coord → K) (j : Fin 6) :
    o.rowSum f j = (List.finRange (ZkLayout.width N)).foldr (fun r z =>
      Ext3.fromLimbs (fun c => f (true,r) (j,c)) *
        ZkLayout.eqWeight o.maskedPoint r.val (N-7) + z) 0 := by
  have hN : 7 ≤ N := committed_ge g.minIndex
  have e6 : N - 6 = N - 7 + 1 := by omega
  have half (h : Bool) (r : Half N) : (rowIndex (h, r)).testBit (N-7) = h :=
    (chunk_bit (N-7) h.toNat r.val r.isLt).1.trans (by cases h <;> rfl)
  have low (r : Half N) : ZkLayout.eqWeight o.maskedPoint (rowIndex (false, r)) (N-6) = 0 := by
    rw [e6]
    apply eq_weight_zero _ _ (N-7) _ (Nat.lt_succ_self _)
    rw [half, g.highRow]
    exact (sub_eq_add 1 1).trans (add_self 1)
  have high (r : Half N) : ZkLayout.eqWeight o.maskedPoint (rowIndex (true, r)) (N-6) =
      ZkLayout.eqWeight o.maskedPoint r.val (N-7) := by
    rw [e6, ZkLayout.eqWeight, half, g.highRow, ite_eq_left rfl, mul_one]
    apply eq_weight_congr
    intro k hk
    show (1 * 2^(N-7) + r.val).testBit k = _
    rw [Nat.one_mul]
    exact Nat.testBit_two_pow_add_gt hk r.val
  unfold rowSum
  simp only [low, high, mul_zero, zero_add]

def leftMessages (f : Row N → Coord → K) (target : E) : List (E × E) :=
  let js := List.finRange 6
  let c := fun j : Fin 6 => if j.val = 0 then target else o.rowSum f ⟨j.val-1,
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
  let scale := js.foldr (fun j z => (1 + o.lanePoint j.val + o.coins j) * z) 1
  (o.recover c (o.rowSum f 5 * scale) js).2

/-- The second kernel has a separate contraction in each lane. Use its
own lane point with the same six coins and the public batching scalar. -/
def mixedMessages (f : Row N → Coord → K) (target : E)
    (v : Bool × Lane × Limb → K) : List (E × E) :=
  let point := fun j => o.indexPoint (N-6+j)
  let term := fun (j : Fin 13) (b : Bool) (a : Lane) =>
    Ext3.fromLimbs (fun k => v (b,a,k)) * laneColumn point o.coins (2*a.val+b.toNat) j
  let right := fun j => (List.finRange 32).foldr
    (fun a z => term j false a + term j true a + z) 0
  (o.leftMessages f target).zipWith (fun pair (j : Fin 6) =>
    have h := Nat.mul_le_mul_left 2 j.isLt
    (pair.1 + o.η * right ⟨2*j.val, Nat.lt_succ_of_le (Nat.le_trans
      (Nat.mul_le_mul_left 2 (Nat.le_of_lt j.isLt)) (Nat.le_refl 12))⟩,
     pair.2 + o.η * right ⟨2*j.val+1, Nat.lt_succ_of_le (Nat.le_trans
      (Nat.le_succ (2*j.val+1)) h)⟩)) (List.finRange 6)

structure View (K E : Type) (n : Nat) (qs : List K) where
  queries : Bool → Lane → Query qs → K
  folded : Row n → Coord → K
  contractions : Bool × Lane × Limb → K
  maskedClaim : E
  indexClaim : E
  messages : List (E × E)

def view (w : Data K N) (p : Pads K N) : View K E N o.qs :=
  ⟨fun b a => o.rs.run (table w p b a), o.folds (table w p),
    o.indexRows w p, o.tableClaim (table w p), o.indexValue (o.indexRows w p),
    o.mixedMessages (o.folds (table w p)) (o.tableClaim (table w p)) (o.indexRows w p)⟩

private theorem table_add (w d : Data K n) (p q : Pads K n) :
    table (w+d) (p+q) = table w p + table d q := by
  funext b a
  cases b with
  | true => rfl
  | false => exact join_add (p.2 a) (q.2 a) (w a) (d a)

private theorem folds_add (v t : TablePair K N) :
    o.folds (v+t) = o.folds v + o.folds t := by
  funext r
  have eq (b) : laneInput (v+t) b r = laneInput v b r + laneInput t b r := rfl
  rw [add_apply, folds, folds, folds, eq, eq, o.even.add, o.odd.add]
  ac_rfl

def padShift (w v : Data K N) : Bijection (Pads K N) (Pads K N) :=
  Bijection.translate (o.repair g (w + v))

/-- First interpolate and cancel the three per-lane index limbs. Then
repair all six extension coordinates rowwise. No inverse of the entire
observation map is assumed. The same pads work for the full joint view. -/
theorem kernel_complement_blinding (w v : Data K N) (target : E)
    (hw : o.claim w = target) (hv : o.claim v = target) (p : Pads K N) :
    o.view w p = o.view v ((o.padShift g w v).toFun p) := by
  let d := w+v
  let q := o.repair g d
  have tv : table v (p+q) = table w p + table d q := by
    rw [← table_add, show w+d = v from by unfold d; rw [← add_assoc, add_self, zero_add]]
  obtain ⟨zero, folded⟩ := o.lane_compensation g d
  change ∀ b a, o.rs.run (table d q b a) = 0 ∧ o.weight.run (table d q b a) = 0 at zero
  have fq : o.folds (table v (p+q)) = o.folds (table w p) := by
    rw [tv, o.folds_add, show o.folds (table d q) = 0 from funext folded, add_zero]
  have idx : o.indexRows v (p+q) = o.indexRows w p := by
    funext j
    simp only [indexRows, tv, add_apply, o.weight.add, (zero _ _).2,
      o.index_cross_zero g.minIndex, zero_apply, add_zero]
  change o.view w p = o.view v (p+q)
  unfold view
  rw [idx, fq, o.table_claim g w p, o.table_claim g v (p+q), hw, hv]
  congr 1
  funext b a
  simp only [tv, add_apply, o.rs.add, (zero _ _).1, add_zero]

end Opening
end GkrKeccak.ZK
