import Rvm.Reflect.Permutation

/-! Replaying the chips of a row.

Each check is one method of `Chips` in `core/rvm/src/air.rs`, or the part of `evaluate_with` for
a chip that has none. The cells of its equations are batched at the end, so a theorem here
first gives the value of each equation and then uses `checkBatch_sound`. The third permutation
row is in `Rvm.Reflect.ThirdRow`. -/
noncomputable section

namespace Rvm.Reflect

open Replay Chips
open Lean.Grind (Semiring)

/-- The cells of the sixteen ports. -/
def Ports (a : Assignment) (ports : List Nat) (m : Nat → Ef) : Prop :=
  ∀ k < 16, a (nth 0 ports k) = port m k

section
variable (p : FullProgram) (l : Layout)

/-- All ports of a row. -/
def checkPorts (c : AirCells) : Replay (List Nat) :=
  checkList (fun k => checkTriple p l c.main (3 * k)) 16 0

/-! ## Rows with free wiring -/

/-- Gate lanes. -/
def checkGateLane (q : Nat → Nat) (i : Nat) : Replay Nat := do
  let d ← checkSub p l (q (4 * i + 2)) (q (4 * i + 3))
  checkFma p l (q (4 * i)) (q (4 * i + 1)) d

def checkGateRow (alphas ports : List Nat) : Replay Nat := do
  let e ← checkList (checkGateLane p l fun i => nth 0 ports i) 4 0
  checkBatch p l alphas 0 e

/-- Dot lanes. `less` is the cell of minus one. -/
def checkDotLane (less : Nat) (q : Nat → Nat) (i : Nat) : Replay Nat := do
  let last ← checkMul p l less (q (8 * i + 7))
  let start ← checkSum p l [q (8 * i + 6), last]
  checkDot p l [(q (8 * i), q (8 * i + 1)), (q (8 * i + 2), q (8 * i + 3)),
    (q (8 * i + 4), q (8 * i + 5))] start

def checkDotRow (less : Nat) (alphas ports : List Nat) : Replay Nat := do
  let e ← checkList (checkDotLane p l less fun i => nth 0 ports i) 2 0
  checkBatch p l alphas 0 e

/-- `Chips::sboxes`: two equations for each of `n` lanes from lane `i` on. -/
def checkSboxLanes (less : Nat) (c : AirCells) (q : Nat → Nat) : Nat → Nat → Replay (List Nat)
  | 0, _ => pure []
  | n + 1, i => do
    let x ← checkSum p l [q i, q (4 + i)]
    let cube ← checkTriple p l c.main (36 + 3 * i)
    let minus ← checkMul p l less x
    let square ← checkMul p l x x
    let e₀ ← checkFma p l minus square cube
    let square ← checkMul p l cube cube
    let e₁ ← checkFma p l minus square (q (8 + i))
    let rest ← force (i + 1) (checkSboxLanes less c q n)
    pure (e₀ :: e₁ :: rest)

def checkSboxRow (alphas ports : List Nat) (c : AirCells) : Replay Nat := do
  let less ← checkConst p l 18446744069414584320
  let e ← checkSboxLanes p l less c (fun i => nth 0 ports i) 4 0
  checkBatch p l alphas 0 e

/-- Minus the fixed value `i`, `Circuit::constant`. -/
def checkFixedValue : Nat → Replay Nat
  | 0 => pure 0
  | 1 => checkConst p l 18446744069414584320
  | 2 => do
    let x ← checkConst p l 18446744069414584320
    checkDot p l [(x, 2), (0, 3)] 0
  | _ => do
    let y ← checkConst p l 18446744069414584320
    checkDot p l [(0, 2), (y, 3)] 0

def checkFixedRow (alphas ports : List Nat) : Replay Nat := do
  let e ← checkList (fun i => do
    let c ← checkFixedValue p l i
    checkSum p l [nth 0 ports i, c]) 4 0
  checkBatch p l alphas 0 e

def checkConstantRow (alphas ports : List Nat) (c : AirCells) : Replay Nat := do
  let e ← checkList (fun k => checkSub p l (nth 0 ports k) (c.main (3 * k))) 16 0
  checkBatch p l alphas 0 e

/-! ## Equality rows -/

/-- One factor of a step, `w (q (x - 1) + 1)`. -/
def checkFactor (less w q x : Nat) : Replay Nat := do
  let d ← checkSum p l [x, less]
  let factor ← checkFma p l q d 1
  checkMul p l w factor

/-- Step `i` of `Chips::equality` from `x` and `w` to `x'` and `w'`, as two equations. -/
def checkEqualityStep (less : Nat) (q : Nat → Nat) (i x w x' w' : Nat) : Replay (Nat × Nat) := do
  let square ← checkMul p l x x
  let v ← checkFactor p l less w (q (2 * i)) x
  let v ← checkFactor p l less v (q (2 * i + 1)) square
  let e₀ ← checkSub p l v w'
  let fourth ← checkMul p l square square
  let e₁ ← checkSub p l fourth x'
  pure (e₀, e₁)

def checkEqualityRow (alphas ports : List Nat) (c : AirCells) : Replay Nat := do
  let q := fun i => nth 0 ports i
  let less ← checkConst p l 18446744069414584320
  let x₁ ← checkTriple p l c.main 36
  let w₁ ← checkTriple p l c.main 45
  let e₀ ← checkEqualityStep p l less q 0 (q 8) (q 9) x₁ w₁
  let x₂ ← checkTriple p l c.main 39
  let w₂ ← checkTriple p l c.main 48
  let e₁ ← checkEqualityStep p l less q 1 x₁ w₁ x₂ w₂
  let x₃ ← checkTriple p l c.main 42
  let w₃ ← checkTriple p l c.main 51
  let e₂ ← checkEqualityStep p l less q 2 x₂ w₂ x₃ w₃
  let e₃ ← checkEqualityStep p l less q 3 x₃ w₃ (q 11) (q 10)
  checkBatch p l alphas 0 [e₀.1, e₀.2, e₁.1, e₁.2, e₂.1, e₂.2, e₃.1, e₃.2]

/-! ## Digit rows -/

/-- `d (d - 1) (d - 2) (d - 3)`. -/
def checkDigit (three two d : Nat) : Replay Nat := do
  let less ← checkSum p l [d, three]
  let w ← checkMul p l d less
  let more ← checkSum p l [w, two]
  checkMul p l w more

/-- The terms of a digit string, `n` digits from digit `i` on. -/
def weighTerms (d : Nat → Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n + 1, i => (4 ^ i, d i) :: weighTerms d n (i + 1)

/-- The flags of the output digits: the products of a digit with its weight, and the equation
of each flag. -/
def checkFlags (less : Nat) (c : AirCells) : Nat → Nat → Replay (List (Nat × Nat) × List Nat)
  | 0, _ => pure ([], [])
  | n + 1, i => do
    let on := c.main (48 + i)
    let w ← checkConst p l (4 ^ (8 + i))
    let v ← checkMul p l w on
    let d ← checkSum p l [on, less]
    let e ← checkMul p l on d
    let rest ← force (i + 1) (checkFlags less c n)
    pure ((v, c.main (14 + i)) :: rest.1, e :: rest.2)

def checkDigitRow (alphas : List Nat) (c : AirCells) : Replay Nat := do
  let m := c.main
  let three ← checkConst p l (minus 3)
  let two ← checkConst p l 2
  let digits ← checkList (fun i => checkDigit p l three two (m (6 + i))) 32 0
  let index ← checkLinear p l (weighTerms (fun i => m (6 + i)) 8 0) 0
  let middle ← checkLinear p l (weighTerms (fun i => m (14 + i)) 8 0) 0
  let high ← checkLinear p l (weighTerms (fun i => m (22 + i)) 16 0) 0
  let e₃₂ ← checkLinear p l [(1, index), (65536, middle), (4294967296, high),
    (18446744069414584320, m 0)] 0
  let ones ← checkConst p l (minus 4294967295)
  let gap ← checkSum p l [high, ones]
  let less ← checkConst p l 18446744069414584320
  let e₃₃ ← checkFma p l gap (m 38) less
  let flags ← checkFlags p l less c 6 0
  let e₃₄ ← checkDot p l (flags.1 ++ [(less, m 3)]) index
  checkBatch p l alphas 0 (digits ++ (e₃₂ :: e₃₃ :: e₃₄ :: (flags.2 ++
    [m 4, m 5, m 54, m 55, m 62, m 63])))

end

/-! ## Soundness -/

section
variable {p : FullProgram} {l : Layout} {words : Nat → Fp} {a : Assignment}
  {s m n : Nat → Ef} {c : AirCells} {alphas ports : List Nat} {alpha : Ef}

theorem checkPorts_sound (h : p.Realizes l words a) (air : c.Have a s m n) :
    (checkPorts p l c).Ensures fun ports => Ports a ports m :=
  (checkList_all (a := a) (g := port m) 16 fun k _ => checkTriple_columns h air.main (3 * k)).mono
    fun _ ⟨_, all⟩ => all

theorem checkGateRow_sound (h : p.Realizes l words a) (powers : Powers a alphas alpha 82)
    (hp : Ports a ports m) : (checkGateRow p l alphas ports).Ensures fun o =>
      a o = batch alpha 4 (gate m) := by
  refine (checkList_all (a := a) (g := gate m) 4 fun i hi => ?_).bind fun e ⟨size, all⟩ =>
    checkBatch_first h powers size (by decide) all
  refine (checkSub_sound h _ _).bind fun d e₁ => (checkFma_sound h _ _ _).mono fun o e₂ => ?_
  unfold Denotes at e₁ e₂
  rw [e₂, e₁, hp _ (by omega), hp _ (by omega), hp _ (by omega), hp _ (by omega)]
  rfl

theorem checkDotRow_sound (h : p.Realizes l words a) (powers : Powers a alphas alpha 82)
    (hp : Ports a ports m) {less : Nat} (hl : a less = -1) :
    (checkDotRow p l less alphas ports).Ensures fun o => a o = batch alpha 2 (Chips.dot m) := by
  refine (checkList_all (a := a) (g := Chips.dot m) 2 fun i hi => ?_).bind fun e ⟨size, all⟩ =>
    checkBatch_first h powers size (by decide) all
  refine (checkMul_sound h _ _).bind fun last e₁ => (cell_two h _ _).bind fun start e₂ =>
    (checkDot_sound h _ _).mono fun o e₃ => ?_
  unfold Denotes at e₁ e₃
  simp only [e₃, pairSum, e₂, e₁, hl, hp (8 * i) (by omega), hp (8 * i + 1) (by omega),
    hp (8 * i + 2) (by omega), hp (8 * i + 3) (by omega), hp (8 * i + 4) (by omega),
    hp (8 * i + 5) (by omega), hp (8 * i + 6) (by omega), hp (8 * i + 7) (by omega), Chips.dot,
    Nat.add_zero]
  grobner

private theorem sbox_lanes (h : p.Realizes l words a) (air : c.Have a s m n)
    (hp : Ports a ports m) {less : Nat} (hl : a less = -1) : ∀ r i, i + r ≤ 4 →
    (checkSboxLanes p l less c (fun i => nth 0 ports i) r i).Ensures fun es =>
      es.length = 2 * r ∧ ∀ k < 2 * r, at' a es k = Chips.sbox m (2 * i + k)
  | 0, _, _ => .pure ⟨rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | r + 1, i, le => by
    simp only [checkSboxLanes, force_eq]
    refine (cell_two h _ _).bind fun x e₁ => ?_
    refine (checkTriple_columns h air.main _).bind fun cube e₂ => ?_
    refine (checkMul_sound h _ _).bind fun minus e₃ => ?_
    refine (checkMul_sound h _ _).bind fun square e₄ => ?_
    refine (checkFma_sound h _ _ _).bind fun o₀ e₅ => ?_
    refine (checkMul_sound h _ _).bind fun square' e₆ => ?_
    refine (checkFma_sound h _ _ _).bind fun o₁ e₇ => ?_
    refine (sbox_lanes h air hp hl r (i + 1) (by omega)).bind fun rest ⟨size, all⟩ =>
      .pure ⟨by rw [List.length_cons, List.length_cons, size]; omega, fun k hk => ?_⟩
    have e₁ : a x = port m i + port m (4 + i) := by rw [e₁, hp _ (by omega), hp _ (by omega)]
    have e₂ : a cube = port m (12 + i) := by
      rw [e₂, port, show 3 * (12 + i) = 36 + 3 * i by omega]
    unfold Denotes at *
    match k with
    | 0 =>
      rw [Nat.add_zero, sbox, show 2 * i / 2 = i by omega, ite_eq_left (by omega)]
      show a o₀ = _
      rw [e₅, e₄, e₃, e₂, e₁, hl]
      grobner
    | 1 =>
      rw [sbox, show (2 * i + 1) / 2 = i by omega, ite_eq_right (by omega)]
      show a o₁ = _
      rw [e₇, e₆, e₃, e₂, e₁, hl, hp _ (by omega)]
      grobner
    | k + 2 =>
      rw [show 2 * i + (k + 2) = 2 * (i + 1) + k by omega]
      exact all k (by omega)

theorem checkSboxRow_sound (h : p.Realizes l words a) (powers : Powers a alphas alpha 82)
    (air : c.Have a s m n) (hp : Ports a ports m) :
    (checkSboxRow p l alphas ports c).Ensures fun o => a o = batch alpha 8 (Chips.sbox m) := by
  refine (checkConst_sound h _).bind fun less e => ?_
  refine (sbox_lanes h air hp (e.trans value_minus_one) 4 0 (by decide)).bind
    fun es ⟨size, all⟩ => checkBatch_first h powers size (by decide) fun i hi => ?_
  rw [all i hi, Nat.mul_zero, Nat.zero_add]

theorem checkFixedRow_sound (h : p.Realizes l words a) (powers : Powers a alphas alpha 82)
    (hp : Ports a ports m) : (checkFixedRow p l alphas ports).Ensures fun o =>
      a o = batch alpha 4 (Chips.fixed m) := by
  have zero := realizes_zero h
  have ⟨u, u2⟩ := realizes_u h
  have values (i : Nat) (hi : i < 4) :
      (checkFixedValue p l i).Ensures fun o => a o = 0 - fixedValue i := by
    match i, hi with
    | 0, _ => exact .pure (by rw [zero]; decide)
    | 1, _ => exact (checkConst_sound h _).mono fun o e => Eq.trans e (by decide)
    | 2, _ =>
      refine (checkConst_sound h _).bind fun x e₁ => (checkDot_sound h _ _).mono fun o e₂ => ?_
      unfold Denotes at e₁ e₂
      simp only [e₂, pairSum, e₁, value_minus_one, zero, u, u2]
      decide
    | 3, _ =>
      refine (checkConst_sound h _).bind fun x e₁ => (checkDot_sound h _ _).mono fun o e₂ => ?_
      unfold Denotes at e₁ e₂
      simp only [e₂, pairSum, e₁, value_minus_one, zero, u, u2]
      decide
  refine (checkList_all (a := a) (g := Chips.fixed m) 4 fun i hi => ?_).bind fun e ⟨size, all⟩ =>
    checkBatch_first h powers size (by decide) all
  refine (values i hi).bind fun v e => (cell_two h _ _).mono fun o e' => ?_
  rw [e', e, hp i (by omega)]
  rfl

theorem checkConstantRow_sound (h : p.Realizes l words a) (powers : Powers a alphas alpha 82)
    (air : c.Have a s m n) (hp : Ports a ports m) :
    (checkConstantRow p l alphas ports c).Ensures fun o =>
      a o = batch alpha 16 (Chips.constant m) := by
  refine (checkList_all (a := a) (g := Chips.constant m) 16 fun i hi => ?_).bind
    fun e ⟨size, all⟩ => checkBatch_first h powers size (by decide) all
  refine (checkSub_sound h _ _).mono fun o e => ?_
  unfold Denotes at e
  rw [e, hp i hi, air.main]
  rfl

/-! ### Equality rows -/

private theorem check_factor (h : p.Realizes l words a) {less : Nat} (hl : a less = -1)
    (w q x : Nat) : (checkFactor p l less w q x).Ensures fun o =>
      a o = a w * (a q * (a x + -1) + 1) := by
  refine (cell_two h _ _).bind fun d e₁ => (checkFma_sound h _ _ _).bind fun f e₂ =>
    (checkMul_sound h _ _).mono fun o e₃ => ?_
  unfold Denotes at e₂ e₃
  rw [e₃, e₂, e₁, hl, realizes_one h]

private theorem equality_step (h : p.Realizes l words a) {less : Nat} (hl : a less = -1)
    (q : Nat → Nat) (i x w x' w' : Nat) :
    (checkEqualityStep p l less q i x w x' w').Ensures fun o =>
      a o.1 = a w * (a (q (2 * i)) * (a x + -1) + 1) *
        (a (q (2 * i + 1)) * (a x * a x + -1) + 1) - a w' ∧
      a o.2 = a x * a x * (a x * a x) - a x' := by
  refine (checkMul_sound h _ _).bind fun square e₁ => ?_
  refine (check_factor h hl _ _ _).bind fun v e₂ => ?_
  refine (check_factor h hl _ _ _).bind fun v' e₃ => ?_
  refine (checkSub_sound h _ _).bind fun o₀ e₄ => ?_
  refine (checkMul_sound h _ _).bind fun fourth e₅ => ?_
  refine (checkSub_sound h _ _).bind fun o₁ e₆ => .pure ⟨?_, ?_⟩
  · unfold Denotes at *
    rw [e₄, e₃, e₂, e₁]
  · unfold Denotes at *
    rw [e₆, e₅, e₁]

theorem checkEqualityRow_sound (h : p.Realizes l words a) (powers : Powers a alphas alpha 82)
    (air : c.Have a s m n) (hp : Ports a ports m) :
    (checkEqualityRow p l alphas ports c).Ensures fun o =>
      a o = batch alpha 8 (Chips.equality m) := by
  have triple' := checkTriple_columns h air.main
  have port' (k : Nat) (hk : k < 16) : a (nth 0 ports k) = port m k := hp k hk
  refine (checkConst_sound h _).bind fun less e => ?_
  have step := equality_step h (e.trans value_minus_one) fun i => nth 0 ports i
  refine (triple' 36).bind fun x₁ hx₁ => (triple' 45).bind fun w₁ hw₁ => ?_
  refine (step 0 _ _ _ _).bind fun e₀ ⟨r₀, r₁⟩ => ?_
  refine (triple' 39).bind fun x₂ hx₂ => (triple' 48).bind fun w₂ hw₂ => ?_
  refine (step 1 _ _ _ _).bind fun e₁ ⟨r₂, r₃⟩ => ?_
  refine (triple' 42).bind fun x₃ hx₃ => (triple' 51).bind fun w₃ hw₃ => ?_
  refine (step 2 _ _ _ _).bind fun e₂ ⟨r₄, r₅⟩ => ?_
  refine (step 3 _ _ _ _).bind fun e₃ ⟨r₆, r₇⟩ => ?_
  refine checkBatch_first h powers rfl (by decide) fun i hi => ?_
  simp only [Nat.reduceMul, Nat.reduceAdd, port' 0 (by decide), port' 1 (by decide),
    port' 2 (by decide), port' 3 (by decide), port' 4 (by decide), port' 5 (by decide),
    port' 6 (by decide), port' 7 (by decide), port' 8 (by decide), port' 9 (by decide),
    port' 10 (by decide), port' 11 (by decide), hx₁, hx₂, hx₃, hw₁, hw₂, hw₃] at r₀ r₁ r₂ r₃ r₄ r₅ r₆ r₇
  match i, hi with
  | 0, _ => exact r₀.trans (by simp [Chips.equality])
  | 1, _ => exact r₁.trans (by simp [Chips.equality])
  | 2, _ => exact r₂.trans (by simp [Chips.equality])
  | 3, _ => exact r₃.trans (by simp [Chips.equality])
  | 4, _ => exact r₄.trans (by simp [Chips.equality])
  | 5, _ => exact r₅.trans (by simp [Chips.equality])
  | 6, _ => exact r₆.trans (by simp [Chips.equality])
  | 7, _ => exact r₇.trans (by simp [Chips.equality])

/-! ### Digit rows -/

private theorem check_digit (h : p.Realizes l words a) {three two : Nat} (h₃ : a three = -3)
    (h₂ : a two = 2) (d : Nat) : (checkDigit p l three two d).Ensures fun o =>
      a o = a d * (a d + -3) * (a d * (a d + -3) + 2) := by
  refine (cell_two h _ _).bind fun less e₁ => (checkMul_sound h _ _).bind fun w e₂ =>
    (cell_two h _ _).bind fun more e₃ => (checkMul_sound h _ _).mono fun o e₄ => ?_
  unfold Denotes at e₂ e₄
  rw [e₄, e₃, e₂, e₁, h₃, h₂]

private theorem weigh_append (f : Nat → Ef) (start : Nat) : ∀ r i,
    Digits.weigh f start (i + r) = Digits.weigh f start i +
      sumTo (fun k => ((4 ^ (i + k) : Nat) : Ef) * f (start + (i + k))) r
  | 0, _ => (Semiring.add_zero _).symm
  | r + 1, i => by
    rw [← Nat.add_assoc, Digits.weigh, weigh_append f start r i, sumTo, Semiring.add_assoc]

private theorem weigh_terms {d : Nat → Nat} {f : Nat → Ef} {start : Nat}
    (cells : ∀ i, a (d i) = f (start + i)) : ∀ r i, termSum a (weighTerms d r i) =
      sumTo (fun k => ((4 ^ (i + k) : Nat) : Ef) * f (start + (i + k))) r
  | 0, _ => rfl
  | r + 1, i => by
    rw [weighTerms, termSum, weigh_terms cells r (i + 1), sumTo_front, cells]
    refine congr (congrArg _ rfl) (sumTo_congr fun k _ => ?_)
    rw [show i + 1 + k = i + (k + 1) by omega]

private theorem check_weigh (h : p.Realizes l words a) {d : Nat → Nat} {f : Nat → Ef} {start : Nat}
    (cells : ∀ i, a (d i) = f (start + i)) (r : Nat) :
    (checkLinear p l (weighTerms d r 0) 0).Ensures fun o => a o = Digits.weigh f start r :=
  (checkLinear_sound h _ _).mono fun o e => by
    have := weigh_append f start r 0
    rw [Nat.zero_add, Digits.weigh, Ef.zero_add] at this
    unfold Denotes at e
    rw [e, realizes_zero h, Semiring.add_zero, weigh_terms cells, this]

private theorem flagged_append (f : Nat → Ef) : ∀ r i, Digits.flagged f (i + r) =
    Digits.flagged f i + sumTo (fun k => ((4 ^ (8 + (i + k)) : Nat) : Ef) * f (48 + (i + k)) *
      f (14 + (i + k))) r
  | 0, _ => (Semiring.add_zero _).symm
  | r + 1, i => by
    rw [← Nat.add_assoc, Digits.flagged, flagged_append f r i, sumTo, Semiring.add_assoc]
    rfl

private theorem check_flags (h : p.Realizes l words a) (air : c.Have a s m n) {less : Nat}
    (hl : a less = -1) : ∀ r i, (checkFlags p l less c r i).Ensures fun o =>
      pairSum a o.1 = sumTo (fun k => ((4 ^ (8 + (i + k)) : Nat) : Ef) * m (48 + (i + k)) *
        m (14 + (i + k))) r ∧
      o.2.length = r ∧ ∀ k < r, at' a o.2 k = m (48 + (i + k)) * (m (48 + (i + k)) + -1)
  | 0, _ => .pure ⟨rfl, rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | r + 1, i => by
    simp only [checkFlags, force_eq]
    refine (checkConst_sound h _).bind fun w e₁ => ?_
    refine (checkMul_sound h _ _).bind fun v e₂ => ?_
    refine (cell_two h _ _).bind fun d e₃ => ?_
    refine (checkMul_sound h _ _).bind fun e e₄ => ?_
    refine (check_flags h air hl r (i + 1)).bind fun rest ⟨r₁, size, r₂⟩ => .pure ⟨?_, ?_, ?_⟩
    · unfold Denotes at e₁ e₂
      rw [pairSum, r₁, sumTo_front, e₂, e₁, air.main, air.main]
      refine congr (congrArg _ rfl) (sumTo_congr fun k _ => ?_)
      rw [show i + 1 + k = i + (k + 1) by omega]
    · rw [List.length_cons, size]
    · intro k hk
      cases k with
      | zero =>
        show a e = _
        unfold Denotes at e₄
        rw [e₄, e₃, hl, air.main]
        rfl
      | succ k =>
        have := r₂ k (Nat.lt_of_succ_lt_succ hk)
        rwa [show i + 1 + k = i + (k + 1) by omega] at this

theorem checkDigitRow_sound (h : p.Realizes l words a) (powers : Powers a alphas alpha 82)
    (air : c.Have a s m n) : (checkDigitRow p l alphas c).Ensures fun o =>
      a o = batch alpha 47 (Digits.equation m) := by
  have zero := realizes_zero h
  refine (checkConst_sound h _).bind fun three (e₁ : a three = -3) => ?_
  refine (checkConst_sound h _).bind fun two (e₂ : a two = 2) => ?_
  refine (checkList_all (a := a) (g := fun i => m (6 + i) * (m (6 + i) + -3) *
    (m (6 + i) * (m (6 + i) + -3) + 2)) 32 fun i _ => (check_digit h e₁ e₂ _).mono fun o e => by
      rw [e, air.main]).bind fun digits ⟨size, e₃⟩ => ?_
  refine (check_weigh (f := m) (start := 6) h (fun i => air.main _) 8).bind fun index e₄ => ?_
  refine (check_weigh (f := m) (start := 14) h (fun i => air.main _) 8).bind fun middle e₅ => ?_
  refine (check_weigh (f := m) (start := 22) h (fun i => air.main _) 16).bind fun high e₆ => ?_
  refine (checkLinear_sound h _ _).bind fun o₃₂ e₇ => ?_
  refine (checkConst_sound h _).bind fun ones e₈ => ?_
  refine (cell_two h _ _).bind fun gap e₉ => ?_
  refine (checkConst_sound h _).bind fun less e₁₀ => ?_
  have hl : a less = -1 := e₁₀.trans value_minus_one
  refine (checkFma_sound h _ _ _).bind fun o₃₃ e₁₁ => ?_
  refine (check_flags h air hl 6 0).bind fun flags ⟨e₁₂, size', e₁₃⟩ => ?_
  refine (checkDot_sound h _ _).bind fun o₃₄ e₁₄ => ?_
  refine checkBatch_first h powers (by
    simp only [List.length_append, List.length_cons, size, size', List.length_nil]) (by decide)
      fun i hi => ?_
  unfold Denotes at *
  by_cases first : i < 32
  · rw [at_append_left (by rw [size]; exact first), e₃ i first, Digits.equation, ite_eq_left first]
    rfl
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt first)
  rw [show 32 + j = digits.length + j by rw [size], at_append_right, size]
  match j, hi with
  | 0, _ =>
    show a o₃₂ = Digits.weigh m 6 8 + ((65536 : Nat) : Ef) * Digits.weigh m 14 8 +
      ((4294967296 : Nat) : Ef) * Digits.weigh m 22 16 + -1 * m 0
    simp only [e₇, termSum, value_nat 65536, value_nat 4294967296, value_minus_one, value_one, e₄, e₅,
      e₆, zero, air.main]
    generalize ((65536 : Nat) : Ef) = x
    generalize ((4294967296 : Nat) : Ef) = y
    grobner
  | 1, _ =>
    show a o₃₃ = (Digits.weigh m 22 16 + -((4294967295 : Nat) : Ef)) * m 38 + -1
    rw [value_minus] at e₈
    rw [e₁₁, e₉, e₈, hl, e₆, air.main]
  | 2, _ =>
    show a o₃₄ = Digits.weigh m 6 8 + Digits.flagged m 6 + -1 * m 3
    have all := flagged_append m 6 0
    rw [Digits.flagged, Ef.zero_add] at all
    rw [e₁₄, pair_sum_append, e₁₂, ← all, pairSum, pairSum, e₄, hl, air.main]
    grobner
  | j + 3, hi =>
    show at' a (flags.2 ++ [c.main 4, c.main 5, c.main 54, c.main 55, c.main 62, c.main 63]) j = _
    by_cases low : j < 6
    · rw [at_append_left (by rw [size']; exact low), e₁₃ j low, Digits.equation,
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left (by omega), show 32 + (j + 3) - 35 = j by omega,
        Nat.zero_add]
      rfl
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt low)
      rw [show 6 + k = flags.2.length + k by rw [size'], at_append_right, size', Digits.equation,
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), show 32 + (6 + k + 3) - 41 = k by omega]
      have : k < 6 := by omega
      match k, this with
      | 0, _ => exact air.main _
      | 1, _ => exact air.main _
      | 2, _ => exact air.main _
      | 3, _ => exact air.main _
      | 4, _ => exact air.main _
      | 5, _ => exact air.main _

end

end Rvm.Reflect
