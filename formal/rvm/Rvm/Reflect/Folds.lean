import Rvm.Reflect.Chips

/-! Replaying `Chips::folds` and `coset_fold` of `core/rvm/src/air.rs`. -/
namespace Rvm.Reflect

open Replay Chips
open Lean.Grind (Semiring)

section
variable (p : FullProgram) (l : Layout)

/-- `twiddle` as a numeral. The base is the inverse of the root of order sixteen. -/
def twiddleAt (j : Nat) : Nat := 68719476736 ^ j % 18446744069414584321

/-- One fold of two values with the factors `left + right t` and `left - right t`. -/
def checkHalf (left right t lo hi : Nat) : Replay Nat := do
  let t ← checkConst p l t
  let step ← checkMul p l right t
  let plus ← checkSum p l [left, step]
  let less ← checkSub p l left step
  checkDot p l [(plus, lo), (less, hi)] 0

/-- `fold4`. -/
def checkFold4 (v : Nat → Nat) (x₀ x₁ r₀ r₁ t₀ t₁ t₂ : Nat) : Replay Nat := do
  let l₀ ← checkSub p l 1 r₀
  let l₁ ← checkSub p l 1 r₁
  let s₀ ← checkMul p l r₀ x₀
  let s₁ ← checkMul p l r₁ x₁
  let a ← checkHalf p l l₀ s₀ t₀ (v 0) (v 2)
  let b ← checkHalf p l l₀ s₀ t₁ (v 1) (v 3)
  checkHalf p l l₁ s₁ t₂ a b

/-- `y - x^2`. -/
def checkSquare (less y x : Nat) : Replay Nat := do
  let negated ← checkMul p l less x
  checkFma p l negated x y

/-- The first row of a fold: five equations. -/
def checkFoldFirst (less : Nat) (c : AirCells) (ports : List Nat) : Replay (Nat × List Nat) := do
  let base := c.sel Sel.BASE
  let ext := c.sel Sel.EXT
  let batch ← checkMul p l base (ports.getD 12 0)
  let leaf ← checkList (fun i => checkDot p l [(ext, ports.getD i 0), (base, c.main i),
    (batch, c.main (18 + i))] 0) 16 0
  let middle ← checkList (fun i => checkTriple p l c.main (48 + 3 * i)) 4 0
  let coins ← checkList (fun i => checkTriple p l c.next (3 * (1 + i))) 4 0
  let out ← checkTriple p l c.next 15
  let leaves ← checkSum p l [base, ext]
  let first ← checkList (fun g => checkFold4 p l (fun j => leaf.getD (g + 4 * j) 0) (c.next 0)
    (c.next 1) (coins.getD 0 0) (coins.getD 1 0) (twiddleAt g) (twiddleAt (g + 4))
    (twiddleAt (2 * g))) 4 0
  let last ← checkFold4 p l (fun j => middle.getD j 0) (c.next 2) (c.next 18) (coins.getD 2 0)
    (coins.getD 3 0) 1 (twiddleAt 4) 1
  let e ← checkList (fun i => do
    let off ← checkMul p l less leaves
    checkFma p l off (middle.getD i 0) (first.getD i 0)) 4 0
  let scale ← checkConst p l 17293822565076172801
  let last ← checkFma p l scale last 0
  let last ← checkSub p l last out
  let e₄ ← checkMul p l leaves last
  pure (leaves, e ++ [e₄])

/-- The second row of a fold: seven equations. -/
def checkFoldSecond (less : Nat) (c : AirCells) : Replay (List Nat) := do
  let m := c.main
  let x₁₆ ← checkMul p l (m 18) (m 18)
  let e₀ ← checkSquare p l less (m 1) (m 0)
  let e₁ ← checkSquare p l less (m 2) (m 1)
  let e₂ ← checkSquare p l less (m 18) (m 2)
  let e₃ ← checkFma p l (m 0) (m 19) less
  let e₄ ← checkFma p l x₁₆ (m 39) less
  pure [e₀, e₁, e₂, e₃, e₄, m 40, m 41]

/-- `Chips::folds`. -/
def checkFoldRow (alphas ports : List Nat) (c : AirCells) : Replay Nat := do
  let m := c.main
  let less ← checkConst p l 18446744069414584320
  let first ← checkFoldFirst p l less c ports
  let row ← checkBatch p l alphas 0 first.2
  let u₀ ← checkMul p l (c.sel Sel.EXT) (m 61)
  let u₁ ← checkMul p l (c.sel Sel.EXT) (m 62)
  let u₂ ← checkMul p l first.1 (m 63)
  let unused ← checkBatch p l alphas 5 [u₀, u₁, u₂]
  let e ← checkFoldSecond p l less c
  let second ← checkBatch p l alphas 0 e
  let single ← checkBatch p l alphas 7 [m 49, m 51, m 53, m 55]
  let both ← checkSum p l [c.sel (Sel.BASE + 1), c.sel (Sel.EXT + 1)]
  checkDot p l [(1, unused), (both, second), (c.sel (Sel.EXT + 1), single)] row

end

/-! ## Soundness -/

section
variable {p : FullProgram} {l : Layout} {words : Nat → Fp} {a : Assignment}
  {s m n : Nat → Ef} {c : AirCells} {alphas ports : List Nat} {alpha : Ef}

private theorem root_inverse : value 68719476736 = Ef.ofBase (ROOT16 ^ 15) := by decide +kernel

theorem twiddle_value (j : Nat) : value (twiddleAt j) = twiddle j := by
  rw [twiddleAt, value_power, root_inverse, twiddle]

private theorem check_half (h : p.Realizes l words a) (left right t lo hi : Nat) :
    (checkHalf p l left right t lo hi).Ensures fun o => a o =
      (a left + a right * value t) * a lo + (a left - a right * value t) * a hi := by
  refine (checkConst_sound h _).bind fun t' e₁ => (checkMul_sound h _ _).bind fun step e₂ =>
    (cell_two h _ _).bind fun plus e₃ => (checkSub_sound h _ _).bind fun less e₄ =>
      (checkDot_sound h _ _).mono fun o e₅ => ?_
  unfold Denotes at *
  simp only [e₅, pairSum, e₄, e₃, e₂, e₁, realizes_zero h, Semiring.add_zero]

theorem checkFold4_sound (h : p.Realizes l words a) {v : Nat → Nat} {w : Nat → Ef}
    {x₀ x₁ r₀ r₁ t₀ t₁ t₂ : Nat} {y₀ y₁ q₀ q₁ u₀ u₁ u₂ : Ef} (hv : ∀ j < 4, a (v j) = w j)
    (hx₀ : a x₀ = y₀) (hx₁ : a x₁ = y₁) (hr₀ : a r₀ = q₀) (hr₁ : a r₁ = q₁) (ht₀ : value t₀ = u₀)
    (ht₁ : value t₁ = u₁) (ht₂ : value t₂ = u₂) :
    (checkFold4 p l v x₀ x₁ r₀ r₁ t₀ t₁ t₂).Ensures fun o =>
      a o = fold4 w y₀ y₁ q₀ q₁ u₀ u₁ u₂ := by
  refine (checkSub_sound h _ _).bind fun l₀ e₁ => ?_
  refine (checkSub_sound h _ _).bind fun l₁ e₂ => ?_
  refine (checkMul_sound h _ _).bind fun s₀ e₃ => ?_
  refine (checkMul_sound h _ _).bind fun s₁ e₄ => ?_
  refine (check_half h _ _ _ _ _).bind fun f e₅ => ?_
  refine (check_half h _ _ _ _ _).bind fun g e₆ => ?_
  refine (check_half h _ _ _ _ _).mono fun o e₇ => ?_
  unfold Denotes at *
  rw [e₇, e₆, e₅, e₄, e₃, e₂, e₁, realizes_one h, hx₀, hx₁, hr₀, hr₁, ht₀, ht₁, ht₂,
    hv 0 (by decide), hv 1 (by decide), hv 2 (by decide), hv 3 (by decide)]
  rfl

/-- The sixteen leaf values that `folds` selects. -/
private def leafValue (s m : Nat → Ef) (i : Nat) : Ef :=
  s Sel.EXT * port m i + s Sel.BASE * m i + s Sel.BASE * port m 12 * m (18 + i)

private def inverseAt (n : Nat → Ef) (j : Nat) : Ef := if j = 3 then n 18 else n j

private theorem sixteenth : value 17293822565076172801 = SIXTEENTH := by decide +kernel

/-- The five equations of the first row. -/
private def firstValue (s m n : Nat → Ef) (i : Nat) : Ef :=
  if i < 4 then foldFirst (leafValue s m) (inverseAt n) (fun j => port n (1 + j)) i -
      (s Sel.BASE + s Sel.EXT) * triple m (48 + 3 * i)
  else (s Sel.BASE + s Sel.EXT) * (foldLast (fun g => triple m (48 + 3 * g)) (inverseAt n)
    (fun j => port n (1 + j)) * SIXTEENTH - port n 5)

private theorem fold_first (h : p.Realizes l words a) (air : c.Have a s m n) (hp : Ports a ports m)
    {less : Nat} (hl : a less = -1) : (checkFoldFirst p l less c ports).Ensures fun o =>
      a o.1 = s Sel.BASE + s Sel.EXT ∧ o.2.length = 5 ∧
      ∀ i < 5, at' a o.2 i = firstValue s m n i := by
  have sb := air.sel Sel.BASE (by decide)
  have se := air.sel Sel.EXT (by decide)
  have zero := realizes_zero h
  refine (checkMul_sound h _ _).bind fun batch e₁ => ?_
  refine (checkList_all (a := a) (g := leafValue s m) 16 fun i hi =>
    (checkDot_sound h _ _).mono fun o e => ?_).bind fun leaf ⟨_, e₂⟩ => ?_
  · unfold Denotes at e e₁
    simp only [e, pairSum, e₁, sb, se, hp i hi, hp 12 (by decide), air.main, zero, leafValue]
    grobner
  refine (checkList_all (a := a) (g := fun i => triple m (48 + 3 * i)) 4 fun i _ =>
    checkTriple_columns h air.main _).bind fun middle ⟨_, e₃⟩ => ?_
  refine (checkList_all (a := a) (g := fun i => port n (1 + i)) 4 fun i _ =>
    checkTriple_columns h air.next _).bind fun coins ⟨_, e₄⟩ => ?_
  refine (checkTriple_columns h air.next 15).bind fun out e₅ => ?_
  refine (cell_two h _ _).bind fun leaves e₆ => ?_
  rw [sb, se] at e₆
  refine (checkList_all (a := a) (g := foldFirst (leafValue s m) (inverseAt n)
    fun j => port n (1 + j)) 4 fun g hg => checkFold4_sound h
      (w := fun j => leafValue s m (g + 4 * j)) (fun j hj => e₂ _ (by omega)) (air.next 0)
      (air.next 1) (e₄ 0 (by decide)) (e₄ 1 (by decide)) (twiddle_value _) (twiddle_value _)
      (twiddle_value _)).bind fun first ⟨_, e₇⟩ => ?_
  refine (checkFold4_sound h (w := fun g => triple m (48 + 3 * g)) (fun j hj => e₃ j hj) (air.next 2)
    (air.next 18) (e₄ 2 (by decide)) (e₄ 3 (by decide)) value_one (twiddle_value _) value_one).bind
      fun last e₈ => ?_
  refine (checkList_all (a := a) (g := firstValue s m n) 4 fun i hi =>
    (checkMul_sound h _ _).bind fun off e => (checkFma_sound h _ _ _).mono fun o e' => ?_).bind
      fun e ⟨size, e₉⟩ => ?_
  · have mid : a (middle.getD i 0) = _ := e₃ i hi
    have fst : a (first.getD i 0) = _ := e₇ i hi
    unfold Denotes at e e'
    rw [e', e, hl, e₆, mid, fst, firstValue, ite_eq_left hi]
    grobner
  refine (checkConst_sound h _).bind fun scale e₁₀ => ?_
  refine (checkFma_sound h _ _ _).bind fun last' e₁₁ => ?_
  refine (checkSub_sound h _ _).bind fun last'' e₁₂ => ?_
  refine (checkMul_sound h _ _).bind fun o e₁₃ => .pure ⟨e₆, by
    rw [List.length_append, size]; rfl, fun i hi => ?_⟩
  by_cases low : i < 4
  · rw [at', List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [size]; exact low),
      ← List.getD_eq_getElem?_getD]
    exact e₉ i low
  · obtain rfl : i = 4 := by omega
    rw [at', List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [size]; exact Nat.le_refl 4),
      size]
    show a o = _
    have e₈ : a last = foldLast (fun g => triple m (48 + 3 * g)) (inverseAt n)
      (fun j => port n (1 + j)) := e₈
    unfold Denotes at *
    rw [e₁₃, e₁₂, e₁₁, e₁₀, sixteenth, e₈, e₆, e₅, zero, firstValue, ite_eq_right (by decide)]
    show _ = _ * (_ - triple n 15)
    grobner

private def secondValue (m : Nat → Ef) (j : Nat) : Ef :=
  if j = 0 then m 1 - m 0 * m 0 else if j = 1 then m 2 - m 1 * m 1
  else if j = 2 then m 18 - m 2 * m 2 else if j = 3 then m 0 * m 19 + -1
  else if j = 4 then m 18 * m 18 * m 39 + -1 else m (35 + j)

private theorem fold_second (h : p.Realizes l words a) (air : c.Have a s m n) {less : Nat}
    (hl : a less = -1) : (checkFoldSecond p l less c).Ensures fun o =>
      o.length = 7 ∧ ∀ i < 7, at' a o i = secondValue m i := by
  have square (y x : Nat) : (checkSquare p l less y x).Ensures fun o => a o = a y - a x * a x := by
    refine (checkMul_sound h _ _).bind fun z e₁ => (checkFma_sound h _ _ _).mono fun o e₂ => ?_
    unfold Denotes at e₁ e₂
    rw [e₂, e₁, hl]
    grobner
  refine (checkMul_sound h _ _).bind fun x e₀ => ?_
  refine (square _ _).bind fun y₀ e₁ => (square _ _).bind fun y₁ e₂ => (square _ _).bind fun y₂ e₃ => ?_
  refine (checkFma_sound h _ _ _).bind fun y₃ e₄ => (checkFma_sound h _ _ _).bind fun y₄ e₅ =>
    .pure ⟨rfl, fun i hi => ?_⟩
  unfold Denotes at *
  simp only [air.main, hl] at e₀ e₁ e₂ e₃ e₄ e₅
  rw [e₀] at e₅
  match i, hi with
  | 0, _ => exact e₁
  | 1, _ => exact e₂
  | 2, _ => exact e₃
  | 3, _ => exact e₄
  | 4, _ => exact e₅
  | 5, _ => exact air.main _
  | 6, _ => exact air.main _

theorem checkFoldRow_sound (h : p.Realizes l words a) (powers : Powers a alphas alpha 82)
    (air : c.Have a s m n) (hp : Ports a ports m) :
    (checkFoldRow p l alphas ports c).Ensures fun o => a o = batch alpha COUNT (folds s m n) := by
  refine (checkConst_sound h _).bind fun less e => ?_
  have hl : a less = -1 := e.trans value_minus_one
  refine (fold_first h air hp hl).bind fun first ⟨e₀, size, all⟩ => ?_
  refine (checkBatch_first h powers size (by decide) all).bind fun row e₁ => ?_
  refine (checkMul_sound h _ _).bind fun u₀ f₀ => ?_
  refine (checkMul_sound h _ _).bind fun u₁ f₁ => ?_
  refine (checkMul_sound h _ _).bind fun u₂ f₂ => ?_
  unfold Denotes at f₀ f₁ f₂
  rw [air.sel _ (by decide), air.main] at f₀ f₁
  rw [e₀, air.main] at f₂
  refine (checkBatch_sound h powers 5 (n := 3) (e := fun j => if j = 0 then s Sel.EXT * m 61
    else if j = 1 then s Sel.EXT * m 62 else (s Sel.BASE + s Sel.EXT) * m 63) rfl (by decide)
      fun i hi => ?_).bind fun unused e₂ => ?_
  · match i, hi with
    | 0, _ => exact f₀
    | 1, _ => exact f₁
    | 2, _ => exact f₂
  refine (fold_second h air hl).bind fun e ⟨size', all'⟩ => ?_
  refine (checkBatch_first h powers size' (by decide) all').bind fun second e₃ => ?_
  refine (checkBatch_sound h powers 7 (n := 4) (e := fun j => m (49 + 2 * j)) rfl (by decide)
    fun i hi => ?_).bind fun single e₄ => ?_
  · match i, hi with
    | 0, _ => exact air.main _
    | 1, _ => exact air.main _
    | 2, _ => exact air.main _
    | 3, _ => exact air.main _
  refine (cell_two h _ _).bind fun both e₅ => (checkDot_sound h _ _).mono fun o e₆ => ?_
  unfold Denotes at e₆
  have sb := air.sel (Sel.BASE + 1) (by decide)
  have se := air.sel (Sel.EXT + 1) (by decide)
  have split : batch alpha 5 (firstValue s m n) =
      batch alpha 4 (fun g => foldFirst (leafValue s m) (inverseAt n) (fun j => port n (1 + j)) g -
        (s Sel.BASE + s Sel.EXT) * triple m (48 + 3 * g)) +
      alpha ^ 4 * batch alpha 1 (fun _ => (s Sel.BASE + s Sel.EXT) *
        (foldLast (fun g => triple m (48 + 3 * g)) (inverseAt n) (fun j => port n (1 + j)) *
          SIXTEENTH - port n 5)) := by
    rw [batch_append alpha 1 4]
    exact congr (congrArg _ (batch_congr fun i hi => ite_eq_left hi))
      (congrArg _ (batch_congr fun i _ => ite_eq_right (by omega)))
  have whole : folds s m n = fun i =>
      piece 0 4 (fun g => foldFirst (leafValue s m) (inverseAt n) (fun j => port n (1 + j)) g -
        (s Sel.BASE + s Sel.EXT) * triple m (48 + 3 * g)) i +
      piece 4 1 (fun _ => (s Sel.BASE + s Sel.EXT) *
        (foldLast (fun g => triple m (48 + 3 * g)) (inverseAt n) (fun j => port n (1 + j)) *
          SIXTEENTH - port n 5)) i +
      piece 5 3 (fun j => if j = 0 then s Sel.EXT * m 61 else if j = 1 then s Sel.EXT * m 62
        else (s Sel.BASE + s Sel.EXT) * m 63) i +
      (s (Sel.BASE + 1) + s (Sel.EXT + 1)) * piece 0 7 (secondValue m) i +
      s (Sel.EXT + 1) * piece 7 4 (fun j => m (49 + 2 * j)) i := rfl
  rw [whole, batch_add, batch_add, batch_add, batch_add, batch_mul, batch_mul,
    batch_piece alpha _ (by decide), batch_piece alpha _ (by decide), batch_piece alpha _ (by decide),
    batch_piece alpha _ (by decide), batch_piece alpha _ (by decide)]
  simp only [e₆, pairSum, e₅, e₄, e₃, e₂, e₁, sb, se, split, realizes_one h]
  generalize batch alpha 4 _ = y₀
  generalize batch alpha 1 _ = y₁
  generalize batch alpha 3 _ = y₂
  generalize batch alpha 7 _ = y₃
  generalize batch alpha 4 _ = y₄
  grobner

end

end Rvm.Reflect
