import Rvm.Reflect.Relation

/-! Replaying the lookup terms of a row, `terms_with` of `core/rvm/src/air.rs`.

Rust adds the contribution of each chip to the numerator and the denominator of a slot. The
checks do the same with a `Slot`, and `Slot.Is` says what it has so far: a multiplicity and
the fingerprint that the denominator subtracts from `gamma`. At the end these are the terms of
`Rvm.Bus` (`checkTerms_sound`). -/
namespace Rvm.Reflect

open Replay Bus
open Lean.Grind (Semiring)

/-! ## Selector sums -/

/-- `Groups`. -/
structure GroupCells where
  wired : Nat
  fold : Nat
  leaf : Nat
  program : Nat
  stop : Nat
  index : Nat

structure GroupCells.Have (g : GroupCells) (a : Assignment) (s m : Nat → Ef) : Prop where
  wired : a g.wired = Bus.wired s
  fold : a g.fold = Bus.fold s
  leaf : a g.leaf = Bus.leaf s
  program : a g.program = Bus.program s
  stop : a g.stop = Bus.stop m
  index : a g.index = Bus.index s

/-- The numerator and the denominator of one term. -/
structure Slot where
  num : Nat
  den : Nat

/-- The values of a slot. -/
structure Slot.Is (a : Assignment) (gamma : Ef) (t : Slot) (num print : Ef) : Prop where
  num : a t.num = num
  den : a t.den = gamma - print

section
variable (p : FullProgram) (l : Layout)

/-- `Groups::new`. -/
def checkGroups (c : AirCells) : Replay GroupCells := do
  let s := c.sel
  let wired ← checkSum p l [s Sel.GATE, s Sel.DOT, s Sel.SBOX]
  let fold ← checkSum p l [s (Sel.BASE + 1), s (Sel.EXT + 1)]
  let leaf ← checkSum p l [s Sel.BASE, s Sel.EXT]
  let program ← checkSum p l [wired, fold, leaf, s Sel.DIGITS, s Sel.EQUALITY]
  let stop ← checkLinear p l [(18446744069414584320, c.main 60), (18446744069414584320, c.main 61)] 1
  let shift ← checkConst p l (minus (2 * 12297829379609722881))
  let third ← checkConst p l 12297829379609722881
  let index ← checkFma p l third (s Sel.INDEX) shift
  pure ⟨wired, fold, leaf, program, stop, index⟩

/-- `tape_block`. -/
def checkTapeBlock (inner : Layout) (g : GroupCells) : Replay Nat := do
  let four ← checkConst p l 4
  let shift ← checkConst p l (minus (4 * inner.hash))
  checkFma p l four g.index shift

/-! ## Ports -/

/-- What `ports` computes before its loop. -/
structure PortCells where
  lead : Nat
  first : Nat
  twoLeaves : Nat
  steps : Nat
  equality : List Nat
  fold : List Nat
  secondRoot : Nat
  batch : Nat
  digits : List Nat
  cells : Nat
  tapeOut : Nat
  fixed : Nat

/-- The products of a cell with the columns at these positions. -/
def checkProducts (x : Nat) (f : Nat → Nat) : List Nat → Replay (List Nat)
  | [] => pure []
  | i :: is => do
    let y ← checkMul p l x (f i)
    let ys ← checkProducts x f is
    pure (y :: ys)

/-- The shared cells of `ports`. -/
def checkPortCells (inner : Layout) (c : AirCells) (g : GroupCells) (gamma : Nat) :
    Replay PortCells := do
  let s := c.sel
  let m := c.main
  let lead ← checkSum p l [s Sel.EQUALITY, g.leaf]
  let first ← checkMul p l lead (m 60)
  let twoLeaves ← checkDot p l [(s Sel.EXT, m 60), (s Sel.BASE, m 61)] 0
  let steps ← checkFma p l (s Sel.EQUALITY) (m 60) twoLeaves
  let equality ← checkProducts p l (s Sel.EQUALITY) m [61, 62, 63]
  let fold ← checkProducts p l g.fold m [60, 61, 62, 63, 48]
  let secondRoot ← checkMul p l (s (Sel.BASE + 1)) (m 49)
  let batch ← checkMul p l (s Sel.BASE) (m 62)
  let digits ← checkProducts p l (s Sel.DIGITS) m [60, 61]
  let scale ← checkConst p l 16
  let shift ← checkConst p l (minus (16 * inner.memoryStart))
  let start ← checkFma p l scale (s Sel.INDEX) shift
  let cells ← checkMul p l (s Sel.MEMORY) start
  let block ← checkTapeBlock p l inner g
  let out ← checkConst p l inner.tapeOut
  let address ← checkSum p l [block, out]
  let tapeOut ← checkMul p l (s Sel.TRANSCRIPT) address
  let fixed ← checkSub p l gamma 1
  pure ⟨lead, first, twoLeaves, steps, equality, fold, secondRoot, batch, digits, cells, tapeOut, fixed⟩

/-- The addresses that the rows of leaves and of an equality row have. -/
def stepPairs (c : AirCells) (g : GroupCells) (q : PortCells) (step back k : Nat) :
    List (Nat × Nat) :=
  if k < 6 then [(q.lead, step), (1, q.first)] else
  if k < 8 then [(q.lead, step), (c.sel Sel.BASE, back), (1, q.steps)] else
  if k < 12 then
    (g.leaf, step) :: (c.sel Sel.BASE, back) :: (1, q.twoLeaves) ::
      (1, q.equality.getD (if k < 10 then k - 8 else 2) 0) ::
      if k = 11 then [(1, c.sel Sel.EQUALITY)] else []
  else [(c.sel Sel.EXT, step), (c.sel Sel.EXT, c.main 60)]

/-- The addresses that the second row of a fold has. -/
def foldPairs (c : AirCells) (g : GroupCells) (q : PortCells) (near : Nat) :
    Nat → List (Nat × Nat)
  | 1 | 2 | 3 | 4 => [(1, q.fold.getD 0 0), (g.fold, near)]
  | 5 => [(1, q.fold.getD 1 0)]
  | 7 => [(1, q.fold.getD 2 0)]
  | 8 => [(1, q.fold.getD 4 0)]
  | 9 => [(1, q.fold.getD 4 0), (1, g.fold)]
  | 10 => [(1, q.secondRoot)]
  | 11 => [(1, q.secondRoot), (1, c.sel (Sel.BASE + 1))]
  | 12 => [(1, q.fold.getD 3 0)]
  | 13 => [(1, q.fold.getD 1 0), (1, g.fold)]
  | _ => []

/-- The reads of the second row of a fold. -/
def foldReads (c : AirCells) (g : GroupCells) : Nat → List (Nat × Nat)
  | 0 | 6 | 14 | 15 => []
  | 10 | 11 => [(1, c.sel (Sel.BASE + 1))]
  | _ => [(1, g.fold)]

/-- All products of the address of port `k`. -/
def addressPairs (c : AirCells) (g : GroupCells) (q : PortCells) (step back wired offset near k : Nat) :
    List (Nat × Nat) :=
  (c.sel Sel.MEMORY, step) :: (1, q.cells) :: (wired, c.main (48 + k)) ::
    ((if k < 12 then [] else [(c.sel Sel.TRANSCRIPT, offset), (1, q.tapeOut)]) ++
    (stepPairs c g q step back k ++ ((if k = 12 then [(1, q.batch)] else []) ++
    (foldPairs c g q near k ++ if k < 2 then [(1, q.digits.getD k 0)] else []))))

/-- All summands of the multiplicity of port `k`, without the count of a memory row. -/
def readPairs (c : AirCells) (g : GroupCells) (wired k : Nat) : List (Nat × Nat) :=
  (1, wired) :: (1, c.sel (if k < 12 then Sel.EQUALITY else Sel.TRANSCRIPT)) ::
    (1, if k < 12 then g.leaf else c.sel Sel.EXT) ::
    ((if k = 12 then [(1, c.sel Sel.BASE)] else []) ++
    (foldReads c g k ++ if k < 2 then [(1, c.sel Sel.DIGITS)] else []))

/-- A check that only some positions have. -/
def optional (here : Prop) [Decidable here] (check : Replay Nat) (other : Nat) : Replay Nat :=
  if here then check else pure other

/-- One step of the loop of `ports`. `less` are the cells of `-beta^i`. -/
def checkPort (c : AirCells) (g : GroupCells) (q : PortCells) (less : List Nat) (k : Nat) :
    Replay Slot := do
  let step ← checkConst p l k
  let back ← checkConst p l (minus 6)
  let wired ← optional (¬k < 12) (checkSum p l [c.sel Sel.GATE, c.sel Sel.DOT]) g.wired
  let offset ← optional (¬k < 12) (checkConst p l (k - 12)) 0
  let near ← optional (0 < k ∧ k < 5) (checkConst p l (k - 1)) 0
  let address ← checkDot p l (addressPairs c g q step back wired offset near k) 0
  let den ← checkDot p l [(less.getD 1 0, address), (less.getD 2 0, c.main (3 * k)),
    (less.getD 3 0, c.main (3 * k + 1)), (less.getD 4 0, c.main (3 * k + 2))] q.fixed
  let minus ← checkConst p l 18446744069414584320
  let count ← checkMul p l minus (c.main (48 + k))
  let num ← checkDot p l (readPairs c g wired k ++ [(c.sel Sel.MEMORY, count)]) 0
  pure ⟨num, den⟩

/-- The slots of the ports from `k` on. -/
def checkPortSlots (c : AirCells) (g : GroupCells) (q : PortCells) (less : List Nat) :
    Nat → Nat → Replay (List Slot)
  | 0, _ => pure []
  | n + 1, k => do
    let t ← checkPort p l c g q less k
    let ts ← force (k + 1) (checkPortSlots c g q less n)
    pure (t :: ts)

end

/-! ## Soundness -/

/-- The fingerprint of a port before `rate`. -/
def portPrint (l : Layout) (s m : Nat → Ef) (beta : Ef) (k : Nat) : Ef :=
  1 + beta * (portAddress l s m k + beta * (m (3 * k) + beta * (m (3 * k + 1) + beta * m (3 * k + 2))))

section
variable {p : FullProgram} {l : Layout} {words : Nat → Fp} {a : Assignment}
  {s m n : Nat → Ef} {c : AirCells} {g : GroupCells}

private theorem third_values : value (minus (2 * 12297829379609722881)) = -(2 * Ef.ofBase THIRD) ∧
    value 12297829379609722881 = Ef.ofBase THIRD := by decide

theorem checkGroups_sound (h : p.Realizes l words a) (air : c.Have a s m n) :
    (checkGroups p l c).Ensures fun g => g.Have a s m := by
  have ⟨v₁, v₂⟩ := third_values
  refine (checkSum_sound h _).bind fun wired e₁ => ?_
  refine (checkSum_sound h _).bind fun fold e₂ => ?_
  refine (checkSum_sound h _).bind fun leaf e₃ => ?_
  refine (checkSum_sound h _).bind fun program e₄ => ?_
  refine (checkLinear_sound h _ _).bind fun stop e₅ => ?_
  refine (checkConst_sound h _).bind fun shift e₆ => ?_
  refine (checkConst_sound h _).bind fun third e₇ => ?_
  refine (checkFma_sound h _ _ _).bind fun index e₈ => .pure ?_
  unfold Denotes at *
  simp only [cellSum, Semiring.add_zero] at e₁ e₂ e₃ e₄
  have w : a wired = Bus.wired s := by
    rw [e₁, air.sel _ (by decide), air.sel _ (by decide), air.sel _ (by decide), ← Semiring.add_assoc]
    rfl
  have f : a fold = Bus.fold s := by
    rw [e₂, air.sel _ (by decide), air.sel _ (by decide)]
    rfl
  have t : a leaf = Bus.leaf s := by
    rw [e₃, air.sel _ (by decide), air.sel _ (by decide)]
    rfl
  refine ⟨w, f, t, ?_, ?_, ?_⟩
  · rw [e₄, w, f, t, air.sel _ (by decide), air.sel _ (by decide), Bus.program]
    grobner
  · simp only [e₅, termSum, value_minus_one, air.main, realizes_one h, Bus.stop]
    grobner
  · rw [e₈, e₇, e₆, v₁, v₂, air.sel _ (by decide), Bus.index]
    grobner

theorem checkTapeBlock_sound (h : p.Realizes l words a) (inner : Layout) (groups : g.Have a s m) :
    (checkTapeBlock p l inner g).Ensures fun o => a o = tapeBlock inner s := by
  refine (checkConst_sound h _).bind fun four e₁ => ?_
  refine (checkConst_sound h _).bind fun shift e₂ => ?_
  refine (checkFma_sound h _ _ _).mono fun o e => ?_
  unfold Denotes at *
  rw [value_minus] at e₂
  have v : value 4 = 4 := rfl
  rw [e, e₁, e₂, v, groups.index, tapeBlock]
  grobner

theorem checkProducts_sound (h : p.Realizes l words a) (x : Nat) {f : Nat → Nat} {m : Nat → Ef}
    (main : ∀ i, a (f i) = m i) : ∀ is : List Nat, (checkProducts p l x f is).Ensures fun ys =>
      ∀ k < is.length, a (ys.getD k 0) = a x * m (is.getD k 0)
  | [] => .pure fun _ hk => absurd hk (Nat.not_lt_zero _)
  | i :: is => (checkMul_sound h _ _).bind fun y e => (checkProducts_sound h x main is).bind
    fun ys all => .pure fun k hk => by
      unfold Denotes at e
      cases k with
      | zero => exact e.trans (by rw [main]; rfl)
      | succ k => exact all k (Nat.lt_of_succ_lt_succ hk)

/-- The values of the shared cells of the ports. -/
structure PortCells.Have (q : PortCells) (a : Assignment) (inner : Layout) (s m : Nat → Ef)
    (gamma : Ef) : Prop where
  lead : a q.lead = s Sel.EQUALITY + (s Sel.BASE + s Sel.EXT)
  first : a q.first = (s Sel.EQUALITY + (s Sel.BASE + s Sel.EXT)) * m 60
  twoLeaves : a q.twoLeaves = s Sel.EXT * m 60 + s Sel.BASE * m 61
  steps : a q.steps = s Sel.EQUALITY * m 60 + (s Sel.EXT * m 60 + s Sel.BASE * m 61)
  equality : ∀ k < 3, a (q.equality.getD k 0) = s Sel.EQUALITY * m (61 + k)
  fold : a (q.fold.getD 0 0) = Bus.fold s * m 60 ∧ a (q.fold.getD 1 0) = Bus.fold s * m 61 ∧
    a (q.fold.getD 2 0) = Bus.fold s * m 62 ∧ a (q.fold.getD 3 0) = Bus.fold s * m 63 ∧
    a (q.fold.getD 4 0) = Bus.fold s * m 48
  secondRoot : a q.secondRoot = s (Sel.BASE + 1) * m 49
  batch : a q.batch = s Sel.BASE * m 62
  digits : a (q.digits.getD 0 0) = s Sel.DIGITS * m 60 ∧ a (q.digits.getD 1 0) = s Sel.DIGITS * m 61
  cells : a q.cells = s Sel.MEMORY * (16 * s Sel.INDEX - ((16 * inner.memoryStart : Nat) : Ef))
  tapeOut : a q.tapeOut = s Sel.TRANSCRIPT * (tapeBlock inner s + (inner.tapeOut : Ef))
  fixed : a q.fixed = gamma - 1

theorem checkPortCells_sound (h : p.Realizes l words a) (inner : Layout) (air : c.Have a s m n)
    (groups : g.Have a s m) (gamma : Nat) :
    (checkPortCells p l inner c g gamma).Ensures fun q => q.Have a inner s m (a gamma) := by
  refine (cell_two h _ _).bind fun lead e₁ => ?_
  refine (checkMul_sound h _ _).bind fun first e₂ => ?_
  refine (checkDot_sound h _ _).bind fun twoLeaves e₃ => ?_
  refine (checkFma_sound h _ _ _).bind fun steps e₄ => ?_
  refine (checkProducts_sound h _ air.main _).bind fun equality e₅ => ?_
  refine (checkProducts_sound h _ air.main _).bind fun fold e₆ => ?_
  refine (checkMul_sound h _ _).bind fun secondRoot e₇ => ?_
  refine (checkMul_sound h _ _).bind fun batch e₈ => ?_
  refine (checkProducts_sound h _ air.main _).bind fun digits e₉ => ?_
  refine (checkConst_sound h _).bind fun scale e₁₀ => ?_
  refine (checkConst_sound h _).bind fun shift e₁₁ => ?_
  refine (checkFma_sound h _ _ _).bind fun start e₁₂ => ?_
  refine (checkMul_sound h _ _).bind fun cells e₁₃ => ?_
  refine (checkTapeBlock_sound h inner groups).bind fun block e₁₄ => ?_
  refine (checkConst_sound h _).bind fun out e₁₅ => ?_
  refine (cell_two h _ _).bind fun address e₁₆ => ?_
  refine (checkMul_sound h _ _).bind fun tapeOut e₁₇ => ?_
  refine (checkSub_sound h _ _).bind fun fixed e₁₈ => .pure ?_
  unfold Denotes at *
  rw [value_minus] at e₁₁
  have v : value 16 = 16 := rfl
  have sel {i : Nat} (hi : i < 24) := air.sel i hi
  have e₁ : a lead = s Sel.EQUALITY + (s Sel.BASE + s Sel.EXT) := by
    rw [e₁, sel (by decide), groups.leaf]
    rfl
  have e₃ : a twoLeaves = s Sel.EXT * m 60 + s Sel.BASE * m 61 := by
    simp only [e₃, pairSum, realizes_zero h, Semiring.add_zero, air.main, sel (i := Sel.EXT) (by decide),
      sel (i := Sel.BASE) (by decide)]
  refine ⟨e₁, ?_, e₃, ?_, fun k hk => ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [e₂, e₁, air.main]
  · rw [e₄, e₃, sel (by decide), air.main]
  · rw [e₅ k hk, sel (by decide)]
    match k, hk with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
  · exact (e₆ 0 (by decide)).trans (by rw [groups.fold]; rfl)
  · exact (e₆ 1 (by decide)).trans (by rw [groups.fold]; rfl)
  · exact (e₆ 2 (by decide)).trans (by rw [groups.fold]; rfl)
  · exact (e₆ 3 (by decide)).trans (by rw [groups.fold]; rfl)
  · exact (e₆ 4 (by decide)).trans (by rw [groups.fold]; rfl)
  · rw [e₇, sel (by decide), air.main]
  · rw [e₈, sel (by decide), air.main]
  · exact (e₉ 0 (by decide)).trans (by rw [sel (by decide)]; rfl)
  · exact (e₉ 1 (by decide)).trans (by rw [sel (by decide)]; rfl)
  · rw [e₁₃, e₁₂, e₁₁, e₁₀, v, sel (by decide), sel (by decide)]
    grobner
  · rw [e₁₇, e₁₆, e₁₅, e₁₄, sel (by decide)]
    rfl
  · rw [e₁₈, realizes_one h]

/-- The cells of `-beta^i`. -/
def Less (a : Assignment) (less : List Nat) (beta : Ef) : Prop :=
  ∀ i < 5, a (less.getD i 0) = -1 * beta ^ i

private theorem cases_sixteen {k : Nat} (hk : k < 16) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨
    k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by
  omega

section
variable {q : PortCells} {inner : Layout} {gamma : Ef}

private theorem step_sum (one : a 1 = 1) (air : c.Have a s m n) (groups : g.Have a s m)
    (ports : q.Have a inner s m gamma) {step back k : Nat} (hk : k < 16)
    (hs : a step = ((k : Nat) : Ef)) (hb : a back = -6) :
    pairSum a (stepPairs c g q step back k) =
      s Sel.EQUALITY * (if k < 8 then m 60 + (k : Ef) else if k < 11 then m (60 + (k - 7))
        else if k = 11 then m 63 + 1 else 0) +
      s Sel.BASE * (if k < 6 then m 60 + (k : Ef) else if k < 12 then m 61 + ((k - 6 : Nat) : Ef)
        else 0) + s Sel.EXT * (m 60 + (k : Ef)) := by
  have sb := air.sel Sel.BASE (by decide)
  have se := air.sel Sel.EXT (by decide)
  have sq := air.sel Sel.EQUALITY (by decide)
  have lf := groups.leaf
  have q₀ := ports.equality 0 (by decide)
  have q₁ := ports.equality 1 (by decide)
  have q₂ := ports.equality 2 (by decide)
  rcases cases_sixteen hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;>
  simp only [stepPairs, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ite_true,
    ite_false, pairSum, ports.lead, ports.first, ports.twoLeaves, ports.steps, q₀, q₁, q₂, hs, hb, sb,
    se, sq, lf, one, air.main, Bus.leaf] <;> grobner

private theorem fold_sum (one : a 1 = 1) (air : c.Have a s m n) (groups : g.Have a s m)
    (ports : q.Have a inner s m gamma) {near k : Nat} (hk : k < 16)
    (hn : 0 < k → k < 5 → a near = ((k - 1 : Nat) : Ef)) :
    pairSum a (foldPairs c g q near k) =
      Bus.fold s * (if k = 0 then 0 else if k < 5 then m 60 + ((k - 1 : Nat) : Ef)
        else if k = 5 then m 61 else if k = 7 then m 62 else if k = 8 then m 48
        else if k = 9 then m 48 + 1 else if k = 12 then m 63 else if k = 13 then m 61 + 1 else 0) +
      s (Sel.BASE + 1) * (if k = 10 then m 49 else if k = 11 then m 49 + 1 else 0) := by
  have sb := air.sel (Sel.BASE + 1) (by decide)
  have ⟨f₀, f₁, f₂, f₃, f₄⟩ := ports.fold
  rcases cases_sixteen hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;>
  simp only [foldPairs, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false, pairSum,
    hn, ports.secondRoot, f₀, f₁, f₂, f₃, f₄, sb, groups.fold, one] <;> grobner

end
section
variable {q : PortCells} {inner : Layout} {gamma : Ef}

private theorem address_sum (one : a 1 = 1) (air : c.Have a s m n) (groups : g.Have a s m)
    (ports : q.Have a inner s m gamma) {step back wired offset near k : Nat} (hk : k < 16)
    (hs : a step = ((k : Nat) : Ef)) (hb : a back = -6)
    (hw : a wired = if k < 12 then Bus.wired s else s Sel.GATE + s Sel.DOT)
    (ho : ¬k < 12 → a offset = ((k - 12 : Nat) : Ef))
    (hn : 0 < k → k < 5 → a near = ((k - 1 : Nat) : Ef)) :
    pairSum a (addressPairs c g q step back wired offset near k) = portAddress inner s m k := by
  have st := air.sel Sel.TRANSCRIPT (by decide)
  have sm := air.sel Sel.MEMORY (by decide)
  have ⟨d₀, d₁⟩ := ports.digits
  have tape : pairSum a (if k < 12 then [] else [(c.sel Sel.TRANSCRIPT, offset), (1, q.tapeOut)]) =
      if k < 12 then 0 else s Sel.TRANSCRIPT *
        (tapeBlock inner s + (inner.tapeOut : Ef) + ((k - 12 : Nat) : Ef)) := by
    split
    · rfl
    · next c =>
      simp only [pairSum, ho c, ports.tapeOut, one, st]
      grobner
  have batch : pairSum a (if k = 12 then [(1, q.batch)] else []) =
      if k = 12 then s Sel.BASE * m 62 else 0 := by
    split
    · simp only [pairSum, ports.batch, one]
      grobner
    · rfl
  have digits : pairSum a (if k < 2 then [(1, q.digits.getD k 0)] else []) =
      s Sel.DIGITS * (if k = 0 then m 60 else if k = 1 then m 61 else 0) := by
    split
    · next c =>
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;>
      simp only [pairSum, d₀, d₁, one, Nat.reduceEqDiff, ite_true, ite_false] <;> grobner
    · next c =>
      rw [ite_eq_right (by omega), ite_eq_right (by omega), Semiring.mul_zero]
      rfl
  have shift : ((48 + k : Nat) : Ef) = ((48 + k : Nat) : Ef) := rfl
  rw [addressPairs, pairSum, pairSum, pairSum, pair_sum_append, pair_sum_append, pair_sum_append,
    pair_sum_append, tape, step_sum one air groups ports hk hs hb, batch,
    fold_sum one air groups ports hk hn, digits, hw, hs, ports.cells, one, sm, air.main, portAddress]
  by_cases twelve : k = 12
  · subst twelve
    simp only [Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub, ite_true, ite_false]
    grobner
  · have sb : ∀ x y z : Ef, (if k < 6 then x else if k < 12 then y else if k = 12 then z else 0) =
        if k < 6 then x else if k < 12 then y else 0 := fun x y z => by rw [ite_eq_right twelve]
    rw [ite_eq_right twelve, sb]
    dsimp only
    generalize (if k < 12 then Bus.wired s else s Sel.GATE + s Sel.DOT) = x₁
    generalize (if k < 12 then (0 : Ef) else _) = x₂
    generalize (if k < 8 then _ else _ : Ef) = x₃
    generalize (if k < 6 then _ else _ : Ef) = x₄
    generalize (if k = 0 then (0 : Ef) else _) = x₅
    generalize (if k = 10 then _ else _ : Ef) = x₆
    generalize (if k = 0 then _ else _ : Ef) = x₇
    grobner

private theorem read_sum (one : a 1 = 1) (air : c.Have a s m n) (groups : g.Have a s m)
    {wired k : Nat} (hk : k < 16)
    (hw : a wired = if k < 12 then Bus.wired s else s Sel.GATE + s Sel.DOT) :
    pairSum a (readPairs c g wired k) = portReads s k := by
  have sb := air.sel Sel.BASE (by decide)
  have se := air.sel Sel.EXT (by decide)
  have sq := air.sel Sel.EQUALITY (by decide)
  have st := air.sel Sel.TRANSCRIPT (by decide)
  have sd := air.sel Sel.DIGITS (by decide)
  have sb' := air.sel (Sel.BASE + 1) (by decide)
  have lf := groups.leaf
  rcases cases_sixteen hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;>
  simp only [Nat.reduceLT, ite_true, ite_false] at hw <;>
  simp only [readPairs, foldReads, portReads, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff,
    ite_true, ite_false, pairSum, List.nil_append, List.cons_append, or_true, or_false, or_self,
    hw, sb, se, sq, st, sd, sb', lf, groups.fold, one, Bus.leaf] <;> grobner

theorem checkPort_sound (h : p.Realizes l words a) (air : c.Have a s m n) (groups : g.Have a s m)
    (ports : q.Have a inner s m gamma) {less : List Nat} {beta : Ef} (lesses : Less a less beta)
    {k : Nat} (hk : k < 16) : (checkPort p l c g q less k).Ensures fun t =>
      t.Is a gamma (portReads s k - s Sel.MEMORY * m (48 + k)) (portPrint inner s m beta k) := by
  have one := realizes_one h
  refine (checkConst_sound h _).bind fun step e₁ => ?_
  refine (checkConst_sound h _).bind fun back e₂ => ?_
  have when {here : Prop} [Decidable here] {check : Replay Nat} {other : Nat} {Q : Nat → Prop}
      (yes : here → check.Ensures Q) (no : ¬here → Q other) :
      (optional here check other).Ensures Q := by
    unfold optional
    split
    · next c => exact yes c
    · next c => exact .pure (no c)
  refine (when (Q := fun o => a o = if k < 12 then Bus.wired s else s Sel.GATE + s Sel.DOT)
    (fun high => (cell_two h _ _).mono fun o e => by
      rw [e, air.sel _ (by decide), air.sel _ (by decide), ite_eq_right high])
    fun low => by rw [ite_eq_left (Decidable.not_not.1 low)]; exact groups.wired).bind
      fun wired e₃ => ?_
  refine (when (Q := fun o => ¬k < 12 → a o = ((k - 12 : Nat) : Ef))
    (fun _ => (checkConst_sound h _).mono fun o e _ => e) fun low c => absurd c low).bind
      fun offset e₄ => ?_
  refine (when (Q := fun o => 0 < k → k < 5 → a o = ((k - 1 : Nat) : Ef))
    (fun _ => (checkConst_sound h _).mono fun o e _ _ => e) fun low c d => absurd ⟨c, d⟩ low).bind
      fun near e₅ => ?_
  refine (checkDot_sound h _ _).bind fun address e₆ => ?_
  refine (checkDot_sound h _ _).bind fun den e₇ => ?_
  refine (checkConst_sound h _).bind fun minus e₈ => ?_
  refine (checkMul_sound h _ _).bind fun count e₉ => ?_
  refine (checkDot_sound h _ _).bind fun num e₁₀ => .pure ⟨?_, ?_⟩
  · unfold Denotes at e₈ e₉ e₁₀
    rw [value_minus_one] at e₈
    rw [e₁₀, pair_sum_append, read_sum one air groups hk e₃, pairSum, pairSum, e₉, e₈,
      air.sel _ (by decide), air.main, realizes_zero h]
    grobner
  · unfold Denotes at e₁ e₂ e₆ e₇
    have six : a back = -6 := e₂.trans (value_minus 6)
    rw [address_sum one air groups ports hk e₁ six e₃ e₄ e₅, realizes_zero h, Semiring.add_zero] at e₆
    simp only [e₇, pairSum, e₆, lesses 1 (by decide), lesses 2 (by decide), lesses 3 (by decide),
      lesses 4 (by decide), air.main, ports.fixed, portPrint]
    grobner

theorem checkPortSlots_sound (h : p.Realizes l words a) (air : c.Have a s m n)
    (groups : g.Have a s m) (ports : q.Have a inner s m gamma) {less : List Nat} {beta : Ef}
    (lesses : Less a less beta) : ∀ r k, k + r ≤ 16 →
    (checkPortSlots p l c g q less r k).Ensures fun ts => ∀ i < r, (ts.getD i ⟨0, 0⟩).Is a gamma
      (portReads s (k + i) - s Sel.MEMORY * m (48 + (k + i))) (portPrint inner s m beta (k + i))
  | 0, _, _ => .pure fun _ hi => absurd hi (Nat.not_lt_zero _)
  | r + 1, k, le => by
    simp only [checkPortSlots, force_eq]
    refine (checkPort_sound h air groups ports lesses (by omega)).bind fun t e => ?_
    refine (checkPortSlots_sound h air groups ports lesses r (k + 1) (by omega)).bind fun ts all =>
      .pure fun i hi => ?_
    cases i with
    | zero => exact e
    | succ i =>
      have := all i (Nat.lt_of_succ_lt_succ hi)
      rwa [show k + 1 + i = k + (i + 1) by omega] at this

end
end

end Rvm.Reflect
