import Rvm.Reflect.Row

/-! Replaying the three rows of Poseidon2.

The checks follow `external`, `external_transposed` and the methods `round`, `carry`, `first`
and `second` of `Chips` in `core/rvm/src/air.rs`. Their theorems give the functions with
these names in `Rvm.Poseidon2`. The partial rounds advance by three at a time, and
`check_steps` is an induction over these steps. -/
noncomputable section

namespace Rvm.Reflect

open Replay Poseidon2
open Lean.Grind (Semiring)

/-- The cells have the lanes of a state. -/
def Lanes (a : Assignment) (c : Nat → Nat) (s : State) : Prop := ∀ i < 16, a (c i) = get s i

/-- Lane `i` of a list of cells. -/
abbrev lane (cs : List Nat) (i : Nat) : Nat := nth 0 cs i

/-! ## The external layer -/

section
variable (p : FullProgram) (l : Layout)

/-- Row `j` of `BLOCK` on the four cells from `b` on. -/
def blockTerms (x : Nat → Nat) (b : Nat) : Nat → List (Nat × Nat)
  | 0 => [(2, x b), (3, x (b + 1)), (1, x (b + 2)), (1, x (b + 3))]
  | 1 => [(1, x b), (2, x (b + 1)), (3, x (b + 2)), (1, x (b + 3))]
  | 2 => [(1, x b), (1, x (b + 1)), (2, x (b + 2)), (3, x (b + 3))]
  | _ => [(3, x b), (1, x (b + 1)), (1, x (b + 2)), (2, x (b + 3))]

/-- `external`. -/
def checkExternal (x : Nat → Nat) : Replay (List Nat) := do
  let y ← checkList (fun i => checkLinear p l (blockTerms x (i / 4 * 4) (i % 4)) 0) 16 0
  let sums ← checkList (fun j => checkSum p l [lane y j, lane y (j + 4), lane y (j + 8),
    lane y (j + 12)]) 4 0
  checkList (fun i => checkSum p l [lane y i, lane sums (i % 4)]) 16 0

/-- Minus column `i` of `BLOCK` on the first four cells. -/
def columnTerms (v : Nat → Nat) : Nat → List (Nat × Nat)
  | 0 => [(minus 2, v 0), (minus 1, v 1), (minus 1, v 2), (minus 3, v 3)]
  | 1 => [(minus 3, v 0), (minus 2, v 1), (minus 1, v 2), (minus 1, v 3)]
  | 2 => [(minus 1, v 0), (minus 3, v 1), (minus 2, v 2), (minus 1, v 3)]
  | _ => [(minus 1, v 0), (minus 1, v 1), (minus 3, v 2), (minus 2, v 3)]

/-- `external_transposed`. -/
def checkTransposed (alphas : List Nat) : Replay (List Nat) := do
  let sums ← checkList (fun j => checkSum p l [lane alphas j, lane alphas (j + 4),
    lane alphas (j + 8), lane alphas (j + 12)]) 4 0
  let own ← checkList (fun i => checkLinear p l (columnTerms (lane alphas) i) 0) 4 0
  let shared ← checkList (fun i => checkLinear p l (columnTerms (lane sums) i) 0) 4 0
  checkList (fun i => checkFma p l (lane alphas (i / 4 * 4)) (lane own (i % 4))
    (lane shared (i % 4))) 16 0

/-! ## Full rounds -/

/-- The products of `Chips::round`, `n` lanes from lane `i` on. Each seventh power is followed
by its two products. -/
def checkLanes (alphas weights : List Nat) (state out key : Nat → Nat) :
    Nat → Nat → Replay (List (Nat × Nat))
  | 0, _ => pure []
  | n + 1, i => do
    let z ← force (state i) fun x => checkSeventh p l x (key i)
    let rest ← force (i + 1) (checkLanes alphas weights state out key n)
    pure ((lane alphas i, out i) :: (lane weights i, z) :: rest)

/-- `full_key` as a numeral. All keys of a round share the list that starts with them. -/
def fullKeyAt (r : Nat) : Nat → Nat := nth 0 (Compiled.Poseidon2.keys.drop
  (select (Nat.blt r 4) (Nat.mul 16 r) (Nat.add 86 (Nat.mul 16 (Nat.sub r 4)))))

private theorem fullKeyAt_eq (r i : Nat) : fullKeyAt r i =
    Compiled.Poseidon2.keys.getD (if r < 4 then 16 * r + i else 86 + 16 * (r - 4) + i) 0 := by
  rw [fullKeyAt, nth_drop, select_eq]
  by_cases first : r < 4
  · rw [show Nat.blt r 4 = true from Nat.ble_eq_true_of_le first, ite_eq_left first]
    rfl
  · rw [show Nat.blt r 4 = false from Bool.eq_false_iff.2 fun c => first (Nat.le_of_ble_eq_true c),
      ite_eq_right first]
    rfl

/-- `Chips::round`. -/
def checkRound (alphas weights : List Nat) (r : Nat) (state out : Nat → Nat) : Replay Nat := do
  let pairs ← checkLanes p l alphas weights state out (fullKeyAt r) 16 0
  checkDot p l pairs 0

/-- `Chips::carry`. -/
def checkCarry (alphas : List Nat) (c : AirCells) (start : Nat) : Replay Nat := do
  let e ← checkList (fun i => checkSub p l (c.next (16 + i)) (c.main (start + i))) 4 0
  checkBatch p l alphas 0 e

/-- `Chips::first`. -/
def checkFirst (alphas weights : List Nat) (c : AirCells) : Replay Nat := do
  let s ← checkExternal p l c.main
  let r₀ ← checkRound p l alphas weights 0 (lane s) fun i => c.main (16 + i)
  let r₁ ← checkRound p l alphas weights 1 (fun i => c.main (16 + i)) fun i => c.main (32 + i)
  let r₂ ← checkRound p l alphas weights 2 (fun i => c.main (32 + i)) fun i => c.main (48 + i)
  let r₃ ← checkRound p l alphas weights 3 (fun i => c.main (48 + i)) c.next
  let carry ← checkCarry p l alphas c 0
  checkDot p l [(lane alphas 16, r₁), (lane alphas 32, r₂), (lane alphas 48, r₃),
    (lane alphas 64, carry)] r₀

/-! ## Partial rounds -/

/-- `DIAG_16[i]^e`. -/
def diagAt (e i : Nat) : Nat :=
  Nat.mod (Nat.pow (nth 0 Compiled.Poseidon2.diag i) e) 18446744069414584321

/-- `x d + …` for the lanes from `i` on and the powers `e` of their constants. -/
def diagTerms (e : Nat) : List Nat → Nat → List (Nat × Nat)
  | [], _ => []
  | x :: xs, i => (diagAt e i, x) :: diagTerms e xs (i + 1)

/-- The sum of these powers over the last fifteen lanes. -/
def diagSum (e : Nat) : Nat := ((List.range 15).foldl (fun v i => v + diagAt e (i + 1)) 0) %
  18446744069414584321

/-- One round of a step: the two products of its seventh power, the sum of all lanes, and the
next first lane. `known` are the earlier sums of this step with their factors. -/
def checkInner (less d alpha y key t first : Nat) (rest : List Nat) (known : List (Nat × Nat)) :
    Replay (List (Nat × Nat) × Nat × Nat) := do
  let z ← checkSeventh p l first key
  let weight ← checkMul p l less alpha
  let sum ← checkLinear p l (diagTerms t rest 1 ++ known) y
  let lead ← checkFma p l d y sum
  pure ([(alpha, y), (weight, z)], sum, lead)

/-- The lanes from `i` on after a step of `e` rounds. -/
def checkOthers (e : Nat) (known : Nat → List (Nat × Nat)) (sum : Nat) :
    List Nat → Nat → Replay (List Nat)
  | [], _ => pure []
  | x :: xs, i => do
    let y ← checkLinear p l ((diagAt e i, x) :: known i) sum
    let ys ← checkOthers e known sum xs (i + 1)
    pure (y :: ys)

/-- `partial_key` as a numeral. -/
def partialKeyAt : Nat → Nat := nth 0 (Compiled.Poseidon2.keys.drop 64)

/-- Three rounds from round `j` on. The result is the list of products and the next state, its
first lane apart. -/
def checkThreeRounds (less d : Nat) (alphas : List Nat) (y : Nat → Nat) (j first : Nat)
    (rest : List Nat) : Replay (List (Nat × Nat) × Nat × List Nat) := do
  let r₀ ← checkInner p l less d (lane alphas j) (y j) (partialKeyAt j) 0 first rest []
  let r₁ ← checkInner p l less d (lane alphas (j + 1)) (y (j + 1)) (partialKeyAt (j + 1)) 1 r₀.2.2
    rest [(diagSum 0, r₀.2.1)]
  let r₂ ← checkInner p l less d (lane alphas (j + 2)) (y (j + 2)) (partialKeyAt (j + 2)) 2 r₁.2.2
    rest [(diagSum 1, r₀.2.1), (diagSum 0, r₁.2.1)]
  let rest ← checkOthers p l 3 (fun i => [(diagAt 2 i, r₀.2.1), (diagAt 1 i, r₁.2.1)]) r₂.2.1 rest 1
  pure (r₀.1 ++ (r₁.1 ++ r₂.1), r₂.2.2, rest)

/-- `n` steps of three rounds, from step `k` on. -/
def checkSteps (less d : Nat) (alphas : List Nat) (y : Nat → Nat) :
    Nat → Nat → Nat → List Nat → Replay (List (Nat × Nat) × Nat × List Nat)
  | 0, _, first, rest => pure ([], first, rest)
  | n + 1, k, first, rest => do
    let s ← force (3 * k) fun j => checkThreeRounds p l less d alphas y j first rest
    let t ← force (k + 1) fun k => checkSteps less d alphas y n k s.2.1 s.2.2
    pure (s.1 ++ t.1, t.2)

/-- `Chips::second`. -/
def checkSecond (alphas weights : List Nat) (c : AirCells) : Replay Nat := do
  let less ← checkConst p l 18446744069414584320
  let d ← checkConst p l (nth 0 Compiled.Poseidon2.diag 0)
  let y := fun j => c.main (20 + j)
  let s ← checkSteps p l less d alphas y 7 0 (c.main 0) (cells (fun i => c.main (i + 1)) 15)
  let r ← checkInner p l less d (lane alphas 21) (y 21) (partialKeyAt 21) 0 s.2.1 s.2.2 []
  let rest ← checkOthers p l 1 (fun _ => []) r.2.1 s.2.2 1
  let partials ← checkDot p l (s.1 ++ r.1) 0
  let fifth := fun i => c.main (42 + i)
  let x ← checkRound p l alphas weights 4 (lane (r.2.2 :: rest)) fifth
  let z ← checkRound p l alphas weights 5 fifth c.next
  let carry ← checkCarry p l alphas c 16
  checkDot p l [(lane alphas 22, x), (lane alphas 38, z), (lane alphas 54, carry)] partials

/-- The two rounds of `Chips::third`. -/
def checkThirdRounds (alphas weights : List Nat) (c : AirCells) : Replay (Nat × Nat) := do
  let seventh := fun i => c.main (20 + i)
  let x ← checkRound p l alphas weights 6 c.main seventh
  let y ← checkRound p l alphas weights 7 seventh fun i => c.main (36 + i)
  pure (x, y)

end

/-! ## Soundness -/

section
variable {p : FullProgram} {l : Layout} {words : Nat → Fp} {a : Assignment}

private theorem small_values : value 1 = 1 ∧ value 2 = 2 ∧ value 3 = 3 ∧
    value (minus 1) = -1 ∧ value (minus 2) = -2 ∧ value (minus 3) = -3 := by decide

private theorem sum_four (h : p.Realizes l words a) (x y z w : Nat) :
    (checkSum p l [x, y, z, w]).Ensures fun c => a c = a x + a y + a z + a w :=
  (checkSum_sound h _).mono fun c e => by
    unfold Denotes at e
    simp only [e, cellSum]
    grobner

private theorem block_sum {x : Nat → Nat} {s : State} (lanes : Lanes a x s) {b : Nat}
    (hb : b + 3 < 16) (j : Nat) : termSum a (blockTerms x b j) =
      mix (get s b) (get s (b + 1)) (get s (b + 2)) (get s (b + 3)) j := by
  have ⟨one, two, three, _⟩ := small_values
  unfold blockTerms mix
  split <;> simp only [termSum, one, two, three, lanes b (by omega), lanes (b + 1) (by omega),
    lanes (b + 2) (by omega), lanes (b + 3) (by omega)] <;> grobner

private theorem get_external (s : State) {i : Nat} (hi : i < 16) :
    get (external s) i = mixed s i + (mixed s (i % 4) + mixed s (i % 4 + 4) + mixed s (i % 4 + 8) +
      mixed s (i % 4 + 12)) := by
  have val : (Fin.ofNat 16 i).val = i := Nat.mod_eq_of_lt hi
  simp only [Poseidon2.get, Poseidon2.external, val]

theorem checkExternal_sound (h : p.Realizes l words a) {x : Nat → Nat} {s : State}
    (lanes : Lanes a x s) : (checkExternal p l x).Ensures fun y => Lanes a (lane y) (external s) := by
  refine (checkList_all (a := a) 16 (g := mixed s) fun i hi => (checkLinear_sound h _ _).mono fun c e => ?_).bind
    fun y ⟨_, ys⟩ => ?_
  · unfold Denotes at e
    rw [e, realizes_zero h, Semiring.add_zero, block_sum lanes (by omega)]
    rfl
  refine (checkList_all (a := a) 4 (g := fun j => mixed s j + mixed s (j + 4) + mixed s (j + 8) +
    mixed s (j + 12)) fun j hj => (sum_four h _ _ _ _).mono fun c e => ?_).bind fun sums ⟨_, all⟩ => ?_
  · rw [e]
    exact congr (congrArg _ (congr (congrArg _ (congr (congrArg _ (ys j (by omega)))
      (ys (j + 4) (by omega)))) (ys (j + 8) (by omega)))) (ys (j + 12) (by omega))
  refine (checkList_all (a := a) 16 (g := get (external s)) fun i hi => (checkSum_sound h _).mono
    fun c e => ?_).mono fun out ⟨_, o⟩ i hi => o i hi
  unfold Denotes at e
  rw [e, get_external s hi, cellSum, cellSum, cellSum, Semiring.add_zero]
  exact congr (congrArg _ (ys i hi)) (all (i % 4) (Nat.mod_lt _ (by decide)))

private theorem column_sum {v : Nat → Nat} {w : Nat → Ef} (cells : ∀ i < 4, a (v i) = w i) (i : Nat) :
    termSum a (columnTerms v i) = column w i := by
  have ⟨_, _, _, one, two, three⟩ := small_values
  unfold columnTerms column
  split <;> simp only [termSum, one, two, three, cells 0 (by decide), cells 1 (by decide),
    cells 2 (by decide), cells 3 (by decide)] <;> grobner

/-- The cells of the weights of a round. -/
def Weights (a : Assignment) (weights : List Nat) (alpha : Ef) : Prop :=
  ∀ i < 16, at' a weights i = externalTransposed alpha i

theorem checkTransposed_sound (h : p.Realizes l words a) {alphas : List Nat} {alpha : Ef} {m : Nat}
    (powers : Powers a alphas alpha m) (hm : 16 ≤ m) :
    (checkTransposed p l alphas).Ensures fun w => Weights a w alpha := by
  have power (i : Nat) (hi : i < 16) : a (lane alphas i) = alpha ^ i := powers.all i (by omega)
  refine (checkList_all (a := a) 4 (g := fun j => alpha ^ j + alpha ^ (j + 4) + alpha ^ (j + 8) +
    alpha ^ (j + 12)) fun j hj => (sum_four h _ _ _ _).mono fun c e => ?_).bind fun sums ⟨_, all⟩ => ?_
  · rw [e, power j (by omega), power (j + 4) (by omega), power (j + 8) (by omega),
      power (j + 12) (by omega)]
  refine (checkList_all (a := a) 4 (g := column (alpha ^ ·)) fun i hi => (checkLinear_sound h _ _).mono
    fun c e => ?_).bind fun own ⟨_, owns⟩ => ?_
  · unfold Denotes at e
    rw [e, realizes_zero h, Semiring.add_zero, column_sum fun i hi => power i (by omega)]
  refine (checkList_all (a := a) 4 (g := column fun j => alpha ^ j + alpha ^ (j + 4) + alpha ^ (j + 8) +
    alpha ^ (j + 12)) fun i hi => (checkLinear_sound h _ _).mono fun c e => ?_).bind
      fun shared ⟨_, shares⟩ => ?_
  · unfold Denotes at e
    rw [e, realizes_zero h, Semiring.add_zero, column_sum (v := lane sums) all]
  refine (checkList_all (a := a) 16 fun i hi => (checkFma_sound h _ _ _).mono fun c e => ?_).mono
    fun out ⟨_, o⟩ => o
  unfold Denotes at e
  rw [e, power _ (by omega)]
  exact congr (congrArg _ (congrArg _ (owns (i % 4) (Nat.mod_lt _ (by decide)))))
    (shares (i % 4) (Nat.mod_lt _ (by decide)))

/-! ### Full rounds -/

private theorem check_lanes (h : p.Realizes l words a) (alphas weights : List Nat)
    (state out key : Nat → Nat) : ∀ n i,
    (checkLanes p l alphas weights state out key n i).Ensures fun pairs =>
      pairSum a pairs = sumTo (fun k => at' a alphas (i + k) * a (out (i + k)) +
        at' a weights (i + k) * (a (state (i + k)) + value (key (i + k))) ^ 7) n
  | 0, _ => .pure rfl
  | n + 1, i => by
    simp only [checkLanes, force_eq]
    refine (checkSeventh_sound h _ _).bind fun z e => (check_lanes h alphas weights state out key n
      (i + 1)).bind fun rest r => .pure ?_
    unfold Denotes at e
    rw [pairSum, pairSum, r, sumTo_front, e, ← Semiring.add_assoc]
    refine congrArg _ (sumTo_congr fun k _ => ?_)
    rw [show i + 1 + k = i + (k + 1) by omega]

theorem checkRound_sound (h : p.Realizes l words a) {alphas weights : List Nat} {alpha : Ef}
    {m : Nat} (powers : Powers a alphas alpha m) (hm : 16 ≤ m) (weighted : Weights a weights alpha)
    (r : Nat) {state out : Nat → Nat} {s t : State} (hs : Lanes a state s) (ht : Lanes a out t) :
    (checkRound p l alphas weights r state out).Ensures fun c => a c = round alpha r s t := by
  refine (check_lanes h alphas weights state out _ 16 0).bind fun pairs e =>
    (checkDot_sound h _ _).mono fun c o => ?_
  unfold Denotes at o
  rw [o, e, realizes_zero h, Semiring.add_zero, round]
  refine sumTo_congr fun i hi => ?_
  rw [Nat.zero_add, powers.all i (by omega), weighted i hi, hs i hi, ht i hi, fullKeyAt_eq]
  rfl

theorem columns_lanes {f : Nat → Nat} {m : Nat → Ef} (main : ∀ i, a (f i) = m i) (start : Nat) :
    Lanes a (fun i => f (start + i)) (columns m start) := fun i hi => by
  have val : (Fin.ofNat 16 i).val = i := Nat.mod_eq_of_lt hi
  rw [main, Poseidon2.get, columns, val]

private theorem columns_start {f : Nat → Nat} {m : Nat → Ef} (main : ∀ i, a (f i) = m i) :
    Lanes a f (columns m 0) := fun i hi => by
  have : a (f (0 + i)) = _ := columns_lanes main 0 i hi
  rwa [Nat.zero_add] at this

theorem checkCarry_sound (h : p.Realizes l words a) {alphas : List Nat} {alpha : Ef}
    {k : Nat} (powers : Powers a alphas alpha k) (hk : 4 ≤ k) {c : AirCells} {s m n : Nat → Ef}
    (have' : c.Have a s m n) (start : Nat) :
    (checkCarry p l alphas c start).Ensures fun o => a o = carry alpha m n start := by
  refine (checkList_all (a := a) 4 (g := fun i => n (16 + i) - m (start + i)) fun i _ =>
    (checkSub_sound h _ _).mono fun o e => ?_).bind fun e ⟨size, all⟩ =>
      checkBatch_first h powers size hk all
  unfold Denotes at e
  rw [e, have'.main, have'.next]

theorem checkFirst_sound (h : p.Realizes l words a) {alphas weights : List Nat} {alpha : Ef}
    (powers : Powers a alphas alpha 82) (weighted : Weights a weights alpha) {c : AirCells}
    {s m n : Nat → Ef} (have' : c.Have a s m n) :
    (checkFirst p l alphas weights c).Ensures fun o => a o = first alpha m n := by
  have cols := columns_lanes have'.main
  have round := fun r {state out : Nat → Nat} {s t : State} (hs : Lanes a state s)
    (ht : Lanes a out t) => checkRound_sound h powers (by decide) weighted r hs ht
  refine (checkExternal_sound h (columns_start have'.main)).bind fun s hs => ?_
  refine (round 0 hs (cols 16)).bind fun r₀ e₀ => ?_
  refine (round 1 (cols 16) (cols 32)).bind fun r₁ e₁ => ?_
  refine (round 2 (cols 32) (cols 48)).bind fun r₂ e₂ => ?_
  refine (round 3 (cols 48) (columns_start have'.next)).bind fun r₃ e₃ => ?_
  refine (checkCarry_sound h powers (by decide) have' 0).bind fun carry e₄ => ?_
  refine (checkDot_sound h _ _).mono fun o e => ?_
  unfold Denotes at e
  have p₁ : a (lane alphas 16) = _ := powers.all 16 (by decide)
  have p₂ : a (lane alphas 32) = _ := powers.all 32 (by decide)
  have p₃ : a (lane alphas 48) = _ := powers.all 48 (by decide)
  have p₄ : a (lane alphas 64) = _ := powers.all 64 (by decide)
  rw [e, first]
  simp only [pairSum, p₁, p₂, p₃, p₄, e₀, e₁, e₂, e₃, e₄]
  generalize alpha ^ 16 = x₁
  generalize alpha ^ 32 = x₂
  generalize alpha ^ 48 = x₃
  generalize alpha ^ 64 = x₄
  grobner

theorem checkThirdRounds_sound (h : p.Realizes l words a) {alphas weights : List Nat} {alpha : Ef}
    (powers : Powers a alphas alpha 82) (weighted : Weights a weights alpha) {c : AirCells}
    {s m n : Nat → Ef} (have' : c.Have a s m n) :
    (checkThirdRounds p l alphas weights c).Ensures fun o =>
      a o.1 + alpha ^ 16 * a o.2 = third alpha m := by
  have cols := columns_lanes have'.main
  refine (checkRound_sound h powers (by decide) weighted 6 (columns_start have'.main)
    (cols 20)).bind fun x e => ?_
  refine (checkRound_sound h powers (by decide) weighted 7 (cols 20) (cols 36)).bind fun y f =>
    .pure ?_
  rw [e, f, third]

/-! ### Partial rounds -/

private theorem diag_value (e i : Nat) : value (diagAt e i) = diag i ^ e := by
  rw [diagAt, nth_eq]
  exact value_power _ e

private theorem diag_sums : value (diagSum 0) = diagPowers 0 ∧ value (diagSum 1) = diagPowers 1 := by
  decide +kernel

private theorem diag_terms (e : Nat) : ∀ (xs : List Nat) (i : Nat), termSum a (diagTerms e xs i) =
    sumTo (fun k => diag (i + k) ^ e * at' a xs k) xs.length
  | [], _ => rfl
  | x :: xs, i => by
    rw [diagTerms, termSum, diag_terms e xs (i + 1), List.length_cons, sumTo_front, diag_value]
    refine congrArg _ (sumTo_congr fun k _ => ?_)
    rw [show i + 1 + k = i + (k + 1) by omega]
    rfl

/-- A state with its first lane apart. -/
structure Split (a : Assignment) (first : Nat) (rest : List Nat) (s : State) : Prop where
  first : a first = s 0
  size : rest.length = 15
  rest : ∀ i < 15, at' a rest i = get s (i + 1)

private theorem Split.sum {first : Nat} {rest : List Nat} {s : State} (split : Split a first rest s)
    (e : Nat) : termSum a (diagTerms e rest 1) = Poseidon2.rest s e := by
  rw [diag_terms, split.size]
  refine sumTo_congr fun i hi => ?_
  rw [split.rest i hi, Nat.add_comm 1 i]

private theorem Split.lanes {first : Nat} {rest : List Nat} {s : State}
    (split : Split a first rest s) : Lanes a (lane (first :: rest)) s := fun i hi => by
  cases i with
  | zero => exact split.first
  | succ i => exact split.rest i (by omega)

/-- The products of round `j` with the seventh power of the lane `x`. -/
private def term (alpha : Ef) (y : Nat → Ef) (j : Nat) (x : Ef) : Ef :=
  alpha ^ j * y j + -1 * alpha ^ j * (x + partialKey j) ^ 7

private theorem check_inner (h : p.Realizes l words a) {less d c y first t j : Nat}
    {rest : List Nat} {known : List (Nat × Nat)} {s : State} {alpha x : Ef} {ys : Nat → Ef}
    (hless : a less = -1) (hd : a d = diag 0) (hc : a c = alpha ^ j) (hy : a y = ys j)
    (hx : a first = x) (split : ∃ first, Split a first rest s) :
    (checkInner p l less d c y (partialKeyAt j) t first rest known).Ensures fun r =>
      pairSum a r.1 = term alpha ys j x ∧
      a r.2.1 = ys j + (Poseidon2.rest s t + termSum a known) ∧ a r.2.2 = diag 0 * ys j + a r.2.1 := by
  obtain ⟨_, split⟩ := split
  refine (checkSeventh_sound h _ _).bind fun z e₁ => ?_
  refine (checkMul_sound h _ _).bind fun weight e₂ => ?_
  refine (checkLinear_sound h _ _).bind fun sum e₃ => ?_
  refine (checkFma_sound h _ _ _).bind fun lead e₄ => .pure ⟨?_, ?_, ?_⟩
  · unfold Denotes at e₁ e₂
    have key : value (partialKeyAt j) = partialKey j := congrArg value (nth_drop 0 _ 64 j)
    simp only [pairSum, e₁, e₂, hless, hc, hy, hx, key, term, Semiring.add_zero]
  · unfold Denotes at e₃
    rw [e₃, term_sum_append, split.sum, hy, Semiring.add_comm]
  · unfold Denotes at e₄
    rw [e₄, hd, hy]

private theorem check_others (h : p.Realizes l words a) (e : Nat) (known : Nat → List (Nat × Nat))
    (sum : Nat) : ∀ (xs : List Nat) (i : Nat), (checkOthers p l e known sum xs i).Ensures fun ys =>
      ys.length = xs.length ∧ ∀ k < xs.length, at' a ys k =
        diag (i + k) ^ e * at' a xs k + termSum a (known (i + k)) + a sum
  | [], _ => .pure ⟨rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | x :: xs, i => by
    refine (checkLinear_sound h _ _).bind fun y o => (check_others h e known sum xs (i + 1)).bind
      fun ys ⟨size, all⟩ => .pure ⟨by rw [List.length_cons, size, List.length_cons], fun k hk => ?_⟩
    unfold Denotes at o
    cases k with
    | zero =>
      rw [termSum, diag_value] at o
      exact o
    | succ k =>
      have := all k (Nat.lt_of_succ_lt_succ hk)
      rwa [show i + 1 + k = i + (k + 1) by omega] at this

/-- The other lanes after a step, from their values. -/
private theorem after_split {first : Nat} {rest : List Nat} {s : State} {ys : Nat → Ef}
    {e : Nat} (hfirst : a first = lead s ys e) (size : rest.length = 15)
    (all : ∀ i < 15, at' a rest i = get (after s ys e) (i + 1)) :
    Split a first rest (after s ys e) :=
  ⟨hfirst, size, all⟩

private theorem get_after (s : State) (ys : Nat → Ef) (e : Nat) {i : Nat} (hi : i < 15) :
    get (after s ys e) (i + 1) =
      if e = 1 then diag (i + 1) ^ 1 * get s (i + 1) + sums s ys 0
      else if e = 2 then diag (i + 1) ^ 2 * get s (i + 1) + diag (i + 1) ^ 1 * sums s ys 0 + sums s ys 1
      else diag (i + 1) ^ 3 * get s (i + 1) +
        (diag (i + 1) ^ 2 * sums s ys 0 + diag (i + 1) ^ 1 * sums s ys 1) + sums s ys 2 := by
  have val : (Fin.ofNat 16 (i + 1)).val = i + 1 := Nat.mod_eq_of_lt (by omega)
  have ne : Fin.ofNat 16 (i + 1) ≠ 0 := fun c => by
    have := congrArg Fin.val c
    rw [val] at this
    exact Nat.succ_ne_zero i this
  unfold Poseidon2.get after
  rw [ite_eq_right ne, val]

private theorem sums_eq (s : State) (ys : Nat → Ef) :
    sums s ys 0 = ys 0 + Poseidon2.rest s 0 ∧
    sums s ys 1 = ys 1 + (Poseidon2.rest s 1 + diagPowers 0 * sums s ys 0) ∧
    sums s ys 2 = ys 2 + (Poseidon2.rest s 2 + diagPowers 1 * sums s ys 0 +
      diagPowers 0 * sums s ys 1) := ⟨rfl, rfl, rfl⟩

private theorem lead_zero (s : State) (ys : Nat → Ef) : lead s ys 0 = s 0 := ite_eq_left rfl

private theorem lead_succ (s : State) (ys : Nat → Ef) (t : Nat) :
    lead s ys (t + 1) = diag 0 * ys t + sums s ys t := ite_eq_right (Nat.succ_ne_zero t)

private theorem check_three (h : p.Realizes l words a) {less d first j : Nat} {alphas rest : List Nat}
    {y : Nat → Nat} {s : State} {alpha : Ef} {ys : Nat → Ef} (hless : a less = -1)
    (hd : a d = diag 0) (powers : ∀ i < 3, a (lane alphas (j + i)) = alpha ^ (j + i))
    (hy : ∀ i, a (y i) = ys i) (split : Split a first rest s) :
    (checkThreeRounds p l less d alphas y j first rest).Ensures fun r =>
      pairSum a r.1 = term alpha ys j (lead s (fun i => ys (j + i)) 0) +
        term alpha ys (j + 1) (lead s (fun i => ys (j + i)) 1) +
        term alpha ys (j + 2) (lead s (fun i => ys (j + i)) 2) ∧
      Split a r.2.1 r.2.2 (after s (fun i => ys (j + i)) 3) := by
  have ⟨c₀, c₁⟩ := diag_sums
  have ⟨t₀, t₁, t₂⟩ := sums_eq s fun i => ys (j + i)
  refine (check_inner h hless hd (powers 0 (by decide)) (hy j) split.first ⟨_, split⟩).bind
    fun r₀ ⟨p₀, s₀, l₀⟩ => ?_
  have s₀ : a r₀.2.1 = sums s (fun i => ys (j + i)) 0 := by
    rw [s₀, termSum, Semiring.add_zero (Poseidon2.rest s 0), t₀]
  refine (check_inner h hless hd (powers 1 (by decide)) (hy (j + 1)) l₀ ⟨_, split⟩).bind
    fun r₁ ⟨p₁, s₁, l₁⟩ => ?_
  have s₁ : a r₁.2.1 = sums s (fun i => ys (j + i)) 1 := by
    rw [s₁, termSum, termSum, Semiring.add_zero, c₀, s₀, t₁]
  refine (check_inner h hless hd (powers 2 (by decide)) (hy (j + 2)) l₁ ⟨_, split⟩).bind
    fun r₂ ⟨p₂, s₂, l₂⟩ => ?_
  have s₂ : a r₂.2.1 = sums s (fun i => ys (j + i)) 2 := by
    rw [s₂, termSum, termSum, termSum, Semiring.add_zero, c₀, c₁, s₀, s₁, t₂, Semiring.add_assoc]
  refine (check_others h 3 _ _ rest 1).bind fun out ⟨size, all⟩ => .pure ⟨?_, ?_, ?_, ?_⟩
  · rw [pair_sum_append, pair_sum_append, p₀, p₁, p₂, s₀, s₁, ← Semiring.add_assoc,
      lead_zero, lead_succ, lead_succ, Nat.add_zero]
  · rw [l₂, s₂, after, ite_eq_left rfl, lead_succ]
  · rw [size, split.size]
  · intro i hi
    rw [split.size] at all
    rw [all i hi, get_after _ _ _ hi, ite_eq_right (by decide), ite_eq_right (by decide),
      split.rest i hi, termSum, termSum, termSum, Semiring.add_zero, diag_value, diag_value, s₀, s₁,
      s₂, Nat.add_comm 1 i]

/-- The products of step `n`. -/
private def stepTerm (alpha : Ef) (s : State) (ys : Nat → Ef) (n : Nat) : Ef :=
  term alpha ys (3 * n) (lead (steps s ys n) (fun i => ys (3 * n + i)) 0) +
    term alpha ys (3 * n + 1) (lead (steps s ys n) (fun i => ys (3 * n + i)) 1) +
    term alpha ys (3 * n + 2) (lead (steps s ys n) (fun i => ys (3 * n + i)) 2)

private theorem sum_front (f : Nat → Ef) (k n : Nat) : sumTo (fun i => f (k + i)) (n + 1) =
    f k + sumTo (fun i => f (k + 1 + i)) n := by
  rw [sumTo_front]
  refine congrArg (f k + ·) (sumTo_congr fun i _ => ?_)
  rw [show k + 1 + i = k + (i + 1) by omega]

private theorem check_steps (h : p.Realizes l words a) {less d : Nat} {alphas : List Nat}
    {y : Nat → Nat} {s : State} {alpha : Ef} {ys : Nat → Ef} (hless : a less = -1)
    (hd : a d = diag 0) (powers : ∀ i < 22, a (lane alphas i) = alpha ^ i)
    (hy : ∀ i, a (y i) = ys i) : ∀ n k first rest, k + n ≤ 7 → Split a first rest (steps s ys k) →
    (checkSteps p l less d alphas y n k first rest).Ensures fun r =>
      pairSum a r.1 = sumTo (fun i => stepTerm alpha s ys (k + i)) n ∧
      Split a r.2.1 r.2.2 (steps s ys (k + n))
  | 0, _, _, _, _, split => .pure ⟨rfl, split⟩
  | n + 1, k, first, rest, le, split => by
    simp only [checkSteps, force_eq]
    refine (check_three h hless hd (fun i hi => powers _ (by omega)) hy split).bind
      fun r ⟨e, next⟩ => ?_
    have next : Split a r.2.1 r.2.2 (steps s ys (k + 1)) := next
    refine (check_steps h hless hd powers hy n (k + 1) _ _ (by omega) next).bind
      fun t ⟨f, last⟩ => .pure ⟨?_, ?_⟩
    · rw [pair_sum_append, show _ = stepTerm alpha s ys k from e, f]
      exact (sum_front (stepTerm alpha s ys) k n).symm
    · rwa [show k + 1 + n = k + (n + 1) by omega] at last

private theorem partial_terms (alpha : Ef) (s : State) (ys : Nat → Ef) :
    sumTo (fun j => alpha ^ j * ys j + -1 * alpha ^ j * (partialLead s ys j + partialKey j) ^ 7) 22 =
      sumTo (stepTerm alpha s ys) 7 +
        term alpha ys 21 (lead (steps s ys 7) (fun i => ys (21 + i)) 0) := by
  have same (f : Nat → Ef) : sumTo f 22 =
      sumTo (fun n => f (3 * n) + f (3 * n + 1) + f (3 * n + 2)) 7 + f 21 := by
    simp only [sumTo, Nat.reduceMul, Nat.reduceAdd]
    grobner
  have lead' (n t : Nat) (ht : t < 3) : partialLead s ys (3 * n + t) =
      lead (steps s ys n) (fun i => ys (3 * n + i)) t := by
    rw [partialLead, show (3 * n + t) / 3 = n by omega, show (3 * n + t) % 3 = t by omega,
      Nat.mul_comm n 3]
  rw [same]
  refine congr (congrArg _ (sumTo_congr fun n _ => ?_)) ?_
  · rw [lead' n 1 (by decide), lead' n 2 (by decide), show partialLead s ys (3 * n) = _ from
      lead' n 0 (by decide)]
    rfl
  · rw [show partialLead s ys 21 = _ from lead' 7 0 (by decide)]
    rfl

theorem checkSecond_sound (h : p.Realizes l words a) {alphas weights : List Nat} {alpha : Ef}
    (powers : Powers a alphas alpha 82) (weighted : Weights a weights alpha) {c : AirCells}
    {s m n : Nat → Ef} (have' : c.Have a s m n) :
    (checkSecond p l alphas weights c).Ensures fun o => a o = second alpha m n := by
  have cols := columns_lanes have'.main
  have start := columns_start have'.main
  have round := fun r {state out : Nat → Nat} {s t : State} (hs : Lanes a state s)
    (ht : Lanes a out t) => checkRound_sound h powers (by decide) weighted r hs ht
  have hy (j : Nat) : a (c.main (20 + j)) = m (20 + j) := have'.main _
  have power (i : Nat) (hi : i < 82) : a (lane alphas i) = alpha ^ i := powers.all i hi
  refine (checkConst_sound h _).bind fun less e₁ => ?_
  refine (checkConst_sound h _).bind fun d e₂ => ?_
  have e₁ : a less = -1 := e₁.trans value_minus_one
  refine (check_steps (s := columns m 0) (ys := fun j => m (20 + j)) h e₁ e₂
    (fun i hi => power i (by omega)) hy 7 0 _ _ (by decide) ⟨start 0 (by decide), cells_length _ _,
      fun i hi => (at_cells _ hi).trans (start (i + 1) (by omega))⟩).bind fun r ⟨e₃, split⟩ => ?_
  refine (check_inner (ys := fun j => m (20 + j)) h e₁ e₂ (power 21 (by decide)) (hy 21) split.first
    ⟨_, split⟩).bind
    fun q ⟨e₄, s₀, l₀⟩ => ?_
  have s₀ : a q.2.1 = sums (steps (columns m 0) (fun j => m (20 + j)) 7)
      (fun i => m (20 + (21 + i))) 0 := by
    rw [s₀, termSum, Semiring.add_zero]
    rfl
  refine (check_others h 1 _ _ r.2.2 1).bind fun rest ⟨size, all⟩ => ?_
  rw [split.size] at size all
  have last : Split a q.2.2 rest (partialEnd (columns m 0) fun j => m (20 + j)) := by
    refine ⟨?_, size, fun i hi => ?_⟩
    · rw [l₀, s₀]
      rfl
    · rw [all i hi, partialEnd, get_after _ _ _ hi, ite_eq_left rfl, split.rest i hi, termSum,
        Semiring.add_zero, s₀, Nat.add_comm 1 i]
  refine (checkDot_sound h _ _).bind fun partials e₅ => ?_
  refine (round 4 last.lanes (cols 42)).bind fun x e₆ => ?_
  refine (round 5 (cols 42) (columns_start have'.next)).bind fun z e₇ => ?_
  refine (checkCarry_sound h powers (by decide) have' 16).bind fun carry e₈ => ?_
  refine (checkDot_sound h _ _).mono fun o e => ?_
  unfold Denotes at e e₅
  have all : a partials = sumTo (fun j => alpha ^ j * m (20 + j) + -1 * alpha ^ j *
      (partialLead (columns m 0) (fun j => m (20 + j)) j + partialKey j) ^ 7) 22 := by
    rw [e₅, pair_sum_append, e₃, e₄, realizes_zero h, Semiring.add_zero]
    refine Eq.trans ?_ (partial_terms alpha (columns m 0) fun j => m (20 + j)).symm
    exact congr (congrArg _ (sumTo_congr fun i _ => by rw [Nat.zero_add])) rfl
  rw [e, second]
  dsimp only
  rw [← all]
  simp only [pairSum, power 22 (by decide), power 38 (by decide), power 54 (by decide), e₆, e₇, e₈]
  generalize alpha ^ 22 = x₁
  generalize alpha ^ 38 = x₂
  generalize alpha ^ 54 = x₃
  grobner

end

end Rvm.Reflect
