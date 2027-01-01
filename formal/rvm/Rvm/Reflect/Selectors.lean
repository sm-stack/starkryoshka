import Rvm.Restart
import Rvm.Reflect.Combinators

/-! Replaying the selectors of a compiled verifier.

`selectors_at_point` of `core/rvm/src/layout.rs` evaluates the selectors of the inner machine
at the random row. `residues` goes over the coordinates once and keeps, for each residue
modulo three, the weight of all rows and of the rows below each end. `Point::at` and
`Point::from` are products along the coordinates. The functions here are the same loops over
cells, and the theorems are inductions along `belowMod`, `rowAtPoint` and `fromLoop`. So the
result has the values of `Layout.selectorsAtPoint`, and with the restarts of an aggregate
those of `markedAtPoint`. The layout `inner` is the one of the machine whose proof is
verified, and `l` the one of the program. -/
namespace Rvm.Reflect

open Replay
open Lean.Grind (Semiring)

/-- The cells of a value for each residue modulo three. -/
structure Residues where
  zero : Nat
  one : Nat
  two : Nat

def Residues.get (r : Residues) : Nat → Nat
  | 0 => r.zero
  | 1 => r.one
  | _ => r.two

/-! ## The loops -/

section
variable (p : FullProgram) (l : Layout)

/-- The three cells of `f 0`, `f 1` and `f 2`. -/
def checkEach (f : Nat → Replay Nat) : Replay Residues := do
  let x ← f 0
  let y ← f 1
  let z ← f 2
  pure ⟨x, y, z⟩

/-- `c · all + r · v`, with `v` shifted by the weight `w` of the bit. -/
def checkMix (c r w : Nat) (all v : Residues) : Replay Residues :=
  checkEach fun i => checkDot p l [(c, all.get i), (r, v.get ((i + 3 - w) % 3))] 0

/-- The step of bit `b` for the rows below each end. -/
def checkBelow (c r w b : Nat) (all : Residues) : List Nat → List Residues → Replay (List Residues)
  | e :: ends, v :: vs => do
    let next ← bif Nat.beq (e / 2 ^ b % 2) 1 then checkMix p l c r w all v
      else bif Nat.beq (e % 2 ^ b) 0 then pure v
      else checkEach fun i => checkMul p l c (v.get i)
    let rest ← checkBelow c r w b all ends vs
    pure (next :: rest)
  | _, _ => pure []

/-- `residues` after `b` bits: the cells for all rows, and for the rows below each end. -/
def checkResidues (point comp : Nat → Nat) (ends : List Nat) : Nat → Replay (Residues × List Residues)
  | 0 => pure (⟨1, 0, 0⟩, ends.map fun _ => ⟨0, 0, 0⟩)
  | b + 1 => do
    let s ← checkResidues point comp ends b
    force (comp b) fun c => force (point b) fun r => force (weight b) fun w => do
      let below ← checkBelow p l c r w b s.1 ends s.2
      let all ← bif ends.any (fun e => !Nat.beq (e / 2 ^ b / 2) 0) then checkMix p l c r w s.1 s.1
        else pure s.1
      pure (all, below)

/-- The cell of `factor`. -/
def factorCell (point comp : Nat → Nat) (row b : Nat) : Nat :=
  bif Nat.beq (row / 2 ^ b % 2) 1 then point b else comp b

/-- `Point::at`. -/
def checkAt (point comp : Nat → Nat) (row : Nat) : Nat → Replay Nat
  | 0 => pure 1
  | 1 => force (factorCell point comp row 0) fun c => pure c
  | n + 2 => do
    let v ← checkAt point comp row (n + 1)
    force (factorCell point comp row (n + 1)) (checkMul p l v)

/-- The loop of `Point::from`. -/
def checkFromLoop (point comp : Nat → Nat) (e : Nat) : Nat → Replay Nat
  | 0 => pure 1
  | n + 1 =>
    bif Nat.beq (e % 2 ^ (n + 1)) 0 then pure 1 else do
      let v ← checkFromLoop point comp e n
      force (point n) fun r =>
        bif Nat.beq (e / 2 ^ n % 2) 1 then checkMul p l r v
        else force (comp n) fun c => checkFma p l c v r

/-- `Point::from`. -/
def checkFrom (point comp : Nat → Nat) (n e : Nat) : Replay Nat :=
  bif Nat.beq (e / 2 ^ n) 0 then checkFromLoop p l point comp e n else pure 0

/-- The last end with its cell gives the cell of an equal end. -/
def checkNext (point comp : Nat → Nat) (n e : Nat) : Option (Nat × Nat) → Replay Nat
  | some last => bif Nat.beq e last.1 then pure last.2 else checkFrom p l point comp n e
  | none => checkFrom p l point comp n e

/-- `Point::from` for a list of ends. An end that equals the one before takes its cell. -/
def checkFroms (point comp : Nat → Nat) (n : Nat) : List Nat → Option (Nat × Nat) →
    Replay (List Nat)
  | [], _ => pure []
  | e :: ends, last => force e fun e => do
    let v ← checkNext p l point comp n e last
    let vs ← checkFroms point comp n ends (some (e, v))
    pure (v :: vs)

/-- `fold(zero, fma(v, two, r))` from the highest coordinate. -/
def checkIndex (point : Nat → Nat) (two : Nat) : Nat → Nat → Replay Nat
  | 0, v => pure v
  | n + 1, v => do
    let v ← force (point n) (checkFma p l v two)
    checkIndex point two n v

/-- The three selectors `from a - from b`, its product with the first coordinate, and the
difference of the two, in the order of their indices. -/
def checkPair (x y first : Nat) : Replay (Nat × Nat) := do
  let block ← checkSub p l x y
  let odd ← checkMul p l block first
  let even ← checkSub p l block odd
  pure (even, odd)

/-- `selectors_at_point`. The result has the cells of all 24 selectors. -/
def checkSelectors (inner : Layout) (point : Nat → Nat) : Replay (List Nat) :=
  force inner.rowLog fun n => do
  let complements ← checkComplements p l (cells point n)
  let comp := fun b => complements.getD b 0
  let chain := inner.hash + inner.transcript
  let ends ← force (3 * inner.hash) fun e₀ => force (3 * chain) fun e₁ =>
    force (3 * (chain + inner.chain)) fun e₂ => checkResidues p l point comp [e₀, e₁, e₂] n
  let hash := (ends.2.getD 0 ⟨0, 0, 0⟩).two
  let transcript := (ends.2.getD 1 ⟨0, 0, 0⟩).two
  let last := (ends.2.getD 2 ⟨0, 0, 0⟩).two
  let perms ← force (3 * inner.permutations) fun e => checkResidues p l point comp [e] n
  let rows := perms.2.getD 0 ⟨0, 0, 0⟩
  let s₄ ← checkSub p l transcript hash
  let s₅ ← checkSub p l last transcript
  let s₇ ← checkAt p l point comp 2 n
  let s₈ ← force (3 * inner.hash + 2) fun row => checkAt p l point comp row n
  let before ← force (3 * chain + 2) fun row => checkAt p l point comp row n
  let below ← checkSum p l [transcript, before]
  let s₆ ← checkSub p l rows.two below
  let froms ← checkFroms p l point comp n [inner.programStart, inner.extStart, inner.digitsStart,
    inner.equalityStart, inner.dotsStart, inner.sboxesStart, inner.gatesStart, inner.memoryStart,
    inner.usedRows] none
  let start := fun i => froms.getD i 0
  let base ← force (point 0) (checkPair p l (start 0) (start 1))
  let ext ← force (point 0) (checkPair p l (start 1) (start 2))
  let s₁₃ ← checkSub p l (start 2) (start 3)
  let s₁₄ ← checkSub p l (start 3) (start 4)
  let s₁₅ ← checkSub p l (start 4) (start 5)
  let s₁₆ ← checkSub p l (start 5) (start 6)
  let s₁₇ ← checkSub p l (start 6) (start 7)
  let s₁₈ ← checkSub p l (start 7) (start 8)
  let s₂₀ ← force inner.memoryStart fun row => checkAt p l point comp row n
  let s₁₉ ← bif Nat.blt 0 inner.constants then do
      let rest ← force (inner.memoryStart + 1 + inner.constants) (checkFrom p l point comp n)
      let rest ← checkSum p l [rest, s₂₀]
      checkSub p l (start 7) rest
    else pure 0
  let s₂₁ ← checkAt p l point comp 0 n
  let s₂₂ ← force (inner.rows - 1) fun row => checkAt p l point comp row n
  let two ← checkConst p l 2
  let s₂₃ ← checkIndex p l point two n 0
  pure [rows.zero, rows.one, rows.two, hash, s₄, s₅, s₆, s₇, s₈, base.1, base.2, ext.1, ext.2, s₁₃,
    s₁₄, s₁₅, s₁₆, s₁₇, s₁₈, s₁₉, s₂₀, s₂₁, s₂₂, s₂₃]

/-- The loop of `marked_at_point`, which adds the indicator of the row of every restart. -/
def checkMarks (inner : Layout) (point : Nat → Nat) : List Nat → Nat → Replay Nat
  | [], s => pure s
  | block :: restarts, s => do
    let complements ← checkComplements p l (cells point inner.rowLog)
    let row ← force (turn inner block) fun row => force inner.rowLog
      (checkAt p l point (fun b => complements.getD b 0) row)
    let s ← checkSum p l [s, row]
    checkMarks inner point restarts s

/-- `marked_at_point`. -/
def checkMarked (inner : Layout) (restarts : List Nat) (point : Nat → Nat) : Replay (List Nat) := do
  let s ← checkSelectors p l inner point
  let mark ← checkMarks p l inner point restarts (s.getD 8 0)
  pure (s.set 8 mark)

end

/-! ## Soundness of the loops -/

section
variable {p : FullProgram} {l : Layout} {words : Nat → Fp} {a : Assignment} {point comp : Nat → Nat}
  {n : Nat}

private theorem beq_iff {m n : Nat} : Nat.beq m n = true ↔ m = n :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl m⟩

private theorem beq_false {m n : Nat} (h : m ≠ n) : Nat.beq m n = false :=
  Bool.eq_false_iff.2 fun e => h (beq_iff.1 e)

theorem checkEach_sound {f : Nat → Replay Nat} {g : Nat → Ef}
    (each : ∀ i < 3, (f i).Ensures fun c => a c = g i) :
    (checkEach f).Ensures fun r => ∀ i < 3, a (r.get i) = g i :=
  (each 0 (by decide)).bind fun _ e₀ => (each 1 (by decide)).bind fun _ e₁ =>
    (each 2 (by decide)).bind fun _ e₂ => .pure fun i hi => match i, hi with
      | 0, _ => e₀
      | 1, _ => e₁
      | 2, _ => e₂

private theorem check_mix (h : p.Realizes l words a) (c r w : Nat) {all v : Residues} {f g : Nat → Ef}
    (hall : ∀ i < 3, a (all.get i) = f i) (hv : ∀ i < 3, a (v.get i) = g i) :
    (checkMix p l c r w all v).Ensures fun s => ∀ i < 3,
      a (s.get i) = a c * f i + a r * g ((i + 3 - w) % 3) :=
  checkEach_sound fun i hi => (checkDot_sound h _ _).mono fun o e => by
    unfold Denotes at e
    simp only [e, pairSum, realizes_zero h, hall i hi, hv _ (Nat.mod_lt _ (by decide))]
    grobner

private theorem check_below (h : p.Realizes l words a) {r : Nat → Ef} {ends : List Nat} {c x b : Nat}
    {all : Residues} (hc : a c = 1 - r b) (hr : a x = r b)
    (hall : ∀ i < 3, a (all.get i) = allMod r ends b i) : ∀ (es : List Nat) (vs : List Residues),
    vs.length = es.length →
    (∀ k < es.length, ∀ i < 3, a ((vs.getD k ⟨0, 0, 0⟩).get i) = belowMod r ends (es.getD k 0) b i) →
    (checkBelow p l c x (weight b) b all es vs).Ensures fun out => out.length = es.length ∧
      ∀ k < es.length, ∀ i < 3,
        a ((out.getD k ⟨0, 0, 0⟩).get i) = belowMod r ends (es.getD k 0) (b + 1) i
  | [], [], _, _ => .pure ⟨rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | e :: es, v :: vs, size, hv => by
    have first := hv 0 (Nat.zero_lt_succ _)
    refine Ensures.bind (Q := fun s => ∀ i < 3, a (s.get i) = belowMod r ends e (b + 1) i) ?_
      fun next hnext => ?_
    · by_cases bit : e / 2 ^ b % 2 = 1
      · rw [beq_iff.2 bit, Bool.cond_true]
        refine (check_mix h c x _ hall first).mono fun s all i hi => ?_
        rw [all i hi, belowMod, ite_eq_left bit, hc, hr]
        rfl
      · rw [beq_false bit, Bool.cond_false]
        by_cases low : e % 2 ^ b = 0
        · rw [beq_iff.2 low, Bool.cond_true]
          refine .pure fun i hi => ?_
          rw [belowMod, ite_eq_right bit, ite_eq_right (fun c => c low)]
          exact first i hi
        · rw [beq_false low, Bool.cond_false]
          refine checkEach_sound fun i hi => (checkMul_sound h _ _).mono fun o t => ?_
          unfold Denotes at t
          rw [t, belowMod, ite_eq_right bit, ite_eq_left low, hc]
          exact congrArg _ (first i hi)
    · refine (check_below h hc hr hall es vs (Nat.succ.inj size) fun k hk =>
        hv (k + 1) (Nat.succ_lt_succ hk)).bind fun rest ⟨length, all⟩ =>
          .pure ⟨by rw [List.length_cons, List.length_cons, length], fun k hk => ?_⟩
      cases k with
      | zero => exact hnext
      | succ k => exact all k (Nat.lt_of_succ_lt_succ hk)

theorem checkResidues_sound (h : p.Realizes l words a) (comps : ∀ b < n, a (comp b) = 1 - a (point b))
    (ends : List Nat) : ∀ b ≤ n, (checkResidues p l point comp ends b).Ensures fun s =>
      (∀ i < 3, a (s.1.get i) = allMod (fun b => a (point b)) ends b i) ∧
      s.2.length = ends.length ∧ ∀ k < ends.length, ∀ i < 3,
        a ((s.2.getD k ⟨0, 0, 0⟩).get i) = belowMod (fun b => a (point b)) ends (ends.getD k 0) b i
  | 0, _ => by
    refine .pure ⟨fun i hi => ?_, List.length_map _, fun k hk i _ => ?_⟩
    · match i, hi with
      | 0, _ => exact realizes_one h
      | 1, _ | 2, _ => exact realizes_zero h
    · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]
      show a (Residues.get ⟨0, 0, 0⟩ i) = 0
      unfold Residues.get
      split <;> exact realizes_zero h
  | b + 1, hb => by
    simp only [checkResidues, force_eq]
    refine (checkResidues_sound h comps ends b (by omega)).bind fun s ⟨all, size, below⟩ => ?_
    have hc := comps b (by omega)
    refine (check_below (r := fun b => a (point b)) h hc rfl all ends s.2 size below).bind
      fun next ⟨length, hnext⟩ => ?_
    refine Ensures.bind (Q := fun s => ∀ i < 3,
      a (s.get i) = allMod (fun b => a (point b)) ends (b + 1) i) ?_
        fun all' hall => .pure ⟨hall, length, hnext⟩
    have test : (ends.any fun e => !Nat.beq (e / 2 ^ b / 2) 0) =
        ends.any fun e => decide (e / 2 ^ b / 2 ≠ 0) := rfl
    rw [test]
    cases more : ends.any fun e => decide (e / 2 ^ b / 2 ≠ 0)
    · refine .pure fun i hi => ?_
      rw [allMod, ite_eq_right (by rw [more]; exact Bool.false_ne_true), all i hi]
    · refine (check_mix h _ _ _ all all).mono fun s mixed i hi => ?_
      rw [mixed i hi, allMod, ite_eq_left more, hc]

theorem factor_cell (comps : ∀ b < n, a (comp b) = 1 - a (point b)) (row : Nat) {b : Nat} (hb : b < n) :
    a (factorCell point comp row b) = factor (fun b => a (point b)) row b := by
  unfold factorCell factor
  by_cases bit : row / 2 ^ b % 2 = 1
  · rw [beq_iff.2 bit, ite_eq_left bit]
    rfl
  · rw [beq_false bit, ite_eq_right bit]
    exact comps b hb

theorem checkAt_sound (h : p.Realizes l words a) (comps : ∀ b < n, a (comp b) = 1 - a (point b))
    (row : Nat) : ∀ b ≤ n, (checkAt p l point comp row b).Ensures fun c =>
      a c = rowAtPoint (fun b => a (point b)) row b
  | 0, _ => .pure (realizes_one h)
  | 1, hb => by
    rw [checkAt, force_eq]
    exact .pure (factor_cell comps row (by omega))
  | b + 2, hb => by
    simp only [checkAt, force_eq]
    refine (checkAt_sound h comps row (b + 1) (by omega)).bind fun v e =>
      (checkMul_sound h _ _).mono fun c o => ?_
    unfold Denotes at o
    rw [o, e, factor_cell comps row (by omega), rowAtPoint]

private theorem check_from_loop (h : p.Realizes l words a)
    (comps : ∀ b < n, a (comp b) = 1 - a (point b)) (e : Nat) : ∀ b ≤ n,
    (checkFromLoop p l point comp e b).Ensures fun c =>
      a c = fromLoop (fun b => a (point b)) e b
  | 0, _ => .pure (realizes_one h)
  | b + 1, hb => by
    simp only [checkFromLoop, force_eq]
    by_cases low : e % 2 ^ (b + 1) = 0
    · rw [beq_iff.2 low, Bool.cond_true]
      refine .pure ?_
      rw [fromLoop, ite_eq_left low]
      exact realizes_one h
    · rw [beq_false low, Bool.cond_false]
      refine (check_from_loop h comps e b (by omega)).bind fun v t => ?_
      by_cases bit : e / 2 ^ b % 2 = 1
      · rw [beq_iff.2 bit, Bool.cond_true]
        refine (checkMul_sound h _ _).mono fun c o => ?_
        unfold Denotes at o
        rw [o, t, fromLoop, ite_eq_right low, ite_eq_left bit]
      · rw [beq_false bit, Bool.cond_false]
        refine (checkFma_sound h _ _ _).mono fun c o => ?_
        unfold Denotes at o
        rw [o, t, fromLoop, ite_eq_right low, ite_eq_right bit, comps b (by omega)]

theorem checkFrom_sound (h : p.Realizes l words a) (comps : ∀ b < n, a (comp b) = 1 - a (point b))
    (e : Nat) : (checkFrom p l point comp n e).Ensures fun c =>
      a c = fromPoint (fun b => a (point b)) n e := by
  unfold checkFrom fromPoint
  by_cases top : e / 2 ^ n = 0
  · rw [beq_iff.2 top, Bool.cond_true, ite_eq_right (fun c => c top)]
    exact check_from_loop h comps e n (Nat.le_refl n)
  · rw [beq_false top, Bool.cond_false, ite_eq_left top]
    exact .pure (realizes_zero h)

theorem checkFroms_sound (h : p.Realizes l words a) (comps : ∀ b < n, a (comp b) = 1 - a (point b)) :
    ∀ (ends : List Nat) (last : Option (Nat × Nat)),
    (∀ e v, last = some (e, v) → a v = fromPoint (fun b => a (point b)) n e) →
    (checkFroms p l point comp n ends last).Ensures fun vs => ∀ k < ends.length,
      a (vs.getD k 0) = fromPoint (fun b => a (point b)) n (ends.getD k 0)
  | [], _, _ => .pure fun _ hk => absurd hk (Nat.not_lt_zero _)
  | e :: ends, last, known => by
    simp only [checkFroms, force_eq]
    refine Ensures.bind (Q := fun v => a v = fromPoint (fun b => a (point b)) n e) ?_ fun v value => ?_
    · cases last with
      | none => exact checkFrom_sound h comps e
      | some last =>
        show (bif Nat.beq e last.1 then pure last.2 else checkFrom p l point comp n e).Ensures _
        cases same : Nat.beq e last.1
        · exact checkFrom_sound h comps e
        · exact .pure ((known last.1 last.2 rfl).trans (by rw [beq_iff.1 same]))
    · refine (checkFroms_sound h comps ends (some (e, v)) fun e' v' same => ?_).bind
        fun vs all => ?_
      · cases same
        exact value
      refine .pure fun k hk => ?_
      cases k with
      | zero => exact value
      | succ k => exact all k (Nat.lt_of_succ_lt_succ hk)

theorem checkIndex_sound (h : p.Realizes l words a) (point : Nat → Nat) {two : Nat} (e : a two = 2) :
    ∀ n v, (checkIndex p l point two n v).Ensures fun c =>
      a c = horner (fun b => a (point b)) n (a v)
  | 0, _ => .pure rfl
  | n + 1, v => by
    simp only [checkIndex, force_eq]
    refine (checkFma_sound h _ _ _).bind fun w o => (checkIndex_sound h point e n w).mono fun c t => ?_
    unfold Denotes at o
    rw [t, o, e, horner]

theorem checkPair_sound (h : p.Realizes l words a) (x y first : Nat) :
    (checkPair p l x y first).Ensures fun s =>
      a s.1 = (a x - a y) - (a x - a y) * a first ∧ a s.2 = (a x - a y) * a first := by
  refine (checkSub_sound h _ _).bind fun block e₁ => ?_
  refine (checkMul_sound h _ _).bind fun odd e₂ => ?_
  refine (checkSub_sound h _ _).bind fun even e₃ => .pure ?_
  unfold Denotes at *
  rw [e₁] at e₂
  exact ⟨by rw [e₃, e₁, e₂], e₂⟩

/-! ## All selectors -/

theorem value_two : value 2 = 2 := rfl

private theorem check_sum_two (h : p.Realizes l words a) (x y : Nat) :
    (checkSum p l [x, y]).Ensures fun c => a c = a x + a y :=
  (checkSum_sound h _).mono fun c e => by
    unfold Denotes at e
    rw [e, cellSum, cellSum, cellSum, Semiring.add_zero]

private theorem complement_cells (h : p.Realizes l words a) (point : Nat → Nat) (n : Nat) :
    (checkComplements p l (cells point n)).Ensures fun cs => ∀ b < n,
      a (cs.getD b 0) = 1 - a (point b) :=
  (checkComplements_sound h _).mono fun cs all b hb => by
    have := all b (by rwa [cells_length])
    rw [at_cells point hb] at this
    exact this

/-- The cells have the selectors of the inner machine at this point. -/
theorem checkSelectors_sound (h : p.Realizes l words a) (inner : Layout) (point : Nat → Nat) :
    (checkSelectors p l inner point).Ensures fun s => s.length = Sel.COUNT ∧
      ∀ i < Sel.COUNT, at' a s i = inner.selectorsAtPoint (fun b => a (point b)) i := by
  simp only [checkSelectors, force_eq]
  refine (complement_cells h point _).bind fun complements comps => ?_
  have at'' := fun row => checkAt_sound (comp := fun b => complements.getD b 0) h comps row
    inner.rowLog (Nat.le_refl _)
  refine (checkResidues_sound (comp := fun b => complements.getD b 0) h comps _ _
    (Nat.le_refl _)).bind fun ends ⟨_, _, below⟩ => ?_
  refine (checkResidues_sound (comp := fun b => complements.getD b 0) h comps _ _
    (Nat.le_refl _)).bind fun perms ⟨_, _, rows⟩ => ?_
  have hash : a (ends.2.getD 0 ⟨0, 0, 0⟩).two = _ := below 0 (by show 0 < 3; decide) 2 (by decide)
  have transcript : a (ends.2.getD 1 ⟨0, 0, 0⟩).two = _ := below 1 (by show 1 < 3; decide) 2 (by decide)
  have last : a (ends.2.getD 2 ⟨0, 0, 0⟩).two = _ := below 2 (by show 2 < 3; decide) 2 (by decide)
  have row := rows 0 (by show 0 < 1; decide)
  refine (checkSub_sound h _ _).bind fun s₄ e₄ => ?_
  refine (checkSub_sound h _ _).bind fun s₅ e₅ => ?_
  refine (at'' 2).bind fun s₇ e₇ => ?_
  refine (at'' _).bind fun s₈ e₈ => ?_
  refine (at'' _).bind fun before e₀ => ?_
  refine (check_sum_two h _ _).bind fun sum e₁ => ?_
  refine (checkSub_sound h _ _).bind fun s₆ e₆ => ?_
  refine (checkFroms_sound (comp := fun b => complements.getD b 0) h comps _ none
    (fun _ _ c => by cases c)).bind fun froms starts => ?_
  have f₀ := starts 0 (by show 0 < 9; decide)
  have f₁ := starts 1 (by show 1 < 9; decide)
  have f₂ := starts 2 (by show 2 < 9; decide)
  have f₃ := starts 3 (by show 3 < 9; decide)
  have f₄ := starts 4 (by show 4 < 9; decide)
  have f₅ := starts 5 (by show 5 < 9; decide)
  have f₆ := starts 6 (by show 6 < 9; decide)
  have f₇ := starts 7 (by show 7 < 9; decide)
  have f₈ := starts 8 (by show 8 < 9; decide)
  refine (checkPair_sound h _ _ _).bind fun base ⟨e₉, e₁₀⟩ => ?_
  refine (checkPair_sound h _ _ _).bind fun ext ⟨e₁₁, e₁₂⟩ => ?_
  refine (checkSub_sound h _ _).bind fun s₁₃ e₁₃ => ?_
  refine (checkSub_sound h _ _).bind fun s₁₄ e₁₄ => ?_
  refine (checkSub_sound h _ _).bind fun s₁₅ e₁₅ => ?_
  refine (checkSub_sound h _ _).bind fun s₁₆ e₁₆ => ?_
  refine (checkSub_sound h _ _).bind fun s₁₇ e₁₇ => ?_
  refine (checkSub_sound h _ _).bind fun s₁₈ e₁₈ => ?_
  refine (at'' _).bind fun s₂₀ e₂₀ => ?_
  refine Ensures.bind (Q := fun c => a c = inner.selectorsAtPoint (fun b => a (point b)) 19) ?_
    fun s₁₉ e₁₉ => ?_
  · by_cases some : 0 < inner.constants
    · rw [show Nat.blt 0 inner.constants = true from Nat.ble_eq_true_of_le some, Bool.cond_true]
      refine (checkFrom_sound (comp := fun b => complements.getD b 0) h comps _).bind fun rest r => ?_
      refine (check_sum_two h _ _).bind fun sum s => (checkSub_sound h _ _).mono fun c o => ?_
      unfold Denotes at o
      rw [o, s, r, e₂₀, f₇]
      exact (ite_eq_left some).symm
    · rw [show Nat.blt 0 inner.constants = false from
        Bool.eq_false_iff.2 fun e => some (Nat.le_of_ble_eq_true e), Bool.cond_false]
      exact .pure ((realizes_zero h).trans (ite_eq_right some).symm)
  refine (at'' 0).bind fun s₂₁ e₂₁ => ?_
  refine (at'' _).bind fun s₂₂ e₂₂ => ?_
  refine (checkConst_sound h 2).bind fun two t => ?_
  refine (checkIndex_sound h point t _ 0).bind fun s₂₃ e₂₃ => .pure ⟨rfl, fun i hi => ?_⟩
  unfold Denotes at *
  rw [transcript, hash] at e₄
  rw [last, transcript] at e₅
  rw [transcript, e₀] at e₁
  rw [show a (perms.2.getD 0 ⟨0, 0, 0⟩).two = _ from row 2 (by decide), e₁] at e₆
  rw [f₀, f₁] at e₉ e₁₀
  rw [f₁, f₂] at e₁₁ e₁₂
  rw [f₂, f₃] at e₁₃
  rw [f₃, f₄] at e₁₄
  rw [f₄, f₅] at e₁₅
  rw [f₅, f₆] at e₁₆
  rw [f₆, f₇] at e₁₇
  rw [f₇, f₈] at e₁₈
  rw [realizes_zero h] at e₂₃
  unfold Sel.COUNT at hi
  match i, hi with
  | 0, _ => exact row 0 (by decide)
  | 1, _ => exact row 1 (by decide)
  | 2, _ => exact row 2 (by decide)
  | 3, _ => exact hash
  | 4, _ => exact e₄
  | 5, _ => exact e₅
  | 6, _ => exact e₆
  | 7, _ => exact e₇
  | 8, _ => exact e₈
  | 9, _ => exact e₉
  | 10, _ => exact e₁₀
  | 11, _ => exact e₁₁
  | 12, _ => exact e₁₂
  | 13, _ => exact e₁₃
  | 14, _ => exact e₁₄
  | 15, _ => exact e₁₅
  | 16, _ => exact e₁₆
  | 17, _ => exact e₁₇
  | 18, _ => exact e₁₈
  | 19, _ => exact e₁₉
  | 20, _ => exact e₂₀
  | 21, _ => exact e₂₁
  | 22, _ => exact e₂₂
  | 23, _ => exact e₂₃
  | i + 24, hi => exact absurd hi (Nat.not_lt_of_le (Nat.le_add_left 24 i))

private theorem check_marks (h : p.Realizes l words a) (inner : Layout) (point : Nat → Nat) :
    ∀ restarts s, (checkMarks p l inner point restarts s).Ensures fun c =>
      a c = restarts.foldl (fun s block => s + rowAtPoint (fun b => a (point b)) (turn inner block)
        inner.rowLog) (a s)
  | [], _ => .pure rfl
  | block :: restarts, s => by
    simp only [checkMarks, force_eq]
    refine (complement_cells h point _).bind fun complements comps => ?_
    refine (checkAt_sound (comp := fun b => complements.getD b 0) h comps _ _
      (Nat.le_refl _)).bind fun row e => ?_
    refine (check_sum_two h _ _).bind fun sum f => (check_marks h inner point restarts sum).mono
      fun c o => ?_
    rw [o, f, e, List.foldl_cons]

/-- The cells have the selectors of a machine with restarts at this point. -/
theorem checkMarked_sound (h : p.Realizes l words a) (inner : Layout) (restarts : List Nat)
    (point : Nat → Nat) : (checkMarked p l inner restarts point).Ensures fun s =>
      s.length = Sel.COUNT ∧ ∀ i < Sel.COUNT,
        at' a s i = markedAtPoint inner restarts (fun b => a (point b)) i := by
  refine (checkSelectors_sound h inner point).bind fun s ⟨size, all⟩ => ?_
  refine (check_marks h inner point restarts _).bind fun mark e => .pure
    ⟨by rw [List.length_set, size], fun i hi => ?_⟩
  have last : a (s.getD 8 0) = _ := all 8 (by decide)
  rw [last] at e
  unfold markedAtPoint at' Sel.HASH_LAST
  rw [List.getD_eq_getElem?_getD]
  by_cases same : i = 8
  · subst same
    rw [List.getElem?_set_self (by rw [size]; exact hi), ite_eq_left rfl]
    exact e
  · rw [List.getElem?_set_ne (fun c => same c.symm), ite_eq_right same,
      ← List.getD_eq_getElem?_getD]
    exact all i hi

end

end Rvm.Reflect
