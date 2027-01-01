import Rvm.Reflect.Bus
import Rvm.Reflect.Chips

/-! Replaying `Chips::third` of `core/rvm/src/air.rs`: the last two full rounds of a
permutation, the capacity of the next one, the end of the program hash and the state of a
Merkle chain. -/
noncomputable section

namespace Rvm.Reflect

open Replay Chips
open Lean.Grind (Semiring)

section
variable (p : FullProgram) (l : Layout)

/-- The capacity equation. `own` and `next` are the batched capacities of this permutation and of
the input of the next one. The results are this equation and the cell of `base`. -/
def checkCapacity (c : AirCells) (stop less sponge own next : Nat) : Replay (Nat × Nat × Nat) := do
  let s := c.sel
  let chain := s Sel.TO_CHAIN
  let notNode ← checkSub p l 1 (c.main 61)
  let known ← checkFma p l chain notNode sponge
  let starts ← checkSum p l [s Sel.HASH_FIRST, s Sel.HASH_LAST]
  let kept ← checkFma p l chain (c.main 60) sponge
  let kept ← checkFma p l less kept starts
  let fresh ← checkMul p l chain stop
  let base ← checkMul p l fresh (c.main 59)
  let known ← checkSub p l known base
  let fresh ← checkSub p l fresh base
  let capacity ← checkDot p l [(known, next), (kept, own)] 0
  let capacity ← checkLinear p l [(minus 0x52564d5f50524f47, s Sel.HASH_FIRST),
    (minus 0x52564d5f46530002, s Sel.HASH_LAST), (minus 0x4c45414600000001, fresh)] capacity
  pure (capacity, base, notNode)

/-- The digest at the position of the two bits of a node. -/
def checkPlaced (alphas : List Nat) (c : AirCells) (less digest : Nat) (lanes : List Nat) :
    Replay Nat := do
  let m := c.main
  let both ← checkMul p l (m 62) (m 63)
  let only₀ ← checkSub p l (m 62) both
  let only₁ ← checkSub p l (m 63) both
  let none ← checkLinear p l [(18446744069414584320, m 62), (18446744069414584320, only₁)] 1
  let carried ← checkBatch p l alphas 0 (cells (fun i => m (16 + i)) 4)
  let tag ← checkConst p l (minus 0x4e4f444500000001)
  let tag ← checkFma p l tag (nth 0 alphas 3) (nth 0 lanes 3)
  let placed ← checkDot p l [(none, nth 0 lanes 0), (only₀, nth 0 lanes 1),
    (only₁, nth 0 lanes 2), (both, tag), (less, carried), (less, digest)] 0
  checkMul p l (m 61) placed

/-- `bit (g - 1) + 1`. -/
def checkBitFactor (bit g : Nat) : Replay Nat := do
  let g ← checkSub p l g 1
  checkFma p l bit g 1

/-- `f (f - 1)`. -/
def checkFlag (f : Nat) : Replay Nat := do
  let less ← checkSub p l f 1
  checkMul p l f less

/-- The twelve equations of the state of a chain. -/
def checkFlagList (c : AirCells) (stop base notNode : Nat) : Replay (List Nat) := do
  let m := c.main
  let square ← checkMul p l (m 57) (m 57)
  let fourth ← checkMul p l square square
  let low ← checkBitFactor p l (m 62) (m 57)
  let high ← checkBitFactor p l (m 63) square
  let point ← checkMul p l low high
  let point ← checkMul p l point (m 56)
  let generator ← checkDot p l [(m 60, m 57), (m 61, fourth)] base
  let notLeaf ← checkSub p l 1 (m 54)
  let moved ← checkSub p l (m 52) (m 53)
  let f₀ ← checkFlag p l (m 60)
  let f₁ ← checkFlag p l (m 61)
  let f₂ ← checkMul p l (m 60) (m 61)
  let f₃ ← checkFlag p l (m 62)
  let f₄ ← checkFlag p l (m 63)
  let f₅ ← checkMul p l notNode (m 62)
  let f₆ ← checkMul p l notNode (m 63)
  let f₇ ← checkMul p l (m 60) notLeaf
  let f₈ ← checkMul p l (m 60) moved
  let f₉ ← checkMul p l stop (m 55)
  let f₁₀ ← checkSub p l (m 58) point
  let f₁₁ ← checkSub p l (m 59) generator
  pure [f₀, f₁, f₂, f₃, f₄, f₅, f₆, f₇, f₈, f₉, f₁₀, f₁₁]

/-- The inverse of `n` in the base field, as a numeral. -/
def reciprocal (n : Nat) : Nat := powMod 64 n 18446744069414584319 1

/-- `hash_end`: the cell of the mark `e` times one line in the row index for each restart. -/
def checkHashEnd (inner : Layout) (index : Nat) : List Nat → Nat → Replay Nat
  | [], e => pure e
  | block :: restarts, e => do
    let e ← force (reciprocal (3 * block)) fun scale => do
      let line ← checkConst p l (scale * turn inner block % 18446744069414584321)
      let line ← checkLinear p l [(minus scale, index)] line
      checkMul p l e line
    checkHashEnd inner index restarts e

/-- `Chips::third` for a machine with restarts. Without one, `HASH_LAST` also ends the program
hash. -/
def checkThird (inner : Layout) (restarts alphas weights : List Nat) (c : AirCells) (stop : Nat)
    (program : Nat → Nat) : Replay Nat := do
  let s := c.sel
  let less ← checkConst p l 18446744069414584320
  let rounds ← checkThirdRounds p l alphas weights c
  let digest ← checkBatch p l alphas 0 (cells (fun i => c.main (36 + i)) 4)
  let lanes ← checkList (fun b => checkBatch p l alphas 0 (cells (fun i => c.next (4 * b + i)) 4)) 4 0
  let sponge ← checkSum p l [s Sel.HASH, s Sel.TRANSCRIPT]
  let own ← checkBatch p l alphas 0 (cells (fun i => c.main (48 + i)) 4)
  let capacity ← checkCapacity p l c stop less sponge own (nth 0 lanes 3)
  let claimed ← checkBatch p l alphas 0 (cells program 4)
  let claimed ← checkSub p l digest claimed
  let ends ← checkHashEnd p l inner (s Sel.INDEX) restarts (s Sel.HASH_LAST)
  let claimed ← checkMul p l ends claimed
  let placed ← checkPlaced p l alphas c less digest lanes
  let flags ← checkFlagList p l c stop capacity.2.1 capacity.2.2
  let flags ← checkBatch p l alphas 40 flags
  let whole ← checkDot p l [(nth 0 alphas 16, rounds.2), (nth 0 alphas 36, placed), (1, flags)]
    rounds.1
  checkDot p l [(s 2, whole), (nth 0 alphas 52, capacity.1), (nth 0 alphas 56, claimed)] 0

end

/-! ## Soundness -/

section
variable {p : FullProgram} {l : Layout} {words : Nat → Fp} {a : Assignment}
  {s m n : Nat → Ef} {c : AirCells} {alphas weights : List Nat} {alpha : Ef}

private theorem batch_four (alpha : Ef) (v : Nat → Ef) : batch4 alpha v = batch alpha 4 v := by
  simp only [batch4, batch, Nat.zero_add, Nat.reduceAdd]
  grobner

private theorem batch_cells (h : p.Realizes l words a) (powers : Powers a alphas alpha 82)
    {f : Nat → Nat} {v : Nat → Ef} (values : ∀ i, a (f i) = v i) :
    (checkBatch p l alphas 0 (cells f 4)).Ensures fun o => a o = batch alpha 4 v :=
  checkBatch_first h powers (cells_length f 4) (by decide) fun i hi => by
    rw [at_cells f hi, values]

private theorem tags : value (minus 0x52564d5f50524f47) = Ef.ofBase (-HASH_TAG) ∧
    value (minus 0x52564d5f46530002) = Ef.ofBase (-TRANSCRIPT_TAG) ∧
    value (minus 0x4c45414600000001) = Ef.ofBase (-LEAF_TAG) ∧
    value (minus 0x4e4f444500000001) = -Ef.ofBase NODE_TAG := by decide

private theorem check_capacity (h : p.Realizes l words a) (air : c.Have a s m n)
    {stop less sponge own next : Nat} (hs : a stop = Bus.stop m) (hl : a less = -1)
    (hp : a sponge = s Sel.HASH + s Sel.TRANSCRIPT)
    (ho : a own = batch alpha 4 fun i => m (48 + i))
    (hn : a next = batch alpha 4 fun i => n (12 + i)) :
    (checkCapacity p l c stop less sponge own next).Ensures fun o =>
      a o.1 = capacity s (thirdRow m n) alpha ∧
      a o.2.1 = s Sel.TO_CHAIN * Bus.stop m * m 59 ∧ a o.2.2 = 1 - m 61 := by
  have ⟨v₁, v₂, v₃, _⟩ := tags
  have chain := air.sel Sel.TO_CHAIN (by decide)
  refine (checkSub_sound h _ _).bind fun notNode e₁ => ?_
  refine (checkFma_sound h _ _ _).bind fun known e₂ => ?_
  refine (cell_two h _ _).bind fun starts e₃ => ?_
  refine (checkFma_sound h _ _ _).bind fun kept e₄ => ?_
  refine (checkFma_sound h _ _ _).bind fun kept' e₅ => ?_
  refine (checkMul_sound h _ _).bind fun fresh e₆ => ?_
  refine (checkMul_sound h _ _).bind fun base e₇ => ?_
  refine (checkSub_sound h _ _).bind fun known' e₈ => ?_
  refine (checkSub_sound h _ _).bind fun fresh' e₉ => ?_
  refine (checkDot_sound h _ _).bind fun sum e₁₀ => ?_
  refine (checkLinear_sound h _ _).bind fun o e₁₁ => .pure ?_
  unfold Denotes at *
  rw [air.main, realizes_one h] at e₁
  rw [chain, hs] at e₆
  rw [e₆, air.main] at e₇
  refine ⟨?_, e₇, e₁⟩
  have out : (fun i => (thirdRow m n).out (12 + i)) = fun i => m (48 + i) := funext fun i => by
    show m (36 + (12 + i)) = _
    rw [show 36 + (12 + i) = 48 + i by omega]
  rw [capacity, batch_four, batch_four, out]
  simp only [e₁₁, termSum, v₁, v₂, v₃, e₁₀, pairSum, e₉, e₈, e₇, e₆, e₅, e₄, e₃, e₂, e₁, hl, hp, ho, hn, chain,
    air.main, air.sel Sel.HASH_FIRST (by decide), air.sel Sel.HASH_LAST (by decide), realizes_zero h,
    thirdRow, Bus.stop]
  generalize batch alpha 4 _ = x₁
  generalize batch alpha 4 _ = x₂
  grobner

private theorem check_placed (h : p.Realizes l words a) (powers : Powers a alphas alpha 82)
    (air : c.Have a s m n) {less digest : Nat} {lanes : List Nat} (hl : a less = -1)
    (hd : a digest = batch alpha 4 fun i => m (36 + i))
    (hn : ∀ b < 4, a (nth 0 lanes b) = batch alpha 4 fun i => n (4 * b + i)) :
    (checkPlaced p l alphas c less digest lanes).Ensures fun o =>
      a o = batch alpha 4 (placed m n) := by
  have ⟨_, _, _, v⟩ := tags
  refine (checkMul_sound h _ _).bind fun both e₁ => ?_
  refine (checkSub_sound h _ _).bind fun only₀ e₂ => ?_
  refine (checkSub_sound h _ _).bind fun only₁ e₃ => ?_
  refine (checkLinear_sound h _ _).bind fun none e₄ => ?_
  refine (batch_cells h powers fun i => air.main (16 + i)).bind fun carried e₅ => ?_
  refine (checkConst_sound h _).bind fun tag e₆ => ?_
  refine (checkFma_sound h _ _ _).bind fun tag' e₇ => ?_
  refine (checkDot_sound h _ _).bind fun sum e₈ => ?_
  refine (checkMul_sound h _ _).mono fun o e₉ => ?_
  have cube : a (nth 0 alphas 3) = alpha ^ 3 := powers.all 3 (by decide)
  unfold Denotes at *
  simp only [e₉, e₈, pairSum, e₇, e₆, v, e₅, e₄, termSum, value_minus_one, e₃, e₂, e₁, hl, hd, cube,
    hn 0 (by decide), hn 1 (by decide), hn 2 (by decide), hn 3 (by decide), air.main, realizes_zero h,
    realizes_one h, batch, placed, Nat.zero_add, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff,
    ite_true, ite_false]
  generalize Ef.ofBase NODE_TAG = x
  grobner

private theorem check_flag (h : p.Realizes l words a) {f : Nat} {x : Ef} (e : a f = x) :
    (checkFlag p l f).Ensures fun o => a o = x * (x - 1) :=
  (checkSub_sound h _ _).bind fun less e₁ => (checkMul_sound h _ _).mono fun o e₂ => by
    unfold Denotes at e₁ e₂
    rw [e₂, e₁, e, realizes_one h]

private theorem check_flags (h : p.Realizes l words a) (air : c.Have a s m n)
    {stop base notNode : Nat} (hs : a stop = Bus.stop m)
    (hb : a base = s Sel.TO_CHAIN * Bus.stop m * m 59) (hn : a notNode = 1 - m 61) :
    (checkFlagList p l c stop base notNode).Ensures fun o =>
      o.length = 12 ∧ ∀ i < 12, at' a o i = flags s m i := by
  have one := realizes_one h
  have factor (bit g : Nat) : (checkBitFactor p l bit g).Ensures fun o =>
      a o = a bit * (a g - 1) + 1 :=
    (checkSub_sound h _ _).bind fun d e₁ => (checkFma_sound h _ _ _).mono fun o e₂ => by
      unfold Denotes at e₁ e₂
      rw [e₂, e₁, one]
  have main := air.main
  refine (checkMul_sound h _ _).bind fun square e₁ => ?_
  refine (checkMul_sound h _ _).bind fun fourth e₂ => ?_
  refine (factor _ _).bind fun low e₃ => ?_
  refine (factor _ _).bind fun high e₄ => ?_
  refine (checkMul_sound h _ _).bind fun point e₅ => ?_
  refine (checkMul_sound h _ _).bind fun point' e₆ => ?_
  refine (checkDot_sound h _ _).bind fun generator e₇ => ?_
  refine (checkSub_sound h _ _).bind fun notLeaf e₈ => ?_
  refine (checkSub_sound h _ _).bind fun moved e₉ => ?_
  refine (check_flag h (main 60)).bind fun f₀ r₀ => ?_
  refine (check_flag h (main 61)).bind fun f₁ r₁ => ?_
  refine (checkMul_sound h _ _).bind fun f₂ r₂ => ?_
  refine (check_flag h (main 62)).bind fun f₃ r₃ => ?_
  refine (check_flag h (main 63)).bind fun f₄ r₄ => ?_
  refine (checkMul_sound h _ _).bind fun f₅ r₅ => ?_
  refine (checkMul_sound h _ _).bind fun f₆ r₆ => ?_
  refine (checkMul_sound h _ _).bind fun f₇ r₇ => ?_
  refine (checkMul_sound h _ _).bind fun f₈ r₈ => ?_
  refine (checkMul_sound h _ _).bind fun f₉ r₉ => ?_
  refine (checkSub_sound h _ _).bind fun f₁₀ r₁₀ => ?_
  refine (checkSub_sound h _ _).bind fun f₁₁ r₁₁ => .pure ⟨rfl, fun i hi => ?_⟩
  unfold Denotes at *
  simp only [main, one] at e₁ e₂ e₃ e₄ e₆ e₈ e₉ r₂ r₅ r₆ r₇ r₈ r₉ r₁₀ r₁₁
  rw [hn] at r₅ r₆
  rw [e₈] at r₇
  rw [e₉] at r₈
  rw [hs] at r₉
  rw [e₁] at e₂ e₄
  rw [e₃, e₄] at e₅
  rw [e₅] at e₆
  simp only [pairSum, main, e₂, hb] at e₇
  match i, hi with
  | 0, _ => exact r₀
  | 1, _ => exact r₁
  | 2, _ => exact r₂
  | 3, _ => exact r₃
  | 4, _ => exact r₄
  | 5, _ => exact r₅
  | 6, _ => exact r₆
  | 7, _ => exact r₇
  | 8, _ => exact r₈
  | 9, _ => exact r₉
  | 10, _ =>
    show a f₁₀ = m 58 - (m 62 * (m 57 - 1) + 1) * (m 63 * (m 57 * m 57 - 1) + 1) * m 56
    rw [r₁₀, e₆]
  | 11, _ =>
    show a f₁₁ = m 59 - (m 60 * m 57 + m 61 * (m 57 * m 57 * (m 57 * m 57)) +
      s Sel.TO_CHAIN * Bus.stop m * m 59)
    rw [r₁₁, e₇]
    grobner

theorem value_reciprocal (n : Nat) : value (reciprocal n) = Ef.ofBase (Fp.ofNat n).inv := by
  rw [value, reciprocal, powMod_eq 64 _ _ _ (by decide), Fp.inv_eq_pow,
    show P - 2 = 18446744069414584319 from rfl]
  show Ef.ofBase (1 * _) = _
  rw [Semiring.one_mul]

theorem checkHashEnd_sound (h : p.Realizes l words a) (inner : Layout) {index : Nat}
    (hi : a index = s Sel.INDEX) : ∀ restarts e, (checkHashEnd p l inner index restarts e).Ensures
      fun o => a o = restarts.foldl (fun e block =>
        e * (Ef.ofBase (-(Fp.ofNat (3 * block)).inv) * s Sel.INDEX +
          Ef.ofBase ((Fp.ofNat (3 * block)).inv * Fp.ofNat (turn inner block)))) (a e)
  | [], _ => .pure rfl
  | block :: restarts, e => by
    simp only [checkHashEnd, force_eq]
    refine Ensures.bind (Q := fun o => a o = a e * (Ef.ofBase (-(Fp.ofNat (3 * block)).inv) *
      s Sel.INDEX + Ef.ofBase ((Fp.ofNat (3 * block)).inv * Fp.ofNat (turn inner block)))) ?_
        fun o first => (checkHashEnd_sound h inner hi restarts o).mono fun _ all => by
          rw [all, first, List.foldl_cons]
    refine (checkConst_sound h _).bind fun line e₁ => ?_
    refine (checkLinear_sound h _ _).bind fun line' e₂ => (checkMul_sound h _ _).mono fun o e₃ => ?_
    have v := value_reciprocal (3 * block)
    have v₁ : value (reciprocal (3 * block) * turn inner block % 18446744069414584321) =
        Ef.ofBase ((Fp.ofNat (3 * block)).inv * Fp.ofNat (turn inner block)) := by
      rw [Ef.ofBase_mul, ← v, value, value, ← Ef.ofBase_mul, ← Fp.ofNat_mul]
      exact congrArg Ef.ofBase (Fp.ext (Nat.mod_mod _ _))
    have v₂ : value (minus (reciprocal (3 * block))) = Ef.ofBase (-(Fp.ofNat (3 * block)).inv) := by
      rw [value_minus, ← value_nat, v, Ef.ofBase_neg]
    unfold Denotes at *
    rw [e₃, e₂, termSum, termSum, e₁, v₁, v₂, hi, Semiring.add_zero]

theorem checkThird_sound (h : p.Realizes l words a) (inner : Layout) (restarts : List Nat)
    (powers : Powers a alphas alpha 82)
    (weighted : Weights a weights alpha) (air : c.Have a s m n) {stop : Nat}
    (hs : a stop = Bus.stop m) (program : Nat → Nat) :
    (checkThird p l inner restarts alphas weights c stop program).Ensures fun o => a o =
      s 2 * (Poseidon2.third alpha m + alpha ^ 36 * batch alpha 4 (placed m n) +
        alpha ^ 40 * batch alpha 12 (flags s m)) + alpha ^ 52 * capacity s (thirdRow m n) alpha +
      hashEnd inner restarts s * (alpha ^ 56 * batch alpha 4 fun i => m (36 + i) - a (program i)) := by
  refine (checkConst_sound h _).bind fun less e => ?_
  have hl : a less = -1 := e.trans value_minus_one
  refine (checkThirdRounds_sound h powers weighted air).bind fun rounds e₁ => ?_
  refine (batch_cells h powers fun i => air.main (36 + i)).bind fun digest e₂ => ?_
  refine (checkList_all (a := a) (g := fun b => batch alpha 4 fun i => n (4 * b + i)) 4 fun b _ =>
    batch_cells h powers fun i => air.next (4 * b + i)).bind fun lanes ⟨_, e₃⟩ => ?_
  refine (cell_two h _ _).bind fun sponge e₄ => ?_
  rw [air.sel _ (by decide), air.sel _ (by decide)] at e₄
  refine (batch_cells h powers fun i => air.main (48 + i)).bind fun own e₅ => ?_
  refine (check_capacity h air hs hl e₄ e₅ (e₃ 3 (by decide))).bind fun cap ⟨e₆, e₇, e₈⟩ => ?_
  refine (batch_cells h powers fun i => rfl).bind fun claimed e₉ => ?_
  refine (checkSub_sound h _ _).bind fun claimed' e₁₀ => ?_
  refine (checkHashEnd_sound h inner (air.sel Sel.INDEX (by decide)) restarts _).bind fun ends e₀ => ?_
  refine (checkMul_sound h _ _).bind fun claimed'' e₁₁ => ?_
  refine (check_placed h powers air hl e₂ e₃).bind fun placed' e₁₂ => ?_
  refine (check_flags h air hs e₇ e₈).bind fun flags' ⟨size, e₁₃⟩ => ?_
  refine (checkBatch_sound h powers 40 size (by decide) e₁₃).bind fun flag e₁₄ => ?_
  refine (checkDot_sound h _ _).bind fun whole e₁₅ => (checkDot_sound h _ _).mono fun o e₁₆ => ?_
  have e₀ : a ends = hashEnd inner restarts s := by
    rw [e₀, air.sel Sel.HASH_LAST (by decide)]
    rfl
  have p₁ : a (nth 0 alphas 16) = _ := powers.all 16 (by decide)
  have p₂ : a (nth 0 alphas 36) = _ := powers.all 36 (by decide)
  have p₃ : a (nth 0 alphas 52) = _ := powers.all 52 (by decide)
  have p₄ : a (nth 0 alphas 56) = _ := powers.all 56 (by decide)
  unfold Denotes at *
  rw [batch_sub, ← e₁]
  simp only [e₁₆, e₁₅, pairSum, p₁, p₂, p₃, p₄, e₁₄, e₁₂, e₁₁, e₁₀, e₀, e₉, e₆, e₂, air.sel 2 (by decide),
    realizes_zero h, realizes_one h]
  generalize batch alpha 4 _ = x₁
  generalize batch alpha 4 _ = x₂
  generalize batch alpha 4 _ = x₃
  generalize batch alpha 12 _ = x₄
  generalize capacity s (thirdRow m n) alpha = x₅
  generalize alpha ^ 16 = y₁
  generalize alpha ^ 36 = y₂
  generalize alpha ^ 40 = y₃
  generalize alpha ^ 52 = y₄
  generalize alpha ^ 56 = y₅
  grobner

end

end Rvm.Reflect
