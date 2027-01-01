import Rvm.Reflect.Terms

/-! Replaying `terms_with` and `lookups` of `core/rvm/src/air.rs` as a whole. -/
namespace Rvm.Reflect

open Replay Bus
open Lean.Grind (Semiring)

section
variable (p : FullProgram) (l : Layout)

/-- The cells of `-beta^i`. -/
def checkLess (beta : List Nat) : Replay (List Nat) := do
  let less ← checkConst p l 18446744069414584320
  checkList (fun i => checkMul p l less (beta.getD i 0)) 5 0

/-- `program_hash`, on the slots from 20 on. -/
def checkProgramHash (inner : Layout) (c : AirCells) (beta : List Nat) (t₀ t₁ t₂ t₃ : Slot) :
    Replay (Slot × Slot × Slot × Slot) := do
  let two ← checkConst p l 2
  let less ← checkConst p l 18446744069414584320
  let off ← checkMul p l less (c.sel Sel.CONSTANT)
  let four ← checkConst p l 4
  let t₀ ← checkConstantChunk p l inner c beta two off four 0 t₀
  let t₁ ← checkConstantChunk p l inner c beta two off four 1 t₁
  let t₂ ← checkConstantChunk p l inner c beta two off four 2 t₂
  let t₃ ← checkConstantChunk p l inner c beta two off four 3 t₃
  let less ← checkConst p l 18446744069414584320
  let off ← checkMul p l less (c.sel Sel.HASH)
  let t₀ ← checkHashChunk p l c beta two off 0 t₀
  let t₁ ← checkHashChunk p l c beta two off 1 t₁
  let t₂ ← checkHashChunk p l c beta two off 2 t₂
  pure (t₀, t₁, t₂, t₃)

/-- `terms_with`: the 24 terms of a row. An empty slot has the zero cell and `gamma`. -/
def checkTerms (inner : Layout) (c : AirCells) (g : GroupCells) (beta : List Nat) (gamma : Nat) :
    Replay (List Slot) := do
  let less ← checkLess p l beta
  let q ← checkPortCells p l inner c g gamma
  let ports ← checkPortSlots p l c g q less 16 0
  let reads ← checkSum p l [c.sel Sel.TRANSCRIPT, c.sel Sel.TO_CHAIN]
  let r ← checkRate p l inner c g beta gamma reads (ports.getD 0 ⟨0, 0⟩) (ports.getD 1 ⟨0, 0⟩)
  let rate := fun j => r.2.2.getD j ⟨0, 0⟩
  let empty := ⟨0, gamma⟩
  let t ← checkRequests p l c g beta empty empty empty (rate 0) (rate 1) (rate 2)
  let first ← checkInstruction p l inner c g beta empty
  let u ← checkProgramHash p l inner c beta first t.1.1 t.1.2.1 t.1.2.2
  let v ← checkOwnState p l c g beta u.1 u.2.2.1
  let w ← checkNextState p l c g beta u.2.1 u.2.2.2
  pure (r.1 :: r.2.1 :: (ports.drop 2 ++ [t.2.1, t.2.2.1, t.2.2.2, rate 3, v.1, w.1, v.2, w.2]))

/-- Pair `k` of `lookups`: the cells of its sum and of its equation. -/
def checkPair' (aux : Nat → Nat) (less : Nat) (t u : Slot) (k : Nat) : Replay (Nat × Nat) := do
  let x ← checkTriple p l aux (3 + 3 * k)
  let left ← checkMul p l less u.den
  let left ← checkMul p l left t.num
  let right ← checkMul p l less u.num
  let product ← checkFma p l x u.den right
  let e ← checkFma p l product t.den left
  pure (x, e)

/-- The pairs from `k` on. -/
def checkPairs (aux : Nat → Nat) (less : Nat) (slots : List Slot) :
    Nat → Nat → Replay (List Nat × List Nat)
  | 0, _ => pure ([], [])
  | n + 1, k => do
    let r ← checkPair' p l aux less (slots.getD (2 * k) ⟨0, 0⟩) (slots.getD (2 * k + 1) ⟨0, 0⟩) k
    let rest ← force (k + 1) (checkPairs aux less slots n)
    pure (r.1 :: rest.1, r.2 :: rest.2)

/-- `lookups`. -/
def checkLookups (c : AirCells) (aux : Nat → Nat) (alphas : List Nat) (publicSum : Nat)
    (slots : List Slot) : Replay Nat := do
  let less ← checkConst p l 18446744069414584320
  let pairs ← checkPairs p l aux less slots 12 0
  let sum ← checkTriple p l aux 0
  let last ← checkMul p l (c.sel Sel.LAST) publicSum
  let change ← checkSum p l (pairs.1 ++ [sum, last])
  let sumNext ← checkTriple p l aux 39
  let e₁ ← checkSub p l sumNext change
  let e₂ ← checkMul p l (c.sel Sel.FIRST) sum
  checkBatch p l alphas 68 (pairs.2 ++ [e₁, e₂])

end

/-! ## Soundness -/

section
variable {p : FullProgram} {l : Layout} {words : Nat → Fp} {a : Assignment}
  {s m n : Nat → Ef} {c : AirCells} {g : GroupCells} {beta : List Nat} {b gamma : Ef} {inner : Layout}

theorem checkLess_sound (h : p.Realizes l words a) (powers : Powers a beta b 8) :
    (checkLess p l beta).Ensures fun less => Less a less b := by
  refine (checkConst_sound h _).bind fun less e => (checkList_all (a := a)
    (g := fun i => -1 * b ^ i) 5 fun i hi => (checkMul_sound h _ _).mono fun c o => ?_).mono
      fun cs ⟨_, all⟩ => all
  unfold Denotes at e o
  rw [o, e, value_minus_one]
  exact congrArg _ (powers.all i (by omega))

theorem checkProgramHash_sound (h : p.Realizes l words a) (air : c.Have a s m n)
    (powers : Powers a beta b 8) {t₀ t₁ t₂ t₃ : Slot} {N₀ N₁ N₂ N₃ D₀ D₁ D₂ D₃ : Ef}
    (ht₀ : t₀.Is a gamma N₀ D₀) (ht₁ : t₁.Is a gamma N₁ D₁) (ht₂ : t₂.Is a gamma N₂ D₂)
    (ht₃ : t₃.Is a gamma N₃ D₃) :
    (checkProgramHash p l inner c beta t₀ t₁ t₂ t₃).Ensures fun r =>
      let constant := s Sel.CONSTANT
      let hash := s Sel.HASH
      r.1.Is a gamma (N₀ + constant + -hash) (D₀ + constant *
        fingerprint b (constantChunk inner s m 0) + hash * fingerprint b (hashChunk s n 0)) ∧
      r.2.1.Is a gamma (N₁ + constant + -hash) (D₁ + constant *
        fingerprint b (constantChunk inner s m 1) + hash * fingerprint b (hashChunk s n 1)) ∧
      r.2.2.1.Is a gamma (N₂ + constant + -hash) (D₂ + constant *
        fingerprint b (constantChunk inner s m 2) + hash * fingerprint b (hashChunk s n 2)) ∧
      r.2.2.2.Is a gamma (N₃ + constant)
        (D₃ + constant * fingerprint b (constantChunk inner s m 3)) := by
  refine (checkConst_sound h _).bind fun two (e₁ : a two = 2) => ?_
  refine (checkConst_sound h _).bind fun less e₂ => ?_
  refine (checkMul_sound h _ _).bind fun off e₃ => ?_
  refine (checkConst_sound h _).bind fun four (e₄ : a four = 4) => ?_
  have ho : a off = -s Sel.CONSTANT := by
    unfold Denotes at e₂ e₃
    rw [e₃, e₂, value_minus_one, air.sel _ (by decide)]
    grobner
  refine (checkConstantChunk_sound h air powers e₁ e₄ ho 0 ht₀).bind fun t₀ ht₀ => ?_
  refine (checkConstantChunk_sound h air powers e₁ e₄ ho 1 ht₁).bind fun t₁ ht₁ => ?_
  refine (checkConstantChunk_sound h air powers e₁ e₄ ho 2 ht₂).bind fun t₂ ht₂ => ?_
  refine (checkConstantChunk_sound h air powers e₁ e₄ ho 3 ht₃).bind fun t₃ ht₃ => ?_
  refine (checkConst_sound h _).bind fun less' e₅ => ?_
  refine (checkMul_sound h _ _).bind fun off' e₆ => ?_
  have ho' : a off' = -s Sel.HASH := by
    unfold Denotes at e₅ e₆
    rw [e₆, e₅, value_minus_one, air.sel _ (by decide)]
    grobner
  refine (checkHashChunk_sound h air powers e₁ ho' 0 ht₀).bind fun t₀ ht₀ => ?_
  refine (checkHashChunk_sound h air powers e₁ ho' 1 ht₁).bind fun t₁ ht₁ => ?_
  refine (checkHashChunk_sound h air powers e₁ ho' 2 ht₂).bind fun t₂ ht₂ => ?_
  exact .pure ⟨ht₀, ht₁, ht₂, ht₃⟩

private theorem print_add (x : Ef) (t u : Nat → Ef) :
    fingerprint b (fun j => t j + x * u j) = fingerprint b t + x * fingerprint b u := by
  unfold fingerprint
  rw [batch_add, batch_mul]

private theorem print_mul (x : Ef) (t : Nat → Ef) :
    fingerprint b (fun j => x * t j) = x * fingerprint b t := batch_mul b x WIDTH t

/-- The multiplicities and fingerprints of the last four terms. -/
private theorem last_terms :
    ((term inner s m n 20).num = Bus.program s + s Sel.CONSTANT - s Sel.HASH - s Sel.CHAIN ∧
      fingerprint b (term inner s m n 20).entry = fingerprint b (instruction inner s m) +
        s Sel.CONSTANT * fingerprint b (constantChunk inner s m 0) +
        s Sel.HASH * fingerprint b (hashChunk s n 0) +
        s Sel.CHAIN * fingerprint b (ownState s m)) ∧
    ((term inner s m n 21).num =
        Bus.fold s + s Sel.CONSTANT - s Sel.HASH + s Sel.TO_CHAIN * (1 - Bus.stop m) ∧
      fingerprint b (term inner s m n 21).entry = Bus.fold s * fingerprint b (request s m 0 0) +
        s Sel.CONSTANT * fingerprint b (constantChunk inner s m 1) +
        s Sel.HASH * fingerprint b (hashChunk s n 1) +
        s Sel.TO_CHAIN * fingerprint b (nextState s m)) ∧
    ((term inner s m n 22).num =
        s Sel.CONSTANT - Bus.fold s - s Sel.HASH + s Sel.CHAIN * Bus.stop m ∧
      fingerprint b (term inner s m n 22).entry = Bus.fold s * fingerprint b (request s m 0 1) +
        s Sel.CONSTANT * fingerprint b (constantChunk inner s m 2) +
        s Sel.HASH * fingerprint b (hashChunk s n 2) +
        s Sel.CHAIN * fingerprint b (ownEnd s m)) ∧
    ((term inner s m n 23).num = s Sel.CONSTANT - Bus.fold s + s Sel.TO_CHAIN * Bus.stop m ∧
      fingerprint b (term inner s m n 23).entry = Bus.fold s * fingerprint b (request s m 0 2) +
        s Sel.CONSTANT * fingerprint b (constantChunk inner s m 3) +
        s Sel.TO_CHAIN * fingerprint b (nextStart s m)) := by
  refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
  · show fingerprint b (fun j => instruction inner s m j + s Sel.CONSTANT *
      constantChunk inner s m 0 j + s Sel.HASH * hashChunk s n 0 j + s Sel.CHAIN * ownState s m j) = _
    simp only [print_add]
  · show fingerprint b (fun j => Bus.fold s * request s m 0 0 j + s Sel.CONSTANT *
      constantChunk inner s m 1 j + s Sel.HASH * hashChunk s n 1 j + s Sel.TO_CHAIN *
        nextState s m j) = _
    simp only [print_add, print_mul]
  · show fingerprint b (fun j => Bus.fold s * request s m 0 1 j + s Sel.CONSTANT *
      constantChunk inner s m 2 j + s Sel.HASH * hashChunk s n 2 j + s Sel.CHAIN * ownEnd s m j) = _
    simp only [print_add, print_mul]
  · show fingerprint b (fun j => Bus.fold s * request s m 0 2 j + s Sel.CONSTANT *
      constantChunk inner s m 3 j + s Sel.TO_CHAIN * nextStart s m j) = _
    simp only [print_add, print_mul]

theorem Slot.Is.cast {t : Slot} {N N' D D' : Ef} (h : t.Is a gamma N D) (hn : N = N')
    (hd : D = D') : t.Is a gamma N' D' := hn ▸ hd ▸ h

/-- The slots have the terms of the row. -/
def TermSlots (a : Assignment) (inner : Layout) (s m n : Nat → Ef) (b gamma : Ef)
    (slots : List Slot) : Prop :=
  ∀ k < 24, a (slots.getD k ⟨0, 0⟩).num = (term inner s m n k).num ∧
    a (slots.getD k ⟨0, 0⟩).den = (term inner s m n k).den b gamma

theorem checkTerms_sound (h : p.Realizes l words a) (air : c.Have a s m n) (groups : g.Have a s m)
    (powers : Powers a beta b 8) (cell : Nat) :
    (checkTerms p l inner c g beta cell).Ensures (TermSlots a inner s m n b (a cell)) := by
  have zero := realizes_zero h
  refine (checkLess_sound h powers).bind fun less lesses => ?_
  refine (checkPortCells_sound h inner air groups cell).bind fun q ports => ?_
  refine ((checkPortSlots_sound h air groups ports lesses 16 0 (by decide)).and
    (Q' := fun ts => ts.length = 16) ?_).bind fun ts ⟨slots, size⟩ => ?_
  · have length : ∀ r k, (checkPortSlots p l c g q less r k).Ensures fun ts => ts.length = r := by
      intro r
      induction r with
      | zero => exact fun _ => .pure rfl
      | succ r ih =>
        intro k
        simp only [checkPortSlots, force_eq]
        exact Ensures.bind (Q := fun _ => True) (fun _ _ _ _ => trivial) fun t _ =>
          (ih (k + 1)).bind fun ts e => .pure (by rw [List.length_cons, e])
    exact length 16 0
  refine (checkSum_sound h _).bind fun reads e => ?_
  have hr : a reads = s Sel.TRANSCRIPT + s Sel.TO_CHAIN := by
    unfold Denotes at e
    rw [e, cellSum, cellSum, cellSum, Semiring.add_zero, air.sel _ (by decide),
      air.sel _ (by decide)]
  refine (checkRate_sound (inner := inner) h air groups powers rfl hr (slots 0 (by decide))
    (slots 1 (by decide))).bind fun r rate => ?_
  have empty : Slot.Is a (a cell) ⟨0, cell⟩ 0 0 := ⟨zero, by grobner⟩
  refine (checkRequests_sound h air groups powers empty empty empty (rate.rest 0 (by decide))
    (rate.rest 1 (by decide)) (rate.rest 2 (by decide))).bind
      fun t ⟨⟨t₀, t₁, t₂⟩, ⟨u₀, u₁, u₂⟩⟩ => ?_
  refine (checkInstruction_sound (inner := inner) h air groups powers empty).bind fun first f => ?_
  refine (checkProgramHash_sound (inner := inner) h air powers f t₀ t₁ t₂).bind
    fun u ⟨v₀, v₁, v₂, v₃⟩ => ?_
  refine (checkOwnState_sound h air groups powers v₀ v₂).bind fun v ⟨w₀, w₂⟩ => ?_
  refine (checkNextState_sound h air groups powers v₁ v₃).bind fun w ⟨w₁, w₃⟩ => .pure ?_
  -- The ports from the second on.
  have port (k : Nat) (hk : k < 16) (high : ¬k < 2) : (ts.getD k ⟨0, 0⟩).Is a (a cell)
      (term inner s m n k).num (fingerprint b (term inner s m n k).entry) := by
    have ⟨num, print⟩ := port_print_rest (b := b) (inner := inner) (s := s) (m := m) (n := n) high
    have := slots k hk
    rw [Nat.zero_add] at this
    rw [term, ite_eq_left hk]
    exact this.cast num.symm print.symm
  suffices all : ∀ k < 24, ((r.1 :: r.2.1 :: (ts.drop 2 ++ [t.2.1, t.2.2.1, t.2.2.2,
      r.2.2.getD 3 ⟨0, 0⟩, v.1, w.1, v.2, w.2])).getD k ⟨0, 0⟩).Is a (a cell)
        (term inner s m n k).num (fingerprint b (term inner s m n k).entry) from
    fun k hk => ⟨(all k hk).num, (all k hk).den⟩
  intro k hk
  have tail (i : Nat) : (ts.drop 2 ++ [t.2.1, t.2.2.1, t.2.2.2, r.2.2.getD 3 ⟨0, 0⟩, v.1, w.1, v.2,
      w.2]).getD (14 + i) ⟨0, 0⟩ = [t.2.1, t.2.2.1, t.2.2.2, r.2.2.getD 3 ⟨0, 0⟩, v.1, w.1, v.2,
        w.2].getD i ⟨0, 0⟩ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by
      rw [List.length_drop, size]; omega), List.length_drop, size, Nat.add_sub_cancel_left,
      ← List.getD_eq_getElem?_getD]
  match k, hk with
  | 0, _ => exact rate.first
  | 1, _ => exact rate.second
  | k + 2, hk =>
    by_cases low : k < 14
    · have : (r.1 :: r.2.1 :: (ts.drop 2 ++ [t.2.1, t.2.2.1, t.2.2.2, r.2.2.getD 3 ⟨0, 0⟩, v.1, w.1,
          v.2, w.2])).getD (k + 2) ⟨0, 0⟩ = ts.getD (k + 2) ⟨0, 0⟩ := by
        rw [List.getD_cons_succ, List.getD_cons_succ, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by rw [List.length_drop, size]; omega), List.getElem?_drop,
          Nat.add_comm 2 k, ← List.getD_eq_getElem?_getD]
      rw [this]
      exact port _ (by omega) (by omega)
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt low)
      rw [List.getD_cons_succ, List.getD_cons_succ, tail]
      have : i < 8 := by omega
      match i, this with
      | 0, _ => exact u₀.cast rfl (print_add _ _ _).symm
      | 1, _ => exact u₁.cast (by rw [← Lean.Grind.Ring.sub_eq_add_neg]; rfl) (print_add _ _ _).symm
      | 2, _ => exact u₂.cast (by rw [← Lean.Grind.Ring.sub_eq_add_neg]; rfl) (print_add _ _ _).symm
      | 3, _ => exact rate.rest 3 (by decide)
      | 4, _ =>
        have ⟨num, print⟩ := (last_terms (b := b) (inner := inner) (s := s) (m := m) (n := n)).1
        refine w₀.cast (N' := (term inner s m n 20).num)
          (D' := fingerprint b (term inner s m n 20).entry) ?_ ?_
        · rw [num]
          grobner
        · rw [print, Ef.zero_add]
      | 5, _ =>
        have ⟨num, print⟩ := (last_terms (b := b) (inner := inner) (s := s) (m := m) (n := n)).2.1
        refine w₁.cast (N' := (term inner s m n 21).num)
          (D' := fingerprint b (term inner s m n 21).entry) ?_ ?_
        · rw [num]
          grobner
        · rw [print, Ef.zero_add]
      | 6, _ =>
        have ⟨num, print⟩ := (last_terms (b := b) (inner := inner) (s := s) (m := m) (n := n)).2.2.1
        refine w₂.cast (N' := (term inner s m n 22).num)
          (D' := fingerprint b (term inner s m n 22).entry) ?_ ?_
        · rw [num]
          grobner
        · rw [print, Ef.zero_add]
      | 7, _ =>
        have ⟨num, print⟩ := (last_terms (b := b) (inner := inner) (s := s) (m := m) (n := n)).2.2.2
        refine w₃.cast (N' := (term inner s m n 23).num)
          (D' := fingerprint b (term inner s m n 23).entry) ?_ ?_
        · rw [num]
          grobner
        · rw [print, Ef.zero_add]

/-! ### The equations -/

/-- Equation `i` of the lookup argument, for a pair. -/
private def pairValue (inner : Layout) (s m n aux : Nat → Ef) (b gamma : Ef) (i : Nat) : Ef :=
  let num := fun k => (term inner s m n k).num
  let den := fun k => (term inner s m n k).den b gamma
  (triple aux (3 + 3 * i) * den (2 * i + 1) - num (2 * i + 1)) * den (2 * i) -
    den (2 * i + 1) * num (2 * i)

private theorem check_pairs (h : p.Realizes l words a) (aux : Nat → Nat) {less : Nat}
    (hl : a less = -1) {slots : List Slot} (terms : TermSlots a inner s m n b gamma slots) :
    ∀ r k, k + r ≤ 12 →
    (checkPairs p l aux less slots r k).Ensures fun o => o.1.length = r ∧ o.2.length = r ∧
      (∀ i < r, at' a o.1 i = triple (fun i => a (aux i)) (3 + 3 * (k + i))) ∧
      ∀ i < r, at' a o.2 i = pairValue inner s m n (fun i => a (aux i)) b gamma (k + i)
  | 0, _, _ => .pure ⟨rfl, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _),
      fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | r + 1, k, le => by
    simp only [checkPairs, force_eq]
    refine Ensures.bind (Q := fun o => a o.1 = triple (fun i => a (aux i)) (3 + 3 * k) ∧
      a o.2 = pairValue inner s m n (fun i => a (aux i)) b gamma k) ?_
      fun o ⟨e₁, e₂⟩ => ?_
    · refine (checkTriple_sound h aux _).bind fun x f₁ => ?_
      refine (checkMul_sound h _ _).bind fun left f₂ => ?_
      refine (checkMul_sound h _ _).bind fun left' f₃ => ?_
      refine (checkMul_sound h _ _).bind fun right f₄ => ?_
      refine (checkFma_sound h _ _ _).bind fun product f₅ => ?_
      refine (checkFma_sound h _ _ _).bind fun e f₆ => .pure ⟨f₁, ?_⟩
      have ⟨n₀, d₀⟩ := terms (2 * k) (by omega)
      have ⟨n₁, d₁⟩ := terms (2 * k + 1) (by omega)
      unfold Denotes at *
      rw [pairValue, f₆, f₅, f₄, f₃, f₂, f₁, hl, n₀, d₀, n₁, d₁]
      grobner
    · refine (check_pairs h aux hl terms r (k + 1) (by omega)).bind fun rest ⟨s₁, s₂, r₁, r₂⟩ =>
        .pure ⟨by rw [List.length_cons, s₁], by rw [List.length_cons, s₂], fun i hi => ?_,
          fun i hi => ?_⟩
      · cases i with
        | zero => exact e₁
        | succ i =>
          have := r₁ i (Nat.lt_of_succ_lt_succ hi)
          rwa [show k + 1 + i = k + (i + 1) by omega] at this
      · cases i with
        | zero => exact e₂
        | succ i =>
          have := r₂ i (Nat.lt_of_succ_lt_succ hi)
          rwa [show k + 1 + i = k + (i + 1) by omega] at this

theorem checkLookups_sound (h : p.Realizes l words a) (air : c.Have a s m n) (aux : Nat → Nat)
    {alphas : List Nat} {alpha : Ef} (powers : Powers a alphas alpha 82) (publicSum : Nat)
    {slots : List Slot} (terms : TermSlots a inner s m n b gamma slots) :
    (checkLookups p l c aux alphas publicSum slots).Ensures fun o => a o = alpha ^ 68 *
      batch alpha 14 (lookup (fun k => (term inner s m n k).num)
        (fun k => (term inner s m n k).den b gamma) (fun k => triple (fun i => a (aux i)) (3 + 3 * k))
        (triple (fun i => a (aux i)) 0) (triple (fun i => a (aux i)) 39) (a publicSum) (s Sel.FIRST)
        (s Sel.LAST)) := by
  refine (checkConst_sound h _).bind fun less e₁ => ?_
  refine (check_pairs h aux (e₁.trans value_minus_one) terms 12 0 (by decide)).bind
    fun pairs ⟨s₁, s₂, r₁, r₂⟩ => ?_
  refine (checkTriple_sound h aux 0).bind fun sum e₂ => ?_
  refine (checkMul_sound h _ _).bind fun last e₃ => ?_
  refine (checkSum_sound h _).bind fun change e₄ => ?_
  refine (checkTriple_sound h aux 39).bind fun sumNext e₅ => ?_
  refine (checkSub_sound h _ _).bind fun d₁ e₆ => ?_
  refine (checkMul_sound h _ _).bind fun d₂ e₇ => ?_
  refine checkBatch_sound h powers 68 (by rw [List.length_append, s₂]; rfl) (by decide)
    fun i hi => ?_
  unfold Denotes at *
  by_cases low : i < 12
  · rw [at_append_left (by rw [s₂]; exact low), r₂ i low, Nat.zero_add, lookup, ite_eq_left low]
    rfl
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt low)
    rw [show 12 + j = pairs.2.length + j by rw [s₂], at_append_right, s₂]
    have : j < 2 := by omega
    match j, this with
    | 0, _ =>
      rw [lookup, ite_eq_right (by decide), ite_eq_left (by decide)]
      show a d₁ = _
      have sums : cellSum a pairs.1 = sumTo (fun k => triple (fun i => a (aux i)) (3 + 3 * k)) 12 := by
        rw [cell_sum_eq, s₁]
        exact sumTo_congr fun i hi => by rw [r₁ i hi, Nat.zero_add]
      rw [e₆, e₅, e₄, cell_sum_append, sums, cellSum, cellSum, cellSum, e₃, e₂,
        air.sel _ (by decide)]
      grobner
    | 1, _ =>
      rw [lookup, ite_eq_right (by decide), ite_eq_right (by decide)]
      show a d₂ = _
      rw [e₇, e₂, air.sel _ (by decide)]

end

end Rvm.Reflect
