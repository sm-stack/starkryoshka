import Rvm.Layout

/-! The aggregates of `core/rvm/src/aggregate.rs`: the generic machine with
additional transcript starts.

`HASH_LAST` marks the end of the program hash and the row before every
restart. `hashEnd` recovers the first of these rows from the row index. The
capacity equation is the one of `Chips::third` in `core/rvm/src/air.rs`, for
arbitrary row values and an arbitrary `alpha`. -/
namespace Rvm

open Lean.Grind (Semiring)

/-! ## Machines -/

/-- `turn`: third row of the permutation before transcript block `block`. -/
def turn (l : Layout) (block : Nat) : Nat := 3 * (l.hash + block) + 2

/-- Restarts increase strictly from block zero and stay in the transcript. -/
def RestartsValid (l : Layout) (restarts : List Nat) : Prop :=
  (0 :: restarts).Pairwise (· < ·) ∧ ∀ block ∈ restarts, block < l.transcript

/-- `Aggregate`: two transcripts. -/
structure Aggregate where
  layout : Layout
  restart : Nat
deriving DecidableEq

/-- `Aggregate4`: four transcripts. -/
structure Aggregate4 where
  layout : Layout
  second : Nat
  third : Nat
  fourth : Nat
deriving DecidableEq

namespace Aggregate
def restarts (a : Aggregate) : List Nat := [a.restart]
/-- `Aggregate::is_valid`. -/
def Valid (a : Aggregate) : Prop :=
  a.layout.Valid ∧ 0 < a.restart ∧ a.restart < a.layout.transcript
instance (a : Aggregate) : Decidable a.Valid := by unfold Valid; infer_instance

theorem Valid.restarts {a : Aggregate} (h : a.Valid) : RestartsValid a.layout a.restarts := by
  obtain ⟨-, pos, lt⟩ := h
  refine ⟨?_, fun b hb => ?_⟩
  · simp only [Aggregate.restarts, List.pairwise_cons, List.mem_singleton]
    exact ⟨fun b hb => hb ▸ pos, fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil⟩
  · exact List.mem_singleton.1 hb ▸ lt
end Aggregate

namespace Aggregate4
def restarts (a : Aggregate4) : List Nat := [a.second, a.third, a.fourth]
/-- `Aggregate4::is_valid`. -/
def Valid (a : Aggregate4) : Prop :=
  a.layout.Valid ∧ 0 < a.second ∧ a.second < a.third ∧ a.third < a.fourth ∧
    a.fourth < a.layout.transcript
instance (a : Aggregate4) : Decidable a.Valid := by unfold Valid; infer_instance

theorem Valid.restarts {a : Aggregate4} (h : a.Valid) : RestartsValid a.layout a.restarts := by
  obtain ⟨-, h0, h1, h2, h3⟩ := h
  constructor
  · simp only [Aggregate4.restarts, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨?_, ?_, ?_, fun _ h => h.elim, List.Pairwise.nil⟩ <;> intro b hb <;> omega
  · intro b hb
    simp only [Aggregate4.restarts, List.mem_cons, List.not_mem_nil, or_false] at hb
    omega
end Aggregate4

/-! ## Marked selectors -/

/-- The instance that core finds for this membership is classical. This one keeps
the definition constructive. -/
local instance (row : Nat) (rows : List Nat) : Decidable (row ∈ rows) :=
  decidable_of_iff (∃ x ∈ rows, x = row) ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨row, h, rfl⟩⟩

/-- `marked_at_row`. -/
def markedAtRow (l : Layout) (restarts : List Nat) (row i : Nat) : Ef :=
  if i = Sel.HASH_LAST ∧ row ∈ restarts.map (turn l) then 1 else l.selectorsAtRow row i

/-- `marked_at_point`. -/
def markedAtPoint (l : Layout) (restarts : List Nat) (r : Nat → Ef) (i : Nat) : Ef :=
  if i = Sel.HASH_LAST then
    restarts.foldl (fun s block => s + rowAtPoint r (turn l block) l.rowLog)
      (l.selectorsAtPoint r i)
  else l.selectorsAtPoint r i

private theorem turn_inj {l : Layout} {a b : Nat} (h : turn l a = turn l b) : a = b := by
  unfold turn at h
  omega

/-- Every transcript start is a third row of the permutation table. -/
private theorem turn_lt {l : Layout} (h : l.Valid) {block : Nat} (hb : block < l.transcript) :
    turn l block + 1 < 3 * l.permutations ∧ turn l block < l.rows := by
  have o := h.order
  unfold turn
  omega

private theorem hash_last_eq {l : Layout} (h : l.Valid) (row : Nat) :
    l.selectorsAtRow row Sel.HASH_LAST = flag (row = turn l 0) := by
  have := (turn_lt h h.2.2.2.1).1
  refine flag_congr ?_
  show (_ ∧ _) ∧ _ ↔ _
  unfold turn at *
  omega

private theorem marks_eq_mle {l : Layout} (r : Nat → Ef) : ∀ (restarts : List Nat) (seen : List Nat),
    (∀ b ∈ restarts, turn l b < 2 ^ l.rowLog) → restarts.Nodup →
    (∀ b ∈ restarts, turn l b ∉ seen) →
    restarts.foldl (fun s block => s + rowAtPoint r (turn l block) l.rowLog)
        (mle r l.rowLog fun x => flag (x ∈ seen)) =
      mle r l.rowLog fun x => flag (x ∈ seen ∨ x ∈ restarts.map (turn l))
  | [], seen, _, _, _ => mle_congr fun x _ => flag_congr (by simp)
  | b :: rest, seen, lt, nd, fresh => by
    have ⟨out, nd⟩ := List.nodup_cons.1 nd
    rw [List.foldl_cons, row_at_point_eq_mle r (lt b List.mem_cons_self), ← mle_add]
    have step : (mle r l.rowLog fun x => flag (x ∈ seen) + flag (x = turn l b)) =
        mle r l.rowLog fun x => flag (x ∈ turn l b :: seen) := by
      refine mle_congr fun x _ => ?_
      have := fresh b List.mem_cons_self
      unfold flag
      by_cases h : x = turn l b
      · subst h
        rw [ite_eq_right this, ite_eq_left rfl, ite_eq_left List.mem_cons_self]
        grobner
      · rw [ite_eq_right h]
        by_cases m : x ∈ seen
        · rw [ite_eq_left m, ite_eq_left (List.mem_cons_of_mem _ m)]
          grobner
        · rw [ite_eq_right m, ite_eq_right fun c => (List.mem_cons.1 c).elim h m]
          grobner
    rw [step, marks_eq_mle r rest (turn l b :: seen)
      (fun c hc => lt c (List.mem_cons_of_mem _ hc)) nd fun c hc m => ?_]
    · refine mle_congr fun x _ => flag_congr ?_
      rw [List.map_cons, List.mem_cons, List.mem_cons, or_assoc, or_left_comm]
    · rcases List.mem_cons.1 m with e | m
      · exact out (turn_inj e ▸ hc)
      · exact fresh c (List.mem_cons_of_mem _ hc) m

/-- The marked selectors of the verifier are the multilinear extension of the
marked row selectors, at every point. -/
theorem marked_at_point_eq_mle {l : Layout} {restarts : List Nat} (h : l.Valid)
    (hr : RestartsValid l restarts) (r : Nat → Ef) {i : Nat} (hi : i < Sel.COUNT) :
    markedAtPoint l restarts r i = mle r l.rowLog fun row => markedAtRow l restarts row i := by
  unfold markedAtPoint markedAtRow
  split
  · rename_i e
    subst e
    have ⟨pos, order⟩ := List.pairwise_cons.1 hr.1
    have first : l.selectorsAtPoint r Sel.HASH_LAST =
        mle r l.rowLog fun x => flag (x ∈ [turn l 0]) := by
      rw [Layout.selectors_at_point_eq_mle h r hi]
      refine mle_congr fun x _ => ?_
      rw [hash_last_eq h]
      exact flag_congr List.mem_singleton.symm
    rw [first, marks_eq_mle r restarts [turn l 0] (fun b hb => (turn_lt h (hr.2 b hb)).2)
      (order.imp fun lt => Nat.ne_of_lt lt) fun b hb m =>
        absurd (turn_inj (List.mem_singleton.1 m)) (Nat.ne_of_gt (pos b hb))]
    refine mle_congr fun x _ => ?_
    rw [hash_last_eq h, flag_congr (or_congr_left List.mem_singleton)]
    unfold flag
    by_cases m : x ∈ restarts.map (turn l)
    · rw [ite_eq_left (.inr m), ite_eq_left ⟨rfl, m⟩]
    · rw [ite_eq_right (c := Sel.HASH_LAST = Sel.HASH_LAST ∧ x ∈ restarts.map (turn l)) fun c => m c.2]
      exact flag_congr (or_iff_left m)
  · rename_i e
    rw [Layout.selectors_at_point_eq_mle h r hi]
    exact mle_congr fun x _ => (ite_eq_right fun c => e c.1).symm

/-- At the Boolean point of a row, the verifier computes the row's marks. -/
theorem marked_at_point_eq_row {l : Layout} {restarts : List Nat} (h : l.Valid)
    (hr : RestartsValid l restarts) {row i : Nat} (lt : row < 2 ^ l.rowLog) (hi : i < Sel.COUNT) :
    markedAtPoint l restarts (bits row) i = markedAtRow l restarts row i := by
  rw [marked_at_point_eq_mle h hr _ hi]
  exact mle_at_row (fun row => markedAtRow l restarts row i) lt

/-! ## The end of the program hash -/

/-- `hash_end`: the mark times one line in the row index for each restart. -/
def hashEnd (l : Layout) (restarts : List Nat) (s : Nat → Ef) : Ef :=
  restarts.foldl (fun e block =>
    let scale := (Fp.ofNat (3 * block)).inv
    let line := Ef.ofBase (scale * Fp.ofNat (turn l block))
    let line := Ef.ofBase (-scale) * s Sel.INDEX + line
    e * line) (s Sel.HASH_LAST)

private theorem line_eq (c t row : Fp) :
    Ef.ofBase (-c) * Ef.ofBase row + Ef.ofBase (c * t) = Ef.ofBase (c * (t - row)) := by
  rw [← Ef.ofBase_mul, ← Ef.ofBase_add]
  congr 1
  grobner

private theorem restart_scale {l : Layout} (h : l.Valid) {b : Nat} (pos : 0 < b)
    (lt : b < l.transcript) : Fp.ofNat (3 * b) ≠ 0 := by
  have := h.rows_le
  have := (turn_lt h lt).2
  have := P_val
  unfold turn at *
  intro e
  have := (Fp.ofNat_eq_zero (by omega)).1 e
  omega

/-- Of all rows, `hash_end` is one exactly at the end of the program hash. It is
zero at every restart, although the mark is one there. No scale falls back to
the zero that replaces a missing inverse. -/
theorem hash_end_exact {l : Layout} {restarts : List Nat} (h : l.Valid)
    (hr : RestartsValid l restarts) :
    (∀ block ∈ restarts, Fp.ofNat (3 * block) ≠ 0 ∧
      Fp.ofNat (3 * block) * (Fp.ofNat (3 * block)).inv = 1) ∧
    ∀ row < 2 ^ l.rowLog,
      hashEnd l restarts (markedAtRow l restarts row) = if row = turn l 0 then 1 else 0 := by
  have ⟨pos, _⟩ := List.pairwise_cons.1 hr.1
  have scale (b : Nat) (hb : b ∈ restarts) : Fp.ofNat (3 * b) ≠ 0 :=
    restart_scale h (pos b hb) (hr.2 b hb)
  refine ⟨fun b hb => ⟨scale b hb, Fp.mul_inv_cancel (scale b hb)⟩, fun row _ => ?_⟩
  have index : markedAtRow l restarts row Sel.INDEX = Ef.ofBase (Fp.ofNat row) := rfl
  unfold hashEnd
  simp only [index, line_eq]
  -- A zero factor or a zero start makes the product vanish.
  have zero : ∀ (bs : List Nat) (e : Ef), (e = 0 ∨ ∃ b ∈ bs, row = turn l b) →
      bs.foldl (fun e b => e * Ef.ofBase ((Fp.ofNat (3 * b)).inv *
        (Fp.ofNat (turn l b) - Fp.ofNat row))) e = 0 := by
    intro bs
    induction bs with
    | nil => exact fun e he => he.elim id fun ⟨_, h, _⟩ => absurd h List.not_mem_nil
    | cons b bs ih =>
      intro e he
      rw [List.foldl_cons]
      refine ih _ ?_
      rcases he with rfl | ⟨c, hc, eq⟩
      · exact .inl (Semiring.zero_mul _)
      · rcases List.mem_cons.1 hc with rfl | hc
        · refine .inl ?_
          have : (Fp.ofNat (3 * c)).inv * (Fp.ofNat (turn l c) - Fp.ofNat row) = 0 := by
            rw [eq]
            generalize Fp.ofNat (turn l c) = t
            grobner
          rw [this]
          exact Semiring.mul_zero e
        · exact .inr ⟨c, hc, eq⟩
  split
  · rename_i first
    have start : markedAtRow l restarts row Sel.HASH_LAST = 1 := by
      unfold markedAtRow
      split
      · rfl
      · rw [hash_last_eq h, flag_true first]
    rw [start]
    have one : ∀ bs : List Nat, (∀ b ∈ bs, b ∈ restarts) →
        bs.foldl (fun e b => e * Ef.ofBase ((Fp.ofNat (3 * b)).inv *
          (Fp.ofNat (turn l b) - Fp.ofNat row))) 1 = 1 := by
      intro bs
      induction bs with
      | nil => exact fun _ => rfl
      | cons b bs ih =>
        intro sub
        have unit := Fp.inv_mul_cancel (scale b (sub b List.mem_cons_self))
        have gap : Fp.ofNat (turn l b) - Fp.ofNat row = Fp.ofNat (3 * b) := by
          have : turn l b = 3 * b + row := by rw [first]; unfold turn; omega
          rw [this, Fp.ofNat_add]
          grobner
        rw [List.foldl_cons, gap, unit, Ef.ofBase_one, Semiring.mul_one]
        exact ih fun c hc => sub c (List.mem_cons_of_mem _ hc)
    exact one restarts fun _ hb => hb
  · rename_i other
    by_cases mark : row ∈ restarts.map (turn l)
    · obtain ⟨b, hb, e⟩ := List.mem_map.1 mark
      exact zero _ _ (.inr ⟨b, hb, e.symm⟩)
    · refine zero _ _ (.inl ?_)
      unfold markedAtRow
      rw [ite_eq_right fun c => mark c.2, hash_last_eq h, flag_false other]

/-- `hash_end` vanishes at every restart. -/
theorem hash_end_at_restart {l : Layout} {restarts : List Nat} (h : l.Valid)
    (hr : RestartsValid l restarts) {block : Nat} (hb : block ∈ restarts) :
    markedAtRow l restarts (turn l block) Sel.HASH_LAST = 1 ∧
    hashEnd l restarts (markedAtRow l restarts (turn l block)) = 0 := by
  have ⟨pos, _⟩ := List.pairwise_cons.1 hr.1
  refine ⟨ite_eq_left ⟨rfl, List.mem_map.2 ⟨block, hb, rfl⟩⟩, ?_⟩
  rw [(hash_end_exact h hr).2 _ (turn_lt h (hr.2 block hb)).2]
  exact ite_eq_right fun e => absurd (turn_inj e) (Nat.ne_of_gt (pos block hb))

/-! ## The capacity of the next permutation -/

/-- `HASH_TAG`. -/
def HASH_TAG : Fp := Fp.ofNat 0x52564d5f50524f47
/-- `TRANSCRIPT_TAG`. -/
def TRANSCRIPT_TAG : Fp := Fp.ofNat 0x52564d5f46530002
/-- `quaternary::LEAF[0]`. -/
def LEAF_TAG : Fp := Fp.ofNat 0x4c45414600000001

/-- `Chips::batch` of four values from a power of `alpha`, without that power. -/
def batch4 (alpha : Ef) (v : Nat → Ef) : Ef :=
  v 0 + alpha * v 1 + alpha * alpha * v 2 + alpha * alpha * alpha * v 3

/-- The cells of a third permutation row that enter its capacity equation. -/
structure ThirdRow where
  /-- `row.next[0..16]`, the input state of the next permutation. -/
  next : Nat → Ef
  /-- `m[p2::OUT..]`, the output state of this permutation. -/
  out : Nat → Ef
  absorb : Ef
  node : Ef
  nextGenerator : Ef

/-- `capacity` of `Chips::third`. The constraint polynomial multiplies it by
`alpha^52`. -/
def capacity (s : Nat → Ef) (row : ThirdRow) (alpha : Ef) : Ef :=
  let chain := s Sel.TO_CHAIN
  let start := s Sel.HASH_FIRST
  let turn := s Sel.HASH_LAST
  let stop := 1 + -1 * row.absorb + -1 * row.node
  let sponge := s Sel.HASH + s Sel.TRANSCRIPT
  let notNode := 1 - row.node
  let known := chain * notNode + sponge
  let starts := start + turn
  let kept := chain * row.absorb + sponge
  let kept := -1 * kept + starts
  let fresh := chain * stop
  let base := fresh * row.nextGenerator
  let known := known - base
  let fresh := fresh - base
  known * batch4 alpha (fun i => row.next (12 + i)) + kept * batch4 alpha (fun i => row.out (12 + i))
    + Ef.ofBase (-HASH_TAG) * start + Ef.ofBase (-TRANSCRIPT_TAG) * turn
    + Ef.ofBase (-LEAF_TAG) * fresh

/-- Four coefficients are determined by the values at four distinct points. -/
theorem batch4_injective {v w : Nat → Ef} {a b c d : Ef}
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (ha : batch4 a v = batch4 a w) (hb : batch4 b v = batch4 b w)
    (hc : batch4 c v = batch4 c w) (hd : batch4 d v = batch4 d w) :
    v 0 = w 0 ∧ v 1 = w 1 ∧ v 2 = w 2 ∧ v 3 = w 3 := by
  unfold batch4 at *
  have cancel {x y z : Ef} (ne : x ≠ y) (h : (x - y) * z = 0) : z = 0 :=
    (Ef.mul_eq_zero h).resolve_left fun e => ne (by grobner)
  -- Divided differences of the cubic.
  have first {x y : Ef} (ne : x ≠ y)
      (hx : v 0 + x * v 1 + x * x * v 2 + x * x * x * v 3 =
        w 0 + x * w 1 + x * x * w 2 + x * x * x * w 3)
      (hy : v 0 + y * v 1 + y * y * v 2 + y * y * y * v 3 =
        w 0 + y * w 1 + y * y * w 2 + y * y * y * w 3) :
      (v 1 - w 1) + (x + y) * (v 2 - w 2) + (x * x + x * y + y * y) * (v 3 - w 3) = 0 :=
    cancel ne (by grobner)
  have hab := first ab ha hb
  have hac := first ac ha hc
  have had := first ad ha hd
  have hbc : (v 2 - w 2) + (a + b + c) * (v 3 - w 3) = 0 :=
    cancel bc (by clear ha hb hc hd had; grobner)
  have hbd : (v 2 - w 2) + (a + b + d) * (v 3 - w 3) = 0 :=
    cancel bd (by clear ha hb hc hd hac hbc; grobner)
  have h3 : v 3 - w 3 = 0 := cancel cd (by clear ha hb hc hd hab hac had; grobner)
  rw [h3, Semiring.mul_zero, Semiring.add_zero] at hbc hab
  rw [hbc, Semiring.mul_zero, Semiring.add_zero] at hab
  have equal {x y : Ef} (h : x - y = 0) : x = y := by clear ha hb hc hd hab hac had hbc hbd h3; grobner
  have e1 := equal hab
  have e2 := equal hbc
  have e3 := equal h3
  rw [e1, e2, e3] at ha
  exact ⟨by clear hb hc hd hac had hbd; grobner, e1, e2, e3⟩

/-- Agreement at every `alpha` is agreement of the four values. -/
theorem batch4_eq_iff {v w : Nat → Ef} : (∀ alpha, batch4 alpha v = batch4 alpha w) ↔
    v 0 = w 0 ∧ v 1 = w 1 ∧ v 2 = w 2 ∧ v 3 = w 3 := by
  constructor
  · intro h
    exact batch4_injective (a := 0) (b := 1) (c := 2) (d := 3) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (h 0) (h 1) (h 2) (h 3)
  · rintro ⟨h0, h1, h2, h3⟩ alpha
    unfold batch4
    rw [h0, h1, h2, h3]

/-- The state of an empty transcript, `[TRANSCRIPT_TAG, 0, 0, 0]`. -/
def emptyCapacity (i : Nat) : Ef := if i = 0 then Ef.ofBase TRANSCRIPT_TAG else 0

/-- Selectors of a third row between two transcript permutations. -/
theorem transcript_row_selectors {l : Layout} {restarts : List Nat} (h : l.Valid) {block : Nat}
    (hb : block < l.transcript) :
    markedAtRow l restarts (turn l block) Sel.TRANSCRIPT = 1 ∧
    markedAtRow l restarts (turn l block) Sel.HASH = 0 ∧
    markedAtRow l restarts (turn l block) Sel.HASH_FIRST = 0 ∧
    markedAtRow l restarts (turn l block) Sel.TO_CHAIN = 0 := by
  have lt := (turn_lt h hb).1
  have pos : 0 < l.hash := h.2.2.1
  have other {i : Nat} (hi : i ≠ Sel.HASH_LAST) (row : Nat) :
      markedAtRow l restarts row i = l.selectorsAtRow row i := ite_eq_right fun c => hi c.1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [other (by decide)]
  · refine flag_true ?_
    show (_ ∧ _) ∧ _ ∧ _
    unfold turn at *
    omega
  · refine flag_false ?_
    show ¬((_ ∧ _) ∧ _)
    unfold turn at *
    omega
  · refine flag_false ?_
    show ¬((_ ∧ _) ∧ _)
    unfold turn at *
    omega
  · refine flag_false ?_
    show ¬((_ ∧ _) ∧ _ ∧ _)
    unfold turn at *
    omega

/-- Where a transcript starts, the capacity equation is the identity below in
`alpha`, whatever the other cells of the row are. Its coefficients vanish
exactly if the next permutation starts from an empty transcript. This covers
every restart and the first start, `block = 0`. -/
theorem restart_capacity_reset {l : Layout} {restarts : List Nat} (h : l.Valid)
    (hr : RestartsValid l restarts) {block : Nat} (hb : block ∈ 0 :: restarts) (row : ThirdRow) :
    let s := markedAtRow l restarts (turn l block)
    (s Sel.HASH_LAST = 1 ∧ s Sel.TRANSCRIPT = 1 ∧ s Sel.HASH = 0 ∧ s Sel.HASH_FIRST = 0 ∧
      s Sel.TO_CHAIN = 0) ∧
    (∀ alpha, capacity s row alpha =
      batch4 alpha (fun i => row.next (12 + i)) - batch4 alpha emptyCapacity) ∧
    ((∀ alpha, capacity s row alpha = 0) ↔
      row.next 12 = Ef.ofBase TRANSCRIPT_TAG ∧ row.next 13 = 0 ∧ row.next 14 = 0 ∧
        row.next 15 = 0) := by
  intro s
  have lt : block < l.transcript := by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h.2.2.2.1
    · exact hr.2 block hb
  obtain ⟨t, k, f, c⟩ := transcript_row_selectors (restarts := restarts) h lt
  have mark : s Sel.HASH_LAST = 1 := by
    rcases List.mem_cons.1 hb with rfl | hb
    · show markedAtRow _ _ _ _ = 1
      unfold markedAtRow
      split
      · rfl
      · rw [hash_last_eq h, flag_true rfl]
    · exact ite_eq_left ⟨rfl, List.mem_map.2 ⟨block, hb, rfl⟩⟩
  have identity (alpha : Ef) : capacity s row alpha =
      batch4 alpha (fun i => row.next (12 + i)) - batch4 alpha emptyCapacity := by
    have empty : batch4 alpha emptyCapacity = Ef.ofBase TRANSCRIPT_TAG := by
      show Ef.ofBase TRANSCRIPT_TAG + alpha * 0 + alpha * alpha * 0 + alpha * alpha * alpha * 0 = _
      grobner
    rw [empty]
    unfold capacity
    simp only [show s Sel.TRANSCRIPT = 1 from t, show s Sel.HASH = 0 from k,
      show s Sel.HASH_FIRST = 0 from f, show s Sel.TO_CHAIN = 0 from c, mark, Ef.ofBase_neg]
    grobner
  refine ⟨⟨mark, t, k, f, c⟩, identity, ?_⟩
  have zero : (∀ alpha, capacity s row alpha = 0) ↔
      ∀ alpha, batch4 alpha (fun i => row.next (12 + i)) = batch4 alpha emptyCapacity := by
    refine forall_congr' fun alpha => ?_
    rw [identity]
    constructor <;> intro e <;> grobner
  rw [zero, batch4_eq_iff]
  exact Iff.rfl

/-- Between two blocks of one transcript, the capacity is carried on. -/
theorem normal_transcript_capacity_carry {l : Layout} {restarts : List Nat} (h : l.Valid)
    {block : Nat} (pos : 0 < block) (lt : block < l.transcript) (free : block ∉ restarts)
    (row : ThirdRow) :
    let s := markedAtRow l restarts (turn l block)
    (s Sel.HASH_LAST = 0 ∧ s Sel.TRANSCRIPT = 1 ∧ s Sel.HASH = 0 ∧ s Sel.HASH_FIRST = 0 ∧
      s Sel.TO_CHAIN = 0) ∧
    (∀ alpha, capacity s row alpha =
      batch4 alpha (fun i => row.next (12 + i)) - batch4 alpha (fun i => row.out (12 + i))) ∧
    ((∀ alpha, capacity s row alpha = 0) ↔
      row.next 12 = row.out 12 ∧ row.next 13 = row.out 13 ∧ row.next 14 = row.out 14 ∧
        row.next 15 = row.out 15) := by
  intro s
  obtain ⟨t, k, f, c⟩ := transcript_row_selectors (restarts := restarts) h lt
  have mark : s Sel.HASH_LAST = 0 := by
    show markedAtRow _ _ _ _ = 0
    unfold markedAtRow
    rw [ite_eq_right, hash_last_eq h, flag_false]
    · exact fun e => absurd (turn_inj e) (Nat.ne_of_gt pos)
    · rintro ⟨-, m⟩
      obtain ⟨b, hb, e⟩ := List.mem_map.1 m
      exact free (turn_inj e ▸ hb)
  have identity (alpha : Ef) : capacity s row alpha =
      batch4 alpha (fun i => row.next (12 + i)) - batch4 alpha (fun i => row.out (12 + i)) := by
    unfold capacity
    simp only [show s Sel.TRANSCRIPT = 1 from t, show s Sel.HASH = 0 from k,
      show s Sel.HASH_FIRST = 0 from f, show s Sel.TO_CHAIN = 0 from c, mark]
    grobner
  refine ⟨⟨mark, t, k, f, c⟩, identity, ?_⟩
  have zero : (∀ alpha, capacity s row alpha = 0) ↔
      ∀ alpha, batch4 alpha (fun i => row.next (12 + i)) =
        batch4 alpha (fun i => row.out (12 + i)) := by
    refine forall_congr' fun alpha => ?_
    rw [identity]
    constructor <;> intro e <;> grobner
  rw [zero, batch4_eq_iff]

/-! ## A sound machine -/

/-- What every compiled aggregate machine satisfies. -/
structure MachineSound (l : Layout) (restarts : List Nat) : Prop where
  valid : l.Valid
  restartsValid : RestartsValid l restarts
  /-- At most `2^16` rows and `2^15` cells. -/
  rows : l.usedRows ≤ 2 ^ 16 ∧ l.rows = 2 ^ 16
  cells : Layout.PORTS * l.memory ≤ 2 ^ 15
  /-- The verifier evaluates the extension of the marked row selectors. -/
  selectors : ∀ r i, i < Sel.COUNT →
    markedAtPoint l restarts r i = mle r l.rowLog fun row => markedAtRow l restarts row i
  /-- `hash_end` singles out the end of the program hash. -/
  hashEnd : ∀ row < 2 ^ l.rowLog,
    Rvm.hashEnd l restarts (markedAtRow l restarts row) = if row = turn l 0 then 1 else 0
  /-- Every transcript starts from the empty capacity. -/
  reset : ∀ block ∈ 0 :: restarts, ∀ row : ThirdRow,
    (∀ alpha, capacity (markedAtRow l restarts (turn l block)) row alpha = 0) →
      row.next 12 = Ef.ofBase TRANSCRIPT_TAG ∧ row.next 13 = 0 ∧ row.next 14 = 0 ∧ row.next 15 = 0
  /-- Every other transcript block continues the capacity before it. -/
  carry : ∀ block, 0 < block → block < l.transcript → block ∉ restarts → ∀ row : ThirdRow,
    (∀ alpha, capacity (markedAtRow l restarts (turn l block)) row alpha = 0) →
      row.next 12 = row.out 12 ∧ row.next 13 = row.out 13 ∧ row.next 14 = row.out 14 ∧
        row.next 15 = row.out 15

/-! ## Protocol descriptions -/

/-- `u64::to_be_bytes`. -/
def be8 (n : Nat) : List Nat :=
  [n / 2 ^ 56 % 256, n / 2 ^ 48 % 256, n / 2 ^ 40 % 256, n / 2 ^ 32 % 256, n / 2 ^ 24 % 256,
    n / 2 ^ 16 % 256, n / 2 ^ 8 % 256, n % 256]

/-- One more digit of two equal numbers. -/
private theorem next_digit {m n : Nat} (k : Nat) (high : m / (k * 256) = n / (k * 256))
    (low : m / k % 256 = n / k % 256) : m / k = n / k := by
  rw [← Nat.div_add_mod (m / k) 256, ← Nat.div_add_mod (n / k) 256, Nat.div_div_eq_div_mul,
    Nat.div_div_eq_div_mul, high, low]

private theorem be8_append {m n : Nat} {s t : List Nat} (hm : m < 2 ^ 64) (hn : n < 2 ^ 64)
    (h : be8 m ++ s = be8 n ++ t) : m = n ∧ s = t := by
  simp only [be8, List.cons_append, List.nil_append, List.cons.injEq] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, e⟩ := h
  have top : m / (2 ^ 56 * 256) = n / (2 ^ 56 * 256) :=
    (Nat.div_eq_of_lt hm).trans (Nat.div_eq_of_lt hn).symm
  have h := next_digit (2 ^ 8) (next_digit (2 ^ 16) (next_digit (2 ^ 24) (next_digit (2 ^ 32)
    (next_digit (2 ^ 40) (next_digit (2 ^ 48) (next_digit (2 ^ 56) top h0) h1) h2) h3) h4) h5) h6
  have h := next_digit 1 h (by rw [Nat.div_one, Nat.div_one]; exact h7)
  rw [Nat.div_one, Nat.div_one] at h
  exact ⟨h, e⟩

private theorem be8_flat : ∀ {xs ys : List Nat} {s t : List Nat}, xs.length = ys.length →
    (∀ x ∈ xs, x < 2 ^ 64) → (∀ y ∈ ys, y < 2 ^ 64) →
    xs.flatMap be8 ++ s = ys.flatMap be8 ++ t → xs = ys ∧ s = t
  | [], [], _, _, _, _, _, e => ⟨rfl, e⟩
  | x :: xs, y :: ys, s, t, len, hx, hy, e => by
    rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc, List.append_assoc] at e
    have ⟨h, e⟩ := be8_append (hx x List.mem_cons_self) (hy y List.mem_cons_self) e
    have ⟨r, e⟩ := be8_flat (Nat.succ.inj len) (fun z hz => hx z (List.mem_cons_of_mem _ hz))
      (fun z hz => hy z (List.mem_cons_of_mem _ hz)) e
    exact ⟨by rw [h, r], e⟩

/-- A relation of the two-tree proof system. -/
inductive Machine where
  | generic (l : Layout)
  | two (a : Aggregate)
  | four (a : Aggregate4)
deriving DecidableEq

namespace Machine

/-- `Air::is_valid`. -/
def Valid : Machine → Prop
  | generic l => l.Valid
  | two a => a.Valid
  | four a => a.Valid

/-- `Layout::id`. -/
def layoutId (l : Layout) : List Nat := l.sizes.flatMap be8

/-- `Air::id`. -/
def id : Machine → List Nat
  | generic l => layoutId l
  | two a => layoutId a.layout ++ be8 a.restart
  | four a => layoutId a.layout ++ a.restarts.flatMap be8

/-- `b"starkryoshka/rvm/aggregate-2/v1"` and the same with a four. The characters
are listed because the conversion of a string literal is classical in core. -/
def tagOf (arity : Char) : List Nat :=
  ['s', 't', 'a', 'r', 'k', 'r', 'y', 'o', 's', 'h', 'k', 'a', '/', 'r', 'v', 'm', '/', 'a', 'g',
    'g', 'r', 'e', 'g', 'a', 't', 'e', '-', arity, '/', 'v', '1'].map Char.toNat

def TAG2 : List Nat := tagOf '2'
def TAG4 : List Nat := tagOf '4'

/-- `Air::tag`. -/
def tag : Machine → List Nat
  | generic _ => []
  | two _ => TAG2
  | four _ => TAG4

/-- The two parts of `Key::description` that depend on the relation. -/
def serialized (m : Machine) : List Nat × List Nat := (m.id, m.tag)

private theorem layoutId_length (l : Layout) : (layoutId l).length = 104 := rfl

/-- The identifiers of the three kinds have 104, 112 and 128 bytes. -/
theorem id_length : ∀ m : Machine, m.id.length = match m with
    | generic _ => 104
    | two _ => 112
    | four _ => 128
  | generic _ => rfl
  | two _ => rfl
  | four _ => rfl

private theorem sizes_lt {l : Layout} (h : l.Valid) : ∀ x ∈ l.sizes, x < 2 ^ 64 := by
  have n := h.rows_le
  obtain ⟨⟨-, log⟩, sizes, -⟩ := h
  have log : l.rowLog ≤ 18 := log
  intro x hx
  simp only [Layout.sizes, List.mem_cons, List.not_mem_nil, or_false] at hx
  omega

private theorem sizes_inj {l m : Layout} (h : l.sizes = m.sizes) : l = m := by
  simp only [Layout.sizes, List.cons.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  cases l
  cases m
  simp only at *
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  rfl

private theorem layoutId_append {l m : Layout} {s t : List Nat} (hl : l.Valid) (hm : m.Valid)
    (h : layoutId l ++ s = layoutId m ++ t) : l = m ∧ s = t :=
  have ⟨e, r⟩ := be8_flat (xs := l.sizes) (ys := m.sizes) rfl (sizes_lt hl) (sizes_lt hm) h
  ⟨sizes_inj e, r⟩

/-- Different kinds of machines have different tags, whatever their sizes. -/
theorem tags_disjoint (l : Layout) (a : Aggregate) (b : Aggregate4) :
    (generic l).tag ≠ (two a).tag ∧ (generic l).tag ≠ (four b).tag ∧
      (two a).tag ≠ (four b).tag := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [tag] <;> decide

/-- Valid machines with the same identifier and tag are equal: they are of the
same kind and agree in every block size and every restart. -/
theorem air_id_tag_injective {m n : Machine} (hm : m.Valid) (hn : n.Valid)
    (h : m.serialized = n.serialized) : m = n := by
  have ⟨i, t⟩ := Prod.mk.inj h
  have small {l : Layout} (h : l.Valid) {b : Nat} (lt : b < l.transcript) : b < 2 ^ 64 := by
    have := h.rows_le
    have := h.2.1.2.1
    omega
  match m, n, hm, hn with
  | generic l, generic l', hm, hn =>
    have := (layoutId_append (s := []) (t := []) hm hn (congrArg (· ++ []) i)).1
    rw [this]
  | two a, two b, hm, hn =>
    have ⟨e, r⟩ := layoutId_append hm.1 hn.1 i
    have r := (be8_append (s := []) (t := []) (small hm.1 hm.2.2) (small hn.1 hn.2.2)
      (congrArg (· ++ []) r)).1
    cases a
    cases b
    simp only at e r
    rw [e, r]
  | four a, four b, hm, hn =>
    have ⟨e, r⟩ := layoutId_append hm.1 hn.1 i
    have bound {a : Aggregate4} (h : a.Valid) : ∀ x ∈ a.restarts, x < 2 ^ 64 :=
      fun x hx => small h.1 (h.restarts.2 x hx)
    have r := (be8_flat (xs := a.restarts) (ys := b.restarts) (s := []) (t := []) rfl
      (bound hm) (bound hn) (congrArg (· ++ []) r)).1
    cases a
    cases b
    simp only [Aggregate4.restarts, List.cons.injEq, and_true] at e r
    rw [e, r.1, r.2.1, r.2.2]
  | generic l, two a, _, _ => exact absurd t (tags_disjoint l a ⟨l, 0, 0, 0⟩).1
  | two a, generic l, _, _ => exact absurd t.symm (tags_disjoint l a ⟨l, 0, 0, 0⟩).1
  | generic l, four b, _, _ => exact absurd t (tags_disjoint l ⟨l, 0⟩ b).2.1
  | four b, generic l, _, _ => exact absurd t.symm (tags_disjoint l ⟨l, 0⟩ b).2.1
  | two a, four b, _, _ => exact absurd t (tags_disjoint a.layout a b).2.2
  | four b, two a, _, _ => exact absurd t.symm (tags_disjoint a.layout a b).2.2

end Machine

end Rvm
