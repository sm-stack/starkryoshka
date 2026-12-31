import Rvm.Compiled.Commit
import Rvm.Compiled.Machines

/-! Theorems about the exported keys and circuits of the two aggregates.

`leafRows` and `commitRows` restate the builder functions `leaf`, `absorb_pair`
and `commit` of `core/rvm/src/aggregate/build.rs` with explicit cells. The
kernel checks that the exported rows are exactly these lists, so the theorems
hold for the compiled programs. The compression `C` and the folding `F` are
arbitrary functions throughout. -/
namespace Rvm

open Lean.Grind (Semiring CommSemiring)

/-! ## Compiled machines -/

/-- The constants of the models are the ones of the Rust crate. -/
theorem compiled_constants_agree :
    Compiled.Constants.modulus = P ∧
    Fp.ofNat Compiled.Constants.half = Digits.HALF ∧
    Fp.ofNat Compiled.Constants.hashTag = HASH_TAG ∧
    Fp.ofNat Compiled.Constants.transcriptTag = TRANSCRIPT_TAG ∧
    Fp.ofNat Compiled.Constants.leafTag = LEAF_TAG ∧
    Fp.ofNat Compiled.Constants.batchTag = AGG_LEAF_V1 ∧
    Fp.ofNat Compiled.Constants.foldGenerator = ROOT16 ∧
    Fp.ofNat Compiled.Constants.aggregateId = AGGREGATE_ID ∧
    Compiled.Constants.aggregateVkey = (List.range 4).map (lane AGGREGATE_VKEY_V1) ∧
    ∀ p ∈ [Compiled.Leaf.program, Compiled.Commit2.program, Compiled.Commit4.program],
      p.publicCells = (List.range 9).map (Compiled.Constants.publicCell + ·) := by
  decide +kernel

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

private theorem machine_sound {l : Layout} {restarts : List Nat} (h : l.Valid)
    (hr : RestartsValid l restarts) (rows : l.usedRows ≤ 2 ^ 16 ∧ l.rows = 2 ^ 16)
    (cells : Layout.PORTS * l.memory ≤ 2 ^ 15) : MachineSound l restarts where
  valid := h
  restartsValid := hr
  rows := rows
  cells := cells
  selectors r _ hi := marked_at_point_eq_mle h hr r hi
  hashEnd := (hash_end_exact h hr).2
  reset _ hb row := (restart_capacity_reset h hr hb row).2.2.1
  carry _ pos lt free row := (normal_transcript_capacity_carry h pos lt free row).2.2.1

/-- Both exported keys describe valid machines within the row and cell limits.
Their restarts reset the transcript and `hash_end` is exact. The program digests
are canonical, and the identifiers are the exported bytes. -/
theorem compiled_machines_valid :
    (Compiled.Two.machine.Valid ∧
      MachineSound Compiled.Two.machine.layout Compiled.Two.machine.restarts) ∧
    (Compiled.Four.machine.Valid ∧
      MachineSound Compiled.Four.machine.layout Compiled.Four.machine.restarts) ∧
    (∀ w ∈ Compiled.Two.program ++ Compiled.Two.shrinkProgram ++ Compiled.Four.program ++
      Compiled.Four.shrinkProgram, w < P) ∧
    (Machine.two Compiled.Two.machine).serialized = (Compiled.Two.id, Compiled.Two.tag) ∧
    (Machine.four Compiled.Four.machine).serialized = (Compiled.Four.id, Compiled.Four.tag) := by
  have two : Compiled.Two.machine.Valid := by decide +kernel
  have four : Compiled.Four.machine.Valid := by decide +kernel
  refine ⟨⟨two, machine_sound two.1 two.restarts ?_ ?_⟩,
    ⟨four, machine_sound four.1 four.restarts ?_ ?_⟩, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## Builder functions with explicit cells -/

/-- Constant cells of a program. The first five have one place in all of them. -/
structure Constants where
  tag : Nat
  count : Nat
  lanes : Nat

/-- `2^28`. -/
private def c28 : Nat := 16
/-- `2^56`. -/
private def c56 : Nat := 17
/-- The fold generator. -/
private def root : Nat := 18
/-- `ZkVmId::Aggregate`. -/
private def nested : Nat := 19
/-- `-1`. -/
private def minus : Nat := 20

/-- `Circuit::base_element(x)` with fresh cells from `h`: three limbs and their sum. -/
private def baseRows (x h : Nat) : Rows where
  digits := [⟨h, h, 14⟩, ⟨h + 1, h + 1, 14⟩, ⟨h + 2, h + 2, 8⟩]
  dots := [⟨c56, h + 2, c28, h + 1, 0, 0, h, h + 3⟩]
  gates := [⟨x, 1, 0, h + 3⟩]

private def baseAll : List Nat → Nat → Rows
  | [], _ => {}
  | x :: xs, h => baseRows x h ++ baseAll xs (h + 4)

/-- `Circuit::compress` with fresh cells from `h`: four coins, two digest cells,
sixteen leaf cells and the fold with its point. -/
private def compressRows (input : Nat → Nat) (h : Nat) : Rows where
  folds := [⟨h + 6, h + 4, h, h + 22, 0, root, 2⟩]
  gates := (List.range 4).map (fun i => ⟨0, 1, 0, h + i⟩) ++
    (List.range 8).map fun i => ⟨input i, 1, 0, h + 6 + i⟩

/-- Input cells of the chain step of the child at `f`. -/
private def stepCell (f i : Nat) : Nat := if i < 4 then f + i else f + 1 + i

/-- `short`, the test against a nested aggregate and the two packed cells. -/
private def packRows (f : Nat) : Rows where
  digits := [⟨f + 4, f + 4, 8⟩]
  dots := [⟨2, f + 4, 3, f + 9, 0, 0, f + 66, f + 91⟩, ⟨2, f + 11, 3, f + 12, 0, 0, f + 10, f + 92⟩]
  gates := [⟨minus, nested, f + 4, f + 89⟩, ⟨f + 89, f + 90, 0, 1⟩]

/-- The words of a child that `leaf` restricts to the base field. -/
private def baseWords (f : Nat) : List Nat :=
  [f, f + 1, f + 2, f + 3, f + 5, f + 6, f + 7, f + 8, f + 9, f + 10, f + 11, f + 12]

/-- `leaf` for a child whose thirteen statement cells start at `f`. -/
private def leafRows (f : Nat) : Rows :=
  baseAll (baseWords f) (f + 13) ++ (compressRows (stepCell f) (f + 61) ++
    (baseRows (f + 66) (f + 85) ++ packRows f))

private def leavesRows : Nat → Nat → Rows
  | 0, _ => {}
  | n + 1, f => leafRows f ++ leavesRows n (f + 93)

/-- Cells of the child at `f`. -/
private def portsAt (f : Nat) : LeafPorts :=
  ⟨[f, f + 1, f + 2, f + 3], [f + 4, f + 5, f + 6, f + 7, f + 8, f + 9, f + 10, f + 11, f + 12],
    [f + 65, f + 91, f + 92]⟩

/-- Input cells of `absorb_pair` for the leaves at `f` and `f + 93`. -/
private def pairCell (first second f : Nat) : Nat → Nat
  | 0 => first
  | 1 => second
  | 2 => f + 65
  | 3 => f + 91
  | 4 => f + 92
  | 5 => f + 158
  | 6 => f + 184
  | _ => f + 185

/-- `absorb_pair` for every pair after the first. -/
private def chainRows (frame : Nat) : Nat → Nat → Nat → Nat → Rows
  | 0, _, _, _ => {}
  | m + 1, f, state, h =>
    (baseRows (state + 1) h ++ { gates := [⟨1, frame, state + 1, h + 4⟩] }) ++
      (compressRows (pairCell state (h + 4) f) (h + 5) ++ chainRows frame m (f + 186) (h + 9) (h + 29))

/-- Digest cell of that chain. -/
private def chainEnd : Nat → Nat → Nat → Nat
  | 0, state, _ => state
  | m + 1, _, h => chainEnd m (h + 9) (h + 29)

/-- The equalities with the public words. -/
private def publicRows (k : Constants) (digest h : Nat) : Rows where
  dots := [⟨2, 10, 3, 11, 0, 0, 9, h⟩]
  gates := [⟨h, 1, 0, digest⟩, ⟨12, 1, 0, digest + 1⟩, ⟨4, 1, 0, nested⟩, ⟨5, 1, 0, k.lanes⟩,
    ⟨6, 1, 0, k.lanes + 1⟩, ⟨7, 1, 0, k.lanes + 2⟩, ⟨8, 1, 0, k.lanes + 3⟩]

/-- `commit` for `2 (m + 1)` leaves from `f`, with fresh cells from `h`. -/
private def commitRows (k : Constants) (m f h : Nat) : Rows :=
  { dots := [⟨2, k.tag, 3, k.count, 0, 0, 0, h⟩] } ++
    (compressRows (pairCell 0 h f) (h + 1) ++ (chainRows h m (f + 186) (h + 5) (h + 25) ++
      publicRows k (chainEnd m (h + 5) (h + 25)) (h + 25 + 29 * m)))

/-! ## Pinned cells -/

/-- Values of the pinned cells that all programs share. -/
private structure Env (a : Assignment) : Prop where
  zero : a 0 = 0
  one : a 1 = 1
  u : a 2 = Ef.U
  u2 : a 3 = Ef.U2
  c28 : a c28 = ((2 ^ 28 : Nat) : Ef)
  c56 : a c56 = ((2 ^ 56 : Nat) : Ef)
  root : a root = Ef.ofBase ROOT16
  nested : a nested = Ef.ofBase AGGREGATE_ID
  minus : a minus = -1

private theorem Env.agree {a b : Assignment} (e : Env a) (same : ∀ c < 32, b c = a c) : Env b where
  zero := (same _ (by decide)).trans e.zero
  one := (same _ (by decide)).trans e.one
  u := (same _ (by decide)).trans e.u
  u2 := (same _ (by decide)).trans e.u2
  c28 := (same _ (by decide)).trans e.c28
  c56 := (same _ (by decide)).trans e.c56
  root := (same _ (by decide)).trans e.root
  nested := (same _ (by decide)).trans e.nested
  minus := (same _ (by decide)).trans e.minus

/-- Fresh cells from `h`. -/
private def fill (a : Assignment) (h : Nat) (v : Nat → Ef) : Assignment := fun c =>
  if c < h then a c else v (c - h)

private theorem fill_old {a : Assignment} {h c : Nat} {v : Nat → Ef} (lt : c < h) :
    fill a h v c = a c := ite_eq_left lt

private theorem fill_new (a : Assignment) (h : Nat) (v : Nat → Ef) (i : Nat) :
    fill a h v (h + i) = v i := by
  unfold fill
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-! ## Rows of each function -/

section
variable {C : Compression} {F : Folding} {a : Assignment}

private theorem equal_iff (e : Env a) {x y : Nat} : (⟨x, 1, 0, y⟩ : Gate).Holds a ↔ a x = a y := by
  unfold Gate.Holds
  rw [e.one, e.zero, Semiring.mul_one, Semiring.add_zero]

private theorem base_rows_sound (e : Env a) {x h : Nat} (hold : (baseRows x h).Holds C F a) :
    (a x).isBase := by
  have d0 := hold.digits _ List.mem_cons_self
  have d1 := hold.digits _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have d2 := hold.digits _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have s := hold.dots _ List.mem_cons_self
  have g := (equal_iff e).1 (hold.gates _ List.mem_cons_self)
  refine Digits.base_element_sound ⟨a h, a (h + 1), a (h + 2), d0, d1, d2, ?_⟩
  unfold Dot.Holds at s
  simp only [e.c28, e.c56, e.zero] at s
  rw [g, ← s]
  grobner

private theorem base_rows_complete (e : Env a) {x h : Nat} (low : 32 ≤ h) (hx : x < h)
    (base : (a x).isBase) : ∃ b, (∀ c < h, b c = a c) ∧ (baseRows x h).Holds C F b ∧
      (baseRows x h).Below (h + 4) := by
  obtain ⟨p, q, r, hp, hq, hr, sum⟩ := Digits.base_element_complete base
  let v : Nat → Ef := fun | 0 => p | 1 => q | 2 => r | _ => a x
  have same : ∀ c < h, fill a h v c = a c := fun c hc => fill_old hc
  have env := e.agree fun c hc => same c (by omega)
  have n0 : fill a h v h = p := fill_new a h v 0
  have n1 : fill a h v (h + 1) = q := fill_new a h v 1
  have n2 : fill a h v (h + 2) = r := fill_new a h v 2
  have n3 : fill a h v (h + 3) = a x := fill_new a h v 3
  refine ⟨fill a h v, same, ⟨fun _ m => (nomatch m), ?_, ?_, ?_⟩,
    ⟨fun _ m => (nomatch m), ?_, ?_, ?_⟩⟩
  · intro d m
    simp only [baseRows, List.mem_cons, List.not_mem_nil, or_false] at m
    unfold DigitRow.Holds
    rcases m with rfl | rfl | rfl <;> simp only [n0, n1, n2]
    · exact hp
    · exact hq
    · exact hr
  · intro d m
    cases List.mem_singleton.1 m
    unfold Dot.Holds
    simp only [n0, n1, n2, n3, env.c28, env.c56, env.zero]
    rw [sum]
    grobner
  · intro g m
    cases List.mem_singleton.1 m
    rw [equal_iff env, same x hx, n3]
  · intro d m
    simp only [baseRows, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl <;> simp only <;> omega
  · intro d m
    cases List.mem_singleton.1 m
    simp only [c28, c56]
    omega
  · intro g m
    cases List.mem_singleton.1 m
    simp only
    omega

private theorem base_all_sound (e : Env a) : ∀ {xs : List Nat} {h : Nat},
    (baseAll xs h).Holds C F a → ∀ x ∈ xs, (a x).isBase
  | [], _, _, _, m => nomatch m
  | _ :: _, _, hold, x, m => by
    have ⟨head, tail⟩ := Rows.holds_append.1 hold
    rcases List.mem_cons.1 m with rfl | m
    · exact base_rows_sound e head
    · exact base_all_sound e tail x m

/-- Rows with fresh cells in `[h, h')` can be satisfied without changing any
cell below `h`. The new assignment has the property `Q`. -/
private def Extends (C : Compression) (F : Folding) (a : Assignment) (r : Rows) (h h' : Nat)
    (Q : Assignment → Prop) : Prop :=
  ∃ b, (∀ c < h, b c = a c) ∧ r.Holds C F b ∧ r.Below h' ∧ Q b

private theorem Extends.seq {r s : Rows} {h h' h'' : Nat} {Q R : Assignment → Prop} (le : h ≤ h')
    (le' : h' ≤ h'') (first : Extends C F a r h h' Q)
    (next : ∀ b, (∀ c < h, b c = a c) → r.Holds C F b → Q b → Extends C F b s h' h'' R) :
    Extends C F a (r ++ s) h h'' R := by
  obtain ⟨m, same, hold, below, q⟩ := first
  obtain ⟨b, same', hold', below', q'⟩ := next m same hold q
  exact ⟨b, fun c hc => (same' c (by omega)).trans (same c hc),
    Rows.holds_append.2 ⟨hold.agree below same', hold'⟩,
    Rows.below_append (below.mono le') below', q'⟩

/-- Cells from `h` on may be chosen before the rows. -/
private theorem Extends.after {r : Rows} {h h₁ h' : Nat} {b : Assignment} {Q : Assignment → Prop}
    (le : h ≤ h₁) (same : ∀ c < h, b c = a c) (x : Extends C F b r h₁ h' Q) :
    Extends C F a r h h' Q := by
  obtain ⟨m, same', rest⟩ := x
  exact ⟨m, fun c hc => (same' c (by omega)).trans (same c hc), rest⟩

private theorem base_rows_extend (e : Env a) {x h : Nat} (low : 32 ≤ h) (hx : x < h)
    (base : (a x).isBase) : Extends C F a (baseRows x h) h (h + 4) fun _ => True := by
  obtain ⟨b, same, hold, below⟩ := base_rows_complete (C := C) (F := F) e low hx base
  exact ⟨b, same, hold, below, trivial⟩

private theorem empty_extends {h : Nat} : Extends C F a {} h h fun _ => True :=
  ⟨a, fun _ _ => rfl, ⟨fun _ m => (nomatch m), fun _ m => (nomatch m), fun _ m => (nomatch m),
    fun _ m => (nomatch m)⟩, ⟨fun _ m => (nomatch m), fun _ m => (nomatch m), fun _ m => (nomatch m),
    fun _ m => (nomatch m)⟩, trivial⟩

private theorem base_all_extend : ∀ {xs : List Nat} {a : Assignment} {h : Nat}, Env a → 32 ≤ h →
    (∀ x ∈ xs, x < h ∧ (a x).isBase) →
    Extends C F a (baseAll xs h) h (h + 4 * xs.length) fun _ => True
  | [], _, _, _, _, _ => empty_extends
  | x :: xs, a, h, e, low, hx => by
    have ⟨lt, base⟩ := hx x List.mem_cons_self
    refine Extends.seq (h' := h + 4) (by omega) (by rw [List.length_cons]; omega)
      (base_rows_extend e low lt base) fun b same _ _ => ?_
    have ih := base_all_extend (xs := xs) (a := b) (h := h + 4) (e.agree fun c hc => same c (by omega))
      (by omega) fun y hy => by
        have ⟨lt, base⟩ := hx y (List.mem_cons_of_mem _ hy)
        exact ⟨by omega, by rw [same y lt]; exact base⟩
    rwa [show h + 4 + 4 * xs.length = h + 4 * (x :: xs).length by
      rw [List.length_cons]; omega] at ih

/-- The digest that a compression leaves in its two cells. -/
private def state (a : Assignment) (cell : Nat) : Digest := (a cell, (a (cell + 1)).c0)

private theorem compress_rows_sound (e : Env a) {input : Nat → Nat} {h : Nat}
    (hold : (compressRows input h).Holds C F a) :
    state a (h + 4) = C fun i => a (input i) := by
  have gate := fun i (hi : i < 4) => (equal_iff e).1 (hold.gates _ (List.mem_append_left _
    (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)))
  have copy := fun i (hi : i < 8) => (equal_iff e).1 (hold.gates _ (List.mem_append_right _
    (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)))
  obtain ⟨⟨h0, h1⟩, -⟩ := hold.folds _ List.mem_cons_self
    ⟨rfl, e.zero, e.root, fun i hi => (gate i hi).symm.trans e.zero⟩
  have same : (fun i : Fin 8 => a (h + 6 + i)) = fun i : Fin 8 => a (input i) :=
    funext fun i => (copy i i.isLt).symm
  rw [same] at h0 h1
  exact Prod.ext h0 h1

private theorem compress_rows_extend (e : Env a) {input : Nat → Nat} {h : Nat} (low : 32 ≤ h)
    (hi : ∀ i < 8, input i < h) :
    Extends C F a (compressRows input h) h (h + 24) fun b =>
      b (h + 4) = (C fun i => a (input i)).1 ∧
        b (h + 5) = Ef.ofBase (C fun i => a (input i)).2 := by
  let leaf : Nat → Ef := fun i => if i < 8 then a (input i) else 0
  let digest := C fun i => a (input i)
  let folded := F fun i : Fin 16 => leaf i
  let v : Nat → Ef := fun i =>
    if i < 4 then 0 else if i = 4 then digest.1 else if i = 5 then Ef.ofBase digest.2
    else if i < 22 then leaf (i - 6) else if i = 22 then folded.1 else folded.2
  let b := fill a h v
  have same : ∀ c < h, b c = a c := fun c hc => fill_old hc
  have env := e.agree fun c hc => same c (by omega)
  have coin (i : Nat) (hi : i < 4) : b (h + i) = 0 := (fill_new a h v i).trans (ite_eq_left hi)
  have d0 : b (h + 4) = digest.1 := fill_new a h v 4
  have d1 : b (h + 5) = Ef.ofBase digest.2 := fill_new a h v 5
  have cell (i : Nat) (hi : i < 16) : b (h + 6 + i) = leaf i := by
    rw [Nat.add_assoc]
    refine (fill_new a h v (6 + i)).trans ?_
    simp only [v, show ¬6 + i < 4 by omega, show ¬6 + i = 4 by omega, show ¬6 + i = 5 by omega,
      show 6 + i < 22 by omega, ite_false, ite_true, Nat.add_sub_cancel_left]
  have f0 : b (h + 22) = folded.1 := fill_new a h v 22
  have f1 : b (h + 22 + 1) = folded.2 := fill_new a h v 23
  refine ⟨b, same, ⟨?_, fun _ m => (nomatch m), fun _ m => (nomatch m), ?_⟩,
    ⟨?_, fun _ m => (nomatch m), fun _ m => (nomatch m), ?_⟩, d0, d1⟩
  · intro f m
    cases List.mem_singleton.1 m
    intro _
    have head : (fun i : Fin 8 => b (h + 6 + i)) = fun i : Fin 8 => a (input i) :=
      funext fun i => (cell i (by omega)).trans (ite_eq_left i.isLt)
    have all : (fun i : Fin 16 => b (h + 6 + i)) = fun i : Fin 16 => leaf i :=
      funext fun i => cell i i.isLt
    simp only [head, all, d0, f0, f1]
    exact ⟨⟨rfl, congrArg Ef.c0 d1⟩, rfl, rfl⟩
  · intro g m
    rcases List.mem_append.1 m with m | m <;> obtain ⟨i, hi', rfl⟩ := List.mem_map.1 m <;>
      have hi' := List.mem_range.1 hi' <;> rw [equal_iff env]
    · rw [coin i hi', env.zero]
    · rw [same _ (hi i hi'), cell i (by omega)]
      exact (ite_eq_left hi').symm
  · intro f m
    cases List.mem_singleton.1 m
    simp only [root]
    omega
  · intro g m
    rcases List.mem_append.1 m with m | m <;> obtain ⟨i, hi', rfl⟩ := List.mem_map.1 m <;>
      have hi' := List.mem_range.1 hi' <;> simp only
    · omega
    · have := hi i hi'
      omega

end

/-! ## A child -/

/-- The statement of a child: the first lanes of its cells. -/
def LeafPorts.statement (a : Assignment) (p : LeafPorts) : Statement where
  program i := (a (p.program.getD i 0)).c0
  zkvm := (a (p.words.getD 0 0)).c0
  vkey i := (a (p.words.getD (1 + i) 0)).c0
  hash i := (a (p.words.getD (5 + i) 0)).c0

/-- What `leaf` enforces on the cells of one child. -/
structure LeafSpec (C : Compression) (a : Assignment) (p : LeafPorts) : Prop where
  /-- All cells of the program digest and of the statement are base elements. -/
  base : ∀ c ∈ p.program ++ p.words, (a c).isBase
  /-- The identifier is below `2^16` and is not the one of an aggregate. -/
  admitted : (p.statement a).Admitted
  /-- The first output is the chain key of the child. -/
  key : a (p.packed.getD 0 0) = (C (p.statement a).step).1
  /-- The cell after it has the last lane of the key and no other limbs. -/
  keyLane : a (p.packed.getD 0 0 + 1) = Ef.ofBase (C (p.statement a).step).2
  /-- `key.at(1) + u zkvm + u² h₀`. -/
  second : a (p.packed.getD 1 0) = a (p.packed.getD 0 0 + 1) + Ef.U * a (p.words.getD 0 0) +
    Ef.U2 * a (p.words.getD 5 0)
  /-- `h₁ + u h₂ + u² h₃`. -/
  third : a (p.packed.getD 2 0) = a (p.words.getD 6 0) + Ef.U * a (p.words.getD 7 0) +
    Ef.U2 * a (p.words.getD 8 0)

section
variable {C : Compression} {F : Folding} {a : Assignment}

/-- The leaf of the child at `f`. -/
private def leafAt (C : Compression) (a : Assignment) (f : Nat) : Leaf :=
  ((portsAt f).statement a).leaf C

private theorem spec_second {f : Nat} (s : LeafSpec C a (portsAt f)) :
    a (f + 91) = (leafAt C a f).cells.2.1 := by
  have e : a (f + 91) = a (f + 66) + Ef.U * a (f + 4) + Ef.U2 * a (f + 9) := s.second
  have k : a (f + 66) = _ := s.keyLane
  have z := Ef.isBase_iff.1 (s.base (f + 4) (by simp [portsAt]))
  have h := Ef.isBase_iff.1 (s.base (f + 9) (by simp [portsAt]))
  rw [e, k, z, h, Ef.pack_eq]
  rfl

private theorem spec_third {f : Nat} (s : LeafSpec C a (portsAt f)) :
    a (f + 92) = (leafAt C a f).cells.2.2 := by
  have e : a (f + 92) = a (f + 10) + Ef.U * a (f + 11) + Ef.U2 * a (f + 12) := s.third
  have h1 := Ef.isBase_iff.1 (s.base (f + 10) (by simp [portsAt]))
  have h2 := Ef.isBase_iff.1 (s.base (f + 11) (by simp [portsAt]))
  have h3 := Ef.isBase_iff.1 (s.base (f + 12) (by simp [portsAt]))
  rw [e, h1, h2, h3, Ef.pack_eq]
  rfl

private theorem leaf_rows_sound (e : Env a) {f : Nat} (hold : (leafRows f).Holds C F a) :
    LeafSpec C a (portsAt f) := by
  have ⟨words, rest⟩ := Rows.holds_append.1 hold
  have ⟨comp, rest⟩ := Rows.holds_append.1 rest
  have ⟨lane, pack⟩ := Rows.holds_append.1 rest
  have base := base_all_sound e words
  have short := Digits.short_sound (pack.digits _ List.mem_cons_self)
  have other := pack.gates _ List.mem_cons_self
  have inverse := pack.gates _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have second := pack.dots _ List.mem_cons_self
  have third := pack.dots _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have digest := compress_rows_sound e comp
  have single := base_rows_sound e lane
  unfold Gate.Holds at other inverse
  unfold Dot.Holds at second third
  simp only [e.minus, e.nested, e.zero, e.one, e.u, e.u2] at other inverse second third
  have step : (fun i : Fin 8 => a (stepCell f i)) = ((portsAt f).statement a).step :=
    funext fun i => match i with
      | 0 => Ef.isBase_iff.1 (base f (by simp [baseWords]))
      | 1 => Ef.isBase_iff.1 (base (f + 1) (by simp [baseWords]))
      | 2 => Ef.isBase_iff.1 (base (f + 2) (by simp [baseWords]))
      | 3 => Ef.isBase_iff.1 (base (f + 3) (by simp [baseWords]))
      | 4 => Ef.isBase_iff.1 (base (f + 5) (by simp [baseWords]))
      | 5 => Ef.isBase_iff.1 (base (f + 6) (by simp [baseWords]))
      | 6 => Ef.isBase_iff.1 (base (f + 7) (by simp [baseWords]))
      | 7 => Ef.isBase_iff.1 (base (f + 8) (by simp [baseWords]))
  rw [step] at digest
  refine ⟨?_, ⟨short.2, fun h => ?_⟩, congrArg Prod.fst digest, ?_, ?_, ?_⟩
  · intro c m
    by_cases h : c = f + 4
    · exact h ▸ short.1
    · refine base c ?_
      simp only [portsAt, baseWords, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at m ⊢
      omega
  · have z : a (f + 4) = Ef.ofBase AGGREGATE_ID :=
      (Ef.isBase_iff.1 short.1).trans (congrArg Ef.ofBase h)
    have none : a (f + 89) = 0 := by
      rw [← other, z]
      grobner
    rw [none, Semiring.zero_mul, Semiring.add_zero] at inverse
    exact Ef.zero_ne_one inverse
  · exact (Ef.isBase_iff.1 single).trans (congrArg Ef.ofBase (congrArg Prod.snd digest))
  · show a (f + 91) = a (f + 66) + Ef.U * a (f + 4) + Ef.U2 * a (f + 9)
    rw [← second]
    grobner
  · show a (f + 92) = a (f + 10) + Ef.U * a (f + 11) + Ef.U2 * a (f + 12)
    rw [← third]
    grobner

private theorem leaves_rows_sound (e : Env a) : ∀ {n f : Nat}, (leavesRows n f).Holds C F a →
    ∀ i < n, LeafSpec C a (portsAt (f + 93 * i))
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, f, hold, i, h => by
    have ⟨head, tail⟩ := Rows.holds_append.1 hold
    match i with
    | 0 => exact leaf_rows_sound e head
    | i + 1 =>
      have := leaves_rows_sound e tail i (by omega)
      rwa [show f + 93 + 93 * i = f + 93 * (i + 1) by omega] at this

/-! ## The commitment -/

/-- The leaves from `f` in pairs. -/
private def pairsAt (g : Nat → Leaf) : Nat → Nat → List (Leaf × Leaf)
  | 0, _ => []
  | m + 1, f => (g f, g (f + 93)) :: pairsAt g m (f + 186)

private theorem absorb_cells {first second f : Nat} {d : Digest} {count : Fp}
    (h0 : a first = d.1) (h1 : a second = ⟨d.2, AGG_LEAF_V1, count⟩)
    (l : LeafSpec C a (portsAt f)) (r : LeafSpec C a (portsAt (f + 93))) :
    (fun i : Fin 8 => a (pairCell first second f i)) =
      absorb count d (leafAt C a f, leafAt C a (f + 93)) :=
  funext fun i => match i with
    | 0 => h0
    | 1 => h1
    | 2 => l.key
    | 3 => spec_second l
    | 4 => spec_third l
    | 5 => r.key
    | 6 => spec_second r
    | 7 => spec_third r

private theorem chain_rows_sound (e : Env a) {frame : Nat} {count : Fp}
    (hf : a frame = ⟨0, AGG_LEAF_V1, count⟩) : ∀ {m f s h : Nat} {d : Digest},
    (chainRows frame m f s h).Holds C F a → state a s = d →
    (∀ i < 2 * m, LeafSpec C a (portsAt (f + 93 * i))) →
    state a (chainEnd m s h) = run C count d (pairsAt (leafAt C a) m f)
  | 0, _, _, _, _, _, hs, _ => hs
  | m + 1, f, s, h, d, hold, hs, leaves => by
    have ⟨first, rest⟩ := Rows.holds_append.1 hold
    have ⟨lane, sum⟩ := Rows.holds_append.1 first
    have ⟨comp, rest⟩ := Rows.holds_append.1 rest
    have single := Ef.isBase_iff.1 (base_rows_sound e lane)
    have sum := sum.gates _ List.mem_cons_self
    unfold Gate.Holds at sum
    simp only [e.one, hf, Semiring.one_mul] at sum
    have second : a (h + 4) = ⟨d.2, AGG_LEAF_V1, count⟩ := by
      rw [← sum, single, show (a (s + 1)).c0 = d.2 from congrArg Prod.snd hs]
      simp only [Ef.add_def, Ef.ofBase, Semiring.add_zero, show (0 : Fp) + d.2 = d.2 by grobner]
    have next := compress_rows_sound e comp
    rw [absorb_cells (f := f) (congrArg Prod.fst hs) second (leaves 0 (by omega))
      (leaves 1 (by omega))] at next
    exact chain_rows_sound (m := m) (s := h + 9) e hf rest next fun i hi => by
      have := leaves (i + 2) (by omega)
      rwa [show f + 93 * (i + 2) = f + 186 + 93 * i by omega] at this

/-- Values of the pinned cells of a commitment. -/
private structure Pins (a : Assignment) (k : Constants) (count : Fp) (words : Nat → Fp) :
    Prop where
  tag : a k.tag = Ef.ofBase AGG_LEAF_V1
  count : a k.count = Ef.ofBase count
  lanes : ∀ i < 4, a (k.lanes + i) = Ef.ofBase (Fp.ofNat (lane AGGREGATE_VKEY_V1 i))
  words : ∀ i < 9, a (4 + i) = Ef.ofBase (words i)

/-- Cells of the constants. -/
private structure Low (k : Constants) : Prop where
  tag : k.tag < 32
  count : k.count < 32
  lanes : k.lanes + 3 < 32

private theorem Pins.agree {b : Assignment} {k : Constants} {count : Fp} {words : Nat → Fp}
    (p : Pins a k count words) (low : Low k) (same : ∀ c < 32, b c = a c) :
    Pins b k count words where
  tag := (same _ low.tag).trans p.tag
  count := (same _ low.count).trans p.count
  lanes i hi := (same _ (by have := low.lanes; omega)).trans (p.lanes i hi)
  words i hi := (same _ (by omega)).trans (p.words i hi)

/-- The rows before the public equalities compute the commitment. -/
private theorem digest_sound (e : Env a) {k : Constants} {count : Fp} {words : Nat → Fp}
    (p : Pins a k count words) {m f h : Nat}
    (frame : (⟨2, k.tag, 3, k.count, 0, 0, 0, h⟩ : Dot).Holds a)
    (comp : (compressRows (pairCell 0 h f) (h + 1)).Holds C F a)
    (chain : (chainRows h m (f + 186) (h + 5) (h + 25)).Holds C F a)
    (leaves : ∀ i < 2 * (m + 1), LeafSpec C a (portsAt (f + 93 * i))) :
    state a (chainEnd m (h + 5) (h + 25)) =
      run C count (0, 0) (pairsAt (leafAt C a) (m + 1) f) := by
  have hf : a h = ⟨0, AGG_LEAF_V1, count⟩ := by
    unfold Dot.Holds at frame
    simp only [e.zero, e.u, e.u2, p.tag, p.count] at frame
    rw [← frame, ← Ef.pack_eq, Ef.ofBase_zero]
    grobner
  have next := compress_rows_sound e comp
  rw [absorb_cells (f := f) (d := (0, 0)) e.zero hf (leaves 0 (by omega))
    (leaves 1 (by omega))] at next
  refine chain_rows_sound e hf chain next fun i hi => ?_
  have := leaves (i + 2) (by omega)
  rwa [show f + 93 * (i + 2) = f + 186 + 93 * i by omega] at this

/-- The public equalities hold exactly for the words of the digest. -/
private theorem public_words {k : Constants} {count : Fp} {words : Nat → Fp}
    (e : Env a) (p : Pins a k count words) {digest h : Nat}
    (hold : (publicRows k digest h).Holds C F a) :
    ∀ i < 9, words i = statementWords (state a digest) i := by
  have sum := hold.dots _ List.mem_cons_self
  have eq : ∀ g ∈ (publicRows k digest h).gates, g.Holds a := hold.gates
  simp only [publicRows, List.forall_mem_cons, equal_iff e] at eq
  obtain ⟨g0, g8, g1, g2, g3, g4, g5, -⟩ := eq
  unfold Dot.Holds at sum
  simp only [e.zero, e.u, e.u2] at sum
  have w := p.words
  have first : a digest = ⟨words 5, words 6, words 7⟩ := by
    rw [← g0, ← sum, ← Ef.pack_eq, w 5 (by decide), w 6 (by decide), w 7 (by decide)]
    grobner
  have base {i : Nat} {x : Fp} (hi : i < 9) (h : a (4 + i) = Ef.ofBase x) : words i = x :=
    Ef.ofBase_inj.1 ((w i hi).symm.trans h)
  intro i hi
  match i, hi with
  | 0, _ => exact base (by decide) (g1.trans e.nested)
  | 1, _ => exact base (by decide) (g2.trans (p.lanes 0 (by decide)))
  | 2, _ => exact base (by decide) (g3.trans (p.lanes 1 (by decide)))
  | 3, _ => exact base (by decide) (g4.trans (p.lanes 2 (by decide)))
  | 4, _ => exact base (by decide) (g5.trans (p.lanes 3 (by decide)))
  | 5, _ => exact (congrArg Ef.c0 first).symm
  | 6, _ => exact (congrArg Ef.c1 first).symm
  | 7, _ => exact (congrArg Ef.c2 first).symm
  | 8, _ => exact congrArg Ef.c0 ((w 8 (by decide)).symm.trans g8)
  | n + 9, h => omega

private theorem commit_rows_sound (e : Env a) {k : Constants} {count : Fp} {words : Nat → Fp}
    (p : Pins a k count words) {m f h : Nat} (hold : (commitRows k m f h).Holds C F a)
    (leaves : ∀ i < 2 * (m + 1), LeafSpec C a (portsAt (f + 93 * i))) :
    ∀ i < 9, words i =
      statementWords (run C count (0, 0) (pairsAt (leafAt C a) (m + 1) f)) i := by
  have ⟨frame, rest⟩ := Rows.holds_append.1 hold
  have ⟨comp, rest⟩ := Rows.holds_append.1 rest
  have ⟨chain, pub⟩ := Rows.holds_append.1 rest
  rw [← digest_sound e p (frame.dots _ List.mem_cons_self) comp chain leaves]
  exact public_words e p pub

private theorem public_hash_eq {leaves : List Leaf} {p : Leaf × Leaf} {ps : List (Leaf × Leaf)}
    (pairs : inPairs leaves = some (p :: ps)) (h : ∀ l ∈ leaves, l.zkvm ≠ AGGREGATE_ID) :
    aggregatePublicHash C leaves =
      some (run C (Fp.ofNat leaves.length) (0, 0) (p :: ps)) := by
  unfold aggregatePublicHash
  rw [ite_eq_right (fun ⟨l, m, e⟩ => h l m e), pairs]

/-! ## Completeness -/

/-- The thirteen cells of a statement, in the order of the circuit. -/
private def Statement.cell (s : Statement) : Nat → Ef
  | 0 => Ef.ofBase (s.program 0)
  | 1 => Ef.ofBase (s.program 1)
  | 2 => Ef.ofBase (s.program 2)
  | 3 => Ef.ofBase (s.program 3)
  | 4 => Ef.ofBase s.zkvm
  | 5 => Ef.ofBase (s.vkey 0)
  | 6 => Ef.ofBase (s.vkey 1)
  | 7 => Ef.ofBase (s.vkey 2)
  | 8 => Ef.ofBase (s.vkey 3)
  | 9 => Ef.ofBase (s.hash 0)
  | 10 => Ef.ofBase (s.hash 1)
  | 11 => Ef.ofBase (s.hash 2)
  | 12 => Ef.ofBase (s.hash 3)
  | _ => 0

private theorem Statement.cell_base (s : Statement) (i : Nat) : (s.cell i).isBase := by
  unfold Statement.cell
  split <;> exact ⟨rfl, rfl⟩

private theorem statement_cell (a : Assignment) (f : Nat) {i : Nat} (hi : i < 13) :
    (((portsAt f).statement a).cell i).c0 = (a (f + i)).c0 := by
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ =>
    rfl
  | n + 13, h => omega

private theorem ports_statement {s : Statement} {f : Nat}
    (c : ∀ {i : Nat}, i < 13 → (a (f + i)).c0 = (s.cell i).c0) : (portsAt f).statement a = s := by
  have program : ((portsAt f).statement a).program = s.program := funext fun i => match i with
    | 0 => c (i := 0) (by decide)
    | 1 => c (i := 1) (by decide)
    | 2 => c (i := 2) (by decide)
    | 3 => c (i := 3) (by decide)
  have vkey : ((portsAt f).statement a).vkey = s.vkey := funext fun i => match i with
    | 0 => c (i := 5) (by decide)
    | 1 => c (i := 6) (by decide)
    | 2 => c (i := 7) (by decide)
    | 3 => c (i := 8) (by decide)
  have hash : ((portsAt f).statement a).hash = s.hash := funext fun i => match i with
    | 0 => c (i := 9) (by decide)
    | 1 => c (i := 10) (by decide)
    | 2 => c (i := 11) (by decide)
    | 3 => c (i := 12) (by decide)
  have zkvm : ((portsAt f).statement a).zkvm = s.zkvm := c (i := 4) (by decide)
  cases s
  simp only at program vkey hash zkvm
  rw [← program, ← vkey, ← hash, ← zkvm]

private theorem pack_rows_extend (e : Env a) {f : Nat} (low : 32 ≤ f)
    (short : Digits.Short (a (f + 4))) (other : a (f + 4) ≠ Ef.ofBase AGGREGATE_ID) :
    Extends C F a (packRows f) (f + 89) (f + 93) fun _ => True := by
  let d := a (f + 4) - Ef.ofBase AGGREGATE_ID
  have ne : d ≠ 0 := fun h => other (by
    have : a (f + 4) = d + Ef.ofBase AGGREGATE_ID := by simp only [d]; grobner
    rw [this, h]
    grobner)
  let v : Nat → Ef := fun
    | 0 => d
    | 1 => d.inv
    | 2 => a (f + 66) + Ef.U * a (f + 4) + Ef.U2 * a (f + 9)
    | _ => a (f + 10) + Ef.U * a (f + 11) + Ef.U2 * a (f + 12)
  let b := fill a (f + 89) v
  have same : ∀ c < f + 89, b c = a c := fun c hc => fill_old hc
  have env := e.agree fun c hc => same c (by omega)
  have n0 : b (f + 89) = d := fill_new a (f + 89) v 0
  have n1 : b (f + 90) = d.inv := fill_new a (f + 89) v 1
  have n2 : b (f + 91) = _ := fill_new a (f + 89) v 2
  have n3 : b (f + 92) = _ := fill_new a (f + 89) v 3
  refine ⟨b, same, ⟨fun _ m => (nomatch m), ?_, ?_, ?_⟩,
    ⟨fun _ m => (nomatch m), ?_, ?_, ?_⟩, trivial⟩
  · intro g m
    cases List.mem_singleton.1 m
    unfold DigitRow.Holds
    rw [same (f + 4) (by omega)]
    exact short
  · intro g m
    simp only [packRows, List.mem_cons, List.not_mem_nil, or_false] at m
    unfold Dot.Holds
    rcases m with rfl | rfl <;>
      simp only [n2, n3, env.zero, env.u, env.u2, same (f + 4) (by omega), same (f + 9) (by omega),
        same (f + 66) (by omega), same (f + 10) (by omega), same (f + 11) (by omega),
        same (f + 12) (by omega), v] <;> grobner
  · intro g m
    simp only [packRows, List.mem_cons, List.not_mem_nil, or_false] at m
    unfold Gate.Holds
    rcases m with rfl | rfl
    · simp only [n0, env.minus, env.nested, same (f + 4) (by omega), d]
      grobner
    · simp only [n0, n1, env.zero, env.one, Ef.mul_inv_cancel ne]
      grobner
  · intro g m
    cases List.mem_singleton.1 m
    simp only
    omega
  · intro g m
    simp only [packRows, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl <;> simp only <;> omega
  · intro g m
    simp only [packRows, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl <;> simp only [minus, nested] <;> omega

private theorem leaf_rows_extend (e : Env a) {f : Nat} (low : 32 ≤ f) {s : Statement}
    (ok : s.Admitted) : Extends C F a (leafRows f) f (f + 93) fun b =>
      (portsAt f).statement b = s := by
  let start := fill a f s.cell
  have old : ∀ c < f, start c = a c := fun c hc => fill_old hc
  have cells : ∀ i, start (f + i) = s.cell i := fill_new a f s.cell
  have env := e.agree fun c hc => old c (by omega)
  have zkvm : start (f + 4) = Ef.ofBase s.zkvm := cells 4
  have words : ∀ x ∈ baseWords f, x < f + 13 ∧ (start x).isBase := by
    intro x m
    simp only [baseWords, List.mem_cons, List.not_mem_nil, or_false] at m
    have : x = f + (x - f) := by omega
    refine ⟨by omega, ?_⟩
    rw [this, cells]
    exact s.cell_base _
  have rows : Extends C F start (leafRows f) (f + 13) (f + 93) fun _ => True :=
    Extends.seq (h' := f + 61) (by omega) (by omega) (base_all_extend env (by omega) words)
      fun b₁ s₁ _ _ => by
        have e₁ := env.agree fun c hc => s₁ c (by omega)
        exact Extends.seq (h' := f + 85) (by omega) (by omega)
          (compress_rows_extend e₁ (by omega) fun i hi => by unfold stepCell; split <;> omega)
          fun b₂ s₂ _ q => by
            have e₂ := e₁.agree fun c hc => s₂ c (by omega)
            exact Extends.seq (h' := f + 89) (by omega) (by omega)
              (base_rows_extend e₂ (by omega) (by omega)
                (by rw [show b₂ (f + 66) = _ from q.2]; exact Ef.ofBase_isBase _))
              fun b₃ s₃ _ _ => by
                have e₃ := e₂.agree fun c hc => s₃ c (by omega)
                have z : b₃ (f + 4) = Ef.ofBase s.zkvm :=
                  (s₃ _ (by omega)).trans ((s₂ _ (by omega)).trans ((s₁ _ (by omega)).trans zkvm))
                exact pack_rows_extend e₃ low
                  (Digits.short_iff.2 (z ▸ ⟨Ef.ofBase_isBase _, ok.1⟩))
                  (z ▸ fun h => ok.2 (Ef.ofBase_inj.1 h))
  obtain ⟨b, same, hold, below, -⟩ := rows
  exact ⟨b, fun c hc => (same c (by omega)).trans (old c hc), hold, below,
    ports_statement fun hi => congrArg Ef.c0 ((same _ (by omega)).trans (cells _))⟩

private theorem leaves_rows_extend : ∀ {n f : Nat} {a : Assignment} {s : Nat → Statement}, Env a →
    32 ≤ f → (∀ i < n, (s i).Admitted) →
    Extends C F a (leavesRows n f) f (f + 93 * n) fun b =>
      ∀ i < n, (portsAt (f + 93 * i)).statement b = s i
  | 0, _, a, _, _, _, _ => ⟨a, fun _ _ => rfl, ⟨fun _ m => (nomatch m), fun _ m => (nomatch m),
      fun _ m => (nomatch m), fun _ m => (nomatch m)⟩, ⟨fun _ m => (nomatch m),
      fun _ m => (nomatch m), fun _ m => (nomatch m), fun _ m => (nomatch m)⟩,
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, f, a, s, e, low, ok => by
    refine Extends.seq (h' := f + 93) (by omega) (by omega)
      (leaf_rows_extend e low (ok 0 (by omega))) fun b same _ q => ?_
    obtain ⟨c, same', hold, below, q'⟩ := leaves_rows_extend (n := n) (f := f + 93)
      (s := fun i => s (i + 1)) (e.agree fun c hc => same c (by omega)) (by omega)
      fun i hi => ok (i + 1) (by omega)
    refine ⟨c, same', hold, below.mono (by omega), fun i hi => ?_⟩
    match i with
    | 0 =>
      rw [← q]
      exact ports_statement fun hi =>
        (congrArg Ef.c0 (same' _ (by omega))).trans (statement_cell b f hi).symm
    | i + 1 =>
      have := q' i (by omega)
      rwa [show f + 93 + 93 * i = f + 93 * (i + 1) by omega] at this

private theorem chain_end_lt : ∀ {m s h : Nat}, s + 1 < h → chainEnd m s h + 1 < h + 29 * m
  | 0, _, _, lt => lt
  | m + 1, s, h, _ => by
    have := chain_end_lt (m := m) (s := h + 9) (h := h + 29) (by omega)
    show chainEnd m (h + 9) (h + 29) + 1 < _
    omega

private theorem chain_rows_extend {frame : Nat} : ∀ {m f s h : Nat} {a : Assignment}, Env a →
    32 ≤ h → frame < h → s + 1 < h → f + 186 * m ≤ h → (a (s + 1)).isBase →
    Extends C F a (chainRows frame m f s h) h (h + 29 * m) fun b =>
      (b (chainEnd m s h + 1)).isBase
  | 0, _, _, _, a, _, _, _, _, _, base => ⟨a, fun _ _ => rfl, ⟨fun _ m => (nomatch m),
      fun _ m => (nomatch m), fun _ m => (nomatch m), fun _ m => (nomatch m)⟩,
      ⟨fun _ m => (nomatch m), fun _ m => (nomatch m), fun _ m => (nomatch m),
      fun _ m => (nomatch m)⟩, base⟩
  | m + 1, f, s, h, a, e, low, lf, ls, lp, base => by
    have sum : ∀ b, (∀ c < h, b c = a c) → Extends C F b
        { gates := [⟨1, frame, s + 1, h + 4⟩] } (h + 4) (h + 5) fun _ => True := by
      intro b same
      let v := b frame + b (s + 1)
      have env := e.agree fun c hc => same c (by omega)
      have old {c : Nat} (hc : c < h) : fill b (h + 4) (fun _ => v) c = b c := fill_old (by omega)
      have new : fill b (h + 4) (fun _ => v) (h + 4) = v := fill_new b (h + 4) (fun _ => v) 0
      refine ⟨fill b (h + 4) fun _ => v, fun c hc => fill_old hc, ⟨fun _ m => (nomatch m),
        fun _ m => (nomatch m), fun _ m => (nomatch m), ?_⟩, ⟨fun _ m => (nomatch m),
        fun _ m => (nomatch m), fun _ m => (nomatch m), ?_⟩, trivial⟩ <;> intro g m <;>
        cases List.mem_singleton.1 m
      · unfold Gate.Holds
        simp only [new, old (show 1 < h by omega), old lf, old ls, env.one, v]
        grobner
      · simp only
        omega
    refine Extends.seq (h' := h + 5) (by omega) (by omega)
      (Extends.seq (h' := h + 4) (by omega) (by omega) (base_rows_extend e low (by omega) base)
        fun b same _ _ => sum b same) fun b₁ s₁ _ _ => ?_
    have e₁ := e.agree fun c hc => s₁ c (by omega)
    refine Extends.seq (h' := h + 29) (by omega) (by omega)
      (compress_rows_extend e₁ (h := h + 5) (by omega) fun i hi => ?_) fun b₂ s₂ _ q => ?_
    · unfold pairCell
      split <;> omega
    have := chain_rows_extend (frame := frame) (m := m) (f := f + 186) (s := h + 9) (h := h + 29)
      (e₁.agree fun c hc => s₂ c (by omega)) (by omega) (by omega) (by omega) (by omega)
      (by rw [show b₂ (h + 9 + 1) = _ from q.2]; exact Ef.ofBase_isBase _)
    rwa [show h + 29 + 29 * m = h + 29 * (m + 1) by omega] at this

private theorem public_rows_extend (e : Env a) {k : Constants} (low : Low k) {count : Fp}
    {words : Nat → Fp} (p : Pins a k count words) {digest h : Nat} (lh : 32 ≤ h)
    (ld : digest + 1 < h) (base : (a (digest + 1)).isBase)
    (eq : ∀ i < 9, words i = statementWords (state a digest) i) :
    Extends C F a (publicRows k digest h) h (h + 1) fun _ => True := by
  let v := a 9 + Ef.U * a 10 + Ef.U2 * a 11
  let b := fill a h fun _ => v
  have same : ∀ c < h, b c = a c := fun c hc => fill_old hc
  have env := e.agree fun c hc => same c (by omega)
  have pins := p.agree low fun c hc => same c (by omega)
  have new : b h = v := fill_new a h (fun _ => v) 0
  have w := p.words
  have first : a digest = v := by
    show _ = a (4 + 5) + Ef.U * a (4 + 6) + Ef.U2 * a (4 + 7)
    rw [w 5 (by decide), w 6 (by decide), w 7 (by decide), Ef.pack_eq, eq 5 (by decide),
      eq 6 (by decide), eq 7 (by decide)]
    rfl
  have last : a (4 + 8) = a (digest + 1) := by
    rw [w 8 (by decide), eq 8 (by decide)]
    exact (Ef.isBase_iff.1 base).symm
  have lanes := low.lanes
  have cell {i : Nat} (hi : i < 9) : b (4 + i) = Ef.ofBase (statementWords (state a digest) i) := by
    rw [pins.words i hi, eq i hi]
  refine ⟨b, same, ⟨fun _ m => (nomatch m), fun _ m => (nomatch m), ?_, ?_⟩,
    ⟨fun _ m => (nomatch m), fun _ m => (nomatch m), ?_, ?_⟩, trivial⟩
  · intro g m
    cases List.mem_singleton.1 m
    unfold Dot.Holds
    simp only [new, env.zero, env.u, env.u2, same 9 (by omega), same 10 (by omega),
      same 11 (by omega), v]
    grobner
  · simp only [publicRows, List.forall_mem_cons, equal_iff env]
    refine ⟨?_, ?_, (cell (i := 0) (by decide)).trans env.nested.symm,
      (cell (i := 1) (by decide)).trans (pins.lanes 0 (by decide)).symm,
      (cell (i := 2) (by decide)).trans (pins.lanes 1 (by decide)).symm,
      (cell (i := 3) (by decide)).trans (pins.lanes 2 (by decide)).symm,
      (cell (i := 4) (by decide)).trans (pins.lanes 3 (by decide)).symm,
      fun _ m => (nomatch m)⟩
    · rw [new, same digest (by omega), first]
    · rw [same 12 (by omega), same (digest + 1) ld]
      exact last
  · intro g m
    cases List.mem_singleton.1 m
    simp only
    omega
  · simp only [publicRows, List.forall_mem_cons, nested]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ m => (nomatch m)⟩ <;> omega

private theorem commit_rows_extend (e : Env a) {k : Constants} (low : Low k) {count : Fp}
    {words : Nat → Fp} (p : Pins a k count words) {m f h : Nat} (lf : 32 ≤ f)
    (lh : f + 186 * (m + 1) ≤ h) (leaves : ∀ b, (∀ c < h, b c = a c) →
      ∀ i < 2 * (m + 1), LeafSpec C b (portsAt (f + 93 * i)))
    (eq : ∀ b, (∀ c < h, b c = a c) → ∀ i < 9, words i =
      statementWords (run C count (0, 0) (pairsAt (leafAt C b) (m + 1) f)) i) :
    Extends C F a (commitRows k m f h) h (h + 29 * m + 26) fun _ => True := by
  have ⟨tag, cnt, _⟩ := low
  have frame : Extends C F a { dots := [⟨2, k.tag, 3, k.count, 0, 0, 0, h⟩] } h (h + 1)
      fun _ => True := by
    let v := Ef.U * a k.tag + Ef.U2 * a k.count
    let b := fill a h fun _ => v
    have same : ∀ c < h, b c = a c := fun c hc => fill_old hc
    have env := e.agree fun c hc => same c (by omega)
    have new : b h = v := fill_new a h (fun _ => v) 0
    refine ⟨b, same, ⟨fun _ m => (nomatch m), fun _ m => (nomatch m), ?_, fun _ m => (nomatch m)⟩,
      ⟨fun _ m => (nomatch m), fun _ m => (nomatch m), ?_, fun _ m => (nomatch m)⟩, trivial⟩ <;>
      intro g m <;> cases List.mem_singleton.1 m
    · unfold Dot.Holds
      simp only [new, env.zero, env.u, env.u2, same k.tag (by omega), same k.count (by omega), v]
      grobner
    · simp only
      omega
  refine Extends.seq (h' := h + 1) (by omega) (by omega) frame fun b₁ s₁ r₁ _ => ?_
  have e₁ := e.agree fun c hc => s₁ c (by omega)
  refine Extends.seq (h' := h + 25) (by omega) (by omega)
    (compress_rows_extend e₁ (h := h + 1) (by omega) fun i hi => ?_) fun b₂ s₂ r₂ q₂ => ?_
  · unfold pairCell
    split <;> omega
  have e₂ := e₁.agree fun c hc => s₂ c (by omega)
  refine Extends.seq (h' := h + 25 + 29 * m) (by omega) (by omega)
    (chain_rows_extend e₂ (by omega) (by omega) (by omega) (by omega)
      (by rw [show b₂ (h + 5 + 1) = _ from q₂.2]; exact Ef.ofBase_isBase _))
    fun b₃ s₃ r₃ q₃ => ?_
  have e₃ := e₂.agree fun c hc => s₃ c (by omega)
  have to₁ : ∀ c < h + 1, b₃ c = b₁ c := fun c hc => (s₃ c (by omega)).trans (s₂ c hc)
  have to₀ : ∀ c < h, b₃ c = a c := fun c hc => (to₁ c (by omega)).trans (s₁ c hc)
  have pins := p.agree low fun c hc => to₀ c (by omega)
  have dot : (⟨2, k.tag, 3, k.count, 0, 0, 0, h⟩ : Dot).Holds b₃ := by
    have := r₁.dots _ List.mem_cons_self
    unfold Dot.Holds at this ⊢
    simp only at this ⊢
    rwa [to₁ 2 (by omega), to₁ k.tag (by omega), to₁ 3 (by omega), to₁ k.count (by omega),
      to₁ 0 (by omega), to₁ h (by omega)]
  have below : (compressRows (pairCell 0 h f) (h + 1)).Below (h + 25) := by
    obtain ⟨_, _, _, below, _⟩ := compress_rows_extend (C := C) (F := F) e₁ (h := h + 1) (by omega)
      (input := pairCell 0 h f) fun i hi => by unfold pairCell; split <;> omega
    exact below
  have digest := digest_sound e₃ pins dot (r₂.agree below s₃) r₃ (leaves b₃ to₀)
  have := public_rows_extend (C := C) (F := F) e₃ low pins (digest := chainEnd m (h + 5) (h + 25))
    (h := h + 25 + 29 * m) (by omega) (chain_end_lt (by omega)) q₃ (by rw [digest]; exact eq b₃ to₀)
  rwa [show h + 25 + 29 * m + 1 = h + 29 * m + 26 by omega] at this

end

/-! ## The exported programs -/

/-- Constant cells of the batch of two. -/
private def two : Constants := ⟨21, 22, 23⟩
/-- Constant cells of the batch of four. Its count is the identifier `4`. -/
private def four : Constants := ⟨21, 19, 22⟩

/-- The exported rows are exactly the rows of the builder functions. -/
private theorem compiled_rows :
    Compiled.Leaf.program.rows = leavesRows 1 40 ∧
    Compiled.Commit2.program.rows = leavesRows 2 40 ++ commitRows two 0 40 226 ∧
    Compiled.Commit4.program.rows = leavesRows 4 40 ++ commitRows four 1 40 412 := by
  decide +kernel

private theorem compiled_ports :
    Compiled.Leaf.ports = [portsAt 40] ∧
    Compiled.Commit2.ports = [portsAt 40, portsAt 133] ∧
    Compiled.Commit4.ports = [portsAt 40, portsAt 133, portsAt 226, portsAt 319] := by
  decide +kernel

/-- The pinned cells that every program shares. -/
private def Program.Standard (p : Program) : Prop :=
  p.fixed = [(0, 0, 0, 0), (1, 1, 0, 0), (2, 0, 1, 0), (3, 0, 0, 1)] ∧
  p.publicCells = [4, 5, 6, 7, 8, 9, 10, 11, 12] ∧
  (∀ c ∈ p.constants, 16 ≤ c.1 ∧ c.1 < 32 ∧ (p.constants.lookup c.1).getD 0 = c.2) ∧
  ∀ c ∈ [(c28, 2 ^ 28), (c56, 2 ^ 56), (root, ROOT16.val), (nested, AGGREGATE_ID.val),
    (minus, P - 1)], c ∈ p.constants

private instance (p : Program) : Decidable p.Standard :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

private theorem compiled_standard : Compiled.Leaf.program.Standard ∧
    Compiled.Commit2.program.Standard ∧ Compiled.Commit4.program.Standard := by
  decide +kernel

section
variable {C : Compression} {F : Folding} {a : Assignment} {words : Nat → Fp}

private theorem Program.Pinned.env {p : Program} (h : p.Pinned words a) (s : p.Standard) :
    Env a where
  zero := h.fixed (0, 0, 0, 0) (by rw [s.1]; simp)
  one := h.fixed (1, 1, 0, 0) (by rw [s.1]; simp)
  u := h.fixed (2, 0, 1, 0) (by rw [s.1]; simp)
  u2 := h.fixed (3, 0, 0, 1) (by rw [s.1]; simp)
  c28 := h.constants _ (s.2.2.2 (c28, 2 ^ 28) (by simp))
  c56 := h.constants _ (s.2.2.2 (c56, 2 ^ 56) (by simp))
  root := (h.constants _ (s.2.2.2 (root, ROOT16.val) (by simp))).trans
    (congrArg Ef.ofBase (Fp.ofNat_val _))
  nested := (h.constants _ (s.2.2.2 (nested, AGGREGATE_ID.val) (by simp))).trans
    (congrArg Ef.ofBase (Fp.ofNat_val _))
  minus := (h.constants _ (s.2.2.2 (minus, P - 1) (by simp))).trans (by decide)

/-- The constant cells of a commitment to `count` leaves. -/
private def Program.Batch (p : Program) (k : Constants) (count : Nat) : Prop :=
  (k.tag, AGG_LEAF_V1.val) ∈ p.constants ∧ (k.count, count) ∈ p.constants ∧
    ∀ i < 4, (k.lanes + i, lane AGGREGATE_VKEY_V1 i) ∈ p.constants

private instance (p : Program) (k : Constants) (count : Nat) : Decidable (p.Batch k count) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private theorem compiled_batch : Compiled.Commit2.program.Batch two 2 ∧
    Compiled.Commit4.program.Batch four 4 := by
  decide +kernel

private theorem Program.Pinned.pins {p : Program} (h : p.Pinned words a) (s : p.Standard)
    {k : Constants} {count : Nat} (b : p.Batch k count) : Pins a k (Fp.ofNat count) words where
  tag := (h.constants _ b.1).trans (congrArg Ef.ofBase (Fp.ofNat_val _))
  count := h.constants _ b.2.1
  lanes i hi := h.constants _ (b.2.2 i hi)
  words i hi := by
    have := h.publicCells i hi
    rw [s.2.1] at this
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => exact this
    | n + 9, h => omega

/-- The pinned cells of a program, and zero elsewhere. -/
private def Program.start (p : Program) (words : Nat → Fp) : Assignment := fun c =>
  if c < 4 then [0, 1, Ef.U, Ef.U2].getD c 0 else if c < 13 then Ef.ofBase (words (c - 4))
  else Ef.ofBase (Fp.ofNat ((p.constants.lookup c).getD 0))

private theorem Program.Standard.pinned {p : Program} (s : p.Standard)
    (same : ∀ c < 32, a c = p.start words c) : p.Pinned words a where
  fixed c m := by
    rw [s.1] at m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl <;> exact same _ (by decide)
  publicCells i hi := by
    rw [s.2.1]
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => exact same _ (by decide)
    | n + 9, h => omega
  constants c m := by
    have ⟨low, high, value⟩ := s.2.2.1 c m
    rw [same _ high]
    unfold Program.start
    rw [ite_eq_right (by omega), ite_eq_right (by omega), value]

/-- `leaf` is sound: every assignment that satisfies its rows contains an
admitted statement of base elements and its exact packed leaf. -/
theorem leaf_compiled_sound (h : Compiled.Leaf.program.Satisfies C F words a) :
    ∀ p ∈ Compiled.Leaf.ports, LeafSpec C a p := by
  have e := h.pinned.env compiled_standard.1
  have rows := h.rows
  rw [compiled_rows.1] at rows
  rw [compiled_ports.1]
  exact fun p m => List.mem_singleton.1 m ▸ leaves_rows_sound e rows 0 (by decide)

/-- `leaf` is complete: it accepts every admitted statement. -/
theorem leaf_compiled_complete (C : Compression) (F : Folding) (words : Nat → Fp) {s : Statement}
    (ok : s.Admitted) : ∃ a, Compiled.Leaf.program.Satisfies C F words a ∧
      Compiled.Leaf.ports.map (·.statement a) = [s] := by
  have standard := compiled_standard.1
  have pinned := standard.pinned (words := words) fun c _ => rfl
  obtain ⟨a, same, hold, -, read⟩ := leaves_rows_extend (C := C) (F := F) (n := 1) (f := 40)
    (s := fun _ => s) (pinned.env standard) (by decide) fun _ _ => ok
  refine ⟨a, ⟨standard.pinned fun c hc => same c (by omega), ?_⟩, ?_⟩
  · rw [compiled_rows.1]
    exact hold
  · rw [compiled_ports.1]
    exact congrArg (fun s => [s]) (read 0 (by decide))

/-- The three output cells are the cells of `AggregateLeaf`. -/
theorem leaf_spec_cells {p : LeafPorts} (s : LeafSpec C a p) (port : p ∈ Compiled.Leaf.ports ∨
    p ∈ Compiled.Commit2.ports ∨ p ∈ Compiled.Commit4.ports) :
    (a (p.packed.getD 0 0), a (p.packed.getD 1 0), a (p.packed.getD 2 0)) =
      ((p.statement a).leaf C).cells := by
  have : ∃ f, p = portsAt f := by
    simp only [compiled_ports, List.mem_cons, List.not_mem_nil, or_false] at port
    rcases port with rfl | (rfl | rfl) | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  obtain ⟨f, rfl⟩ := this
  exact Prod.ext s.key (Prod.ext (spec_second s) (spec_third s))

/-- What a commitment program enforces: every child satisfies its leaf rows and
the nine public words are `(4, AGGREGATE_VKEY_V1, aggregate_public_hash)`. -/
structure CommitSpec (C : Compression) (a : Assignment) (words : Nat → Fp)
    (ports : List LeafPorts) : Prop where
  leaves : ∀ p ∈ ports, LeafSpec C a p
  words : ∃ d, aggregatePublicHash C (ports.map fun p => (p.statement a).leaf C) = some d ∧
    ∀ i < 9, words i = statementWords d i

/-- The commitment of `Aggregate` is sound. -/
theorem commit2_compiled_sound (h : Compiled.Commit2.program.Satisfies C F words a) :
    CommitSpec C a words Compiled.Commit2.ports := by
  have standard := compiled_standard.2.1
  have e := h.pinned.env standard
  have rows := h.rows
  rw [compiled_rows.2.1] at rows
  have ⟨children, commit⟩ := Rows.holds_append.1 rows
  have leaves := leaves_rows_sound e children
  have all : ∀ p ∈ Compiled.Commit2.ports, LeafSpec C a p := by
    simp only [compiled_ports, List.forall_mem_cons]
    exact ⟨leaves 0 (by decide), leaves 1 (by decide), fun _ m => nomatch m⟩
  refine ⟨all, _, public_hash_eq (p := (leafAt C a 40, leafAt C a 133)) (ps := []) ?_ ?_,
    commit_rows_sound e (h.pinned.pins standard compiled_batch.1) commit leaves⟩
  · rw [compiled_ports.2.1]
    rfl
  · intro l m
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 m
    exact (all p hp).admitted.2

/-- The commitment of `Aggregate4` is sound. -/
theorem commit4_compiled_sound (h : Compiled.Commit4.program.Satisfies C F words a) :
    CommitSpec C a words Compiled.Commit4.ports := by
  have standard := compiled_standard.2.2
  have e := h.pinned.env standard
  have rows := h.rows
  rw [compiled_rows.2.2] at rows
  have ⟨children, commit⟩ := Rows.holds_append.1 rows
  have leaves := leaves_rows_sound e children
  have all : ∀ p ∈ Compiled.Commit4.ports, LeafSpec C a p := by
    simp only [compiled_ports, List.forall_mem_cons]
    exact ⟨leaves 0 (by decide), leaves 1 (by decide), leaves 2 (by decide), leaves 3 (by decide),
      fun _ m => nomatch m⟩
  refine ⟨all, _, public_hash_eq (p := (leafAt C a 40, leafAt C a 133))
    (ps := [(leafAt C a 226, leafAt C a 319)]) ?_ ?_,
    commit_rows_sound e (h.pinned.pins standard compiled_batch.2) commit leaves⟩
  · rw [compiled_ports.2.2]
    rfl
  · intro l m
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 m
    exact (all p hp).admitted.2

/-- Leaves and commitment rows, from the pinned cells on. -/
private theorem commit_complete {p : Program} (standard : p.Standard) {k : Constants} (low : Low k)
    {m : Nat} (batch : p.Batch k (2 * (m + 1)))
    (rows : p.rows = leavesRows (2 * (m + 1)) 40 ++ commitRows k m 40 (40 + 93 * (2 * (m + 1))))
    {s : Nat → Statement} (ok : ∀ i < 2 * (m + 1), (s i).Admitted) {d : Digest}
    (hash : ∀ a, (∀ i < 2 * (m + 1), (portsAt (40 + 93 * i)).statement a = s i) →
      run C (Fp.ofNat (2 * (m + 1))) (0, 0) (pairsAt (leafAt C a) (m + 1) 40) = d) :
    ∃ a, p.Satisfies C F (statementWords d) a ∧
      ∀ i < 2 * (m + 1), (portsAt (40 + 93 * i)).statement a = s i := by
  have e := (standard.pinned (words := statementWords d) fun c _ => rfl).env standard
  obtain ⟨a₁, s₁, r₁, below, read⟩ := leaves_rows_extend (C := C) (F := F) (n := 2 * (m + 1))
    (f := 40) (s := s) e (by decide) ok
  have pinned := standard.pinned (words := statementWords d) fun c hc => s₁ c (by omega)
  have e₁ := pinned.env standard
  have keep {b : Assignment} (same : ∀ c < 40 + 93 * (2 * (m + 1)), b c = a₁ c) :
      ∀ i < 2 * (m + 1), (portsAt (40 + 93 * i)).statement b = s i := fun i hi => by
    rw [← read i hi]
    exact ports_statement fun hj => (congrArg Ef.c0 (same _ (by omega))).trans
      (statement_cell a₁ _ hj).symm
  obtain ⟨a₂, s₂, r₂, -, -⟩ := commit_rows_extend (C := C) (F := F) e₁ low
    (pinned.pins standard batch) (m := m) (f := 40) (h := 40 + 93 * (2 * (m + 1))) (by decide)
    (by omega)
    (fun b same => leaves_rows_sound (e₁.agree fun c hc => same c (by omega)) (r₁.agree below same))
    (fun b same i _ => by rw [hash b (keep same)])
  refine ⟨a₂, ⟨standard.pinned fun c hc => (s₂ c (by omega)).trans (s₁ c (by omega)), ?_⟩, keep s₂⟩
  rw [rows]
  exact Rows.holds_append.2 ⟨r₁.agree below s₂, r₂⟩

/-- The commitment of `Aggregate` is complete: any two admitted statements have
a commitment and the program accepts its public words. -/
theorem commit2_compiled_complete (C : Compression) (F : Folding) {s₀ s₁ : Statement}
    (h₀ : s₀.Admitted) (h₁ : s₁.Admitted) :
    ∃ d a, aggregatePublicHash C [s₀.leaf C, s₁.leaf C] = some d ∧
      Compiled.Commit2.program.Satisfies C F (statementWords d) a ∧
      Compiled.Commit2.ports.map (·.statement a) = [s₀, s₁] := by
  let s : Nat → Statement := fun | 0 => s₀ | _ => s₁
  obtain ⟨a, sat, read⟩ := commit_complete (C := C) (F := F) (m := 0) (s := s)
    compiled_standard.2.1 ⟨by decide, by decide, by decide⟩ compiled_batch.1 compiled_rows.2.1
    (fun i hi => match i, hi with
      | 0, _ => h₀
      | 1, _ => h₁) (d := run C (Fp.ofNat 2) (0, 0) [(s₀.leaf C, s₁.leaf C)])
    fun a read => by
      have r0 : (portsAt 40).statement a = s₀ := read 0 (by decide)
      have r1 : (portsAt 133).statement a = s₁ := read 1 (by decide)
      simp only [pairsAt, leafAt, r0, r1]
  refine ⟨_, a, public_hash_eq (p := (s₀.leaf C, s₁.leaf C)) (ps := []) rfl ?_, sat, ?_⟩
  · simp only [List.forall_mem_cons]
    exact ⟨h₀.2, h₁.2, fun _ m => nomatch m⟩
  · have r0 : (portsAt 40).statement a = s₀ := read 0 (by decide)
    have r1 : (portsAt 133).statement a = s₁ := read 1 (by decide)
    simp only [compiled_ports, List.map_cons, List.map_nil, r0, r1]

/-- The commitment of `Aggregate4` is complete. -/
theorem commit4_compiled_complete (C : Compression) (F : Folding) {s₀ s₁ s₂ s₃ : Statement}
    (h₀ : s₀.Admitted) (h₁ : s₁.Admitted) (h₂ : s₂.Admitted) (h₃ : s₃.Admitted) :
    ∃ d a, aggregatePublicHash C [s₀.leaf C, s₁.leaf C, s₂.leaf C, s₃.leaf C] = some d ∧
      Compiled.Commit4.program.Satisfies C F (statementWords d) a ∧
      Compiled.Commit4.ports.map (·.statement a) = [s₀, s₁, s₂, s₃] := by
  let s : Nat → Statement := fun | 0 => s₀ | 1 => s₁ | 2 => s₂ | _ => s₃
  obtain ⟨a, sat, read⟩ := commit_complete (C := C) (F := F) (m := 1) (s := s)
    compiled_standard.2.2 ⟨by decide, by decide, by decide⟩ compiled_batch.2 compiled_rows.2.2
    (fun i hi => match i, hi with
      | 0, _ => h₀
      | 1, _ => h₁
      | 2, _ => h₂
      | 3, _ => h₃)
    (d := run C (Fp.ofNat 4) (0, 0) [(s₀.leaf C, s₁.leaf C), (s₂.leaf C, s₃.leaf C)])
    fun a read => by
      have r0 : (portsAt 40).statement a = s₀ := read 0 (by decide)
      have r1 : (portsAt 133).statement a = s₁ := read 1 (by decide)
      have r2 : (portsAt 226).statement a = s₂ := read 2 (by decide)
      have r3 : (portsAt 319).statement a = s₃ := read 3 (by decide)
      simp only [pairsAt, leafAt, r0, r1, r2, r3]
  refine ⟨_, a, public_hash_eq (p := (s₀.leaf C, s₁.leaf C)) (ps := [(s₂.leaf C, s₃.leaf C)]) rfl
    ?_, sat, ?_⟩
  · simp only [List.forall_mem_cons]
    exact ⟨h₀.2, h₁.2, h₂.2, h₃.2, fun _ m => nomatch m⟩
  · have r0 : (portsAt 40).statement a = s₀ := read 0 (by decide)
    have r1 : (portsAt 133).statement a = s₁ := read 1 (by decide)
    have r2 : (portsAt 226).statement a = s₂ := read 2 (by decide)
    have r3 : (portsAt 319).statement a = s₃ := read 3 (by decide)
    simp only [compiled_ports, List.map_cons, List.map_nil, r0, r1, r2, r3]

/-! ## Consequences and checks of the model -/

/-- Satisfying assignments of the two programs with the same public words give a
collision of the compression function. -/
theorem compiled_domain_separation {b : Assignment}
    (h : Compiled.Commit2.program.Satisfies C F words a)
    (k : Compiled.Commit4.program.Satisfies C F words b) :
    ∃ w, extractBatchCollision C (Compiled.Commit2.ports.map fun p => (p.statement a).leaf C)
      (Compiled.Commit4.ports.map fun p => (p.statement b).leaf C) = some w ∧ IsCollision C w := by
  obtain ⟨d, hd, hw⟩ := (commit2_compiled_sound h).words
  obtain ⟨d', kd, kw⟩ := (commit4_compiled_sound k).words
  cases statement_words_injective fun i hi => (hw i hi).symm.trans (kw i hi)
  have ⟨collision, extract⟩ := batch_domain_separation hd kd
  exact ⟨_, extract, collision⟩

/-- Every fold of the programs is a compression: its coins and index are zero
and its generator is fixed. `FoldRow.Holds` is therefore never vacuous. -/
theorem compiled_folds_compress {p : Program}
    (member : p = Compiled.Leaf.program ∨ p = Compiled.Commit2.program ∨
      p = Compiled.Commit4.program)
    (h : p.Satisfies C F words a) : ∀ f ∈ p.folds, f.Compresses a := by
  have wired : ∀ q ∈ [Compiled.Leaf.program, Compiled.Commit2.program, Compiled.Commit4.program],
      ∀ f ∈ q.folds, (f.permutations = 2 ∧ f.index = 0 ∧ f.generator = root) ∧
        ∀ i < 4, (⟨0, 1, 0, f.coins + i⟩ : Gate) ∈ q.gates := by decide +kernel
  have standard : p.Standard := by
    rcases member with rfl | rfl | rfl
    · exact compiled_standard.1
    · exact compiled_standard.2.1
    · exact compiled_standard.2.2
  have e := h.pinned.env standard
  intro f m
  have ⟨⟨two, index, generator⟩, coins⟩ := wired p (by simpa using member) f m
  exact ⟨two, index ▸ e.zero, generator ▸ e.root, fun i hi =>
    ((equal_iff e).1 (h.rows.gates _ (coins i hi))).symm.trans e.zero⟩

/-- The fold row of the leaf program alone leaves two limbs of `key.at(1)` open:
for any leaf and any limbs `x` and `y` an assignment satisfies it. The other
rows of the program are not part of this statement. Those of `base_element`
exclude nonzero limbs, see `leaf_compiled_sound`. -/
theorem compression_leaves_limbs_free (C : Compression) (F : Folding) (leaf : Fin 8 → Ef)
    (x y : Fp) : ∃ a, (∀ f ∈ Compiled.Leaf.program.folds, f.Compresses a ∧ f.Holds C F a) ∧
      (∀ p ∈ Compiled.Leaf.ports, a (p.packed.getD 0 0) = (C leaf).1 ∧
        a (p.packed.getD 0 0 + 1) = ⟨(C leaf).2, x, y⟩) := by
  let cells : Fin 16 → Ef := fun i => if h : i.val < 8 then leaf ⟨i.val, h⟩ else 0
  let a : Assignment := fun c =>
    if c = 18 then Ef.ofBase ROOT16 else if c = 105 then (C leaf).1
    else if c = 106 then ⟨(C leaf).2, x, y⟩ else if c = 123 then (F cells).1
    else if c = 124 then (F cells).2
    else if h : 107 ≤ c ∧ c < 123 then cells ⟨c - 107, by omega⟩ else 0
  have cell (i : Nat) (hi : i < 16) : a (107 + i) = cells ⟨i, hi⟩ := by
    simp only [a, show ¬107 + i = 18 by omega, show ¬107 + i = 105 by omega,
      show ¬107 + i = 106 by omega, show ¬107 + i = 123 by omega, show ¬107 + i = 124 by omega,
      show 107 ≤ 107 + i ∧ 107 + i < 123 by omega, ite_false, and_self, dite_true,
      Nat.add_sub_cancel_left]
  have all : (fun i : Fin 16 => a (107 + i)) = cells := funext fun i => cell i i.isLt
  have head : (fun i : Fin 8 => a (107 + i)) = leaf := funext fun i =>
    (cell i (by omega)).trans (dite_eq_left i.isLt)
  refine ⟨a, fun f m => ?_, fun p m => ?_⟩
  · have : f = ⟨107, 105, 101, 123, 0, 18, 2⟩ := List.mem_singleton.1 m
    subst this
    refine ⟨⟨rfl, rfl, rfl, fun i hi => ?_⟩, fun _ => ?_⟩
    · match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    · simp only [all, head]
      exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  · rw [compiled_ports.1] at m
    cases List.mem_singleton.1 m
    exact ⟨rfl, rfl⟩

end

end Rvm
