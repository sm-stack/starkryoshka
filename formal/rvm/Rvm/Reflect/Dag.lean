import Rvm.Reflect.Arithmetic

/-! Circuits without a machine.

The checks of `Rvm.Reflect` find an expression among the rows of a `FullProgram`, and their
theorems are about every assignment that satisfies these rows. A `DagCircuit` has only dots,
seventh powers, gates and constants. Every row computes the next free cell from earlier cells, so
for any values of the inputs there is an assignment that satisfies all rows
(`DagCircuit.realizes`). What the checks prove about such a circuit then holds for all inputs.

The circuits are certificates of the exporter. `orderedCheck` is all that the kernel has to check
about one. This module is constructive. -/
namespace Rvm.Reflect

/-- One numeral from numerals with 24 cells each. -/
def packCells : List Nat → Nat
  | [] => 0
  | w :: ws => Nat.add w (Nat.shiftLeft (packCells ws) 384)

/-- One item of evidence: its kind in the lowest two bits, and above them one more than its index. -/
private def unpackItem (code : Nat) : Evidence :=
  force (Nat.sub (Nat.div code 4) 1) fun k =>
    match Nat.mod code 4 with
    | 0 => .constant k
    | 1 => .gate k
    | 2 => .dot k
    | _ => .sbox k

/-- At most `n` items with 16 bits each, from the lowest one up, and then the others. -/
private def unpackWord : Nat → Nat → List Evidence → List Evidence
  | 0, _, rest => rest
  | n + 1, w, rest => bif Nat.beq w 0 then rest else
    unpackItem (Nat.mod w 65536) :: force (Nat.shiftRight w 16) fun w => unpackWord n w rest

/-- Evidence from numerals with 24 items each. Lean reads a numeral much faster than 24 terms. -/
def unpackEvidence : List Nat → List Evidence
  | [] => []
  | w :: ws => unpackWord 24 w (unpackEvidence ws)

/-- The rows for one list of operations. -/
structure DagCircuit where
  /-- The number of rows of each kind. -/
  dots : Nat
  sboxes : Nat
  gates : Nat
  constants : Nat
  /-- The rows, packed as in a program. -/
  chunks : Table Packed
  /-- The cell of each operation, with 16 bits. The kernel reads an entry of a numeral much faster
  than one of a table. -/
  outputs : Nat
  /-- The rows that the operations use, in the order of the first use. Later uses may follow. -/
  evidence : List Evidence

/-- The cell of input zero. All cells from here on are inputs. -/
def INPUT_CELLS : Nat := 16384

/-- The assignment with one cell changed. -/
def update (a : Assignment) (cell : Nat) (x : Ef) : Assignment := fun i => if i = cell then x else a i

section
variable (p : FullProgram) (l : Layout)

/-- Compute the rows in the order of the evidence. The numbers count the rows of each kind that
have a value already. -/
private def fill : List Evidence → Nat → Nat → Nat → Assignment → Assignment
  | [], _, _, _, a => a
  | .gate k :: ev, g, d, s, a =>
    if k < g then fill ev g d s a else
      let r := gateAt p l g
      fill ev (g + 1) d s (update a r.out (a r.a * a r.b + a r.d))
  | .dot k :: ev, g, d, s, a =>
    if k < d then fill ev g d s a else
      let r := dotAt p l d
      fill ev g (d + 1) s
        (update a r.out (a r.a₀ * a r.b₀ + a r.a₁ * a r.b₁ + a r.a₂ * a r.b₂ + a r.d))
  | .sbox k :: ev, g, d, s, a =>
    if k < s then fill ev g d s a else
      let r := sboxAt p l s
      fill ev g d (s + 1) (update a r.out ((a r.x + a r.y) ^ 7))
  | .constant _ :: ev, g, d, s, a | .digit _ :: ev, g, d, s, a => fill ev g d s a

/-- The cell has a value before the cell `top` gets one. -/
private def known (top cell : Nat) : Bool := Nat.blt cell top || Nat.ble INPUT_CELLS cell

/-- Rows that no evidence names are empty. -/
private def restCheck (g d s : Nat) : Bool :=
  allBelow (fun i => let r := gateAt p l (g + i)
    Nat.beq r.a 0 && Nat.beq r.b 0 && Nat.beq r.d 0 && Nat.beq r.out 0) (4 * l.gates - g) &&
  (allBelow (fun i => let r := dotAt p l (d + i)
    Nat.beq r.a₀ 0 && Nat.beq r.b₀ 0 && Nat.beq r.a₁ 0 && Nat.beq r.b₁ 0 && Nat.beq r.a₂ 0 &&
      Nat.beq r.b₂ 0 && Nat.beq r.d 0 && Nat.beq r.out 0) (2 * l.dots - d) &&
  allBelow (fun i => let r := sboxAt p l (s + i)
    Nat.beq r.x 0 && Nat.beq r.y 0 && Nat.beq r.out 0) (4 * l.sboxes - s))

/-- Every new row is the next one of its kind and has the next cell as its output. Its wires have
values already. -/
private def orderedFrom : List Evidence → Nat → Nat → Nat → Nat → Bool
  | [], g, d, s, top => Nat.ble top INPUT_CELLS && restCheck p l g d s
  | .gate k :: ev, g, d, s, top =>
    bif Nat.blt k g then orderedFrom ev g d s top else
      let r := gateAt p l g
      (Nat.beq r.out top && (known top r.a && (known top r.b && known top r.d))) &&
        force (g + 1) fun g => force (top + 1) (orderedFrom ev g d s)
  | .dot k :: ev, g, d, s, top =>
    bif Nat.blt k d then orderedFrom ev g d s top else
      let r := dotAt p l d
      (Nat.beq r.out top && (known top r.a₀ && (known top r.b₀ && (known top r.a₁ &&
        (known top r.b₁ && (known top r.a₂ && (known top r.b₂ && known top r.d))))))) &&
        force (d + 1) fun d => force (top + 1) (orderedFrom ev g d s)
  | .sbox k :: ev, g, d, s, top =>
    bif Nat.blt k s then orderedFrom ev g d s top else
      let r := sboxAt p l s
      (Nat.beq r.out top && (known top r.x && known top r.y)) &&
        force (s + 1) fun s => force (top + 1) (orderedFrom ev g d s)
  | .constant _ :: ev, g, d, s, top => orderedFrom ev g d s top
  | .digit _ :: _, _, _, _, _ => false

end

section
variable {p : FullProgram} {l : Layout}

private theorem blt_iff {m n : Nat} : Nat.blt m n = true ↔ m < n :=
  ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

private theorem beq_iff {m n : Nat} : Nat.beq m n = true ↔ m = n :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl m⟩

private theorem known_iff {top cell : Nat} : known top cell = true ↔ cell < top ∨ INPUT_CELLS ≤ cell := by
  rw [known, Bool.or_eq_true, blt_iff, Nat.ble_eq]

/-- What `fill` leaves: it changes no cell that has a value, and all rows from the given ones on
hold. -/
private structure Filled (p : FullProgram) (l : Layout) (g d s top : Nat) (a b : Assignment) :
    Prop where
  fits : top ≤ INPUT_CELLS
  same : ∀ i, i < top ∨ INPUT_CELLS ≤ i → b i = a i
  gates : ∀ k, g ≤ k → k < 4 * l.gates → (gateAt p l k).Holds b
  dots : ∀ k, d ≤ k → k < 2 * l.dots → (dotAt p l k).Holds b
  sboxes : ∀ k, s ≤ k → k < 4 * l.sboxes → (sboxAt p l k).Holds b

/-- The cell `top` gets a value, and then the rest follows. -/
private theorem Filled.step {g d s g' d' s' top : Nat} {a b : Assignment} {x : Ef}
    (h : Filled p l g' d' s' (top + 1) (update a top x) b)
    (gates : g' ≠ g → g' = g + 1 ∧ (gateAt p l g).Holds b)
    (dots : d' ≠ d → d' = d + 1 ∧ (dotAt p l d).Holds b)
    (sboxes : s' ≠ s → s' = s + 1 ∧ (sboxAt p l s).Holds b) : Filled p l g d s top a b where
  fits := Nat.le_of_succ_le h.fits
  same i hi := by
    have := h.fits
    rw [h.same i (by omega), update, ite_eq_right (by omega)]
  gates k low high := by
    by_cases e : g' = g
    · exact h.gates k (e ▸ low) high
    · have ⟨next, holds⟩ := gates e
      by_cases first : k = g
      · exact first ▸ holds
      · exact h.gates k (by omega) high
  dots k low high := by
    by_cases e : d' = d
    · exact h.dots k (e ▸ low) high
    · have ⟨next, holds⟩ := dots e
      by_cases first : k = d
      · exact first ▸ holds
      · exact h.dots k (by omega) high
  sboxes k low high := by
    by_cases e : s' = s
    · exact h.sboxes k (e ▸ low) high
    · have ⟨next, holds⟩ := sboxes e
      by_cases first : k = s
      · exact first ▸ holds
      · exact h.sboxes k (by omega) high

/-- The values of a new output and of the wires of its row. -/
private theorem Filled.values {g d s top : Nat} {a b : Assignment} {x : Ef}
    (h : Filled p l g d s (top + 1) (update a top x) b) :
    b top = x ∧ ∀ i, known top i = true → b i = a i := by
  have := h.fits
  refine ⟨by rw [h.same top (by omega), update, ite_eq_left rfl], fun i hi => ?_⟩
  have := known_iff.1 hi
  rw [h.same i (by omega), update, ite_eq_right (by omega)]

private theorem rest_check {g d s top : Nat} {a : Assignment} (zero : a 0 = 0)
    (le : top ≤ INPUT_CELLS) (h : restCheck p l g d s = true) : Filled p l g d s top a a := by
  simp only [restCheck, Bool.and_eq_true] at h
  obtain ⟨gates, dots, sboxes⟩ := h
  refine ⟨le, fun _ _ => rfl, fun k low high => ?_, fun k low high => ?_, fun k low high => ?_⟩
  · have := allBelow_sound gates (k - g) (by omega)
    rw [show g + (k - g) = k by omega] at this
    simp only [Bool.and_eq_true, beq_iff] at this
    obtain ⟨⟨⟨e₀, e₁⟩, e₂⟩, e₃⟩ := this
    unfold Gate.Holds
    rw [e₀, e₁, e₂, e₃, zero]
    decide
  · have := allBelow_sound dots (k - d) (by omega)
    rw [show d + (k - d) = k by omega] at this
    simp only [Bool.and_eq_true, beq_iff] at this
    obtain ⟨⟨⟨⟨⟨⟨⟨e₀, e₁⟩, e₂⟩, e₃⟩, e₄⟩, e₅⟩, e₆⟩, e₇⟩ := this
    unfold Dot.Holds
    rw [e₀, e₁, e₂, e₃, e₄, e₅, e₆, e₇, zero]
    decide
  · have := allBelow_sound sboxes (k - s) (by omega)
    rw [show s + (k - s) = k by omega] at this
    simp only [Bool.and_eq_true, beq_iff] at this
    obtain ⟨⟨e₀, e₁⟩, e₂⟩ := this
    unfold Sbox.Holds
    rw [e₀, e₁, e₂, zero]
    decide

private theorem fill_sound : ∀ {ev : List Evidence} {g d s top : Nat} {a : Assignment},
    a 0 = 0 → 0 < top → orderedFrom p l ev g d s top = true →
      Filled p l g d s top a (fill p l ev g d s a)
  | [], g, d, s, top, a, zero, _, h => by
    rw [orderedFrom, Bool.and_eq_true] at h
    exact rest_check zero (Nat.le_of_ble_eq_true h.1) h.2
  | .constant _ :: ev, g, d, s, top, a, zero, pos, h => fill_sound (ev := ev) zero pos h
  | .digit _ :: ev, g, d, s, top, a, zero, pos, h => by cases h
  | .gate k :: ev, g, d, s, top, a, zero, pos, h => by
    rw [orderedFrom] at h
    rw [fill]
    by_cases old : k < g
    · rw [blt_iff.2 old] at h
      rw [ite_eq_left old]
      exact fill_sound zero pos h
    · rw [Bool.eq_false_iff.2 fun c => old (blt_iff.1 c)] at h
      rw [ite_eq_right old]
      simp only [Bool.cond_false, force_eq, Bool.and_eq_true] at h
      obtain ⟨⟨out, ka, kb, kd⟩, h⟩ := h
      dsimp only
      rw [beq_iff.1 out]
      generalize e : a (gateAt p l g).a * _ + _ = x
      have rest := fill_sound (a := update a top x) ((ite_eq_right (Nat.ne_of_lt pos)).trans zero)
        (Nat.succ_pos _) h
      have ⟨value, wires⟩ := rest.values
      refine rest.step (fun _ => ⟨rfl, ?_⟩) (fun c => absurd rfl c) (fun c => absurd rfl c)
      unfold Gate.Holds
      rw [beq_iff.1 out, value, wires _ ka, wires _ kb, wires _ kd, e]
  | .dot k :: ev, g, d, s, top, a, zero, pos, h => by
    rw [orderedFrom] at h
    rw [fill]
    by_cases old : k < d
    · rw [blt_iff.2 old] at h
      rw [ite_eq_left old]
      exact fill_sound zero pos h
    · rw [Bool.eq_false_iff.2 fun c => old (blt_iff.1 c)] at h
      rw [ite_eq_right old]
      simp only [Bool.cond_false, force_eq, Bool.and_eq_true] at h
      obtain ⟨⟨out, k₀, k₁, k₂, k₃, k₄, k₅, k₆⟩, h⟩ := h
      dsimp only
      rw [beq_iff.1 out]
      generalize e : a (dotAt p l d).a₀ * _ + _ + _ + _ = x
      have rest := fill_sound (a := update a top x) ((ite_eq_right (Nat.ne_of_lt pos)).trans zero)
        (Nat.succ_pos _) h
      have ⟨value, wires⟩ := rest.values
      refine rest.step (fun c => absurd rfl c) (fun _ => ⟨rfl, ?_⟩) (fun c => absurd rfl c)
      unfold Dot.Holds
      rw [beq_iff.1 out, value, wires _ k₀, wires _ k₁, wires _ k₂, wires _ k₃, wires _ k₄,
        wires _ k₅, wires _ k₆, e]
  | .sbox k :: ev, g, d, s, top, a, zero, pos, h => by
    rw [orderedFrom] at h
    rw [fill]
    by_cases old : k < s
    · rw [blt_iff.2 old] at h
      rw [ite_eq_left old]
      exact fill_sound zero pos h
    · rw [Bool.eq_false_iff.2 fun c => old (blt_iff.1 c)] at h
      rw [ite_eq_right old]
      simp only [Bool.cond_false, force_eq, Bool.and_eq_true] at h
      obtain ⟨⟨out, kx, ky⟩, h⟩ := h
      dsimp only
      rw [beq_iff.1 out]
      generalize e : (a (sboxAt p l s).x + _) ^ 7 = x
      have rest := fill_sound (a := update a top x) ((ite_eq_right (Nat.ne_of_lt pos)).trans zero)
        (Nat.succ_pos _) h
      have ⟨value, wires⟩ := rest.values
      refine rest.step (fun c => absurd rfl c) (fun c => absurd rfl c) (fun _ => ⟨rfl, ?_⟩)
      unfold Sbox.Holds
      rw [beq_iff.1 out, value, wires _ kx, wires _ ky, e]

private theorem gate_row {w : Packed} {g : Gate} (h : g ∈ decodeGateRow w.chunk) :
    ∃ k < 4, g = gateLane w k := by
  have all : decodeGateRow w.chunk = [gateLane w 0, gateLane w 1, gateLane w 2, gateLane w 3] := by
    simp only [gateLane, force_eq]
    rfl
  rw [all] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · exact ⟨0, by decide, h⟩
  · exact ⟨1, by decide, h⟩
  · exact ⟨2, by decide, h⟩
  · exact ⟨3, by decide, h⟩

private theorem dot_row {w : Packed} {d : Dot} (h : d ∈ decodeDotRow w.chunk) :
    ∃ k < 2, d = dotLane w k := by
  have all : decodeDotRow w.chunk = [dotLane w 0, dotLane w 1] := by
    simp only [dotLane, force_eq]
    rfl
  rw [all] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · exact ⟨0, by decide, h⟩
  · exact ⟨1, by decide, h⟩

private theorem sbox_row {w : Packed} {s : Sbox} (h : s ∈ decodeSboxRow w.chunk) :
    ∃ k < 4, s = sboxLane w k := by
  have all : decodeSboxRow w.chunk = [sboxLane w 0, sboxLane w 1, sboxLane w 2, sboxLane w 3] := rfl
  rw [all] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · exact ⟨0, by decide, h⟩
  · exact ⟨1, by decide, h⟩
  · exact ⟨2, by decide, h⟩
  · exact ⟨3, by decide, h⟩

end

namespace DagCircuit
variable (c : DagCircuit)

/-- The rows as a program, and where they are in it. -/
def program : FullProgram := ⟨[], [], [], c.chunks⟩
def layout : Layout := ⟨0, 0, 0, 0, 0, 0, 0, 0, c.dots, c.sboxes, c.gates, c.constants, 0⟩

/-- The first cell that a row computes. The constants are before it. -/
private def start : Nat := 16 + 16 * c.constants

/-- The cells before the constants. The public words are zero. -/
private def reserved : Nat → Ef
  | 1 => 1
  | 2 => Ef.U
  | 3 => Ef.U2
  | _ => 0

/-- The cells that no row computes. -/
private def given (x : Nat → Ef) (cell : Nat) : Ef :=
  if cell < 16 then reserved cell
  else if cell < c.start then Ef.ofBase (Fp.ofNat (c.program.constant c.layout (cell - 16)))
  else if INPUT_CELLS ≤ cell then x (cell - INPUT_CELLS) else 0

/-- Every row computes the next cell from cells that have values already. -/
def orderedCheck : Bool := force c.start (orderedFrom c.program c.layout c.evidence 0 0 0)

/-- Any values of the inputs extend to an assignment that satisfies all rows. -/
theorem realizes {c : DagCircuit} (h : c.orderedCheck = true) (x : Nat → Ef) :
    ∃ a, c.program.Realizes c.layout (fun _ => 0) a ∧ ∀ i, a (INPUT_CELLS + i) = x i := by
  rw [orderedCheck, force_eq] at h
  have filled := fill_sound (a := c.given x) rfl (Nat.lt_of_lt_of_le (by decide : 0 < 16)
    (Nat.le_add_right 16 _)) h
  have top := filled.fits
  have small (i : Nat) (hi : i < 16) := filled.same i (.inl (Nat.lt_of_lt_of_le hi
    (Nat.le_add_right 16 _)))
  refine ⟨fill c.program c.layout c.evidence 0 0 0 (c.given x), ⟨?_, fun i hi => ?_,
    fun i hi => ?_, fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => absurd hi (Nat.not_lt_zero i),
    fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi d hd => ?_,
    fun i hi s hs => ?_, fun i hi g hg => ?_⟩, fun i => ?_⟩
  · intro cell m
    simp only [ProductionSlice.FIXED_CELLS, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl <;> exact small _ (by decide)
  · rw [small _ (by unfold Bus.PUBLIC_CELL; omega), given, ite_eq_left (by unfold Bus.PUBLIC_CELL; omega)]
    rw [Bus.PUBLIC_CELL, Nat.add_comm]
    rfl
  · have hi : i < 16 * c.constants := hi
    have lt : 16 + i < c.start := Nat.add_lt_add_left hi 16
    show fill _ _ _ _ _ _ _ (16 + i) = _
    rw [filled.same _ (.inl lt), given, ite_eq_right (by omega), ite_eq_left lt, Nat.add_sub_cancel_left]
  · obtain ⟨k, hk, rfl⟩ := dot_row hd
    have hi : i < c.dots := hi
    have := filled.dots (2 * i + k) (Nat.zero_le _) (show _ < 2 * c.dots by omega)
    rwa [dotAt, show (2 * i + k) / 2 = i by omega, show (2 * i + k) % 2 = k by omega] at this
  · obtain ⟨k, hk, rfl⟩ := sbox_row hs
    have hi : i < c.sboxes := hi
    have := filled.sboxes (4 * i + k) (Nat.zero_le _) (show _ < 4 * c.sboxes by omega)
    rwa [sboxAt, show (4 * i + k) / 4 = i by omega, show (4 * i + k) % 4 = k by omega] at this
  · obtain ⟨k, hk, rfl⟩ := gate_row hg
    have hi : i < c.gates := hi
    have := filled.gates (4 * i + k) (Nat.zero_le _) (show _ < 4 * c.gates by omega)
    rwa [gateAt, show (4 * i + k) / 4 = i by omega, show (4 * i + k) % 4 = k by omega] at this
  · have le : INPUT_CELLS ≤ INPUT_CELLS + i := Nat.le_add_right _ _
    have big : 16 < INPUT_CELLS := by decide
    have : c.start ≤ INPUT_CELLS := top
    rw [filled.same _ (.inr le), given, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left le, Nat.add_sub_cancel_left]

end DagCircuit

end Rvm.Reflect
