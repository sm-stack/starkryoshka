import GkrKeccak.Blueprint

namespace GkrKeccak.Layout

structure Layout where
  slot : Nat
  lane : Nat
  src : Nat
  dst : Nat
  kind : Nat

def layout (log : Nat) : Layout :=
  let (slot, lane) := if log > 12 then (22, 38) else (20, 32)
  ⟨slot, lane, lane+7, lane+13, lane+19⟩

def slotBits (l : Layout) := l.lane - l.slot

/-- Rust discriminants in order: Word, Zero, Last, Shift, Public, Extract,
Single, Byte, Literal, Output, Pair, Swapped. -/
abbrev Kind := Fin 12

def flags (factored : Bool) (i : Kind) : W :=
  if factored then (1 <<< (i.val / 4)) ||| (1 <<< (3 + i.val % 4))
  else 1 <<< i.val

private theorem flags_ok : ∀ b : Bool, ∀ i : Kind,
    flags b i ≠ 0 ∧ flags b i < (if b then 128 else 4096) := by decide

private theorem flags_inj : ∀ b : Bool, ∀ i j : Kind,
    flags b i = flags b j → i = j := by decide

structure Fields where
  k : W
  slot : W
  lane : W
  src : W
  dst : W
  kind : Kind

def Valid (l : Layout) (t : Fields) :=
  t.k < (1 <<< l.slot) ∧ t.slot < (1 <<< slotBits l) ∧ t.lane < 128 ∧
  t.src < 64 ∧ t.dst < 64

def entry (l : Layout) (t : Fields) : W :=
  t.k ||| (t.slot <<< l.slot) ||| (t.lane <<< l.lane) ||| (t.src <<< l.src) |||
    (t.dst <<< l.dst) ||| (flags (decide (l.slot = 22)) t.kind <<< l.kind)

-- Each field is disjoint from the union of all higher fields.
def Disjoint (a b c d e f : W) : Prop :=
  a &&& (b ||| c ||| d ||| e ||| f) = 0 ∧ b &&& (c ||| d ||| e ||| f) = 0 ∧
  c &&& (d ||| e ||| f) = 0 ∧ d &&& (e ||| f) = 0 ∧ e &&& f = 0

def readField (v : W) (start width : Nat) := (v >>> start) &&& ((1 <<< width) - 1)

def Decodes (l : Layout) (t : Fields) (v : W) : Prop :=
  readField v 0 l.slot = t.k ∧ readField v l.slot (slotBits l) = t.slot ∧
  readField v l.lane 7 = t.lane ∧ readField v l.src 6 = t.src ∧
  readField v l.dst 6 = t.dst ∧ v >>> l.kind = flags (decide (l.slot = 22)) t.kind

theorem entry_no_overflow_and_disjoint (log : Nat) (_lo : 6 ≤ log) (_hi : log ≤ 16)
    (t : Fields) (h : Valid (layout log) t) :
    let l := layout log
    Disjoint t.k (t.slot <<< l.slot) (t.lane <<< l.lane) (t.src <<< l.src)
      (t.dst <<< l.dst) (flags (decide (l.slot = 22)) t.kind <<< l.kind) ∧
    Decodes l t (entry l t) := by
  have hf := (flags_ok (decide ((layout log).slot = 22)) t.kind).2
  by_cases large : log > 12 <;>
    simp [layout, large, Disjoint, Decodes, readField, entry, Valid, slotBits] at h hf ⊢ <;>
    bv_decide

theorem top_bit_reached (log : Nat) (lo : 13 ≤ log) (_hi : log ≤ 16) :
    let t : Fields := ⟨4194303,65535,127,63,63,11⟩
    Valid (layout log) t ∧ (entry (layout log) t).getLsbD 63 = true := by
  simp only [Valid, layout, ite_eq_left (show log > 12 by omega)]
  decide

theorem entry_nonzero (log : Nat) (lo : 6 ≤ log) (hi : log ≤ 16)
    (t : Fields) (h : Valid (layout log) t) : entry (layout log) t ≠ 0 := by
  intro eq
  have ⟨_,_,_,_,_,hf⟩ := (entry_no_overflow_and_disjoint log lo hi t h).2
  simp [eq] at hf
  exact (flags_ok _ _).1 hf.symm

theorem entry_injective (log : Nat) (lo : 6 ≤ log) (hi : log ≤ 16)
    (a b : Fields) (ha : Valid (layout log) a) (hb : Valid (layout log) b)
    (eq : entry (layout log) a = entry (layout log) b) : a = b := by
  have da := (entry_no_overflow_and_disjoint log lo hi a ha).2
  rw [eq] at da
  obtain ⟨u,v,w,x,y,z⟩ := da
  obtain ⟨u',v',w',x',y',z'⟩ := (entry_no_overflow_and_disjoint log lo hi b hb).2
  have kind := flags_inj _ _ _ (z.symm.trans z')
  cases a; cases b
  simp_all only

def ranges (l : Layout) : List (Nat × Nat) :=
  let mid := l.slot + (slotBits l + 1) / 2
  let out := l.kind + slotBits l
  [(0,7),(7,14),(14,l.slot),(l.slot,mid),(mid,l.lane),(l.lane,l.src),
   (l.src,l.src+3),(l.src+3,l.dst),(l.dst,l.dst+3),(l.dst+3,l.kind),
   (l.kind,l.kind+mid-l.slot),(l.kind+mid-l.slot,out),(out,out+5)]

def width (l : Layout) := (ranges l).foldl (fun m r => max m (r.2-r.1)) 0
-- Address multiplies by the equality weight. Incidence multiplies three slot,
-- three exponent, four projection groups, and one or two selector factors.
def degrees (l : Layout) := (width l + 1, 3 + 3 + 4 + if l.slot = 22 then 2 else 1)

theorem ranges_width_bound (log : Nat) (_lo : 6 ≤ log) (_hi : log ≤ 16) :
    let l := layout log
    (∀ r ∈ ranges l, r.1 < r.2 ∧ r.2 - r.1 ≤ (if log > 12 then 8 else 7)) ∧
    degrees l = (if log > 12 then (9,12) else (8,11)) := by
  by_cases h : log > 12 <;> simp [layout, h, ranges, slotBits] <;> decide

theorem extra_output_address_in_bounds (log j : Nat) (_lo : 6 ≤ log) (hi : log ≤ 16)
    (hj : j < 21 * 2^log) :
    ((j / 21) ||| ((4 + j % 21) <<< slotBits (layout log))) < 2^(layout log).slot := by
  have cap := Nat.pow_le_pow_right (by decide : 0 < 2) hi
  apply Nat.or_lt_two_pow
  · by_cases h : log > 12 <;> simp [layout,h] <;> omega
  · rw [Nat.shiftLeft_eq]
    by_cases h : log > 12 <;> simp [layout,h,slotBits] <;> omega

end GkrKeccak.Layout
