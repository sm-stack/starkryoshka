import GkrKeccak.Compiled.Add64
import GkrKeccak.Compiled.Word96
import GkrKeccak.Compiled.Select
import GkrKeccak.Compiled.FrontierStep
import GkrKeccak.Compiled.Misc

namespace GkrKeccak
open Compiled

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

private def carry (a b : W) := (a + b) ^^^ a ^^^ b

private theorem adder_sound {a b o ci co : W} (h : Adder a b o ci co) :
    a ≤ a+b ∧ o = a+b ∧ ci = carry a b ∧ co = carry a b >>> 1 := by
  unfold Adder at h
  unfold carry
  bv_decide

private theorem adder_complete (a b : W) (h : a ≤ a+b) :
    Adder a b (a+b) (carry a b) (carry a b >>> 1) := by
  unfold Adder carry
  bv_decide

private theorem fits (a b : W) : a ≤ a+b ↔ a.toNat + b.toNat < 2^64 := by
  rw [BitVec.le_def, BitVec.toNat_add]
  have ha := a.isLt
  have hb := b.isLt
  omega

theorem checked_add64_sound (t p : Table) (h : Satisfies t p Add64.constraints) :
    (t Add64.a).toNat + (t Add64.b).toNat < 2^64 ∧ t Add64.out = t Add64.a + t Add64.b := by
  have e : Adder (t 0) (t 1) (t 2) (t 3) (t 4) := h (.add64 0) (by simp [Add64.constraints])
  exact ⟨(fits ..).mp (adder_sound e).1, (adder_sound e).2.1⟩

private def row (a b : W) : Table
  | 0 => a
  | 1 => b
  | 2 => a+b
  | 3 => carry a b
  | _ => carry a b >>> 1

theorem checked_add64_complete (a b : W) (p : Table) (h : a.toNat + b.toNat < 2^64) :
    ∃ t : Table, Satisfies t p Add64.constraints ∧ t Add64.a = a ∧ t Add64.b = b ∧
      t Add64.out = a+b := by
  refine ⟨row a b, ?_, rfl, rfl, rfl⟩
  simp only [Satisfies, Add64.constraints, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true, Holds]
  exact adder_complete a b ((fits ..).mpr h)

theorem assert_le64_iff (a b : W) (p : Table) :
    (∃ t : Table, Satisfies t p Le64.constraints ∧ t Le64.a = a ∧ t Le64.b = b) ↔
      a.toNat ≤ b.toNat := by
  rw [← BitVec.le_def]
  constructor
  · rintro ⟨t,h,rfl,rfl⟩
    simp [Satisfies, Le64.constraints, Holds] at h
    obtain ⟨le, eq, _⟩ := adder_sound h.1
    unfold Le64.a Le64.b
    exact h.2 ▸ (eq ▸ le : t 0 ≤ t 2)
  · intro h
    refine ⟨fun i => if i = 5 then b else row a (b-a) i, ?_, rfl, rfl⟩
    simp [Satisfies, Le64.constraints, Holds]
    have e : a + (b-a) = b := by bv_decide
    exact ⟨adder_complete a (b-a) (by rw [e]; exact h), e⟩

theorem word96_canonical (t p : Table) (h : Satisfies t p Canonical.constraints) :
    (t Canonical.hi).toNat < 2^32 := by
  simp [Satisfies, Canonical.constraints, Holds, pack] at h
  change (t 1).toNat < (4294967296 : W).toNat
  rw [← BitVec.lt_def]
  bv_decide

-- Concatenation into 128 bits keeps all high bits visible, including any overflow.
def value (lo hi : W) : BitVec 128 := hi ++ lo
def canonical (hi : W) : Prop := hi < 4294967296

private theorem sum_of_adder {a b o ci co : W} (h : Adder a b o ci co) :
    a ≤ a+b ∧ o = a+b := ⟨(adder_sound h).1, (adder_sound h).2.1⟩

-- Use the 64-bit lemma independently on each of the six physical rows.
-- The remaining bit blast checks wiring, reconstruction and the final range check.
theorem checked_add96_sound (t p : Table) (h : Satisfies t p Add96.constraints) :
    canonical (t Add96.hi) ∧ canonical (t Add96.hiB) ∧ canonical (t Add96.outHi) ∧
    value (t Add96.lo) (t Add96.hi) + value (t Add96.loB) (t Add96.hiB) < 2^96 ∧
    value (t Add96.outLo) (t Add96.outHi) =
      value (t Add96.lo) (t Add96.hi) + value (t Add96.loB) (t Add96.hiB) := by
  simp [Satisfies, Add96.constraints, Holds, pack] at h
  obtain ⟨u, e, v, w, f, x, y, g, z, rest⟩ := h
  replace u := sum_of_adder u
  replace v := sum_of_adder v
  replace w := sum_of_adder w
  replace x := sum_of_adder x
  replace y := sum_of_adder y
  replace z := sum_of_adder z
  unfold canonical value Add96.outLo Add96.outHi Add96.lo Add96.hi Add96.loB Add96.hiB
  rw [show (2 : BitVec 128)^96 = 0x1000000000000000000000000 by decide]
  bv_decide (config := { timeout := 30 })

private def low (x : W) : W := x &&& 4294967295
private def high (x : W) : W := x >>> 32
private def addTable (a b c d : W) : Table :=
  let x := low a + low c
  let y := high a + high c
  let z := y + high x
  fun i => match i with
    | 5 => a
    | 6 => b
    | 7 => c
    | 8 => d
    | 9 => low x ||| (z <<< 32)
    | 10 => b + d + high z
    | _ => match i / 32 with
      | 0 => row (low a) (low c) i
      | 1 => row x 0 (i%32)
      | 2 => row (high a) (high c) (i%32)
      | 3 => row y (high x) (i%32)
      | 4 => row b d (i%32)
      | _ => row (b+d) (high z) (i%32)

private theorem row_iff (a b : W) :
    Adder a b (a+b) (carry a b) (carry a b >>> 1) ↔ a ≤ a+b :=
  ⟨fun h => (adder_sound h).1, adder_complete a b⟩

theorem checked_add96_complete (a b c d : W) (p : Table)
    (ha : canonical b) (hb : canonical d)
    (bound : value a b + value c d < 2^96) :
    ∃ t : Table, Satisfies t p Add96.constraints ∧ t Add96.lo = a ∧ t Add96.hi = b ∧
      t Add96.loB = c ∧ t Add96.hiB = d := by
  refine ⟨addTable a b c d, ?_, rfl, rfl, rfl, rfl⟩
  unfold canonical at ha hb
  change (b ++ a) + (d ++ c) < (0x1000000000000000000000000 : BitVec 128) at bound
  simp [Satisfies, Add96.constraints, Holds, pack, addTable, row, row_iff, high, low]
  simp only [Adder, carry]
  bv_decide (config := { timeout := 30 })

private def leTable (a b c d : W) : Table :=
  let diff := d-b
  let lhs := if b = d then a else c
  fun i => match i with
    | 0 => broadcast ((diff + 4294967295).getLsbD 32)
    | 1 => a
    | 2 => c
    | 3 => lhs
    | 4 => b
    | 5 => d
    | 6 => d
    | _ => match i / 32 with
      | 1 => row b diff (i%32)
      | 2 => row diff 4294967295 (i%32)
      | _ => row lhs (c-lhs) (i%32)

private theorem leSound (t p : Table) (h : Satisfies t p Le96.constraints) :
    canonical (t Le96.hi) ∧ canonical (t Le96.hiB) ∧
    value (t Le96.lo) (t Le96.hi) ≤ value (t Le96.loB) (t Le96.hiB) := by
  unfold canonical value
  simp [Satisfies, Le96.constraints, Holds, pack, broadcast] at h
  obtain ⟨u,e,v,f,g,w,rest⟩ := h
  replace u := sum_of_adder u
  replace v := sum_of_adder v
  replace w := sum_of_adder w
  unfold Le96.lo Le96.hi Le96.loB Le96.hiB
  bv_decide

private theorem bias_mux (a b c d : W) (h : canonical b ∧ canonical d ∧ value a b ≤ value c d) :
    let mask := broadcast ((d-b+4294967295).getLsbD 32)
    (if b = d then a else c) = a ^^^ (mask &&& a) ^^^ (mask &&& c) := by
  unfold canonical value at h
  have test : (d-b+4294967295).getLsbD 32 = decide (b ≠ d) := by bv_decide
  rw [test]
  by_cases he : b = d <;> simp [he, broadcast] <;> bv_decide

private theorem mask32 (x : W) (hx : x < 4294967296) : x = x &&& 4294967295 := by
  bv_decide

private theorem addDiff (x y : W) : x + (y-x) = y := by bv_decide

private theorem leComplete (a b c d : W) (p : Table)
    (h : canonical b ∧ canonical d ∧ value a b ≤ value c d) :
    Satisfies (leTable a b c d) p Le96.constraints := by
  unfold canonical value at h
  let lhs := if b = d then a else c
  have highOk : b ≤ b + (d-b) := by bv_decide
  have biasOk : d-b ≤ d-b + 4294967295 := by bv_decide
  have lowOk : lhs ≤ lhs + (c-lhs) := by unfold lhs; bv_decide
  have eq := bias_mux a b c d h
  simp [broadcast] at eq
  simp [Satisfies, Le96.constraints, Holds, pack, leTable, row, row_iff, broadcast]
  exact ⟨highOk, biasOk, eq, lowOk, mask32 b h.1, mask32 d h.2.1, addDiff b d, addDiff lhs c⟩

theorem assert_le96_iff (a b c d : W) (p : Table) :
    (∃ t : Table, Satisfies t p Le96.constraints ∧ t Le96.lo = a ∧ t Le96.hi = b ∧
      t Le96.loB = c ∧ t Le96.hiB = d) ↔
    canonical b ∧ canonical d ∧ value a b ≤ value c d := by
  constructor
  · rintro ⟨t,h,rfl,rfl,rfl,rfl⟩
    exact leSound t p h
  · exact fun h => ⟨leTable a b c d, leComplete a b c d p h, rfl, rfl, rfl, rfl⟩

theorem select_standard_sound (t p : Table) (h : Satisfies t p Standard.constraints) :
    t Standard.out = (if t Standard.bit ≠ 0 then t Standard.b else t Standard.a) ∧
    t Standard.rev = (if t Standard.bit ≠ 0 then t Standard.a else t Standard.b) := by
  simp [Satisfies, Standard.constraints, Holds, broadcast] at h
  unfold Standard.out Standard.rev Standard.bit Standard.a Standard.b
  bv_decide

theorem select_compact_sound (t p : Table) (h : Satisfies t p Compact.constraints) :
    t Compact.out = (if t Compact.bit ≠ 0 then t Compact.b else t Compact.a) ∧
    t Compact.rev = (if t Compact.bit ≠ 0 then t Compact.a else t Compact.b) := by
  have r : Satisfies t p (Compact.constraints.drop 64) := fun c hc => h c (List.mem_of_mem_drop hc)
  simp [Satisfies, Compact.constraints, Holds, broadcast, List.drop] at r
  unfold Compact.out Compact.rev Compact.bit Compact.a Compact.b
  bv_decide

def writeBit (old next : W) (i : Nat) : W :=
  broadcast (!(old.getLsbD i) && next.getLsbD i)

open FrontierStep in
theorem frontier_step_write_logic_sound (t p : Table) (h : Satisfies t p constraints) :
    t next = t count + 1 ∧ t count < 15 ∧
    t write0 = writeBit (t count) (t next) 0 ∧
    t write1 = writeBit (t count) (t next) 1 ∧
    t write2 = writeBit (t count) (t next) 2 ∧
    t write3 = writeBit (t count) (t next) 3 := by
  have add : Adder (t 224) (t 225) (t 226) (t 227) (t 228) := h (.add64 224) (by decide)
  have sum := sum_of_adder add
  have check : Adder (t 256) (t 257) (t 258) (t 259) (t 260) := h (.add64 256) (by decide)
  have limit := sum_of_adder check
  have input := h (.copy 256 226) (by decide)
  have output := h (.copy 258 25) (by decide)
  have maxCount := h (.constPin 25 15) (by decide)
  have one := h (.constPin 225 1) (by decide)
  have zero := h (.constPin 98 0) (by decide)
  have u := h (.copy 118 98) (by decide)
  have v := h (.copy 146 98) (by decide)
  have w := h (.copy 174 98) (by decide)
  have mux0 := h (.mux 96) (by decide)
  have old0 := h (.extract 96 224 0) (by decide)
  have new0 := h (.extract 97 226 0) (by decide)
  have mux1 := h (.mux 116) (by decide)
  have old1 := h (.extract 116 224 1) (by decide)
  have new1 := h (.extract 117 226 1) (by decide)
  have mux2 := h (.mux 144) (by decide)
  have old2 := h (.extract 144 224 2) (by decide)
  have new2 := h (.extract 145 226 2) (by decide)
  have mux3 := h (.mux 172) (by decide)
  have old3 := h (.extract 172 224 3) (by decide)
  have new3 := h (.extract 173 226 3) (by decide)
  simp only [Holds, broadcast, Nat.reduceAdd] at *
  unfold count next write0 write1 write2 write3
  simp only [writeBit, broadcast]
  bv_decide

-- The literal bytes 1 and 7 are disjoint from both slices, so the XOR fold
-- of the pack reads as a bitwise OR.
def xorPack (x y z : W) : W :=
  0xa500000000003c00 ||| (((x ^^^ y ^^^ z) >>> 8) &&& 0xff) ||| ((y &&& 0xffff) <<< 16)

open XorPackPin in
theorem xor_pack_public_sound (tab pub : Table) (h : Satisfies tab pub constraints) :
    tab mixed = tab x ^^^ tab y ^^^ tab z ∧ tab pin = pub 0 ∧
      pub 0 = xorPack (tab x) (tab y) (tab z) := by
  simp [Satisfies, constraints, Holds, pack] at h
  unfold mixed x y z pin xorPack
  bv_decide

open XorPackPin in
theorem xor_pack_public_iff (a b c : W) (pub : Table) :
    (∃ tab : Table, Satisfies tab pub constraints ∧ tab x = a ∧ tab y = b ∧ tab z = c) ↔
      pub 0 = xorPack a b c := by
  constructor
  · rintro ⟨tab, h, rfl, rfl, rfl⟩
    exact (xor_pack_public_sound tab pub h).2.2
  · intro h
    refine ⟨fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c
      else if i = 3 then a ^^^ b ^^^ c else pub 0, ?_, rfl, rfl, rfl⟩
    unfold xorPack at h
    simp [Satisfies, constraints, Holds, pack]
    bv_decide

/-- Constructor index in declaration order. -/
def Constraint.tag : Constraint → Nat
  | .copy .. => 0
  | .xor .. => 1
  | .constPin .. => 2
  | .publicPin .. => 3
  | .broadcast .. => 4
  | .pack .. => 5
  | .extract .. => 6
  | .mux .. => 7
  | .delta .. => 8
  | .select .. => 9
  | .add64 .. => 10

theorem Constraint.tag_lt (c : Constraint) : c.tag < 11 := by
  cases c <;> simp [Constraint.tag]

/-- Every fixture exported by `lean_export_in_sync` and proved above. -/
def compiledFixtures : List (List Constraint) :=
  [Add64.constraints, Le64.constraints, Canonical.constraints, Add96.constraints,
    Le96.constraints, Standard.constraints, Compact.constraints, FrontierStep.constraints,
    XorPackPin.constraints]

/-- Each of the eleven constructors occurs in at least one proved fixture. -/
theorem compiled_fixtures_cover_constraints (c : Constraint) :
    ∃ cs ∈ compiledFixtures, ∃ d ∈ cs, d.tag = c.tag := by
  have h : ∀ k < 11, ∃ cs ∈ compiledFixtures, ∃ d ∈ cs, d.tag = k := by decide +kernel
  exact h c.tag c.tag_lt

end GkrKeccak
