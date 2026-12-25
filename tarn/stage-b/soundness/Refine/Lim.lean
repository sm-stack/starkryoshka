import Refine.Packed

/-!
# Limb bounds through the packed operations (Phase B7b)

`Lim B a`: the three limbs of the register `a` are below `B`. Each lemma
gives the bound of a result together with its element, so a stage proof
carries one hypothesis per register through its loops.
-/

namespace Refine

open StageB.Bounds

/-- A register whose three limbs are below `B`. -/
def Lim (B a : ℕ) : Prop := l0 a < B ∧ l1 a < B ∧ l2 a < B

theorem Lim.wide {B a : ℕ} (h : Lim B a) (hB : B ≤ 0x100000000000000000000) : Wide a := by
  have e := reg_limbs a
  obtain ⟨h0, h1, h2⟩ := h
  rw [← e]; unfold reg; omega

theorem Lim.mono {B C a : ℕ} (h : Lim B a) (hBC : B ≤ C) : Lim C a :=
  ⟨by have := h.1; omega, by have := h.2.1; omega, by have := h.2.2; omega⟩

theorem lim_reg {B x y z : ℕ} (hx : x < B) (hy : y < B) (hz : z < B)
    (hB : B ≤ 0x100000000000000000000) : Lim B (reg x y z) := by
  have hy' : y < 0x100000000000000000000 := Nat.lt_of_lt_of_le hy hB
  have hz' : z < 0x100000000000000000000 := Nat.lt_of_lt_of_le hz hB
  obtain ⟨h0, h1, h2⟩ := l_reg (x := x) hy' hz'
  refine ⟨?_, ?_, ?_⟩
  · rw [h0]; exact hx
  · rw [h1]; exact hy
  · rw [h2]; exact hz

theorem lim_pack (x y z : ℕ) : Lim 0xffffffff00000001 (StageB.pack x y z) := by
  obtain ⟨h0, h1, h2⟩ := pack_limbs x y z
  exact ⟨h0 ▸ Nat.mod_lt _ (by decide), h1 ▸ Nat.mod_lt _ (by decide), h2 ▸ Nat.mod_lt _ (by decide)⟩

theorem lim_mul {a b : ℕ} (ha : Wide a) (hb : Wide b) :
    Lim 0xffffffff00000001 (StageB.mul a b) ∧ toF (StageB.mul a b) = toF a * toF b := by
  refine ⟨?_, toF_mul ha hb⟩
  rw [show StageB.mul a b = StageB.times a b from rfl, times_exact ha hb]; exact lim_pack _ _ _

theorem lim_times {a b : ℕ} (ha : Wide a) (hb : Wide b) :
    Lim 0xffffffff00000001 (StageB.times a b) ∧ toF (StageB.times a b) = toF a * toF b :=
  lim_mul ha hb

theorem lim_final_mul {a b : ℕ} (ha : Wide a) (hb : Wide b) :
    Lim 0xffffffff00000001 (StageB.Final.mul a b) ∧ toF (StageB.Final.mul a b) = toF a * toF b :=
  lim_mul ha hb

theorem lim_times1 {a x : ℕ} (ha : Wide a) (hx : x < 0x100000000000000000000) :
    Lim 0xffffffff00000001 (StageB.times1 a x) ∧ toF (StageB.times1 a x) = toF a * x := by
  refine ⟨?_, toF_times1 ha hx⟩
  rw [times1_exact ha hx]; exact lim_pack _ _ _

theorem lim_wadd {A B a b : ℕ} (ha : Lim A a) (hb : Lim B b) (hAB : A + B ≤ 0x100000000000000000000) :
    Lim (A + B) (Tarn.wadd a b) ∧ toF (Tarn.wadd a b) = toF a + toF b := by
  obtain ⟨a0, a1, a2⟩ := ha
  obtain ⟨b0, b1, b2⟩ := hb
  obtain ⟨e, t⟩ := toF_wadd (a := a) (b := b) (by omega) (by omega) (by omega)
  exact ⟨e ▸ lim_reg (by omega) (by omega) (by omega) hAB, t⟩

theorem lim_wmul {k A a : ℕ} (ha : Lim A a) (hk0 : 0 < k) (hk : k * A ≤ 0x100000000000000000000) :
    Lim (k * A) (Tarn.wmul k a) ∧ toF (Tarn.wmul k a) = k * toF a := by
  obtain ⟨a0, a1, a2⟩ := ha
  have n0 := Nat.mul_lt_mul_of_pos_left a0 hk0
  have n1 := Nat.mul_lt_mul_of_pos_left a1 hk0
  have n2 := Nat.mul_lt_mul_of_pos_left a2 hk0
  obtain ⟨e, t⟩ := toF_wmul (k := k) (a := a) (by omega) (by omega) (by omega)
  exact ⟨e ▸ lim_reg n0 n1 n2 hk, t⟩

theorem lim_sub {a b : ℕ} (ha : Lim 0xff0000000000000000ff a) (hb : Lim 0xffffffff0000000101 b) :
    Lim 0x100000000000000000000 (StageB.sub a b) ∧ toF (StageB.sub a b) = toF a - toF b := by
  obtain ⟨a0, a1, a2⟩ := ha
  obtain ⟨b0, b1, b2⟩ := hb
  obtain ⟨e, t⟩ := toF_sub (a := a) (b := b) a0 a1 a2 (by omega) (by omega) (by omega)
  exact ⟨e ▸ lim_reg (by omega) (by omega) (by omega) le_rfl, t⟩

theorem lim_less_one {r : ℕ} (hr : Lim 0xffffffff00000001 r) :
    Lim 0x10000000000000000 (StageB.less StageB.one r) ∧
      toF (StageB.less StageB.one r) = 1 - toF r := by
  obtain ⟨r0, r1, r2⟩ := hr
  obtain ⟨o0, o1, o2⟩ := l_reg (x := 1) (y := 0) (z := 0) (by norm_num) (by norm_num)
  obtain ⟨e, t⟩ := toF_less (a := StageB.one) (b := r) (by rw [one_reg, o0]; norm_num)
    (by rw [one_reg, o1]; norm_num) (by rw [one_reg, o2]; norm_num) (by omega) (by omega) (by omega)
  have q0 : l0 StageB.one = 1 := by rw [one_reg, o0]
  have q1 : l1 StageB.one = 0 := by rw [one_reg, o1]
  have q2 : l2 StageB.one = 0 := by rw [one_reg, o2]
  rw [q0, q1, q2] at e
  refine ⟨?_, by rw [t, toF_one]⟩
  rw [e]; exact lim_reg (by omega) (by omega) (by omega) (by norm_num)

theorem lim_wide {x : ℕ} (hx : x < 2 ^ 256) :
    Lim 0x10000000000000000 (StageB.wide x) ∧ toF (StageB.wide x) = ofWire x := by
  obtain ⟨h0, h1, h2⟩ := wide_limbs (x := x) hx
  refine ⟨⟨?_, ?_, ?_⟩, toF_wide hx⟩
  · rw [h0]; unfold w0; omega
  · rw [h1]; unfold w1; omega
  · rw [h2]; unfold w2; omega

/-- The expression the stages use to read a thin wire word back. -/
theorem unthin_eq (w : ℕ) : Tarn.wor (Tarn.wor (Tarn.wshl 160 (Tarn.wshr 128 w))
    (Tarn.wshl 80 (Tarn.wand (Tarn.wshr 64 w) StageB.lane))) (Tarn.wand w StageB.lane) = unthin w := rfl

theorem lim_unthin_thin (a : ℕ) : Lim 0xffffffff00000001 (unthin (StageB.thin a)) ∧ toF (unthin (StageB.thin a)) = toF a :=
  ⟨unthin_thin a ▸ lim_reg (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (by decide), toF_unthin_thin a⟩

theorem lim_foldY {y b f r r1 : ℕ} (hy : Lim 0xff0000000000000000ff y) (hb : Wide b)
    (hf : Wide f) (hr : Wide r) (hr1 : Wide r1) :
    Lim 0xffffffff00000001 (StageB.foldY y b f r r1) ∧
      toF (StageB.foldY y b f r r1) = toF r1 * (toF y - toF b * toF f) + toF r * toF f := by
  refine ⟨?_, toF_foldY hy.1 hy.2.1 hy.2.2 hb hf hr hr1⟩
  obtain ⟨y0, y1, y2⟩ := hy
  obtain ⟨m0, m1, m2⟩ := pack_limbs (e0 b f) (e1 b f) (e2 b f)
  have hm : StageB.mul b f = StageB.pack (e0 b f) (e1 b f) (e2 b f) := times_exact hb hf
  obtain ⟨es, _⟩ := toF_sub (a := y) (b := StageB.mul b f) y0 y1 y2
    (by rw [hm, m0]; omega) (by rw [hm, m1]; omega) (by rw [hm, m2]; omega)
  have ws : Wide (StageB.sub y (StageB.mul b f)) := by
    rw [es]; exact wide_reg (by omega) (by omega) (by omega)
  rw [show StageB.foldY y b f r r1 = StageB.sum2 r1 (StageB.sub y (StageB.mul b f)) r f from rfl,
    sum2_exact hr1 ws hr hf]
  exact lim_pack _ _ _

end Refine
