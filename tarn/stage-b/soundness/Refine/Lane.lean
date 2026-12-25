import Refine.Eval
import Bounds

/-!
# Lane sums of the final evaluation, raw (Phase B7b glue, Mathlib-free)

`group_eq`: one `group` of `Final.evaluate` is a reduced Horner step over
eight packed coefficients, each limb an exact sum of products. `evW_eq`
composes the sixteen groups of `evW` (four `block`s) at a base point `x`.
-/

namespace Refine.Raw

open Tarn Tarn.Surface Refine.Exec StageB.Bounds

/-- Eight coefficient limbs against the powers `X 6, …, X 0, 1`. -/
def gsum (A X : Nat → Nat) : Nat :=
  X 6 * A 0 + X 5 * A 1 + X 4 * A 2 + X 3 * A 3 + X 2 * A 4 + X 1 * A 5 + X 0 * A 6 + A 7

theorem wshr134_word {lo hi : Nat} (hlo : lo < 2 ^ 134) :
    wshr 134 (word lo hi) = hi := by
  unfold wshr word; simp only [show (134 : Nat) < 256 from by decide, ite_true]; omega

theorem wand134_word {lo hi : Nat} (hlo : lo < 2 ^ 134) : wand (word lo hi) StageB.low134 = lo := by
  show word lo hi &&& (2 ^ 134 - 1) = lo
  rw [Nat.and_two_pow_sub_one_eq_mod]; unfold word; omega

theorem recut52 (m x : Nat) :
    m * (x % 0x10000000000000) + 0x10000000000000 * (m * (x / 0x10000000000000)) = m * x := by
  rw [← Nat.mul_assoc, Nat.mul_comm 0x10000000000000 m, Nat.mul_assoc, ← Nat.mul_add, Nat.mod_add_div]

theorem wmul_comm' (a b : Nat) : wmul a b = wmul b a := by unfold wmul; rw [Nat.mul_comm]

/-- The lane word of one `U`/`V` sum of `group`. -/
theorem gword {w X x h : Nat → Nat}
    (hw : ∀ k, k ≤ 7 → w k = word (x k) (h k)) (hx : ∀ k, k ≤ 7 → x k < 2 ^ 64)
    (hh : ∀ k, k ≤ 7 → h k < 2 ^ 52) (hX : ∀ k, k ≤ 6 → X k < 2 ^ 64) :
    wadd (wadd (wadd (wadd (wadd (wadd (wadd (wmul (w 0) (X 6)) (wmul (w 1) (X 5))) (wmul (w 2) (X 4)))
      (wmul (w 3) (X 3))) (wmul (w 4) (X 2))) (wmul (w 5) (X 1))) (wmul (w 6) (X 0))) (w 7) =
      word (gsum x X) (gsum h X) ∧ Fits (gsum x X) (gsum h X) (X 6 + X 5 + X 4 + X 3 + X 2 + X 1 + X 0 + 1) := by
  have x7 := hx 7 (by omega); have h7 := hh 7 (by omega)
  obtain ⟨e0, f0⟩ := lane_step (lo := 0) (hi := 0) (t := 0) (m := X 6) ⟨by omega, by omega⟩ (hx 0 (by omega))
    (hh 0 (by omega)) (by have := hX 6 (by omega); omega)
  have e0' : wmul (w 0) (X 6) = word (X 6 * x 0) (X 6 * h 0) := by
    rw [wmul_comm', hw 0 (by omega)]
    simp only [Nat.zero_add] at e0
    rw [← e0]; unfold word wadd wmul; simp only [Nat.zero_add, Nat.zero_mul, Nat.mod_mod]
  simp only [Nat.zero_add] at f0
  obtain ⟨e1, f1⟩ := lane_step f0 (m := X 5) (hx 1 (by omega)) (hh 1 (by omega))
    (by have := hX 6 (by omega); have := hX 5 (by omega); omega)
  obtain ⟨e2, f2⟩ := lane_step f1 (m := X 4) (hx 2 (by omega)) (hh 2 (by omega))
    (by have := hX 6 (by omega); have := hX 5 (by omega); have := hX 4 (by omega); omega)
  obtain ⟨e3, f3⟩ := lane_step f2 (m := X 3) (hx 3 (by omega)) (hh 3 (by omega))
    (by have := hX 6 (by omega); have := hX 5 (by omega); have := hX 4 (by omega); have := hX 3 (by omega); omega)
  obtain ⟨e4, f4⟩ := lane_step f3 (m := X 2) (hx 4 (by omega)) (hh 4 (by omega))
    (by have := hX 6 (by omega); have := hX 5 (by omega); have := hX 4 (by omega); have := hX 3 (by omega)
        have := hX 2 (by omega); omega)
  obtain ⟨e5, f5⟩ := lane_step f4 (m := X 1) (hx 5 (by omega)) (hh 5 (by omega))
    (by have := hX 6 (by omega); have := hX 5 (by omega); have := hX 4 (by omega); have := hX 3 (by omega)
        have := hX 2 (by omega); have := hX 1 (by omega); omega)
  obtain ⟨e6, f6⟩ := lane_step f5 (m := X 0) (hx 6 (by omega)) (hh 6 (by omega))
    (by have := hX 6 (by omega); have := hX 5 (by omega); have := hX 4 (by omega); have := hX 3 (by omega)
        have := hX 2 (by omega); have := hX 1 (by omega); have := hX 0 (by omega); omega)
  obtain ⟨e7, f7⟩ := lane_step f6 (m := 1) x7 h7
    (by have := hX 6 (by omega); have := hX 5 (by omega); have := hX 4 (by omega); have := hX 3 (by omega)
        have := hX 2 (by omega); have := hX 1 (by omega); have := hX 0 (by omega); omega)
  have w7 : w 7 = wmul 1 (word (x 7) (h 7)) := by
    rw [hw 7 (by omega)]; unfold wmul word; rw [Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
  rw [e0', wmul_comm' (w 1), hw 1 (by omega), e1, wmul_comm' (w 2), hw 2 (by omega), e2, wmul_comm' (w 3),
    hw 3 (by omega), e3, wmul_comm' (w 4), hw 4 (by omega), e4, wmul_comm' (w 5), hw 5 (by omega), e5,
    wmul_comm' (w 6), hw 6 (by omega), e6, w7, e7]
  simp only [Nat.one_mul] at f7 ⊢
  exact ⟨rfl, f7⟩

theorem wmod_p' (x : Nat) : wmod x StageB.p = x % StageB.p := by
  unfold wmod; simp only [show StageB.p ≠ 0 by decide, ↓reduceIte]

/-- **One `group` of `Final.evaluate`**: with the eight coefficients'
lane words below the read position, their limbs below `2^64`, the powers
`X 0 … X 7` of the point in words `256 … 263` and a reduced accumulator,
each limb is `acc · X 7 + gsum` reduced. -/
theorem group_eq {t : Array Nat} {i a b c : Nat} {cd : Call} (hi : i ≤ 240) (A0 A1 A2 X : Nat → Nat)
    (hw : ∀ k, k ≤ 7 → t[254 - i - 2 * k]! = StageB.lane0 (A0 k) (A1 k) ∧
      t[254 - i - 2 * k + 1]! = StageB.lane2 (A2 k) (A1 k))
    (hA : ∀ k, k ≤ 7 → A0 k < 2 ^ 64 ∧ A1 k < 2 ^ 64 ∧ A2 k < 2 ^ 64)
    (hX : ∀ k, k ≤ 7 → t[256 + k]! = X k ∧ X k < 2 ^ 64)
    (ha : a < StageB.p) (hb : b < StageB.p) (hc : c < StageB.p) :
    StageB.Final.group t i a b c cd = .ok ((a * X 7 + gsum A0 X) % StageB.p,
      (b * X 7 + gsum A1 X) % StageB.p, (c * X 7 + gsum A2 X) % StageB.p) := by
  have w0 : wsub 254 i = 254 - i := by unfold wsub; omega
  have w : ∀ m, m ≤ 14 → wsub (254 - i) m = 254 - i - m := fun m hm => by unfold wsub; omega
  have w1 : ∀ m, m ≤ 14 → wadd (254 - i - m) 1 = 254 - i - m + 1 := fun m hm => wadd_small (by omega)
  have w10 : wadd (254 - i) 1 = 254 - i + 1 := wadd_small (by omega)
  unfold StageB.Final.group
  simp only [read_eq, w0, w10, w 2 (by omega), w 4 (by omega), w 6 (by omega), w 8 (by omega), w 10 (by omega),
    w 12 (by omega), w 14 (by omega), w1 0 (by omega), w1 2 (by omega), w1 4 (by omega), w1 6 (by omega),
    w1 8 (by omega), w1 10 (by omega), w1 12 (by omega), w1 14 (by omega), Nat.sub_zero]
  simp (disch := omega) only [pack_lt]
  have r : ∀ k, k ≤ 7 → t[254 - i - 2 * k]! = word (A0 k) (A1 k % 0x10000000000000) ∧
      t[254 - i - 2 * k + 1]! = word (A2 k) (A1 k / 0x10000000000000) := fun k hk => by
    rw [(hw k hk).1, (hw k hk).2, lane0_exact (hA k hk).1, lane2_exact (hA k hk).2.2 (hA k hk).2.1]
    exact ⟨rfl, rfl⟩
  have r0 := r 0 (by omega); have r1 := r 1 (by omega); have r2 := r 2 (by omega); have r3 := r 3 (by omega)
  have r4 := r 4 (by omega); have r5 := r 5 (by omega); have r6 := r 6 (by omega); have r7 := r 7 (by omega)
  have x0 := hX 0 (by omega); have x1 := hX 1 (by omega); have x2 := hX 2 (by omega); have x3 := hX 3 (by omega)
  have x4 := hX 4 (by omega); have x5 := hX 5 (by omega); have x6 := hX 6 (by omega); have x7 := hX 7 (by omega)
  simp only [Nat.mul_zero, Nat.sub_zero, Nat.mul_one, Nat.reduceMul] at r0 r1 r2 r3 r4 r5 r6 r7
  simp only [Nat.add_zero, Nat.reduceAdd] at x0 x1 x2 x3 x4 x5 x6 x7
  rw [r0.1, r0.2, r1.1, r1.2, r2.1, r2.2, r3.1, r3.2, r4.1, r4.2, r5.1, r5.2, r6.1, r6.2, r7.1, r7.2,
    x0.1, x1.1, x2.1, x3.1, x4.1, x5.1, x6.1, x7.1]
  have hX' : ∀ k, k ≤ 6 → X k < 2 ^ 64 := fun k hk => (hX k (by omega)).2
  obtain ⟨gU, fU⟩ := gword (w := fun k => word (A0 k) (A1 k % 0x10000000000000)) (x := A0)
    (h := fun k => A1 k % 0x10000000000000) (X := X) (fun _ _ => rfl) (fun k hk => (hA k hk).1)
    (fun k _ => Nat.mod_lt _ (by decide)) hX'
  obtain ⟨gV, fV⟩ := gword (w := fun k => word (A2 k) (A1 k / 0x10000000000000)) (x := A2)
    (h := fun k => A1 k / 0x10000000000000) (X := X) (fun _ _ => rfl) (fun k hk => (hA k hk).2.2)
    (fun k hk => by have := (hA k hk).2.1; omega) hX'
  try simp only [] at gU gV
  rw [gU, gV]
  obtain ⟨fU0, fU1⟩ := fU
  obtain ⟨fV0, fV1⟩ := fV
  have b6 := x6.2; have b5 := x5.2; have b4 := x4.2; have b3 := x3.2; have b2 := x2.2; have b1 := x1.2
  have b0 := x0.2; have b7 := x7.2
  have lu : gsum A0 X < 2 ^ 134 := by omega
  have lv : gsum A2 X < 2 ^ 134 := by omega
  rw [wand134_word lu, wand134_word lv, wshr134_word lu, wshr134_word lv]
  have m7 : ∀ y, y < StageB.p → wmul y (X 7) = y * X 7 := fun y hy => by
    unfold wmul; apply Nat.mod_eq_of_lt
    have := Nat.mul_lt_mul_of_lt_of_le hy (Nat.le_of_lt b7) (by decide : 0 < 2 ^ 64)
    exact Nat.lt_of_lt_of_le this (by decide)
  have pb : ∀ y, y < StageB.p → y * X 7 < 2 ^ 128 := fun y hy => by
    have := Nat.mul_lt_mul_of_lt_of_le hy (Nat.le_of_lt b7) (by decide : 0 < 2 ^ 64)
    exact Nat.lt_of_lt_of_le this (by decide)
  have pa := pb a ha; have pb' := pb b hb; have pc := pb c hc
  have s52 : wshl 52 (gsum (fun k => A1 k / 0x10000000000000) X) =
      gsum (fun k => A1 k / 0x10000000000000) X * 0x10000000000000 := by
    unfold wshl; simp only [show (52 : Nat) < 256 from by decide, ite_true]
    apply Nat.mod_eq_of_lt; omega
  have hU1 := fU1; have hV1 := fV1
  rw [m7 a ha, m7 b hb, m7 c hc, s52, wmod_p', wmod_p', wmod_p']
  simp (disch := omega) only [wadd_small]
  have k : ∀ m y, m * (y % 0x10000000000000) + m * (y / 0x10000000000000) * 0x10000000000000 = m * y :=
    fun m y => by have := recut52 m y; rw [Nat.mul_comm (m * (y / 0x10000000000000))]; exact this
  have e1 : gsum (fun k => A1 k % 0x10000000000000) X + gsum (fun k => A1 k / 0x10000000000000) X * 0x10000000000000
      = gsum A1 X := by
    unfold gsum
    have := k (X 6) (A1 0); have := k (X 5) (A1 1); have := k (X 4) (A1 2); have := k (X 3) (A1 3)
    have := k (X 2) (A1 4); have := k (X 1) (A1 5); have := k (X 0) (A1 6); have := recut52 1 (A1 7)
    simp only [Nat.one_mul] at *
    omega
  rw [Nat.add_assoc (b * X 7), e1]
  exact run_pure _ _

/-- The limbs of coefficient `q`, as the lane words `pk0`/`pk1` cut them. -/
def cl0 (c : Nat → Nat) (q : Nat) : Nat := wshr 160 (c q)
def cl1 (c : Nat → Nat) (q : Nat) : Nat := wand (wshr 80 (c q)) StageB.lane
def cl2 (c : Nat → Nat) (q : Nat) : Nat := wand (c q) StageB.lane

/-- Group `g` of the Horner evaluation: eight coefficients from `127 - 8 g` down. -/
def gstep (c X : Nat → Nat) (g : Nat) (st : Nat × Nat × Nat) : Nat × Nat × Nat :=
  ((st.1 * X 7 + gsum (fun k => cl0 c (127 - 8 * g - k)) X) % StageB.p,
    (st.2.1 * X 7 + gsum (fun k => cl1 c (127 - 8 * g - k)) X) % StageB.p,
    (st.2.2 * X 7 + gsum (fun k => cl2 c (127 - 8 * g - k)) X) % StageB.p)

/-- The first `g` groups from zero. -/
def hornerG (c X : Nat → Nat) : Nat → Nat × Nat × Nat
  | 0 => (0, 0, 0)
  | g + 1 => gstep c X g (hornerG c X g)

theorem lane_lt (x : Nat) : wand x StageB.lane < 2 ^ 64 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem group_step {t : Array Nat} {c X : Nat → Nat} {g : Nat} {st : Nat × Nat × Nat} {cd : Call}
    (hg : g < 16) (hst : st.1 < StageB.p ∧ st.2.1 < StageB.p ∧ st.2.2 < StageB.p)
    (hpk : ∀ q, q < 128 → t[2 * q]! = pk0 (c q) ∧ t[2 * q + 1]! = pk1 (c q))
    (hc : ∀ q, q < 128 → wshr 160 (c q) < 2 ^ 64)
    (hX : ∀ k, k ≤ 7 → t[256 + k]! = X k ∧ X k < 2 ^ 64) :
    StageB.Final.group t (16 * g) st.1 st.2.1 st.2.2 cd = .ok (gstep c X g st) := by
  refine group_eq (by omega) (fun k => cl0 c (127 - 8 * g - k)) (fun k => cl1 c (127 - 8 * g - k))
    (fun k => cl2 c (127 - 8 * g - k)) X (fun k hk => ?_) (fun k hk => ⟨hc _ (by omega), lane_lt _, lane_lt _⟩)
    hX hst.1 hst.2.1 hst.2.2
  have e : 254 - 16 * g - 2 * k = 2 * (127 - 8 * g - k) := by omega
  rw [e]
  exact ⟨(hpk _ (by omega)).1, (hpk _ (by omega)).2⟩

theorem gstep_lt (c X : Nat → Nat) (g : Nat) (st : Nat × Nat × Nat) :
    (gstep c X g st).1 < StageB.p ∧ (gstep c X g st).2.1 < StageB.p ∧ (gstep c X g st).2.2 < StageB.p :=
  ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

theorem block_step {t : Array Nat} {c X : Nat → Nat} {b : Nat} {st : Nat × Nat × Nat} {cd : Call}
    (hb : b < 4) (hst : st.1 < StageB.p ∧ st.2.1 < StageB.p ∧ st.2.2 < StageB.p)
    (hpk : ∀ q, q < 128 → t[2 * q]! = pk0 (c q) ∧ t[2 * q + 1]! = pk1 (c q))
    (hc : ∀ q, q < 128 → wshr 160 (c q) < 2 ^ 64)
    (hX : ∀ k, k ≤ 7 → t[256 + k]! = X k ∧ X k < 2 ^ 64) :
    StageB.Final.block t (64 * b) st.1 st.2.1 st.2.2 cd =
      .ok (gstep c X (4 * b + 3) (gstep c X (4 * b + 2) (gstep c X (4 * b + 1) (gstep c X (4 * b) st)))) := by
  unfold StageB.Final.block
  simp only [StdDo.run, bind, ReaderT.bind, Except.bind, seq_run]
  have i0 : 64 * b = 16 * (4 * b) := by omega
  have i1 : wadd (64 * b) 16 = 16 * (4 * b + 1) := by rw [wadd_small (by omega)]; omega
  have i2 : wadd (64 * b) 32 = 16 * (4 * b + 2) := by rw [wadd_small (by omega)]; omega
  have i3 : wadd (64 * b) 48 = 16 * (4 * b + 3) := by rw [wadd_small (by omega)]; omega
  rw [i1, i2, i3]
  conv => lhs; rw [i0]
  rw [group_step (by omega) hst hpk hc hX]
  simp only []
  rw [group_step (by omega) (gstep_lt _ _ _ _) hpk hc hX]
  simp only []
  rw [group_step (by omega) (gstep_lt _ _ _ _) hpk hc hX]
  simp only []
  rw [group_step (by omega) (gstep_lt _ _ _ _) hpk hc hX]

/-- The powers `x, …, x^8` as `powT` computes them. -/
def powX (x k : Nat) : Nat :=
  let x2 := Surface.mulmod x x StageB.p
  let x3 := Surface.mulmod x2 x StageB.p
  let x4 := Surface.mulmod x2 x2 StageB.p
  match k with
  | 0 => x
  | 1 => x2
  | 2 => x3
  | 3 => x4
  | 4 => Surface.mulmod x4 x StageB.p
  | 5 => Surface.mulmod x4 x2 StageB.p
  | 6 => Surface.mulmod x4 x3 StageB.p
  | _ => Surface.mulmod x4 x4 StageB.p

theorem mulmod_lt (a b : Nat) : Surface.mulmod a b StageB.p < StageB.p := by
  show wmulmod a b StageB.p < StageB.p
  unfold wmulmod; simp only [show StageB.p ≠ 0 by decide, ↓reduceIte]; exact Nat.mod_lt _ (by decide)

theorem powX_lt {x : Nat} (hx : x < StageB.p) : ∀ k, k ≤ 7 → powX x k < 2 ^ 64 := by
  intro k hk
  have b : ∀ a b, Surface.mulmod a b StageB.p < 2 ^ 64 := fun a b =>
    Nat.lt_of_lt_of_le (mulmod_lt a b) (by decide)
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega)
    with h | h | h | h | h | h | h | h <;> subst h <;> simp only [powX] <;>
    first | exact Nat.lt_of_lt_of_le hx (by decide) | exact b _ _

theorem powT_at {t : Array Nat} {x : Nat} (hs : 264 ≤ t.size) (hx : x < StageB.p) :
    ∀ k, k ≤ 7 → (powT t x)[256 + k]! = powX x k ∧ powX x k < 2 ^ 64 := by
  intro k hk
  refine ⟨?_, powX_lt hx k hk⟩
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega)
    with h | h | h | h | h | h | h | h <;> subst h <;>
    simp (disch := ((try simp only [Exec.size_set]); omega)) only [powT, powX, get_set_ne, get_set_eq,
      Nat.reduceAdd, Nat.add_zero]

/-- **`evW` is the sixteen-group Horner evaluation**, at a point below `p`,
for coefficients whose lane words fill words `0 … 255`. -/
theorem evW_eq {s : Array Nat} {c : Nat → Nat} {x : Nat} {cd : Call} (hs : 264 ≤ s.size) (hx : x < StageB.p)
    (hpk : ∀ q, q < 128 → s[2 * q]! = pk0 (c q) ∧ s[2 * q + 1]! = pk1 (c q))
    (hc : ∀ q, q < 128 → wshr 160 (c q) < 2 ^ 64) :
    evW s x cd = wor (wor (wshl 160 (hornerG c (powX x) 16).1) (wshl 80 (hornerG c (powX x) 16).2.1))
      (hornerG c (powX x) 16).2.2 := by
  have hpk' : ∀ q, q < 128 → (powT s x)[2 * q]! = pk0 (c q) ∧ (powT s x)[2 * q + 1]! = pk1 (c q) :=
    fun q hq => by rw [powT_frame (by omega), powT_frame (by omega)]; exact hpk q hq
  have hX := powT_at hs hx
  have z : ((0 : Nat), (0 : Nat), (0 : Nat)).1 < StageB.p ∧ ((0 : Nat), (0 : Nat), (0 : Nat)).2.1 < StageB.p ∧
      ((0 : Nat), (0 : Nat), (0 : Nat)).2.2 < StageB.p := ⟨by decide, by decide, by decide⟩
  have b0 : StageB.Final.block (powT s x) 0 0 0 0 cd = .ok (hornerG c (powX x) 4) :=
    block_step (b := 0) (st := (0, 0, 0)) (cd := cd) (by omega) z hpk' hc hX
  have b1 : StageB.Final.block (powT s x) 64 (hornerG c (powX x) 4).1 (hornerG c (powX x) 4).2.1
      (hornerG c (powX x) 4).2.2 cd = .ok (hornerG c (powX x) 8) :=
    block_step (b := 1) (st := hornerG c (powX x) 4) (cd := cd) (by omega) (gstep_lt c (powX x) 3 _) hpk' hc hX
  have b2 : StageB.Final.block (powT s x) 128 (hornerG c (powX x) 8).1 (hornerG c (powX x) 8).2.1
      (hornerG c (powX x) 8).2.2 cd = .ok (hornerG c (powX x) 12) :=
    block_step (b := 2) (st := hornerG c (powX x) 8) (cd := cd) (by omega) (gstep_lt c (powX x) 7 _) hpk' hc hX
  have b3 : StageB.Final.block (powT s x) 192 (hornerG c (powX x) 12).1 (hornerG c (powX x) 12).2.1
      (hornerG c (powX x) 12).2.2 cd = .ok (hornerG c (powX x) 16) :=
    block_step (b := 3) (st := hornerG c (powX x) 12) (cd := cd) (by omega) (gstep_lt c (powX x) 11 _) hpk' hc hX
  unfold evW
  simp only [StageB.Final.block0, StageB.Final.block1, StageB.Final.block2, StageB.Final.block3]
  rw [pv_of b0, pv_of b1, pv_of b2, pv_of b3]

end Refine.Raw
