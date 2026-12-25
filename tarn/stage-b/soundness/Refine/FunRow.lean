import Refine.FunCol

/-!
# The row tables of the functional (Phase B7c, Leg C)

`rowTable_spec`: `Functional.rowTable` leaves at `pack 0 .. 31` the `eq`
table of the coins `0..4` and at `pack 32 .. 63` that of the coins `5..9`.
-/

namespace Refine.FunRow

open Tarn Tarn.Surface Refine.Exec StageB.Bounds Finset Refine.FunCol

theorem rep_less {A a b : ℕ} {x y : F} (ha : Rep A a x) (hb : Rep 0xffffffff00000001 b y)
    (hA : A ≤ 0xff0000000000000000ff) :
    Rep (A + 0xffffffff00000001) (StageB.less a b) (x - y) := by
  obtain ⟨a0, a1, a2⟩ := ha.1
  obtain ⟨b0, b1, b2⟩ := hb.1
  obtain ⟨e, t⟩ := toF_less (a := a) (b := b) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨?_, by rw [t, ha.2, hb.2]⟩
  rw [e]; exact lim_reg (by omega) (by omega) (by omega) (by omega)

/-- **A product by a fixed register**, reduced to canonical limbs. -/
theorem mulx {A r z : ℕ} {R Z : F} (hr : Rep A r R) (hA : A ≤ 0x40000000000000000)
    (hz : Rep 0xffffffff00000001 z Z) :
    Rep 0xffffffff00000001 (StageB.join
      (wmod (StageB.limb0 (wadd (wadd (wmul (wshr 160 r) (StageB.fixA z))
        (wmul (wand (wshr 80 r) StageB.low) (StageB.fixC z))) (wmul (wand r StageB.low) (StageB.fixE z)))) StageB.p)
      (wmod (StageB.limb1 (wadd (wadd (wmul (wshr 160 r) (StageB.fixA z))
        (wmul (wand (wshr 80 r) StageB.low) (StageB.fixC z))) (wmul (wand r StageB.low) (StageB.fixE z)))
        (wadd (wadd (wmul (wshr 160 r) (StageB.fixB z))
        (wmul (wand (wshr 80 r) StageB.low) (StageB.fixD z))) (wmul (wand r StageB.low) (StageB.fixF z)))) StageB.p)
      (wmod (StageB.limb2 (wadd (wadd (wmul (wshr 160 r) (StageB.fixB z))
        (wmul (wand (wshr 80 r) StageB.low) (StageB.fixD z))) (wmul (wand r StageB.low) (StageB.fixF z)))) StageB.p))
      (R * Z) := by
  obtain ⟨r0, r1, r2⟩ := hr.1
  have H := horner_wide (a0 := wshr 160 r) (a1 := wand (wshr 80 r) StageB.low) (a2 := wand r StageB.low)
    (c0 := 0) (c1 := 0) (c2 := 0) (z := z) (by unfold l0 at r0; omega) (by unfold l1 at r1; omega)
    (by unfold l2 at r2; omega) (by decide) (by decide) (by decide) hz.1.1 hz.1.2.1 hz.1.2.2
  simp only [] at H
  have hz0 : ∀ a b, Tarn.wadd (Tarn.wadd a b) 0 = Tarn.wadd a b := fun a b => by
    unfold Tarn.wadd; simp [Nat.mod_mod]
  rw [lane0_zero, show StageB.lane2 0 0 = 0 by rw [lane2_exact (by decide) (by decide)]; rfl,
    hz0, hz0] at H
  obtain ⟨H, -, -, -⟩ := H
  have m0 : ∀ x, wmod x StageB.p < 0xffffffff00000001 := fun x => by
    rw [wmod_p]; exact Nat.mod_lt _ (by decide)
  have ej : ∀ a b c, a < 0xffffffff00000001 → b < 0xffffffff00000001 → c < 0xffffffff00000001 →
      StageB.join a b c = reg a b c := fun a b c ha hb hc => by
    rw [show StageB.join a b c = Tarn.wor (Tarn.wor (Tarn.wshl 160 a) (Tarn.wshl 80 b)) c from rfl,
      or3 (by omega) (by omega) (by omega)]
  rw [ej _ _ _ (m0 _) (m0 _) (m0 _)]
  refine ⟨lim_reg (m0 _) (m0 _) (m0 _) (by norm_num), ?_⟩
  rw [toF_reg (Nat.lt_trans (m0 _) (by norm_num)) (Nat.lt_trans (m0 _) (by norm_num))]
  rw [H, ← hz.2, ← hr.2]
  simp [lift3, toF, l0, l1, l2]

set_option maxRecDepth 8000 in
/-- **One level of an `eq` table**: entry `i` of `size` becomes `E i (1 - X)`
and entry `size + i` becomes `E i X`. -/
theorem double_spec {s s' : Array ℕ} {base size xv B : ℕ} {cd : Call} {X : F} {E : ℕ → F}
    (hs : s.size = 682) (hb : base = 0 ∨ base = 32) (hsz : 1 ≤ size) (hsz' : size ≤ 16)
    (hB : B ≤ 0x40000000000000000) (hx : Rep 0xffffffff00000001 xv X)
    (hE : ∀ i < size, Rep B s[453 + base + i]! (E i))
    (e : StageB.Functional.double s base size xv cd = .ok s') :
    s'.size = 682 ∧ (∀ k, (k < 453 + base ∨ 453 + base + 2 * size ≤ k) → s'[k]! = s[k]!) ∧
      ∀ i < size, Rep (B + 0xffffffff00000001) s'[453 + base + i]! (E i * (1 - X)) ∧
        Rep 0xffffffff00000001 s'[453 + base + size + i]! (E i * X) := by
  unfold StageB.Functional.double StdDo.run at e
  delta StdDo.Action at e
  simp only [bind, pure, StdDo.run, seq_run, ret_run, forIn,
    forLoop_run, finish_run, bind_ok_step, read_eq,
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at e
  obtain ⟨x, hv, e⟩ := bind_eq_ok.1 e
  simp only [Except.ok.injEq] at e
  subst e
  have hn : wand size 31 = size := by
    rw [show (31 : ℕ) = 2 ^ 5 - 1 from rfl, wand_mask]; omega
  rw [hn] at hv
  have hP : ∀ a, a < 64 → wadd (StageB.T.pack 0) (wand a 63) = 453 + a := fun a ha => by
    rw [show (63 : ℕ) = 2 ^ 6 - 1 from rfl, wand_mask, Nat.mod_eq_of_lt (by omega),
      show StageB.T.pack 0 = 453 from rfl, wadd_lit (by omega)]
  have := loopExc_inv size _ (fun i (y : Array ℕ) => y.size = 682 ∧
      (∀ k, (k < 453 + base ∨ 453 + base + 2 * size ≤ k) → y[k]! = s[k]!) ∧
      (∀ i' < size, i ≤ i' → y[453 + base + i']! = s[453 + base + i']!) ∧
      ∀ i' < i, Rep (B + 0xffffffff00000001) y[453 + base + i']! (E i' * (1 - X)) ∧
        Rep 0xffffffff00000001 y[453 + base + size + i']! (E i' * X)) ?_ size
    _ le_rfl ⟨hs, fun _ _ => rfl, fun _ _ _ => rfl, fun _ h => absurd h (by omega)⟩ x hv
  · exact ⟨this.1, this.2.1, this.2.2.2⟩
  intro i y hi ⟨g1, g2, g3, g4⟩ r hr
  subst hr
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · cases ht
  simp only [Except.ok.injEq, ForInStep.yield.injEq] at ht
  subst ht
  have hidx : 0 + (size - min (size - i) size) * 1 = i := by omega
  rw [hidx]
  have i1 : wadd base i = base + i := wadd_lit (by omega)
  have i2 : wadd (wadd base size) i = base + size + i := by
    rw [wadd_lit (show base + size < 2 ^ 256 by omega), wadd_lit (by omega)]
  rw [i1, i2, hP _ (by omega), hP _ (by omega)]
  have rr : y[453 + (base + i)]! = s[453 + (base + i)]! := by
    rw [← Nat.add_assoc]; exact g3 i hi le_rfl
  rw [rr]
  have hEi : Rep B s[453 + (base + i)]! (E i) := by rw [← Nat.add_assoc]; exact hE i hi
  have hm := mulx hEi hB hx
  have hl := rep_less hEi hm (by omega)
  have z0 : 453 + (base + size + i) < y.size := by rw [g1]; omega
  have z1 : ∀ v, 453 + (base + i) < (y.set! (453 + (base + size + i)) v).size := fun v => by
    simp only [Exec.size_set, g1]; omega
  refine ⟨by simp only [Exec.size_set, g1], fun k hk => ?_, fun i' hi' hii => ?_, fun i' hi' => ?_⟩
  · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega)]; exact g2 k hk
  · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega)]; exact g3 i' hi' (by omega)
  · by_cases hc : i' < i
    · obtain ⟨a1, a2⟩ := g4 i' hc
      refine ⟨?_, ?_⟩
      · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega)]; exact a1
      · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega)]; exact a2
    · have h1 : i' = i := by omega
      subst h1
      refine ⟨?_, ?_⟩
      · rw [Nat.add_assoc 453 base i', get_set_eq _ _ _ (z1 _)]
        refine hl.congr ?_
        ring
      · rw [get_set_ne _ _ _ _ (by omega), show 453 + base + size + i' = 453 + (base + size + i') by omega,
          get_set_eq _ _ _ z0]
        exact hm

/-- The `eq` table of the coins `C 0 .. C (j - 1)` at row `y`. -/
noncomputable def tab (C : ℕ → F) (j y : ℕ) : F := ∏ t ∈ range j, if y.testBit t then C t else 1 - C t

theorem tab_lo (C : ℕ → F) (j y : ℕ) (hy : y < 2 ^ j) : tab C (j + 1) y = tab C j y * (1 - C j) := by
  unfold tab
  rw [prod_range_succ, Nat.testBit_lt_two_pow hy]; rfl

theorem tab_hi (C : ℕ → F) (j y : ℕ) (hy : y < 2 ^ j) : tab C (j + 1) (2 ^ j + y) = tab C j y * C j := by
  unfold tab
  have hb : ∀ t, (2 ^ j + y).testBit t = if t < j then y.testBit t else (1 : ℕ).testBit (t - j) := fun t => by
    rw [show 2 ^ j + y = 2 ^ j * 1 + y by ring, Nat.testBit_two_pow_mul_add _ hy]
  rw [prod_range_succ, hb j, if_neg (lt_irrefl j), Nat.sub_self]
  congr 1
  · refine prod_congr rfl fun t ht => ?_
    rw [hb t, if_pos (mem_range.1 ht)]

theorem double_run {s s' : Array ℕ} {base size x : ℕ} {cd : Call}
    (e : StdDo.run (StageB.Functional.double s base size x) cd = .ok s') :
    StageB.Functional.double s base size x cd = .ok s' := e

set_option maxRecDepth 8000 in
/-- **The row tables**: the `eq` tables of the coins `0..4` at `pack 0 .. 31`
and of the coins `5..9` at `pack 32 .. 63`. -/
theorem rowTable_spec {s s' : Array ℕ} {k : ℕ} {cd : Call} (hs : s.size = 682)
    (hc : ∀ t < 10, Lim 0xffffffff00000001 s[83 + t]!)
    (e : StageB.Functional.rowTable s k cd = .ok s') :
    s'.size = 682 ∧ (∀ j, (j < 453 ∨ 517 ≤ j) → s'[j]! = s[j]!) ∧
      ∀ y < 32, Rep (2 + 5 * 0xffffffff00000001) s'[453 + y]! (tab (fun t => toF s[83 + t]!) 5 y) ∧
        Rep (2 + 5 * 0xffffffff00000001) s'[485 + y]! (tab (fun t => toF s[83 + (5 + t)]!) 5 y) := by
  set C : ℕ → F := fun t => toF s[83 + t]!
  unfold StageB.Functional.rowTable at e
  obtain ⟨x, hx, e⟩ := run_bind_ok e
  have e := run_pure_ok e
  subst e
  have p0 : StageB.T.pack 0 = 453 := rfl
  have p32 : StageB.T.pack 32 = 485 := rfl
  rw [p0, p32] at hx
  set s0 := (s.set! 453 StageB.one).set! 485 StageB.one
  have s0z : s0.size = 682 := by simp only [s0, Exec.size_set, hs]
  have s0a : s0[453]! = StageB.one := by
    simp only [s0]; rw [get_set_ne _ _ _ _ (by omega), get_set_eq _ _ _ (by omega)]
  have s0b : s0[485]! = StageB.one := by
    simp only [s0]; rw [get_set_eq _ _ _ (by simp only [Exec.size_set]; omega)]
  have s0c : ∀ j, j ≠ 453 → j ≠ 485 → s0[j]! = s[j]! := fun j h1 h2 => by
    simp only [s0]; rw [get_set_ne _ _ _ _ (Ne.symm h2), get_set_ne _ _ _ _ (Ne.symm h1)]
  have r1 : Rep (2 + 0 * 0xffffffff00000001) StageB.one 1 := by simpa using rep_one
  have L := forIn_inv0 (fun b (y : Array ℕ) => y.size = 682 ∧ (∀ j, (j < 453 ∨ 517 ≤ j) → y[j]! = s[j]!) ∧
      (∀ z < 2 ^ (min b 5), Rep (2 + min b 5 * 0xffffffff00000001) y[453 + z]! (tab C (min b 5) z)) ∧
      (∀ z < 2 ^ (b - 5), Rep (2 + (b - 5) * 0xffffffff00000001) y[485 + z]!
        (tab (fun t => C (5 + t)) (b - 5) z)))
    ⟨s0z, fun j hj => s0c j (by omega) (by omega),
      fun z hz => by
        rw [show z = 0 by simpa using hz, Nat.add_zero, s0a]; simpa [tab] using r1,
      fun z hz => by
        rw [show z = 0 by simpa using hz, Nat.add_zero, s0b]; simpa [tab] using r1⟩ ?_ hx
  case refine_1 =>
    intro b y q hb ⟨g1, g2, g3, g4⟩ hq
    obtain ⟨a, ha, hq⟩ := run_bind_ok hq
    have hq := run_pure_ok hq
    subst hq
    have ha := double_run (once ha)
    have hco : StageB.T.coins b = 83 + b := wadd_lit (by omega)
    have hxv : y[83 + b]! = s[83 + b]! := g2 (83 + b) (by omega)
    simp only [read_eq, hco, hxv] at ha
    have hX : Rep 0xffffffff00000001 s[83 + b]! (C b) := ⟨hc b hb, rfl⟩
    refine ⟨_, rfl, ?_⟩
    by_cases h5 : b < 5
    · have hbase : wmul 32 (wdiv b 5) = 0 := by
        rw [show wdiv b 5 = 0 by unfold Tarn.wdiv; split_ifs <;> omega]; rfl
      have hsz : wshl (wmod b 5) 1 = 2 ^ b := by
        rw [show wmod b 5 = b by unfold Tarn.wmod; rw [if_neg (by decide)]; exact Nat.mod_eq_of_lt h5, wshl_eq b 1 (by omega), one_mul,
          Nat.mod_eq_of_lt (show 2 ^ b < 2 ^ 256 from Nat.pow_lt_pow_right (by norm_num) (by omega))]
      rw [hbase, hsz] at ha
      have mb : min b 5 = b := by omega
      have m1 : min (b + 1) 5 = b + 1 := by omega
      have pb : 2 ^ b ≤ 16 := by
        calc 2 ^ b ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 16 := by norm_num
      have hE : ∀ i < 2 ^ b, Rep (2 + b * 0xffffffff00000001) y[453 + 0 + i]! (tab C b i) := fun i hi => by
        have := g3 i (by rw [mb]; exact hi); rw [mb] at this; simpa using this
      have b4 : b ≤ 4 := by omega
      obtain ⟨a1, a2, a3⟩ := double_spec g1 (Or.inl rfl) (Nat.one_le_two_pow) pb
        (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b4) 2) (by norm_num)) hX hE ha
      refine ⟨a1, fun j hj => by rw [a2 j (by omega)]; exact g2 j hj, fun z hz => ?_, fun z hz => ?_⟩
      · rw [m1] at hz ⊢
        by_cases hzz : z < 2 ^ b
        · have := (a3 z hzz).1
          rw [Nat.add_zero] at this
          rw [tab_lo C b z hzz]
          exact this.mono (by ring_nf; omega)
        · obtain ⟨w, rfl⟩ : ∃ w, z = 2 ^ b + w := ⟨z - 2 ^ b, by omega⟩
          have hw : w < 2 ^ b := by rw [pow_succ] at hz; omega
          have := (a3 w hw).2
          rw [Nat.add_zero, Nat.add_assoc] at this
          rw [tab_hi C b w hw]
          exact this.mono (by omega)
      · have h0 : b + 1 - 5 = 0 := by omega
        rw [h0] at hz ⊢
        have hz0 : z = 0 := by simpa using hz
        subst hz0
        rw [a2 _ (by right; rw [Nat.add_zero]; omega)]
        have := g4 0 (by simp [show b - 5 = 0 by omega])
        rwa [show b - 5 = 0 by omega] at this
    · have hbase : wmul 32 (wdiv b 5) = 32 := by
        rw [show wdiv b 5 = 1 by unfold Tarn.wdiv; split_ifs <;> omega]; rfl
      have hsz : wshl (wmod b 5) 1 = 2 ^ (b - 5) := by
        rw [show wmod b 5 = b - 5 by unfold Tarn.wmod; rw [if_neg (by decide)]; omega, wshl_eq (b - 5) 1 (by omega), one_mul,
          Nat.mod_eq_of_lt (show 2 ^ (b - 5) < 2 ^ 256 from Nat.pow_lt_pow_right (by norm_num) (by omega))]
      rw [hbase, hsz] at ha
      have mb : min b 5 = 5 := by omega
      have m1 : min (b + 1) 5 = 5 := by omega
      have pb : 2 ^ (b - 5) ≤ 16 := by
        calc 2 ^ (b - 5) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 16 := by norm_num
      have hE : ∀ i < 2 ^ (b - 5), Rep (2 + (b - 5) * 0xffffffff00000001) y[453 + 32 + i]!
          (tab (fun t => C (5 + t)) (b - 5) i) := fun i hi => by
        have := g4 i hi; rwa [show 453 + 32 + i = 485 + i by omega]
      have b4 : b - 5 ≤ 4 := by omega
      obtain ⟨a1, a2, a3⟩ := double_spec g1 (Or.inr rfl) (Nat.one_le_two_pow) pb
        (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b4) 2) (by norm_num)) hX hE ha
      have e5 : 5 + (b - 5) = b := by omega
      refine ⟨a1, fun j hj => by rw [a2 j (by omega)]; exact g2 j hj, fun z hz => ?_, fun z hz => ?_⟩
      · rw [m1] at hz ⊢
        rw [a2 (453 + z) (by omega)]
        have := g3 z (by rw [mb]; exact hz); rwa [mb] at this
      · have h1 : b + 1 - 5 = (b - 5) + 1 := by omega
        rw [h1] at hz ⊢
        by_cases hzz : z < 2 ^ (b - 5)
        · have := (a3 z hzz).1
          rw [show 453 + 32 + z = 485 + z by omega] at this
          rw [tab_lo _ (b - 5) z hzz]
          simp only [e5]
          exact this.mono (by ring_nf; omega)
        · obtain ⟨w, rfl⟩ : ∃ w, z = 2 ^ (b - 5) + w := ⟨z - 2 ^ (b - 5), by omega⟩
          have hw : w < 2 ^ (b - 5) := by rw [pow_succ] at hz; omega
          have := (a3 w hw).2
          rw [show 453 + 32 + 2 ^ (b - 5) + w = 485 + (2 ^ (b - 5) + w) by omega] at this
          rw [tab_hi _ (b - 5) w hw]
          simp only [e5]
          exact this.mono (by omega)
  obtain ⟨l1, l2, l3, l4⟩ := L
  refine ⟨l1, l2, fun y hy => ⟨?_, ?_⟩⟩
  · have := l3 y (by simpa using hy); simpa using this
  · have := l4 y (by simpa using hy); simpa using this

theorem and124 : ∀ i < 32, wand (wmul 4 i) 124 = 4 * i := by decide

/-- **The fields of P which the functional reads**: the first 96 words and the
final polynomial. -/
theorem fields_spec {s t s' : Array ℕ} {cd : Call} (hs : s.size = 682)
    (e : StageB.Functional.fields s t cd = .ok s') :
    s'.size = 682 ∧ (∀ j < 96, s'[j]! = t[j]!) ∧ (∀ q < 128, s'[96 + q]! = t[146 + q]!) ∧
      ∀ j, 224 ≤ j → s'[j]! = s[j]! := by
  unfold StageB.Functional.fields at e
  obtain ⟨x, hx, e⟩ := run_bind_ok e
  obtain ⟨y, hy, e⟩ := run_bind_ok e
  have e := run_pure_ok e
  subst e
  have L1 := forIn_inv0 (fun i (z : Array ℕ) => z.size = 682 ∧ (∀ j < 4 * i, z[j]! = t[j]!) ∧
      ∀ j, 4 * i ≤ j → z[j]! = s[j]!) ⟨hs, fun _ h => absurd h (by omega), fun _ _ => rfl⟩ ?_ hx
  case refine_1 =>
    intro i z q hi ⟨g1, g2, g3⟩ hq
    have hq := run_pure_ok hq
    subst hq
    simp only [read_eq, and124 i (by omega), wadd_lit (show 1 + 4 * i < 2 ^ 256 by omega),
      wadd_lit (show 2 + 4 * i < 2 ^ 256 by omega), wadd_lit (show 3 + 4 * i < 2 ^ 256 by omega)]
    refine ⟨_, rfl, by simp only [Exec.size_set, g1], fun j hj => ?_, fun j hj => ?_⟩
    · simp only [get_set, Exec.size_set, g1]
      split_ifs <;> first | omega | (rename_i h; obtain ⟨rfl, -⟩ := h; rfl) | exact g2 j (by omega)
    · simp only [get_set, Exec.size_set, g1]
      split_ifs <;> first | omega | exact g3 j (by omega)
  obtain ⟨x1, x2, x3⟩ := L1
  have L2 := forIn_inv0 (fun i (z : Array ℕ) => z.size = 682 ∧ (∀ j < 96, z[j]! = t[j]!) ∧
      (∀ q < 4 * i, z[96 + q]! = t[146 + q]!) ∧ ∀ j, 96 + 4 * i ≤ j → z[j]! = s[j]!)
    ⟨x1, fun j hj => x2 j (by omega), fun _ h => absurd h (by omega), fun j hj => x3 j (by omega)⟩ ?_ hy
  case refine_1 =>
    intro i z q hi ⟨g1, g2, g3, g4⟩ hq
    have hq := run_pure_ok hq
    subst hq
    have tp : ∀ c, c < 4 → StageB.T.poly c = 96 + c := fun c hc => wadd_lit (by omega)
    have pp : ∀ c, c < 4 → StageB.P.poly c = 146 + c := fun c hc => wadd_lit (by omega)
    simp only [read_eq, and124 i (by omega), tp 0 (by decide), tp 1 (by decide), tp 2 (by decide),
      tp 3 (by decide), pp 0 (by decide), pp 1 (by decide), pp 2 (by decide), pp 3 (by decide),
      wadd_lit (show 96 + 0 + 4 * i < 2 ^ 256 by omega), wadd_lit (show 96 + 1 + 4 * i < 2 ^ 256 by omega),
      wadd_lit (show 96 + 2 + 4 * i < 2 ^ 256 by omega), wadd_lit (show 96 + 3 + 4 * i < 2 ^ 256 by omega),
      wadd_lit (show 146 + 0 + 4 * i < 2 ^ 256 by omega), wadd_lit (show 146 + 1 + 4 * i < 2 ^ 256 by omega),
      wadd_lit (show 146 + 2 + 4 * i < 2 ^ 256 by omega), wadd_lit (show 146 + 3 + 4 * i < 2 ^ 256 by omega)]
    refine ⟨_, rfl, by simp only [Exec.size_set, g1], fun j hj => ?_, fun q hq => ?_, fun j hj => ?_⟩
    · simp only [get_set, Exec.size_set, g1]
      split_ifs <;> first | omega | exact g2 j hj
    · simp only [get_set, Exec.size_set, g1]
      split_ifs with h1 h2 h3 h4 <;>
        first | omega | exact g3 q (by omega) |
          (obtain ⟨h, -⟩ := ‹_ ∧ _›; congr 1; omega)
    · simp only [get_set, Exec.size_set, g1]
      split_ifs <;> first | omega | exact g4 j (by omega)
  obtain ⟨y1, y2, y3, y4⟩ := L2
  exact ⟨y1, y2, y3, fun j hj => y4 j (by omega)⟩

end Refine.FunRow
