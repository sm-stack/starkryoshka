import Refine.FinalF
import Refine.Rep

/-!
# The round-zero terms of the final stage over `F` (Phase B7c, Leg C)

`rest_F`: the word `rest` that `Final.final` leaves (slot 97 after
`finalStage`) is, over `F`, the sum of `γ^(1+k) eqP(z_k) f(z_k^32)` over the
four round-zero points and of `γ^(5+k) eqP(x_k) f(x_k^32)` over the fourteen
round-zero draws, with `eqP(z) = prod_b (1 + c_b (z^(2^b) - 1))` over the
round-one coins and `f` the final polynomial.
-/

namespace Refine.RestF

open Tarn Tarn.Surface Refine.Exec StageB.Bounds Finset Refine.Raw

attribute [local irreducible] StageB.times StageB.sub StageB.times1

/-- `prod_b (1 + c_b (z^(2^b) - 1))` over five coins. -/
noncomputable def eP (C : Nat → F) (z : F) : F := ∏ b ∈ range 5, (1 + C b * (z ^ 2 ^ b - 1))

/-- The final polynomial at `y`. -/
noncomputable def fP (T : Nat → F) (y : F) : F := ∑ q ∈ range 128, T q * y ^ q

theorem eqPowers_ok (t : Array Nat) (z : Nat) (cd : Call) : ∃ r, StageB.Final.eqPowers t z cd = .ok r := by
  unfold StageB.Final.eqPowers StdDo.run
  delta StdDo.Action
  simp only [bind, pure, StdDo.run, Pure.runIf, seq_run, ret_run, throw, throwThe, forIn,
    forLoop_run, finish_run, bind_ok_step, keccakPacked_run, loadWord_eq, read_eq,
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  obtain ⟨t, ht⟩ := loopExc_total (ε := List Nat) _ 5 (StageB.one, z)
  rw [ht]
  exact ⟨_, rfl⟩

theorem eqPowers1_ok (t : Array Nat) (z : Nat) (cd : Call) : ∃ r, StageB.Final.eqPowers1 t z cd = .ok r := by
  unfold StageB.Final.eqPowers1 StdDo.run
  delta StdDo.Action
  simp only [bind, pure, StdDo.run, Pure.runIf, seq_run, ret_run, throw, throwThe, forIn,
    forLoop_run, finish_run, bind_ok_step, keccakPacked_run, loadWord_eq, read_eq,
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  obtain ⟨t, ht⟩ := loopExc_total (ε := List Nat) _ 5 (StageB.one, z)
  rw [ht]
  exact ⟨_, rfl⟩

theorem coins_ix (b : Nat) (hb : b < 5) : StageB.P.coins (wadd 5 b) = 88 + b := by
  rw [wadd_lit (show 5 + b < 2 ^ 256 by omega)]
  show wadd 83 (5 + b) = 88 + b
  rw [wadd_lit (by omega)]; omega

theorem eqPowers_F {t : Array Nat} {z r : Nat} {C : Nat → F} {cd : Call} (hz : Lim 0xffffffff00000001 z)
    (hc : ∀ b < 5, Rep 0xffffffff00000001 t[88 + b]! (C b)) (e : StageB.Final.eqPowers t z cd = .ok r) :
    Rep 0xffffffff00000001 r (eP C (toF z)) := by
  unfold StageB.Final.eqPowers at e
  obtain ⟨A, h1, e⟩ := run_bind_ok e
  have e := run_pure_ok e
  subst e
  have L := forIn_inv0 (fun b (st : Nat × Nat) =>
      Rep 0xffffffff00000001 st.1 (∏ b' ∈ range b, (1 + C b' * (toF z ^ 2 ^ b' - 1))) ∧
      Rep 0xffffffff00000001 st.2 (toF z ^ 2 ^ b))
    ⟨by simpa using rep_one.mono (show 2 ≤ 0xffffffff00000001 by norm_num), ⟨hz, by simp⟩⟩
    ?_ h1
  case refine_1 =>
    intro b st q hb ⟨g1, g2⟩ hq
    have hq := run_pure_ok hq
    subst hq
    refine ⟨_, rfl, ?_⟩
    simp only [read_eq, coins_ix b hb]
    refine ⟨(rep_times g1 (rep_wadd rep_one (rep_times (hc b hb) (rep_sub g2 rep_one (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)) (by norm_num)) (by norm_num) (by norm_num)).congr ?_,
      (rep_times g2 g2 (by norm_num) (by norm_num)).congr ?_⟩
    · rw [prod_range_succ]
    · rw [pow_succ, pow_mul]; ring
  exact L.1

theorem eqPowers1_F {t : Array Nat} {x r : Nat} {C : Nat → F} {cd : Call} (hx : x < StageB.p)
    (hc : ∀ b < 5, Rep 0xffffffff00000001 t[88 + b]! (C b)) (e : StageB.Final.eqPowers1 t x cd = .ok r) :
    Rep 0xffffffff00000001 r (eP C (x : F)) := by
  unfold StageB.Final.eqPowers1 at e
  obtain ⟨A, h1, e⟩ := run_bind_ok e
  have e := run_pure_ok e
  subst e
  have L := forIn_inv0 (fun b (st : Nat × Nat) =>
      Rep 0xffffffff00000001 st.1 (∏ b' ∈ range b, (1 + C b' * ((x : F) ^ 2 ^ b' - 1))) ∧
      st.2 < StageB.p ∧ (st.2 : F) = (x : F) ^ 2 ^ b)
    ⟨by simpa using rep_one.mono (show 2 ≤ 0xffffffff00000001 by norm_num), hx, by simp⟩ ?_ h1
  case refine_1 =>
    intro b st q hb ⟨g1, g2, g3⟩ hq
    have hq := run_pure_ok hq
    subst hq
    refine ⟨_, rfl, ?_⟩
    simp only [read_eq, coins_ix b hb]
    have hy : wsub (wadd st.2 StageB.p) 1 = st.2 + StageB.p - 1 := by
      rw [wadd_lit (by unfold StageB.p at g2 ⊢; omega)]; unfold Tarn.wsub; unfold StageB.p at g2 ⊢; omega
    have hk : st.2 + StageB.p - 1 < 0x100000000000000000000 := by unfold StageB.p at g2 ⊢; omega
    have hcast : ((st.2 + StageB.p - 1 : Nat) : F) = (st.2 : F) - 1 := by
      rw [Nat.cast_sub (by unfold StageB.p; omega), Nat.cast_add, p_eq, natCast_p,
        add_zero, Nat.cast_one]
    rw [hy]
    refine ⟨(rep_times g1 (rep_wadd rep_one (rep_times1 (hc b hb) (by norm_num) hk) (by norm_num)) (by norm_num)
      (by norm_num)).congr ?_, mulmod_lt _ _, ?_⟩
    · rw [prod_range_succ, hcast, g3]
    · rw [cast_mulmod, g3, pow_succ, pow_mul]; ring
  exact L.1

theorem x32_lt (x : Nat) : x32 x < StageB.p := mulmod_lt _ _

theorem cast_x32 (x : Nat) : ((x32 x : Nat) : F) = (x : F) ^ 32 := by
  unfold x32; simp only [cast_mulmod]; ring

theorem evW_lim {s : Array ℕ} {c : ℕ → ℕ} {x : ℕ} {cd : Call} (hs : 264 ≤ s.size) (hx : x < StageB.p)
    (hpk : ∀ q, q < 128 → s[2 * q]! = pk0 (c q) ∧ s[2 * q + 1]! = pk1 (c q))
    (hc : ∀ q, q < 128 → l0 (c q) < 2 ^ 64) : Lim 0xffffffff00000001 (evW s x cd) := by
  rw [evW_eq hs hx hpk hc]
  have l : (hornerG c (powX x) 16).1 < 0xffffffff00000001 ∧ (hornerG c (powX x) 16).2.1 < 0xffffffff00000001 ∧
      (hornerG c (powX x) 16).2.2 < 0xffffffff00000001 := gstep_lt c (powX x) 15 (hornerG c (powX x) 15)
  rw [or3 (by have := l.1; omega) (by have := l.2.1; omega) (by have := l.2.2; omega)]
  exact lim_reg l.1 l.2.1 l.2.2 (by norm_num)

/-- **The round-zero terms of the final stage over `F`.** -/
theorem rest_F {tf t2 : Array ℕ} {cd : Call} (ht : tf.size = 274)
    (e : StageB.finalStage tf cd = .ok t2)
    (hpoly : ∀ q < 128, Lim 0x10000000000000000 tf[146 + q]!)
    (hg : Lim 0xffffffff00000001 tf[98]!)
    (hz : ∀ k < 4, Lim 0xffffffff00000001 tf[104 + k]!)
    (hx : ∀ k < 14, tf[112 + k]! < StageB.p)
    (hc : ∀ b < 5, Lim 0xffffffff00000001 tf[88 + b]!) :
    Rep (1 + 18 * 0xffffffff00000001) t2[97]!
      (∑ k ∈ range 4, toF tf[98]! ^ (1 + k) * eP (fun b => toF tf[88 + b]!) (toF tf[104 + k]!) *
          fP (fun q => toF tf[146 + q]!) (toF tf[104 + k]! ^ 32) +
        ∑ k ∈ range 14, toF tf[98]! ^ (5 + k) * eP (fun b => toF tf[88 + b]!) (tf[112 + k]! : F) *
          fP (fun q => toF tf[146 + q]!) ((tf[112 + k]! : F) ^ 32)) := by
  obtain ⟨r, hr, rfl⟩ := Raw.finalStage_spec e
  obtain ⟨s1, s2, g, rr, h1, h2, h3, rfl⟩ := Raw.final_spec hr
  obtain ⟨f1, f2, -, f4, -⟩ := Raw.fields_spec (by simp) h1
  obtain ⟨v1, v2, v3⟩ := Raw.evaluate_spec f1 h2
  rw [get_set_eq _ _ _ (by simp [ht]), get_set_eq _ _ _ (by simp [v1])]
  rw [(Raw.checks_spec h3).2]
  set γ := toF tf[98]!
  set C : ℕ → F := fun b => toF tf[88 + b]!
  set T : ℕ → F := fun q => toF tf[146 + q]!
  have hcoef : ∀ j < 128, Tarn.wshr 160 tf[146 + j]! < 0x10000000000000000 ∧
      Tarn.wand (Tarn.wshr 80 tf[146 + j]!) StageB.lane < 0x10000000000000000 ∧
      Tarn.wand tf[146 + j]! StageB.lane < 0x10000000000000000 ∧
      s2[2 * j]! = StageB.lane0 (Tarn.wshr 160 tf[146 + j]!) (Tarn.wand (Tarn.wshr 80 tf[146 + j]!) StageB.lane) ∧
      s2[2 * j + 1]! = StageB.lane2 (Tarn.wand tf[146 + j]! StageB.lane) (Tarn.wand (Tarn.wshr 80 tf[146 + j]!) StageB.lane) :=
    fun j hj => by
      refine ⟨(hpoly j hj).1, by rw [wand_lane]; exact Nat.mod_lt _ (by decide),
        by rw [wand_lane]; exact Nat.mod_lt _ (by decide), ?_, ?_⟩
      · rw [v3 _ (Or.inl (by omega))]; exact (f2 j hj).1
      · rw [v3 _ (Or.inl (by omega))]; exact (f2 j hj).2
  have hat : ∀ w, Lim 0xffffffff00000001 w → Rep 0xffffffff00000001 (Raw.at3v s2 w cd) (fP T (toF w)) := by
    intro w hw
    obtain ⟨a, ha⟩ := at3_ok s2 w cd
    unfold Raw.at3v; rw [Raw.pv_of ha]
    obtain ⟨l, ta⟩ := at3_spec _ _ _ hcoef hw ha
    refine ⟨l, ta.trans (sum_congr rfl fun q hq => ?_)⟩
    rw [coef, toF_lanes (hpoly q (mem_range.1 hq))]
  have hcR : ∀ b < 5, Rep 0xffffffff00000001 tf[88 + b]! (C b) := fun b hb => ⟨hc b hb, rfl⟩
  have heq : ∀ z, Lim 0xffffffff00000001 z → Rep 0xffffffff00000001 (Raw.eqPv tf z cd) (eP C (toF z)) := by
    intro z hz
    obtain ⟨a, ha⟩ := eqPowers_ok tf z cd
    unfold Raw.eqPv; rw [Raw.pv_of ha]; exact eqPowers_F hz hcR ha
  have heq1 : ∀ x, x < StageB.p → Rep 0xffffffff00000001 (Raw.eqP1v tf x cd) (eP C (x : F)) := by
    intro x hx
    obtain ⟨a, ha⟩ := eqPowers1_ok tf x cd
    unfold Raw.eqP1v; rw [Raw.pv_of ha]; exact eqPowers1_F hx hcR ha
  have hG : Rep 0xffffffff00000001 tf[98]! γ := ⟨hg, rfl⟩
  have Z : ∀ k ≤ 4, Rep 0xffffffff00000001 (Raw.rz s2 tf cd k).1 (γ ^ (k + 1)) ∧
      Rep (1 + k * 0xffffffff00000001) (Raw.rz s2 tf cd k).2
        (∑ k' ∈ range k, γ ^ (1 + k') * eP C (toF tf[104 + k']!) * fP T (toF tf[104 + k']! ^ 32)) := by
    intro k
    induction k with
    | zero => intro _; simp only [Raw.rz]; exact ⟨hG.congr (by ring), by simpa using rep_zero⟩
    | succ k ih =>
      intro hk
      obtain ⟨i1, i2⟩ := ih (by omega)
      have hzk : Rep 0xffffffff00000001 tf[104 + k]! (toF tf[104 + k]!) := ⟨hz k (by omega), rfl⟩
      have r2 := rep_times hzk hzk (by norm_num) (by norm_num)
      have r4 := rep_times r2 r2 (by norm_num) (by norm_num)
      have r8 := rep_times r4 r4 (by norm_num) (by norm_num)
      have r16 := rep_times r8 r8 (by norm_num) (by norm_num)
      have r32 := rep_times r16 r16 (by norm_num) (by norm_num)
      have r32' := r32.congr (show _ = toF tf[104 + k]! ^ 32 by ring)
      have ha := hat _ r32'.1
      rw [r32'.2] at ha
      have term := rep_times (rep_times i1 (heq _ (hz k (by omega))) (by norm_num) (by norm_num)) ha
        (by norm_num) (by norm_num)
      refine ⟨(rep_times i1 hG (by norm_num) (by norm_num)).congr (by ring), ?_⟩
      have := rep_wadd i2 term (by nlinarith)
      refine (this.mono (by nlinarith)).congr ?_
      rw [sum_range_succ]
      ring
  obtain ⟨z1, z2⟩ := Z 4 le_rfl
  have X : ∀ k ≤ 14, Rep 0xffffffff00000001 (Raw.rx s2 tf cd (Raw.rz s2 tf cd 4) k).1 (γ ^ (k + 5)) ∧
      Rep (1 + (4 + k) * 0xffffffff00000001) (Raw.rx s2 tf cd (Raw.rz s2 tf cd 4) k).2
        (∑ k' ∈ range 4, γ ^ (1 + k') * eP C (toF tf[104 + k']!) * fP T (toF tf[104 + k']! ^ 32) +
          ∑ k' ∈ range k, γ ^ (5 + k') * eP C (tf[112 + k']! : F) * fP T ((tf[112 + k']! : F) ^ 32)) := by
    intro k
    induction k with
    | zero => intro _; simp only [Raw.rx]; exact ⟨z1.congr (by ring), by simpa using z2⟩
    | succ k ih =>
      intro hk
      obtain ⟨i1, i2⟩ := ih (by omega)
      have hv : s2[298 + k]! = evW s1 (x32 tf[112 + k]!) cd := by
        rw [show 298 + k = 288 + (10 + k) by omega, v2 _ (by omega), show 264 + (10 + k) = 274 + k by omega,
          f4 k (by omega)]
      have hpk : ∀ q, q < 128 → s1[2 * q]! = pk0 tf[146 + q]! ∧ s1[2 * q + 1]! = pk1 tf[146 + q]! := f2
      have hl : ∀ q, q < 128 → l0 tf[146 + q]! < 2 ^ 64 ∧ l1 tf[146 + q]! < 2 ^ 64 ∧ l2 tf[146 + q]! < 2 ^ 64 :=
        fun q hq => ⟨(hpoly q hq).1, (hpoly q hq).2.1, (hpoly q hq).2.2⟩
      have hE : Rep 0xffffffff00000001 s2[298 + k]! (fP T ((tf[112 + k]! : F) ^ 32)) := by
        rw [hv]
        refine ⟨evW_lim (c := fun q => tf[146 + q]!) (by omega) (x32_lt _) hpk (fun q hq => (hl q hq).1), ?_⟩
        rw [toF_evW (c := fun q => tf[146 + q]!) (by omega) (x32_lt _) hpk hl, cast_x32]
        rfl
      have term := rep_times (rep_times i1 (heq1 _ (hx k (by omega))) (by norm_num) (by norm_num)) hE
        (by norm_num) (by norm_num)
      refine ⟨(rep_times i1 hG (by norm_num) (by norm_num)).congr (by ring), ?_⟩
      have := rep_wadd i2 term (by nlinarith)
      refine (this.mono (by nlinarith)).congr ?_
      rw [sum_range_succ _ k]
      ring
  exact ((X 14 le_rfl).2).congr rfl

end Refine.RestF
