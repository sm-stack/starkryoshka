import Refine.FunQuery
import Refine.FunR1
import Refine.FunLin
import Refine.ProjK

/-!
# The functional over `F` (Phase B7c, Leg C)

`project_spec`: `Functional.project` leaves in `value` the 89 openings at
the row kernels plus `FunF.claimsF` at the row weights `g10` of the coins
and the final polynomial entries.
-/

namespace Refine.FunProj

open Tarn Tarn.Surface Refine.Exec StageB.Bounds Finset Refine.FunCol Refine.FunRow Refine.FunClaim
  Refine.FunQuery

attribute [local irreducible] StageB.times StageB.sub StageB.wsub StageB.times1 StageB.sum2 StageB.square
  StageB.triple StageB.mulU

/-- The two row tables multiply to the ten-bit `eq` weight. -/
theorem tab_g10 (C : Nat → F) (a : Nat) :
    tab C 5 (a % 32) * tab (fun t => C (5 + t)) 5 (a / 32 % 32) = ProjK.g10 C a := by
  unfold tab ProjK.g10
  rw [show (10 : Nat) = 5 + 5 from rfl, prod_range_add]
  congr 1
  · refine prod_congr rfl fun t ht => ?_
    have := mem_range.1 ht
    rw [show (32 : Nat) = 2 ^ 5 from rfl, Nat.testBit_mod_two_pow]
    simp [this]
  · refine prod_congr rfl fun t ht => ?_
    have := mem_range.1 ht
    rw [show (32 : Nat) = 2 ^ 5 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    simp [this, Nat.add_comm t 5]

theorem colSum_eq {δ : F} {T T' : Nat → F} (hT : ∀ q < 128, T q = T' q) {n h : Nat} (hn : n ≤ 64)
    (hh : h < 2) : FunF.colSum δ T n h = FunF.colSum δ T' n h := by
  unfold FunF.colSum
  exact sum_congr rfl fun c hc => by rw [hT _ (by have := mem_range.1 hc; omega)]

/-- **The openings split into the four kernel groups** of `project`. -/
theorem open_split (δ : F) (T : Nat → F) (K : Nat → Bool → F) :
    ∑ i ∈ range 89, δ ^ i * (K (Sel.kOf i) false * T (2 * Sel.colOf i) +
        K (Sel.kOf i) true * T (2 * Sel.colOf i + 1)) =
      (K 0 false * FunF.colSum δ T 64 0 + K 0 true * FunF.colSum δ T 64 1) +
      (K 1 false * FunF.colSum δ T 16 0 + K 1 true * FunF.colSum δ T 16 1) * δ ^ 64 +
      (K 1 false * (FunF.colSum δ T 58 0 - FunF.colSum δ T 54 0) +
        K 1 true * (FunF.colSum δ T 58 1 - FunF.colSum δ T 54 1)) * δ ^ 26 +
      (K 3 false * (FunF.colSum δ T 53 0 - FunF.colSum δ T 48 0) +
        K 3 true * (FunF.colSum δ T 53 1 - FunF.colSum δ T 48 1)) * δ ^ 36 := by
  have dsub : ∀ (a b h : Nat), FunF.colSum δ T (a + b) h - FunF.colSum δ T a h =
      ∑ x ∈ range b, δ ^ (a + x) * T (h + 2 * (a + x)) := fun a b h => by
    show FunF.colSum δ T (a + b) h - FunF.colSum δ T a h = _
    unfold FunF.colSum; rw [sum_range_add]; ring
  rw [dsub 54 4 0, dsub 54 4 1, dsub 48 5 0, dsub 48 5 1]
  have h89 : ∀ f : Nat → F, ∑ i ∈ range 89, f i = ∑ x ∈ range 64, f x + ∑ x ∈ range 16, f (64 + x) +
      ∑ x ∈ range 4, f (64 + 16 + x) + ∑ x ∈ range 5, f (64 + 16 + 4 + x) := fun f => by
    rw [← sum_range_add, ← sum_range_add, ← sum_range_add]
  have p1 : ∑ x ∈ range 64, δ ^ x * (K (Sel.kOf x) false * T (2 * Sel.colOf x) +
      K (Sel.kOf x) true * T (2 * Sel.colOf x + 1)) = K 0 false * FunF.colSum δ T 64 0 + K 0 true * FunF.colSum δ T 64 1 := by
    unfold FunF.colSum; rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have := mem_range.1 hx
    have hk : Sel.kOf x = 0 := by unfold Sel.kOf; split_ifs <;> omega
    have hc : Sel.colOf x = x := by unfold Sel.colOf; split_ifs <;> omega
    rw [hk, hc, Nat.zero_add, show 1 + 2 * x = 2 * x + 1 by omega]; ring
  have p2 : ∑ x ∈ range 16, δ ^ (64 + x) * (K (Sel.kOf (64 + x)) false * T (2 * Sel.colOf (64 + x)) +
      K (Sel.kOf (64 + x)) true * T (2 * Sel.colOf (64 + x) + 1)) =
      (K 1 false * FunF.colSum δ T 16 0 + K 1 true * FunF.colSum δ T 16 1) * δ ^ 64 := by
    unfold FunF.colSum; rw [mul_sum, mul_sum, ← sum_add_distrib, sum_mul]
    refine sum_congr rfl fun x hx => ?_
    have := mem_range.1 hx
    have hk : Sel.kOf (64 + x) = 1 := by unfold Sel.kOf; split_ifs <;> omega
    have hc : Sel.colOf (64 + x) = x := by unfold Sel.colOf; split_ifs <;> omega
    rw [hk, hc, Nat.zero_add, show 1 + 2 * x = 2 * x + 1 by omega, pow_add]; ring
  have p3 : ∑ x ∈ range 4, δ ^ (64 + 16 + x) * (K (Sel.kOf (64 + 16 + x)) false * T (2 * Sel.colOf (64 + 16 + x)) +
      K (Sel.kOf (64 + 16 + x)) true * T (2 * Sel.colOf (64 + 16 + x) + 1)) =
      (K 1 false * ∑ x ∈ range 4, δ ^ (54 + x) * T (0 + 2 * (54 + x)) +
        K 1 true * ∑ x ∈ range 4, δ ^ (54 + x) * T (1 + 2 * (54 + x))) * δ ^ 26 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, sum_mul]
    refine sum_congr rfl fun x hx => ?_
    have := mem_range.1 hx
    have hk : Sel.kOf (64 + 16 + x) = 1 := by unfold Sel.kOf; split_ifs <;> omega
    have hc : Sel.colOf (64 + 16 + x) = 54 + x := by unfold Sel.colOf; split_ifs <;> omega
    rw [hk, hc, Nat.zero_add, show 1 + 2 * (54 + x) = 2 * (54 + x) + 1 by omega,
      show 64 + 16 + x = (54 + x) + 26 by omega, pow_add]; ring
  have p4 : ∑ x ∈ range 5, δ ^ (64 + 16 + 4 + x) * (K (Sel.kOf (64 + 16 + 4 + x)) false *
      T (2 * Sel.colOf (64 + 16 + 4 + x)) + K (Sel.kOf (64 + 16 + 4 + x)) true * T (2 * Sel.colOf (64 + 16 + 4 + x) + 1)) =
      (K 3 false * ∑ x ∈ range 5, δ ^ (48 + x) * T (0 + 2 * (48 + x)) +
        K 3 true * ∑ x ∈ range 5, δ ^ (48 + x) * T (1 + 2 * (48 + x))) * δ ^ 36 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, sum_mul]
    refine sum_congr rfl fun x hx => ?_
    have := mem_range.1 hx
    have hk : Sel.kOf (64 + 16 + 4 + x) = 3 := by unfold Sel.kOf; split_ifs <;> omega
    have hc : Sel.colOf (64 + 16 + 4 + x) = 48 + x := by unfold Sel.colOf; split_ifs <;> omega
    rw [hk, hc, Nat.zero_add, show 1 + 2 * (48 + x) = 2 * (48 + x) + 1 by omega,
      show 64 + 16 + 4 + x = (48 + x) + 36 by omega, pow_add]; ring
  rw [h89, p1, p2, p3, p4]

theorem gR_eq {S : Array Nat} {c : Nat → F}
    (h : ∀ y < 32, Rep (2 + 5 * 0xffffffff00000001) S[453 + y]! (tab c 5 y) ∧
      Rep (2 + 5 * 0xffffffff00000001) S[485 + y]! (tab (fun t => c (5 + t)) 5 y)) (a : Nat) :
    gR S a = ProjK.g10 c a := by
  unfold gR
  rw [(rep_times (h _ (Nat.mod_lt _ (by decide))).1 (h _ (Nat.mod_lt _ (by decide))).2 (by norm_num)
    (by norm_num)).2, tab_g10]

theorem tKer (k : Nat) : StageB.T.ker k = wadd 353 k := rfl
theorem tSlot : StageB.T.slot = 93 := rfl
theorem tMode : StageB.T.mode = 1 := rfl

theorem lastOf_le (i : Nat) (hi : i < 9) : lastOf i ≤ 64 := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ := lastOf_vals
  interval_cases i <;> omega

theorem project_spec {s t s' : Array Nat} {cd : Call} (hs : s.size = 682)
    (hm : t[1]! ≤ 1) (hd : Lim 0xffffffff00000001 t[2]!)
    (hpt : ∀ b ≤ 10, Lim 0xffffffff00000001 t[3 + b]!)
    (hpub : ∀ i < 69, Lim 0xffffffff00000001 t[14 + i]!)
    (hc : ∀ b < 10, Lim 0xffffffff00000001 t[83 + b]!)
    (hslot : Rep 0xffffffff00000001 t[93]! (toF t[2]! ^ 1768))
    (hpoly : ∀ q < 128, Lim 0x10000000000000000 t[146 + q]!)
    (e : StageB.Functional.project s t cd = .ok s') :
    Rep (160 * 0xffffffff00000001) s'[0]!
      (∑ i ∈ range 89, toF t[2]! ^ i *
          (Sel.kern (Sel.kOf i) (fun b => toF t[3 + b]!) (fun b => toF t[83 + b]!) false *
              toF t[146 + 2 * Sel.colOf i]! +
            Sel.kern (Sel.kOf i) (fun b => toF t[3 + b]!) (fun b => toF t[83 + b]!) true *
              toF t[146 + (2 * Sel.colOf i + 1)]!) +
        FunF.claimsF t[1]! (fun k => toF t[14 + k]!) (toF t[2]!) (ProjK.g10 (fun b => toF t[83 + b]!))
          (fun q => toF t[146 + q]!)) := by
  set δ := toF t[2]! with hδ
  set r : Nat → F := fun b => toF t[3 + b]! with hrd
  set c : Nat → F := fun b => toF t[83 + b]! with hcd
  set pb : Nat → F := fun k => toF t[14 + k]! with hpbd
  set T : Nat → F := fun q => toF t[146 + q]! with hTd
  unfold StageB.Functional.project at e
  obtain ⟨S1, h1, e⟩ := run_bind_ok e
  obtain ⟨F1, F2, F3, F4⟩ := fields_spec hs (once h1)
  obtain ⟨S2, h2, e⟩ := run_bind_ok e
  obtain ⟨C1, C2, C3, C4, C5, C6⟩ := columnSums_spec F1 (by rw [F2 2 (by decide)]; exact hd)
    (fun q hq => by rw [F3 q hq]; exact hpoly q hq) (once h2)
  obtain ⟨S3, h3, e⟩ := run_bind_ok e
  have hr : ∀ b, b ≤ 10 → Rep 0xffffffff00000001 S2[3 + b]! (r b) := fun b hb => by
    rw [C2 _ (by omega), F2 _ (by omega)]; exact ⟨hpt b hb, rfl⟩
  have hcc : ∀ b, b < 10 → Rep 0xffffffff00000001 S2[83 + b]! (c b) := fun b hb => by
    rw [C2 _ (by omega), F2 _ (by omega)]; exact ⟨hc b hb, rfl⟩
  obtain ⟨K1, K2, K3⟩ := FunR.kern_F C1 (once h3) r c hr hcc
  obtain ⟨A, h4, e⟩ := run_bind_ok e
  obtain ⟨S5, h5, e⟩ := run_bind_ok e
  obtain ⟨S6, h6, e⟩ := run_bind_ok e
  obtain ⟨S7, h7, e⟩ := run_bind_ok e
  have e := run_pure_ok e
  subst e
  have e5 := once h5
  have e6 := once h6
  have e7 := once h7
  have hM : S1[1]! = t[1]! := F2 1 (by decide)
  have hM1 : S1[1]! ≤ 1 := hM ▸ hm
  simp (disch := omega) only [read_eq, tValue, tSlot, tMode, tPack, tPoly, tDp, wadd_lit, wmul_lit,
    Nat.add_zero, h485] at e5 e6 e7
  simp only [hM] at e5 e6 e7
  set m := t[1]! with hmd
  have hd1 : toF S1[2]! = δ := by rw [F2 2 (by decide)]
  have hTT : ∀ q < 128, colT S1 q = T q := fun q hq => by unfold colT; rw [F3 q hq]
  -- the kernel loop
  have hK : ∀ i < 3, ∀ h < 2, Rep 0xffffffff00000001 S3[385 + 2 * i + h]!
      (Sel.kern (FunW.kkW i) r c (decide (h = 1))) := fun i hi h hh => by
    rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl
    · have := K3 i hi false; simpa using this
    · have := K3 i hi true; simpa using this
  have hcs : ∀ i < 9, ∀ h < 2, Rep (1 + 9 * 0xffffffff00000001) S3[517 + 2 * lastOf i + h]!
      (FunF.colSum δ T (lastOf i) h) := fun i hi h hh => by
    rw [K2 _ (by omega)]
    have := C5 i hi h hh
    rwa [hd1, colSum_eq hTT (lastOf_le i hi) hh] at this
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8⟩ := lastOf_vals
  obtain ⟨k0, k1, k2⟩ := FunR.kk_vals
  set Kf : Nat → Nat → F := fun k h => Sel.kern k r c (decide (h = 1)) with hKf
  have P4 := forIn_inv0 (fun h (st : Nat × Nat × Nat × Nat) =>
      Rep ((1 + h) * 0xffffffff00000001) st.1 (∑ h' ∈ range h, Kf 0 h' * FunF.colSum δ T 64 h') ∧
      Rep ((1 + h) * 0xffffffff00000001) st.2.1 (∑ h' ∈ range h, Kf 1 h' * FunF.colSum δ T 16 h') ∧
      Rep ((1 + h) * 0xffffffff00000001) st.2.2.1
        (∑ h' ∈ range h, Kf 1 h' * (FunF.colSum δ T 58 h' - FunF.colSum δ T 54 h')) ∧
      Rep ((1 + h) * 0xffffffff00000001) st.2.2.2
        (∑ h' ∈ range h, Kf 3 h' * (FunF.colSum δ T 53 h' - FunF.colSum δ T 48 h')))
    (by simp only [sum_range_zero, Nat.add_zero, Nat.one_mul]
        exact ⟨rep_zero.mono (by norm_num), rep_zero.mono (by norm_num), rep_zero.mono (by norm_num),
          rep_zero.mono (by norm_num)⟩) ?_ h4
  case refine_1 =>
    intro h ⟨a1, a2, a3, a4⟩ q hh ⟨g1, g2, g3, g4⟩ hq
    dsimp only at g1 g2 g3 g4
    have hq := run_pure_ok hq
    subst hq
    refine ⟨_, rfl, ?_⟩
    simp (disch := omega) only [read_eq, tKer, tSum, wadd_lit]
    have rk0 : Rep 0xffffffff00000001 S3[353 + (32 + h)]! (Kf 0 h) := by
      have := hK 0 (by decide) h hh; rwa [k0, show 385 + 2 * 0 + h = 353 + (32 + h) by omega] at this
    have rk1 : Rep 0xffffffff00000001 S3[353 + (34 + h)]! (Kf 1 h) := by
      have := hK 1 (by decide) h hh; rwa [k1, show 385 + 2 * 1 + h = 353 + (34 + h) by omega] at this
    have rk3 : Rep 0xffffffff00000001 S3[353 + (36 + h)]! (Kf 3 h) := by
      have := hK 2 (by decide) h hh; rwa [k2, show 385 + 2 * 2 + h = 353 + (36 + h) by omega] at this
    have cs : ∀ i n o, i < 9 → lastOf i = n → 517 + 2 * n + h = 517 + (o + h) →
        Rep (1 + 9 * 0xffffffff00000001) S3[517 + (o + h)]! (FunF.colSum δ T n h) := fun i n o hi hn ho => by
      have := hcs i hi h hh; rwa [hn, ho] at this
    have c64 := cs 8 64 128 (by decide) l8 (by omega)
    have c16 := cs 2 16 32 (by decide) l2 (by omega)
    have c58 := cs 7 58 116 (by decide) l7 (by omega)
    have c54 := cs 6 54 108 (by decide) l6 (by omega)
    have c53 := cs 5 53 106 (by decide) l5 (by omega)
    have c48 := cs 4 48 96 (by decide) l4 (by omega)
    have bnd : (1 + h) * 0xffffffff00000001 + 0xffffffff00000001 ≤ 0x100000000000000000000 :=
      Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (show 1 + h ≤ 2 by omega)) _) (by norm_num)
    have eb : (1 + h) * 0xffffffff00000001 + 0xffffffff00000001 = (1 + (h + 1)) * 0xffffffff00000001 := by ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ((rep_wadd g1 (rep_times rk0 c64 (by norm_num) (by norm_num)) bnd).mono (le_of_eq eb)).congr ?_
      rw [sum_range_succ]
    · refine ((rep_wadd g2 (rep_times rk1 c16 (by norm_num) (by norm_num)) bnd).mono (le_of_eq eb)).congr ?_
      rw [sum_range_succ]
    · refine ((rep_wadd g3 (rep_times rk1 (rep_wsub c58 c54 (by norm_num) (by norm_num)) (by norm_num)
        (by norm_num)) bnd).mono (le_of_eq eb)).congr ?_
      rw [sum_range_succ]
    · refine ((rep_wadd g4 (rep_times rk3 (rep_wsub c53 c48 (by norm_num) (by norm_num)) (by norm_num)
        (by norm_num)) bnd).mono (le_of_eq eb)).congr ?_
      rw [sum_range_succ]
  obtain ⟨A1, A2, A3, A4⟩ := P4
  -- the opening value
  have dp3 : ∀ c' < 65, Rep 0xffffffff00000001 S3[224 + c']! (δ ^ c') := fun c' hc' => by
    rw [K2 _ (by omega), ← hd1]; exact C4 c' hc'
  have rV := rep_wadd (rep_wadd (rep_wadd A1 (rep_times A2 (dp3 64 (by decide)) (by norm_num) (by norm_num))
    (by norm_num)) (rep_times A3 (dp3 26 (by decide)) (by norm_num) (by norm_num)) (by norm_num))
    (rep_times A4 (dp3 36 (by decide)) (by norm_num) (by norm_num)) (by norm_num)
  generalize hV : wadd (wadd (wadd A.1 (StageB.Functional.mul A.2.1 S3[224 + 64]!))
    (StageB.Functional.mul A.2.2.1 S3[224 + 26]!)) (StageB.Functional.mul A.2.2.2 S3[224 + 36]!) = V at e5
  simp only [StageB.Functional.mul] at hV
  rw [hV] at rV
  have z3 : S3.size = 682 := K1
  have fr4 : ∀ j, j ≠ 0 → (S3.set! 0 V)[j]! = S3[j]! := fun j hj => get_set_ne _ _ _ _ (Ne.symm hj)
  -- the row tables
  obtain ⟨R1, R2, R3⟩ := rowTable_spec (by simp only [Exec.size_set, z3])
    (fun t' ht => by rw [fr4 _ (by omega), K2 _ (by omega), C2 _ (by omega), F2 _ (by omega)]; exact hc t' ht) e5
  have hC4 : ∀ t' < 10, toF (S3.set! 0 V)[83 + t']! = c t' := fun t' ht => by
    rw [fr4 _ (by omega), K2 _ (by omega), C2 _ (by omega), F2 _ (by omega)]
  have hpk : ∀ y < 32, Rep (2 + 5 * 0xffffffff00000001) S5[453 + y]! (tab c 5 y) ∧
      Rep (2 + 5 * 0xffffffff00000001) S5[485 + y]! (tab (fun t => c (5 + t)) 5 y) := fun y hy => by
    refine ⟨(R3 y hy).1.congr ?_, (R3 y hy).2.congr ?_⟩
    · unfold tab; exact prod_congr rfl fun t' ht' => by dsimp only; rw [hC4 t' (by have := mem_range.1 ht'; omega)]
    · unfold tab; exact prod_congr rfl fun t' ht' => by
        dsimp only; rw [hC4 (5 + t') (by have := mem_range.1 ht'; omega)]
  -- frames of S5 back to the inputs
  have f5a : ∀ j, 1 ≤ j → j < 224 → S5[j]! = S1[j]! := fun j a b => by
    rw [R2 j (by omega), fr4 j (by omega), K2 j (by omega), C2 j (by omega)]
  have f5b : ∀ j, 224 ≤ j → j < 353 → S5[j]! = S2[j]! := fun j a b => by
    rw [R2 j (by omega), fr4 j (by omega), K2 j (by omega)]
  have f5c : ∀ j, 517 ≤ j → S5[j]! = S2[j]! := fun j a => by
    rw [R2 j (by omega), fr4 j (by omega), K2 j (by omega)]
  have r5 : S5[0]! = V := by rw [R2 0 (by omega), get_set_eq _ _ _ (by rw [z3]; omega)]
  -- the slot term
  have rg0 := rep_times (hpk 0 (by decide)).1 (hpk 0 (by decide)).2 (by norm_num) (by norm_num)
  have rs93 : Rep 0xffffffff00000001 S5[93]! (δ ^ 1768) := by rw [f5a 93 (by omega) (by omega), F2 _ (by omega)]; exact hslot
  have rp0 : Rep 0x10000000000000000 S5[96]! (T 0) := by
    rw [f5a 96 (by omega) (by omega), show 96 = 96 + 0 from rfl, F3 0 (by decide)]; exact ⟨hpoly 0 (by decide), rfl⟩
  have rX := rep_wadd rV (rep_times (rep_times rs93 rg0 (by norm_num) (by norm_num)) rp0 (by norm_num)
    (by norm_num)) (by norm_num)
  generalize hX : wadd S5[0]! (StageB.Functional.mul (StageB.Functional.mul S5[93]! (StageB.times S5[453]! S5[485]!))
    S5[96]!) = X at e6 e7
  rw [r5] at hX
  simp only [StageB.Functional.mul] at hX
  rw [hX] at rX
  generalize hS5 : S5.set! 0 X = U at e6 e7
  have zU : U.size = 682 := by rw [← hS5]; simp only [Exec.size_set, R1]
  have fU : ∀ j, j ≠ 0 → U[j]! = S5[j]! := fun j hj => by rw [← hS5, get_set_ne _ _ _ _ (Ne.symm hj)]
  have uX : U[0]! = X := by rw [← hS5, get_set_eq _ _ _ (by rw [R1]; omega)]
  have uδ : toF U[2]! = δ := by rw [fU 2 (by omega), f5a 2 (by omega) (by omega), hd1]
  have uT : ∀ q < 128, colT U q = T q := fun q hq => by
    unfold colT; rw [fU _ (by omega), f5a _ (by omega) (by omega), ← hTT q hq]; rfl
  have udp : ∀ c' < 65, Rep 0xffffffff00000001 U[224 + c']! (toF U[2]! ^ c') := fun c' hc' => by
    rw [fU _ (by omega), f5b _ (by omega) (by omega), uδ, ← hd1]; exact C4 c' hc'
  have upb : ∀ k < 69, Rep 0xffffffff00000001 U[14 + k]! (pb k) := fun k hk => by
    rw [fU _ (by omega), f5a _ (by omega) (by omega), F2 _ (by omega)]; exact ⟨hpub k hk, rfl⟩
  have upk : ∀ y < 32, Rep (2 + 5 * 0xffffffff00000001) U[453 + y]! (tab c 5 y) ∧
      Rep (2 + 5 * 0xffffffff00000001) U[485 + y]! (tab (fun t => c (5 + t)) 5 y) := fun y hy => by
    rw [fU _ (by omega), fU _ (by omega)]; exact hpk y hy
  have HU : Inp U m := {
    size := zU, mode := hm,
    delta := by rw [fU 2 (by omega), f5a 2 (by omega) (by omega), F2 2 (by decide)]; exact hd
    poly := fun q hq => by rw [fU _ (by omega), f5a _ (by omega) (by omega), F3 q hq]; exact hpoly q hq
    pub := fun i hi => (upb i hi).1
    dp := udp
    pack := fun y hy => ⟨(upk y hy).1.1, (upk y hy).2.1⟩ }
  have rw0 : Rep 0xffffffff00000001 (StageB.Functional.mul (StageB.Functional.mul U[224 + 64]! U[224 + 64]!)
      U[224 + (45 + 3 * m)]!) (δ ^ (173 + 3 * m)) :=
    (rep_times (rep_times (udp 64 (by decide)) (udp 64 (by decide)) (by norm_num) (by norm_num))
      (udp (45 + 3 * m) (by omega)) (by norm_num) (by norm_num)).congr (by
        rw [uδ, ← pow_add, ← pow_add]; ring_nf)
  obtain ⟨CT1, CT2, CT3, CT4, CT5, CT6, acc1, rA1, CT7⟩ := claimTerms_spec HU upb rw0 e6
  rw [uδ] at CT4 CT5 CT6 rA1
  have f6 : ∀ j, j ≠ 0 → (j < 289 ∨ 453 ≤ j) → S6[j]! = U[j]! := fun j a b => CT2 j a (by omega) (by omega) (by omega)
  have δ6 : toF S6[2]! = δ := by rw [f6 2 (by omega) (by omega), uδ]
  have T6 : ∀ q, q < 128 → colT U q = colT S6 q := fun q hq => by unfold colT; rw [f6 _ (by omega) (by omega)]
  have T16 : ∀ q, q < 128 → colT S1 q = colT S6 q := fun q hq => by rw [hTT q hq, ← uT q hq, T6 q hq]
  have hcol6 : ∀ n h, (n = 8 ∨ n = 12 ∨ n = 32 ∨ n = 48) → h < 2 →
      Rep (1 + 9 * 0xffffffff00000001) S6[517 + 2 * n + h]! (FunF.colSum (toF S6[2]!) (colT S6) n h) := by
    intro n h hn hh
    obtain ⟨i, hi, rfl⟩ : ∃ i, i < 9 ∧ lastOf i = n := by
      rcases hn with rfl | rfl | rfl | rfl
      exacts [⟨0, by decide, l0⟩, ⟨1, by decide, l1⟩, ⟨3, by decide, l3⟩, ⟨4, by decide, l4⟩]
    have hl := lastOf_le i hi
    rw [f6 _ (by omega) (by omega), fU _ (by omega), f5c _ (by omega), δ6, ← hd1,
      ← colSum_eq (fun q hq => T16 q hq) hl hh]
    exact C5 i hi h hh
  have w1e : δ ^ (173 + 3 * m) * δ = δ ^ (174 + 3 * m) := by
    rw [← pow_succ, show 173 + 3 * m + 1 = 174 + 3 * m by omega]
  have H6 : QInp S6 m (δ ^ (174 + 3 * m)) pb := {
    size := CT1, hmode := hm,
    delta := by rw [f6 2 (by omega) (by omega)]; exact HU.delta
    poly := fun q hq => by rw [f6 _ (by omega) (by omega)]; exact HU.poly q hq
    pub := fun i hi => by rw [f6 _ (by omega) (by omega)]; exact upb i hi
    dp := fun c' hc' => by rw [f6 _ (by omega) (by omega), δ6, ← uδ]; exact udp c' hc'
    pack := fun y hy => by rw [f6 _ (by omega) (by omega), f6 _ (by omega) (by omega)]; exact HU.pack y hy
    rate := fun k hk => (CT3 k hk).congr (FunLin.rate_congr T6 k hk)
    col := hcol6
    dig := fun n hn => by
      rw [f6 _ (by omega) (by omega), fU _ (by omega), f5c _ (by omega), ← FunLin.digSum_congr T16 n hn]
      exact C6 n hn
    hi := fun k k1 k2 => by
      rcases (show k = 40 ∨ k = 41 ∨ k = 42 by omega) with rfl | rfl | rfl
      · refine CT4.congr ?_; unfold FunF.rowv; simp only [w1e]; rfl
      · refine CT5.congr ?_; unfold FunF.rowv; simp only [w1e]; rfl
      · refine CT6.congr ?_; unfold FunF.rowv
        simp only [w1e, FunF.pubR, Algebra.algebraMap_self, RingHom.id_apply]
        rw [T6 109 (by decide), T6 111 (by decide), T6 113 (by decide), δ6]; rfl }
  have rw3 : Rep 0xffffffff00000001 (StageB.Functional.mul (StageB.Functional.mul (StageB.Functional.mul
      U[224 + 64]! U[224 + 64]!) U[224 + (45 + 3 * m)]!) S6[224 + 3]!) (δ ^ (176 + 3 * m)) :=
    (rep_times rw0 (H6.dp 3 (by decide)) (by norm_num) (by norm_num)).congr (by rw [δ6, ← pow_add]; ring_nf)
  obtain ⟨Q1, Q2, acc2, rA2, Q3⟩ := queryTerms_spec H6 rw3 e7
  rw [δ6] at rA2
  -- the row weights are the ten-bit eq of the coins
  have gU : ∀ a, gR U a = ProjK.g10 c a := gR_eq upk
  have g6 : ∀ a, gR S6 a = ProjK.g10 c a := gR_eq fun y hy => by
    rw [f6 _ (by omega) (by omega), f6 _ (by omega) (by omega)]; exact upk y hy
  have hg0 : tab c 5 0 * tab (fun t => c (5 + t)) 5 0 = ProjK.g10 c 0 := by
    simpa only [Nat.zero_mod, Nat.zero_div] using tab_g10 c 0
  have hsA : FunF.pinsF m δ (gR U) (colT U) * δ ^ 89 + FunF.zeroF m pb (δ ^ (173 + 3 * m)) (gR U) (colT U) +
      FunF.rhoF pb (δ ^ (173 + 3 * m)) (gR U) (colT U) +
      FunF.foldsF m pb (δ ^ (173 + 3 * m) * δ) (gR U) (colT U) +
      FunF.tailF m pb δ (δ ^ (173 + 3 * m) * δ) (gR U) (colT U) =
      FunF.pinsF m δ (gR U) (colT U) * δ ^ 89 + FunF.stageAF m pb δ (gR U) (colT U) := by
    unfold FunF.stageAF; dsimp only; ring
  rw [Q3, CT7, uX]
  show Rep _ _ (∑ i ∈ range 89, δ ^ i * (Sel.kern (Sel.kOf i) r c false * T (2 * Sel.colOf i) +
    Sel.kern (Sel.kOf i) r c true * T (2 * Sel.colOf i + 1)) + FunF.claimsF m pb δ (ProjK.g10 c) T)
  refine ((rep_wadd (rep_wadd rX rA1 (by norm_num)) rA2 (by norm_num)).mono (by norm_num)).congr ?_
  have hq : (∑ r ∈ range 2, ((∑ j ∈ range (StageB.qOf m r),
      FunF.queryF m r pb δ (δ ^ (174 + 3 * m)) (δ ^ (176 + 3 * m)) (gR S6) (colT S6) j) +
      FunF.roundEndF m r pb δ (δ ^ (174 + 3 * m)) (δ ^ (176 + 3 * m)) (gR S6) (colT S6))) =
      FunF.queriesF m pb δ (gR S6) (colT S6) := rfl
  have hgU : ∀ x, x < 1024 → gR U x = ProjK.g10 c x := fun x _ => gU x
  have hg6 : ∀ x, x < 1024 → gR S6 x = ProjK.g10 c x := fun x _ => g6 x
  have hT6 : ∀ q, q < 128 → colT S6 q = T q := fun q hq => by rw [← T6 q hq, uT q hq]
  have hTU : ∀ q, q < 128 → colT U q = T q := uT
  rw [hq, hsA, FunLin.queriesF_congr m pb δ hg6 hT6 hm, FunLin.stageAF_congr m pb δ hgU hTU hm,
    FunLin.pinsF_congr m δ hgU hTU hm, hg0, open_split δ T (fun k h => Sel.kern k r c h)]
  simp only [sum_range_succ, sum_range_zero, zero_add, hKf, k0, k1, k2]
  unfold FunF.claimsF
  simp only [show decide ((0 : Nat) = 1) = false from rfl, show decide ((1 : Nat) = 1) = true from rfl,
    decide_true]
  ring

end Refine.FunProj
