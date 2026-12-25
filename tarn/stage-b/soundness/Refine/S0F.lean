import Refine.Model
import Refine.Band
import Refine.FunNat
import Refine.FunLin
import Refine.ProjK

/-!
# The round-0 claim folded twice (Phase B7c, Leg C)

`s0_F`: the round-0 claim weight `W0`, folded over its rows at `ρ0`, read at
the round-1 flattening and folded again at `ρ1`, pairs with a final
polynomial `Pf` to the closed form the verifier evaluates: the row kernels at
the ten coins `(ρ0, ρ1)` against the opened columns, plus `claimsF` at the
ten-coin `eq` table.
-/

namespace Refine.S0

open Finset Beep BeepSoundness Polynomial Refine.Model Refine.FunF Refine.ProjK

noncomputable section

/-! ### Slots -/

theorem slot_pair (b b' : Rows 5) (x : ℕ) :
    Sel.rowNum b + 32 * (Sel.rowNum b' + 32 * x) = (Sel.rowNum b + 32 * Sel.rowNum b') + 1024 * x := by
  ring

theorem pair_lt (b b' : Rows 5) : Sel.rowNum b + 32 * Sel.rowNum b' < 1024 := by
  have := rowNum_lt b; have := rowNum_lt b'; norm_num at *; omega

theorem bitsF_low (a h : ℕ) (ha : a < 1024) (t : ℕ) (ht : t < 10) :
    Sel.bitsF (a + 1024 * h) t = Sel.bitsF a t := by
  unfold Sel.bitsF
  rw [show a + 1024 * h = 2 ^ 10 * h + a by ring, Nat.testBit_two_pow_mul_add _ (by norm_num; omega),
    if_pos ht]

/-- An opening weight at the round-1 flattening. -/
theorem op_fl (r : Fin 11 → F) (i : ℕ) (b b' : Rows 5) (x : Fin 128) :
    Sel.Op r i b (Sel.fl (b', x)) =
      if (x : ℕ) / 2 = Sel.colOf i then
        Sel.kern (Sel.kOf i) (Sel.co r) (Sel.bitsF (Sel.rowNum b + 32 * Sel.rowNum b')) (((x : ℕ) % 2).testBit 0)
      else 0 := by
  have ha := pair_lt b b'
  set a := Sel.rowNum b + 32 * Sel.rowNum b'
  unfold Sel.Op; dsimp only
  rw [Sel.fl_val, slot_pair]
  have e1 : (a + 1024 * (x : ℕ)) / 2048 = (x : ℕ) / 2 := by omega
  have e2 : (a + 1024 * (x : ℕ)) % 2048 = a + 1024 * ((x : ℕ) % 2) := by omega
  rw [e1, e2]
  split_ifs
  · rw [show a + 1024 * ((x : ℕ) % 2) = 2 ^ 10 * ((x : ℕ) % 2) + a by ring,
      Nat.testBit_two_pow_mul_add _ (by norm_num; omega), if_neg (by omega), Nat.sub_self,
      show 2 ^ 10 * ((x : ℕ) % 2) + a = a + 1024 * ((x : ℕ) % 2) by ring]
    exact kern_congr _ _ _ _ (bitsF_low a _ ha) _
  · rfl

/-- The columns of a final polynomial, zero past 128. -/
def colT (Pf : Fin 128 → F) (q : ℕ) : F := if h : q < 128 then Pf ⟨q, h⟩ else 0

theorem sum_fin_colT (Pf : Fin 128 → F) (G : ℕ → F) :
    ∑ x : Fin 128, G x * Pf x = ∑ q ∈ range 128, G q * colT Pf q := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun x _ => ?_
  rw [colT, dif_pos x.2]

theorem sum_col (c : ℕ) (hc : c < 64) (K : Bool → F) (T : ℕ → F) :
    ∑ q ∈ range 128, (if q / 2 = c then K ((q % 2).testBit 0) else 0) * T q =
      K false * T (2 * c) + K true * T (2 * c + 1) := by
  simp only [ite_mul, zero_mul]
  rw [← sum_filter]
  have e : (range 128).filter (fun q => q / 2 = c) = {2 * c, 2 * c + 1} := by
    ext q; simp only [mem_filter, mem_range, mem_insert, mem_singleton]; omega
  rw [e, Finset.sum_pair (by omega)]
  congr 2
  · rw [show 2 * c % 2 = 0 by omega]; rfl
  · rw [show (2 * c + 1) % 2 = 1 by omega]; rfl

theorem colOf_lt (i : ℕ) (hi : i < 89) : Sel.colOf i < 64 := by
  unfold Sel.colOf; split_ifs <;> omega

/-! ### The opening part -/

/-- **One opening, folded twice.** -/
theorem open_part (r : Fin 11 → F) (i : ℕ) (hi : i < 89) (ρ0 ρ1 : Fin 5 → F) (Pf : Fin 128 → F) :
    ∑ x : Fin 128, (∑ b' : Rows 5, eqB ρ1 b' * ∑ b : Rows 5, eqB ρ0 b * Sel.Op r i b (Sel.fl (b', x))) * Pf x =
      Sel.kern (Sel.kOf i) (Sel.co r) (Sel.co (Fin.append ρ0 ρ1)) false * colT Pf (2 * Sel.colOf i) +
        Sel.kern (Sel.kOf i) (Sel.co r) (Sel.co (Fin.append ρ0 ρ1)) true * colT Pf (2 * Sel.colOf i + 1) := by
  have inner : ∀ x : Fin 128,
      (∑ b' : Rows 5, eqB ρ1 b' * ∑ b : Rows 5, eqB ρ0 b * Sel.Op r i b (Sel.fl (b', x))) =
        if (x : ℕ) / 2 = Sel.colOf i then
          Sel.kern (Sel.kOf i) (Sel.co r) (Sel.co (Fin.append ρ0 ρ1)) (((x : ℕ) % 2).testBit 0)
        else 0 := by
    intro x
    simp only [op_fl]
    split_ifs
    · rw [kern_mle, sum_comm]
      refine sum_congr rfl fun b' _ => ?_
      rw [mul_sum]; refine sum_congr rfl fun b _ => ?_; ring
    · simp
  simp only [inner]
  rw [sum_fin_colT Pf (fun q => if q / 2 = Sel.colOf i then
      Sel.kern (Sel.kOf i) (Sel.co r) (Sel.co (Fin.append ρ0 ρ1)) ((q % 2).testBit 0) else 0),
    sum_col _ (colOf_lt i hi)]

/-! ### The claim part -/

theorem coeff_sum {P : F[X]} (hP : Band.Band 89 1768 P) (δ : F) :
    ∑ j : Fin 1680, δ ^ (89 + (j : ℕ)) * P.coeff (89 + j) = P.eval δ := by
  have hdeg : P.natDegree < 1769 := by
    have : P.natDegree ≤ 1768 := natDegree_le_iff_coeff_eq_zero.2 fun N hN => by
      by_contra h; have := (hP N h).2; omega
    omega
  have h0 : ∑ i ∈ range 89, P.coeff i * δ ^ i = 0 :=
    sum_eq_zero fun i hi => by
      have : P.coeff i = 0 := by
        by_contra h; have := (hP i h).1; have := mem_range.1 hi; omega
      rw [this, zero_mul]
  have h1 := sum_range_add (fun i => P.coeff i * δ ^ i) 89 1680
  rw [eval_eq_sum_range' hdeg, h1, h0, zero_add,
    Fin.sum_univ_eq_sum_range (fun j => δ ^ (89 + j) * P.coeff (89 + j)) 1680]
  exact sum_congr rfl fun j _ => mul_comm _ _

theorem band_unit (a x : ℕ) : Band.Band 0 0 (unit a x : F[X]) := by
  unfold unit; split_ifs
  · exact Band.band_one
  · exact Band.band_zero

theorem aeval_unit (δ : F) (a x : ℕ) : aeval δ (unit a x : F[X]) = FunLin.eU a x := by
  unfold unit FunLin.eU; split_ifs <;> simp

/-- A claim weight entry summed against `δ` powers. -/
theorem claimW_sum (S : Stmt) (δ : F) (a x : ℕ) :
    ∑ j : Fin 1680, δ ^ (89 + (j : ℕ)) *
        (claimsF S.mode S.pub (X : F[X]) (unit a) (unit x)).coeff (89 + j) =
      claimsF S.mode S.pub δ (FunLin.eU a) (FunLin.eU x) := by
  rw [coeff_sum (Band.claimsF_band S.mode S.pub (band_unit a) (band_unit x) S.hmode),
    ← coe_aeval_eq_eval, FunNat.claimsF_map, aeval_X]
  simp only [aeval_unit]

/-- **The claims, folded twice.** -/
theorem claim_part (S : Stmt) (δ : F) (ρ0 ρ1 : Fin 5 → F) (Pf : Fin 128 → F) :
    ∑ x : Fin 128, (∑ b' : Rows 5, eqB ρ1 b' * ∑ b : Rows 5, eqB ρ0 b *
        ∑ j : Fin 1680, δ ^ (89 + (j : ℕ)) *
          (claimsF S.mode S.pub (X : F[X]) (unit (slotOf b (Sel.fl (b', x)) % 1024))
            (unit (slotOf b (Sel.fl (b', x)) / 1024))).coeff (89 + j)) * Pf x =
      claimsF S.mode S.pub δ (g10 (Sel.co (Fin.append ρ0 ρ1))) (colT Pf) := by
  have inner : ∀ x : Fin 128,
      (∑ b' : Rows 5, eqB ρ1 b' * ∑ b : Rows 5, eqB ρ0 b *
        ∑ j : Fin 1680, δ ^ (89 + (j : ℕ)) *
          (claimsF S.mode S.pub (X : F[X]) (unit (slotOf b (Sel.fl (b', x)) % 1024))
            (unit (slotOf b (Sel.fl (b', x)) / 1024))).coeff (89 + j)) =
        ∑ a ∈ range 1024, g10 (Sel.co (Fin.append ρ0 ρ1)) a *
          claimsF S.mode S.pub δ (FunLin.eU a) (FunLin.eU x) := by
    intro x
    have hs : ∀ b b' : Rows 5, slotOf b (Sel.fl (b', x)) % 1024 = Sel.rowNum b + 32 * Sel.rowNum b' ∧
        slotOf b (Sel.fl (b', x)) / 1024 = x := fun b b' => by
      have := pair_lt b b'
      rw [slotOf, Sel.fl_val, slot_pair]; omega
    simp only [fun b b' => (hs b b').1, fun b b' => (hs b b').2, claimW_sum]
    rw [← sum_pair (fun a => g10 (Sel.co (Fin.append ρ0 ρ1)) a *
      claimsF S.mode S.pub δ (FunLin.eU a) (FunLin.eU x)), sum_comm]
    refine sum_congr rfl fun b' _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun b _ => ?_
    rw [← eqB_pair]; ring
  simp only [inner]
  rw [sum_fin_colT Pf (fun q => ∑ a ∈ range 1024, g10 (Sel.co (Fin.append ρ0 ρ1)) a *
      claimsF S.mode S.pub δ (FunLin.eU a) (FunLin.eU q)),
    FunLin.claimsF_decomp S.mode S.pub δ S.hmode, sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_mul]; refine sum_congr rfl fun a _ => ?_; ring

/-! ### The round-0 claim weight, folded twice -/

/-- Fold a round-0 table over its rows at `ρ0`, read it at the round-1
flattening, fold again at `ρ1` and pair with `Pf`. -/
def L2 (ρ0 ρ1 : Fin 5 → F) (Pf : Fin 128 → F) (W : Rows 5 → Fin 4096 → F) : F :=
  ∑ x : Fin 128, (∑ b' : Rows 5, eqB ρ1 b' * ∑ b : Rows 5, eqB ρ0 b * W b (Sel.fl (b', x))) * Pf x

theorem L2_add (ρ0 ρ1 : Fin 5 → F) (Pf : Fin 128 → F) (W W' : Rows 5 → Fin 4096 → F) :
    L2 ρ0 ρ1 Pf (W + W') = L2 ρ0 ρ1 Pf W + L2 ρ0 ρ1 Pf W' := by
  simp only [L2, Pi.add_apply, mul_add, sum_add_distrib, add_mul]

theorem L2_smul (ρ0 ρ1 : Fin 5 → F) (Pf : Fin 128 → F) (c : F) (W : Rows 5 → Fin 4096 → F) :
    L2 ρ0 ρ1 Pf (c • W) = c * L2 ρ0 ρ1 Pf W := by
  simp only [L2, Pi.smul_apply, smul_eq_mul, mul_sum, sum_mul]
  refine sum_congr rfl fun x _ => sum_congr rfl fun b' _ => sum_congr rfl fun b _ => by ring

theorem L2_sum {ι : Type*} (s : Finset ι) (ρ0 ρ1 : Fin 5 → F) (Pf : Fin 128 → F) (c : ι → F)
    (W : ι → Rows 5 → Fin 4096 → F) :
    L2 ρ0 ρ1 Pf (∑ i ∈ s, c i • W i) = ∑ i ∈ s, c i * L2 ρ0 ρ1 Pf (W i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty, L2, Pi.zero_apply, mul_zero, sum_const_zero, zero_mul]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, L2_add, L2_smul, ih]

theorem L2_eq (ρ0 ρ1 : Fin 5 → F) (Pf : Fin 128 → F) (W : Rows 5 → Fin 4096 → F) :
    ∑ x : Fin 128, (∑ b' : Rows 5, eqB ρ1 b' * foldAll 5 ρ0 W default (Sel.fl (b', x))) * Pf x =
      L2 ρ0 ρ1 Pf W := by
  unfold L2
  refine sum_congr rfl fun x _ => ?_
  rw [Multi.foldAll_eq]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

set_option maxRecDepth 100000 in
/-- **The round-0 claim, folded twice**: the row kernels at the ten coins
`(ρ0, ρ1)` against the opened columns, plus the claims at the ten-coin `eq`
table. -/
theorem s0_F (S : Stmt) (θ : PiopCoins F shape) (ρ0 ρ1 : Fin 5 → F) (Pf : Fin 128 → F) :
    ∑ x : Fin 128, (∑ b' : Rows 5, eqB ρ1 b' *
        foldAll 5 ρ0 (W0 (concreteModel S) θ) default (Sel.fl (b', x))) * Pf x =
      ∑ i ∈ range 89, θ.2.2.2 ^ i *
          (Sel.kern (Sel.kOf i) (Sel.co θ.2.2.1) (Sel.co (Fin.append ρ0 ρ1)) false * colT Pf (2 * Sel.colOf i) +
            Sel.kern (Sel.kOf i) (Sel.co θ.2.2.1) (Sel.co (Fin.append ρ0 ρ1)) true *
              colT Pf (2 * Sel.colOf i + 1)) +
        claimsF S.mode S.pub θ.2.2.2 (g10 (Sel.co (Fin.append ρ0 ρ1))) (colT Pf) := by
  refine (L2_eq ρ0 ρ1 Pf (W0 (concreteModel S) θ)).trans ?_
  show L2 ρ0 ρ1 Pf ((∑ i : Fin 89, θ.2.2.2 ^ (i : ℕ) •
      (fun b J => Sel.Op θ.2.2.1 i b J : Rows 5 → Fin 4096 → F)) +
    ∑ j : Fin 1680, θ.2.2.2 ^ (89 + (j : ℕ)) • (fun b J =>
      (claimsF S.mode S.pub (X : F[X]) (unit (slotOf b J % 1024)) (unit (slotOf b J / 1024))).coeff (89 + j) :
        Rows 5 → Fin 4096 → F)) = _
  rw [L2_add, L2_sum, L2_sum, ← claim_part S θ.2.2.2 ρ0 ρ1 Pf,
    Fin.sum_univ_eq_sum_range (fun i => θ.2.2.2 ^ i * L2 ρ0 ρ1 Pf (fun b J => Sel.Op θ.2.2.1 i b J)) 89]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    congr 1; exact open_part θ.2.2.1 i (mem_range.1 hi) ρ0 ρ1 Pf
  · unfold L2
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b' _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    refine sum_congr rfl fun j _ => ?_
    show _ = eqB ρ1 b' * (eqB ρ0 b * (θ.2.2.2 ^ (89 + (j : ℕ)) *
      (claimsF S.mode S.pub (X : F[X]) _ _).coeff (89 + j))) * Pf x
    ring

end

end Refine.S0
