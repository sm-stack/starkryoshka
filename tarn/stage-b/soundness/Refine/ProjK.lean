import Refine.Sel

/-!
# Row kernels are multilinear in the coins (Phase B7c, Leg C)

`kern_mle`: the row kernel at coins `c` is the `eq`-weighted sum of the
kernels at the Boolean rows `a < 1024`, so folding the opening weight tables
of the model at the BEEP coins gives the kernels the verifier evaluates.
-/

namespace Refine.ProjK

open Finset Beep Multi Sel Function

noncomputable section

/-! ### Rows as numbers -/

/-- Rows of `n` bits as numbers below `2 ^ n`. -/
def rowsEq (n : ℕ) : Rows n ≃ Fin (2 ^ n) :=
  (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm).trans finFunctionFinEquiv

theorem rowsEq_val {n : ℕ} (b : Rows n) : (rowsEq n b : ℕ) = rowNum b := by
  rw [rowsEq, Equiv.trans_apply, finFunctionFinEquiv_apply, rowNum]
  refine sum_congr rfl fun t _ => ?_
  cases h : b t <;> simp [Equiv.arrowCongr_apply, h, finTwoEquiv]

theorem rowNum_cons {n : ℕ} (b : Bool) (y : Rows n) :
    rowNum (Fin.cons b y : Rows (n + 1)) = (if b then 1 else 0) + 2 * rowNum y := by
  unfold rowNum
  rw [Fin.sum_univ_succ, mul_sum]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, Fin.val_succ, pow_succ]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  split_ifs <;> ring

theorem testBit_rowNum : ∀ {n : ℕ} (y : Rows n) (t : ℕ),
    (rowNum y).testBit t = if h : t < n then y ⟨t, h⟩ else false
  | 0, y, t => by simp [rowNum]
  | n + 1, y, t => by
    obtain ⟨b, z, rfl⟩ : ∃ b z, y = (Fin.cons b z : Rows (n + 1)) := ⟨y 0, Fin.tail y, (Fin.cons_self_tail y).symm⟩
    rw [rowNum_cons]
    rcases t with _ | t
    · cases b <;> simp [Nat.testBit_zero]
    · have e : (if b then 1 else 0) + 2 * rowNum z = Nat.bit b (rowNum z) := by
        cases b <;> simp [Nat.bit_val] <;> ring
      rw [e, Nat.testBit_bit_succ, testBit_rowNum z t]
      by_cases h : t < n
      · rw [dif_pos h, dif_pos (by omega)]
        show z ⟨t, h⟩ = (Fin.cons b z : Rows (n + 1)) (Fin.succ ⟨t, h⟩)
        rw [Fin.cons_succ]
      · rw [dif_neg h, dif_neg (by omega)]

theorem rowNum_lt {n : ℕ} (y : Rows n) : rowNum y < 2 ^ n := by
  rw [← rowsEq_val]; exact (rowsEq n y).2

/-! ### Kernels in the coins -/

theorem kd_aff_c (k : ℕ) (r : ℕ → F) : ∀ b h, Aff (fun C : Fin ℓ → F => kd k r (co C) b h) ∧
    Supp (fun C : Fin ℓ → F => kd k r (co C) b h) (range b)
  | 0, h => by
    simp only [kd]
    exact ⟨Aff.const _, (supp_const _).mono (by simp)⟩
  | b + 1, h => by
    obtain ⟨a0, s0⟩ := kd_aff_c k r b false
    obtain ⟨a1, s1⟩ := kd_aff_c k r b true
    have aS : Aff (fun C : Fin ℓ → F => same r (co C) b) ∧ Supp (fun C : Fin ℓ → F => same r (co C) b) {b} :=
      ⟨((Aff.const 1).add (((aff_co b).cmul (r b)).cmul 2)).sub ((Aff.const _).add (aff_co b)),
        supp_fun b (fun y => 1 + 2 * (r b * y) - (r b + y))⟩
    have aU : Aff (fun C : Fin ℓ → F => up r (co C) b) ∧ Supp (fun C : Fin ℓ → F => up r (co C) b) {b} :=
      ⟨(aff_co b).sub ((aff_co b).cmul _), supp_fun b (fun y => y - r b * y)⟩
    have aD : Aff (fun C : Fin ℓ → F => down r (co C) b) ∧ Supp (fun C : Fin ℓ → F => down r (co C) b) {b} :=
      ⟨(Aff.const _).sub ((aff_co b).cmul _), supp_fun b (fun y => r b - r b * y)⟩
    have hd : Disjoint (range b) {b} := by simp
    have sub : range b ∪ {b} ⊆ range (b + 1) := by intro t; simp; omega
    cases h <;> simp only [kd] <;> split_ifs
    · exact ⟨aff_mulS a0 aU.1 s0 aU.2 hd, (s0.mul aU.2).mono sub⟩
    · exact ⟨(aff_mulS a0 aS.1 s0 aS.2 hd).add (aff_mulS a1 aU.1 s1 aU.2 hd),
        ((s0.mul aS.2).add (s1.mul aU.2)).mono (by rw [union_self]; exact sub)⟩
    · exact ⟨(aff_mulS a0 aD.1 s0 aD.2 hd).add (aff_mulS a1 aS.1 s1 aS.2 hd),
        ((s0.mul aD.2).add (s1.mul aS.2)).mono (by rw [union_self]; exact sub)⟩
    · exact ⟨aff_mulS a1 aD.1 s1 aD.2 hd, (s1.mul aD.2).mono sub⟩

/-- **The kernel is affine in the coins.** -/
theorem kern_aff_c (k : ℕ) (r : ℕ → F) (h : Bool) : Aff (fun C : Fin ℓ → F => kern k r (co C) h) := by
  obtain ⟨a0, -⟩ := kd_aff_c (ℓ := ℓ) k r 10 false
  obtain ⟨a1, -⟩ := kd_aff_c (ℓ := ℓ) k r 10 true
  unfold kern; cases h <;> simp only [Bool.false_eq_true, if_false, if_true]
  · exact a0.cmul _
  · exact (a0.cmul _).add (a1.cmul _)

theorem kd_congr (k : ℕ) (r c c' : ℕ → F) : ∀ b, (∀ t < b, c t = c' t) → ∀ h,
    kd k r c b h = kd k r c' b h
  | 0, _, h => rfl
  | b + 1, hc, h => by
    have ih := kd_congr k r c c' b (fun t ht => hc t (by omega))
    have e : c b = c' b := hc b (by omega)
    cases h <;> simp only [kd, same, up, down, ih, e]

/-- The kernel reads the coins below 10 only. -/
theorem kern_congr (k : ℕ) (r c c' : ℕ → F) (hc : ∀ t < 10, c t = c' t) (h : Bool) :
    kern k r c h = kern k r c' h := by
  unfold kern; rw [kd_congr k r c c' 10 hc false, kd_congr k r c c' 10 hc true]

/-! ### Splitting the coins -/

theorem natAdd_ne_castAdd {a b : ℕ} (u : Fin b) (i : Fin a) : Fin.natAdd a u ≠ Fin.castAdd b i :=
  fun h => by have := congrArg Fin.val h; simp at this; omega

theorem update_append_left {a b : ℕ} (C : Fin a → F) (D : Fin b → F) (i : Fin a) (x : F) :
    update (Fin.append C D) (Fin.castAdd b i) x = Fin.append (update C i x) D := by
  funext j; refine Fin.addCases (fun u => ?_) (fun u => ?_) j
  · by_cases e : u = i
    · subst e; simp
    · rw [update_of_ne (fun h => e (Fin.castAdd_inj.1 h)), Fin.append_left, Fin.append_left,
        update_of_ne e]
  · rw [update_of_ne (natAdd_ne_castAdd _ _), Fin.append_right, Fin.append_right]

theorem update_append_right {a b : ℕ} (C : Fin a → F) (D : Fin b → F) (i : Fin b) (x : F) :
    update (Fin.append C D) (Fin.natAdd a i) x = Fin.append C (update D i x) := by
  funext j; refine Fin.addCases (fun u => ?_) (fun u => ?_) j
  · rw [update_of_ne (fun h => natAdd_ne_castAdd _ _ h.symm), Fin.append_left, Fin.append_left]
  · by_cases e : u = i
    · subst e; simp
    · rw [update_of_ne (fun h => e ((Fin.natAdd_inj _).1 h)), Fin.append_right, Fin.append_right,
        update_of_ne e]

theorem Aff.left {a b : ℕ} {G : (Fin (a + b) → F) → F} (hG : Aff G) (D : Fin b → F) :
    Aff (fun C : Fin a → F => G (Fin.append C D)) := fun i C x => by
  simpa only [update_append_left] using hG (Fin.castAdd b i) (Fin.append C D) x

theorem Aff.right {a b : ℕ} {G : (Fin (a + b) → F) → F} (hG : Aff G) (C : Fin a → F) :
    Aff (fun D : Fin b → F => G (Fin.append C D)) := fun i D x => by
  simpa only [update_append_right] using hG (Fin.natAdd a i) (Fin.append C D) x

/-- The bits of a two-block row. -/
theorem testBit_pair (b b' : Rows 5) (t : ℕ) :
    (rowNum b + 32 * rowNum b').testBit t =
      if t < 5 then (rowNum b).testBit t else (rowNum b').testBit (t - 5) := by
  rw [show rowNum b + 32 * rowNum b' = 2 ^ 5 * rowNum b' + rowNum b by ring,
    Nat.testBit_two_pow_mul_add _ (rowNum_lt b)]

theorem co_append_bool (b b' : Rows 5) (t : ℕ) (ht : t < 10) :
    co (Fin.append (boolPt b : Fin 5 → F) (boolPt b')) t = bitsF (rowNum b + 32 * rowNum b') t := by
  rw [co, dif_pos ht, bitsF, testBit_pair]
  by_cases h5 : t < 5
  · rw [if_pos h5, testBit_rowNum, dif_pos h5,
      show (⟨t, ht⟩ : Fin (5 + 5)) = Fin.castAdd 5 ⟨t, h5⟩ from rfl, Fin.append_left]
    simp [boolPt]
  · rw [if_neg h5, testBit_rowNum, dif_pos (by omega),
      show (⟨t, ht⟩ : Fin (5 + 5)) = Fin.natAdd 5 ⟨t - 5, by omega⟩ from Fin.ext (by simp; omega),
      Fin.append_right]
    simp [boolPt]

/-- **The kernel at split coins** is the `eq`-weighted sum of the kernels at
the Boolean rows. -/
theorem kern_mle (k : ℕ) (r : ℕ → F) (h : Bool) (C0 C1 : Fin 5 → F) :
    kern k r (co (Fin.append C0 C1)) h =
      ∑ b : Rows 5, ∑ b' : Rows 5, eqB C0 b * eqB C1 b' * kern k r (bitsF (rowNum b + 32 * rowNum b')) h := by
  have hA := kern_aff_c (ℓ := 5 + 5) k r h
  rw [aff_mle (Aff.left hA C1) C0]
  refine sum_congr rfl fun b _ => ?_
  rw [aff_mle (Aff.right hA _) C1, mul_sum]
  refine sum_congr rfl fun b' _ => ?_
  rw [kern_congr k r _ _ (co_append_bool b b') h]; ring

/-! ### The ten-coin `eq` table -/

/-- `eq(c, a)` over ten coins. -/
def g10 (c : ℕ → F) (a : ℕ) : F := ∏ t ∈ range 10, if a.testBit t then c t else 1 - c t

theorem eqB_range (C : Fin 5 → F) (b : Rows 5) :
    eqB C b = ∏ t ∈ range 5, if (rowNum b).testBit t then co C t else 1 - co C t := by
  rw [eqB, ← Fin.prod_univ_eq_prod_range]
  refine prod_congr rfl fun i _ => ?_
  rw [testBit_rowNum, dif_pos i.2, co, dif_pos i.2]

theorem eqB_pair (C0 C1 : Fin 5 → F) (b b' : Rows 5) :
    eqB C0 b * eqB C1 b' = g10 (co (Fin.append C0 C1)) (rowNum b + 32 * rowNum b') := by
  rw [eqB_range, eqB_range, g10, show (10 : ℕ) = 5 + 5 from rfl, prod_range_add]
  congr 1
  · refine prod_congr rfl fun t ht => ?_
    have h5 : t < 5 := mem_range.1 ht
    rw [testBit_pair, if_pos h5, co, co, dif_pos h5, dif_pos (by omega),
      show (⟨t, by omega⟩ : Fin (5 + 5)) = Fin.castAdd 5 ⟨t, h5⟩ from rfl, Fin.append_left]
  · refine prod_congr rfl fun t ht => ?_
    have h5 : t < 5 := mem_range.1 ht
    rw [testBit_pair, if_neg (show ¬ (5 + t < 5) by omega), show 5 + t - 5 = t by omega, co, co, dif_pos h5,
      dif_pos (by omega),
      show (⟨5 + t, by omega⟩ : Fin (5 + 5)) = Fin.natAdd 5 ⟨t, h5⟩ from rfl, Fin.append_right]

theorem sum_rows (f : ℕ → F) : ∑ b : Rows 5, f (rowNum b) = ∑ a ∈ range 32, f a := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv (rowsEq 5) _ _ (fun b => by rw [rowsEq_val])

theorem sum_blocks (f : ℕ → F) : ∀ n,
    ∑ j ∈ range n, ∑ i ∈ range 32, f (i + 32 * j) = ∑ a ∈ range (32 * n), f a
  | 0 => by simp
  | n + 1 => by
    rw [sum_range_succ, sum_blocks f n, show 32 * (n + 1) = 32 * n + 32 by ring, sum_range_add]
    congr 1; refine sum_congr rfl fun i _ => by rw [add_comm]

/-- **Reindexing two row blocks** as the rows below 1024. -/
theorem sum_pair (f : ℕ → F) :
    ∑ b : Rows 5, ∑ b' : Rows 5, f (rowNum b + 32 * rowNum b') = ∑ a ∈ range 1024, f a := by
  rw [sum_comm, sum_congr rfl fun b' _ => sum_rows (fun x => f (x + 32 * rowNum b')),
    sum_rows (fun y => ∑ a ∈ range 32, f (a + 32 * y)), sum_blocks]

/-- **The kernel at split coins** as the `g10`-weighted sum over rows. -/
theorem kern_g10 (k : ℕ) (r : ℕ → F) (h : Bool) (C0 C1 : Fin 5 → F) :
    kern k r (co (Fin.append C0 C1)) h =
      ∑ a ∈ range 1024, g10 (co (Fin.append C0 C1)) a * kern k r (bitsF a) h := by
  rw [kern_mle, ← sum_pair (fun a => g10 (co (Fin.append C0 C1)) a * kern k r (bitsF a) h)]
  refine sum_congr rfl fun b _ => sum_congr rfl fun b' _ => ?_
  rw [eqB_pair]

end

end Refine.ProjK
