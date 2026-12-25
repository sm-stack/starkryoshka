import Refine.Reduce
import Refine.Lim
import Refine.Transcript
import Beep.Piop

/-!
# The zerocheck rounds in `F` (Phase B7c)

`octic_spec`: one round of `reduceRows` is the round polynomial of
`Beep.roundPoly` with the eight message coefficients read at `pos`, evaluated
at the round coin. `zcFinal_seq` reads `Beep.zcFinal` as a forward sequence.
-/

namespace Refine

open Tarn Tarn.Surface Refine.Exec StageB.Bounds Finset

/-- Message coefficient `m` of the zerocheck round at `pos`. -/
noncomputable def zmsg (cd : Call) (pos m : ℕ) : F := toF (StageB.wide (cd (pos + 24 * m)))

theorem lim_sub_le {A a b : ℕ} (ha : Lim A a) (hA : A ≤ 0xff0000000000000000ff)
    (hb : Lim 0xffffffff0000000101 b) (hK : A + 0xffffffff0000000100 ≤ 0x100000000000000000000) :
    Lim (A + 0xffffffff0000000100) (StageB.sub a b) ∧ toF (StageB.sub a b) = toF a - toF b := by
  obtain ⟨a0, a1, a2⟩ := ha
  obtain ⟨b0, b1, b2⟩ := hb
  obtain ⟨e, t⟩ := toF_sub (a := a) (b := b) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨e ▸ lim_reg (by omega) (by omega) (by omega) hK, t⟩

/-- **One zerocheck round.** -/
theorem octic_spec {pos claim r rho value seen B : ℕ} {cd : Call}
    (hc : Lim B claim) (hB : B + 0xffffffff00000001 ≤ 0xff0000000000000000ff)
    (hr : Lim 0xffffffff00000001 r) (hrho : Lim 0xffffffff00000001 rho) (hpos : pos < 0x10000000000000000)
    (e : StageB.octic pos claim r rho cd = .ok (value, seen)) :
    Lim (B + 0xffffffff00000001 + 0xffffffff0000000100) value ∧
      toF value = toF claim - toF rho * ∑ m ∈ range 8, zmsg cd pos m +
        ∑ m ∈ range 8, zmsg cd pos m * toF r ^ (m + 1) := by
  unfold StageB.octic at e
  rw [withCall_run] at e
  obtain ⟨x, hx, e1⟩ := run_bind_ok e
  have ef := run_pure_ok e1
  clear e e1
  have L := forIn_inv0 (fun i (q : ℕ × ℕ × ℕ) => Lim ((i + 1) * 0x10000000000000000) q.2.1 ∧
      toF q.2.1 = ∑ j ∈ range i, zmsg cd pos (7 - j) ∧ Lim 0xffffffff00000001 q.2.2 ∧
      toF q.2.2 = ∑ j ∈ range i, zmsg cd pos (7 - j) * toF r ^ (i - j))
    ⟨⟨by simp [l0, Tarn.wshr], by simp [l1, Tarn.wshr, Tarn.wand], by simp [l2, Tarn.wand]⟩, by simp [toF, lift3, l0, l1, l2, Tarn.wshr, Tarn.wand],
      ⟨by simp [l0, Tarn.wshr], by simp [l1, Tarn.wshr, Tarn.wand], by simp [l2, Tarn.wand]⟩,
      by simp [toF, lift3, l0, l1, l2, Tarn.wshr, Tarn.wand]⟩ ?st hx
  case st =>
    intro i ⟨acc, total, v⟩ q hi ⟨g1, g2, g3, g4⟩ hq
    simp only at g1 g2 g3 g4
    have hq := run_pure_ok hq
    subst hq
    refine ⟨_, rfl, ?_⟩
    dsimp only
    have w : wsub (wadd pos 168) (wmul 24 i) = pos + 24 * (7 - i) := by
      unfold wmul; rw [Nat.mod_eq_of_lt (by omega), wadd_small (by omega)]; unfold wsub; omega
    rw [loadWord_eq, w]
    obtain ⟨lw, tw⟩ := lim_wide (Call.word_lt cd (pos + 24 * (7 - i)))
    have ht := lim_wadd g1 lw (by omega)
    have hv := lim_wadd g3 lw (by norm_num)
    have hm := lim_times (hv.1.wide (by norm_num)) (hr.wide (by norm_num))
    refine ⟨by rw [Nat.succ_mul (i + 1)]; exact ht.1, ?_, hm.1, ?_⟩
    · rw [ht.2, g2, sum_range_succ]; rfl
    · rw [hm.2, hv.2, g4, sum_range_succ, show i + 1 - i = 1 by omega, pow_one, add_mul, sum_mul,
        sum_congr rfl fun j hj => (show zmsg cd pos (7 - j) * toF r ^ (i - j) * toF r =
          zmsg cd pos (7 - j) * toF r ^ (i + 1 - j) by
            rw [show i + 1 - j = i - j + 1 by have := mem_range.1 hj; omega, pow_succ]; ring)]
      rfl
  obtain ⟨acc, total, v⟩ := x
  obtain ⟨g1, g2, g3, g4⟩ := L
  simp only at g1 g2 g3 g4
  have ef1 := (Prod.mk.inj ef).1
  subst ef1
  have hs := lim_wadd hc g3 (by omega)
  have hm := lim_times (hrho.wide (by norm_num)) (g1.wide (by norm_num))
  have hsub := lim_sub_le hs.1 hB (hm.1.mono (by norm_num)) (by omega)
  refine ⟨hsub.1, ?_⟩
  show toF (StageB.sub (wadd claim v) (StageB.times rho total)) = _
  rw [hsub.2, hs.2, hm.2, g2, g4]
  have e1 : ∑ j ∈ range 8, zmsg cd pos (7 - j) = ∑ m ∈ range 8, zmsg cd pos m := by
    simp only [sum_range_succ, sum_range_zero]; ring
  have e2 : ∑ j ∈ range 8, zmsg cd pos (7 - j) * toF r ^ (8 - j) = ∑ m ∈ range 8, zmsg cd pos m * toF r ^ (m + 1) := by
    simp only [sum_range_succ, sum_range_zero]; ring
  rw [e1, e2]; ring

theorem evalC_roundPoly {D : ℕ} (ρj claim x : F) (msg : Fin D → F) :
    Beep.evalC (Beep.roundPoly ρj claim msg) x =
      claim - ρj * ∑ c, msg c + ∑ c : Fin D, msg c * x ^ ((c : ℕ) + 1) := by
  simp only [Beep.evalC, Beep.roundPoly, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero,
    pow_zero, mul_one, Fin.val_succ]

/-- **`zcFinal` as a forward sequence.** -/
theorem zcFinal_seq {D N : ℕ} (ρ r : ℕ → F) (msg : ℕ → Fin D → F) (C : ℕ → F)
    (hC : ∀ j, j < N → C (j + 1) = Beep.evalC (Beep.roundPoly (ρ j) (C j) (msg j)) (r j)) :
    ∀ ℓ k, k + ℓ ≤ N →
      Beep.zcFinal ℓ (fun i => ρ (k + i)) (C k) (fun i => msg (k + i)) (fun i => r (k + i)) = C (k + ℓ)
  | 0, k, _ => by simp [Beep.zcFinal]
  | ℓ + 1, k, hk => by
    simp only [Beep.zcFinal, Fin.val_zero, Nat.add_zero]
    rw [← hC k (by omega)]
    have := zcFinal_seq ρ r msg C hC ℓ (k + 1) (by omega)
    rw [show k + (ℓ + 1) = k + 1 + ℓ by omega, ← this]
    congr 1 <;> funext i <;> simp only [Fin.tail, Fin.val_succ] <;> congr 1 <;> omega

/-- **`reduceRows` in `F`.** The final zerocheck claim is `Beep.zcFinal` of
the eleven rounds, from claim zero, at the coins of the transcript. -/
theorem reduceRows_F {s s' : Array ℕ} {state : ℕ} {cd : Call}
    (e : StageB.reduceRows s state cd = .ok s') :
    ∃ h0, StageB.challenge state Raw.labAlpha 0 cd = .ok (h0, s'[102]!) ∧
      (∀ j, j < 11 → Lim 0xffffffff00000001 (Raw.rhoW h0 cd j)) ∧
      (∀ j, j < 11 → Lim 0xffffffff00000001 s'[104 + j]!) ∧
      Lim 0x10000000000000000000 s'[100]! ∧
      toF s'[100]! = Beep.zcFinal 11 (fun i => toF (Raw.rhoW h0 cd i)) 0
        (fun i (m : Fin 8) => zmsg cd (Raw.zpos cd i) m) (fun i => toF s'[104 + (i : ℕ)]!) := by
  obtain ⟨-, -, h0, ha, hrho, hround, hcl, -⟩ := Raw.reduceRows_spec e
  have lr : ∀ j, j < 11 → Lim 0xffffffff00000001 (Raw.rhoW h0 cd j) := fun j hj =>
    (challenge_coin (hrho j hj)).1
  have lz : ∀ j, j < 11 → Lim 0xffffffff00000001 s'[104 + j]! := fun j hj =>
    (challenge_coin (hround j hj).1).1
  have hz : ∀ j, j ≤ 11 → Raw.zpos cd j < 0x10000000000000000 := fun j hj => by
    have := Raw.zeroAt_lt cd; unfold Raw.zpos; omega
  -- the claims, with their bounds
  have L : ∀ j, j ≤ 11 → Lim (1 + j * 0x100fffffeff00000101) (Raw.zclaim h0 cd j) ∧
      (j < 11 → toF (Raw.zclaim h0 cd (j + 1)) = Beep.evalC (Beep.roundPoly (toF (Raw.rhoW h0 cd j))
        (toF (Raw.zclaim h0 cd j)) (fun m : Fin 8 => zmsg cd (Raw.zpos cd j) m)) (toF s'[104 + j]!)) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨⟨by simp [Raw.zclaim, l0, Tarn.wshr], by simp [Raw.zclaim, l1, Tarn.wshr, Tarn.wand],
        by simp [Raw.zclaim, l2, Tarn.wand]⟩, fun h0' => ?_⟩
      obtain ⟨-, -, seen, ho⟩ := hround 0 h0'
      obtain ⟨-, hv⟩ := octic_spec (B := 1) ⟨by simp [Raw.zclaim, l0, Tarn.wshr], by simp [Raw.zclaim, l1, Tarn.wshr, Tarn.wand],
        by simp [Raw.zclaim, l2, Tarn.wand]⟩ (by norm_num) (lz 0 h0') (lr 0 h0') (hz 0 (by omega)) ho
      rw [hv, evalC_roundPoly]
      simp only [Fin.sum_univ_eq_sum_range (fun m => zmsg cd (Raw.zpos cd 0) m),
        Fin.sum_univ_eq_sum_range (fun m => zmsg cd (Raw.zpos cd 0) m * toF s'[104 + 0]! ^ (m + 1))]
    | succ j ih =>
      intro hj
      obtain ⟨ihl, -⟩ := ih (by omega)
      obtain ⟨-, -, seen, ho⟩ := hround j (by omega)
      obtain ⟨hl, -⟩ := octic_spec ihl (by omega) (lz j (by omega)) (lr j (by omega)) (hz j (by omega)) ho
      refine ⟨hl.mono (by omega), fun hj' => ?_⟩
      obtain ⟨-, -, seen', ho'⟩ := hround (j + 1) hj'
      obtain ⟨-, hv⟩ := octic_spec hl (by omega) (lz (j + 1) hj') (lr (j + 1) hj') (hz (j + 1) (by omega)) ho'
      rw [hv, evalC_roundPoly]
      simp only [Fin.sum_univ_eq_sum_range (fun m => zmsg cd (Raw.zpos cd (j + 1)) m),
        Fin.sum_univ_eq_sum_range (fun m => zmsg cd (Raw.zpos cd (j + 1)) m * toF s'[104 + (j + 1)]! ^ (m + 1))]
  refine ⟨h0, ha, lr, lz, ?_, ?_⟩
  · rw [hcl]; exact (L 11 le_rfl).1.mono (by norm_num)
  · rw [hcl]
    have := zcFinal_seq (N := 11) (fun i => toF (Raw.rhoW h0 cd i)) (fun i => toF s'[104 + i]!)
      (fun i (m : Fin 8) => zmsg cd (Raw.zpos cd i) m) (fun j => toF (Raw.zclaim h0 cd j))
      (fun j hj => (L j (by omega)).2 hj) 11 0 (by omega)
    have z0 : toF (Raw.zclaim h0 cd 0) = 0 := by
      simp [Raw.zclaim, toF, lift3, l0, l1, l2, Tarn.wshr, Tarn.wand]
    simp only [Nat.zero_add, z0] at this
    exact this.symm

end Refine
