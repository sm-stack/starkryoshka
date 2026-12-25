import Refine.FunF
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Coefficient bands (Phase B7c, Leg C)

`Band lo hi P`: every nonzero coefficient of `P` sits in degrees `lo .. hi`.
`claimsF_band`: over `F[X]` at `δ = X`, with constant row weights and
entries, the claim part of the functional lies in degrees `89 .. 1768`.
-/

namespace Refine.Band

open Polynomial Finset Refine.FunF StageB

noncomputable section

def Band (lo hi : ℕ) (P : F[X]) : Prop := ∀ n, P.coeff n ≠ 0 → lo ≤ n ∧ n ≤ hi

variable {lo hi lo' hi' : ℕ} {P Q : F[X]}

theorem band_zero : Band lo hi (0 : F[X]) := fun n h => by simp at h

theorem Band.mono (h : Band lo hi P) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : Band lo' hi' P := fun n hn => by
  have := h n hn; omega

theorem Band.add (hP : Band lo hi P) (hQ : Band lo hi Q) : Band lo hi (P + Q) := fun n hn => by
  rw [coeff_add] at hn
  by_cases h : P.coeff n = 0
  · rw [h, zero_add] at hn; exact hQ n hn
  · exact hP n h

theorem Band.neg (hP : Band lo hi P) : Band lo hi (-P) := fun n hn => by
  rw [coeff_neg, neg_ne_zero] at hn; exact hP n hn

theorem Band.sub (hP : Band lo hi P) (hQ : Band lo hi Q) : Band lo hi (P - Q) := by
  rw [sub_eq_add_neg]; exact hP.add hQ.neg

theorem Band.mul {a b c d : ℕ} (hP : Band a b P) (hQ : Band c d Q) : Band (a + c) (b + d) (P * Q) := fun n hn => by
  rw [coeff_mul] at hn
  obtain ⟨x, hx, hne⟩ := exists_ne_zero_of_sum_ne_zero hn
  have h1 : P.coeff x.1 ≠ 0 := left_ne_zero_of_mul hne
  have h2 : Q.coeff x.2 ≠ 0 := right_ne_zero_of_mul hne
  have e := mem_antidiagonal.1 hx
  have := hP _ h1; have := hQ _ h2; omega

theorem band_C (a : F) : Band 0 0 (C a) := fun n hn => by
  rw [coeff_C] at hn; split_ifs at hn with h
  · omega
  · exact absurd rfl hn

theorem band_X_pow (k : ℕ) : Band k k ((X : F[X]) ^ k) := fun n hn => by
  rw [coeff_X_pow] at hn; split_ifs at hn with h
  · omega
  · exact absurd rfl hn

theorem band_one : Band 0 0 (1 : F[X]) := by simpa using band_C (1 : F)

theorem band_algebraMap (a : F) : Band 0 0 (algebraMap F F[X] a) := by
  rw [algebraMap_eq]; exact band_C a

theorem band_natCast (m : ℕ) : Band 0 0 ((m : F[X])) := by
  rw [← C_eq_natCast]; exact band_C _

theorem band_ofNat (m : ℕ) [m.AtLeastTwo] : Band 0 0 ((OfNat.ofNat m : F[X])) := by
  exact band_natCast m

theorem Band.sum {ι : Type*} (s : Finset ι) {f : ι → F[X]} (h : ∀ i ∈ s, Band lo hi (f i)) :
    Band lo hi (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using band_zero
  | cons a s ha ih =>
    rw [sum_cons]
    exact (h a (mem_cons_self a s)).add (ih fun i hi => h i (mem_cons_of_mem hi))

theorem Band.prod0 {ι : Type*} (s : Finset ι) {f : ι → F[X]} (h : ∀ i ∈ s, Band 0 0 (f i)) :
    Band 0 0 (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using band_one
  | cons a s ha ih =>
    rw [prod_cons]
    exact (h a (mem_cons_self a s)).mul (ih fun i hi => h i (mem_cons_of_mem hi))

theorem Band.pow0 (h : Band 0 0 P) : ∀ n, Band 0 0 (P ^ n)
  | 0 => by simpa using band_one
  | n + 1 => by rw [pow_succ]; exact (Band.pow0 h n).mul h

theorem Band.mulC {a b : ℕ} (hP : Band a b P) (hQ : Band 0 0 Q) : Band a b (P * Q) := by
  simpa using hP.mul hQ

theorem Band.Cmul {a b : ℕ} (hP : Band 0 0 P) (hQ : Band a b Q) : Band a b (P * Q) := by
  simpa using hP.mul hQ

theorem band_ite {p : Prop} [Decidable p] (h1 : p → Band lo hi P) (h2 : ¬ p → Band lo hi Q) :
    Band lo hi (if p then P else Q) := by
  split_ifs with h
  · exact h1 h
  · exact h2 h

/-! ### The claim part over `F[X]` -/

section Claims

variable (m : ℕ) (pb : ℕ → F) {g T : ℕ → F[X]} (hg : ∀ x, Band 0 0 (g x)) (hT : ∀ x, Band 0 0 (T x))
include hg hT

theorem band_trip {a b c : F[X]} (ha : Band 0 0 a) (hb : Band 0 0 b) (hc : Band 0 0 c) :
    Band 0 0 (trip a b c) := by
  unfold trip
  exact (ha.add ((band_algebraMap _).mul hb)).add ((band_algebraMap _).mul hc)

theorem band_rate (k : ℕ) : Band 0 0 (rate T k) := by
  unfold rate; exact band_trip hg hT (hT _) (hT _) (hT _)

omit hg hT in
theorem band_pubR (i : ℕ) : Band 0 0 (pubR pb i : F[X]) := band_algebraMap _

omit hg hT in
theorem band_coinR (i : ℕ) : Band 0 0 (coinR pb i : F[X]) := band_algebraMap _

theorem band_colSum (n h : ℕ) : Band 0 n (colSum (X : F[X]) T n h) := by
  unfold colSum
  refine Band.sum _ fun c hc => ((band_X_pow c).mulC (hT _)).mono (by omega) ?_
  have := mem_range.1 hc; omega

theorem band_digSum (n : ℕ) : Band 0 0 (digSum T n) := by
  unfold digSum
  exact Band.sum _ fun i _ => (band_algebraMap _).mul (hT _)

omit hg hT in
theorem band_muAt {w1 : F[X]} (hw : Band lo hi w1) (n : ℕ) : Band lo hi (muAt m pb w1 n) := by
  unfold muAt
  refine hw.mulC (Band.prod0 _ fun ii _ => (band_coinR pb _).mul ((band_ofNat 2).sub (band_coinR pb _)))

theorem band_pinsF : Band 0 86 (pinsF m (X : F[X]) g T) := by
  unfold pinsF
  suffices ∀ n, n ≤ 87 → Band 0 (n - 1) ((List.range n).foldl (fun acc i =>
      let v := 86 - i
      let cell := pinCell (87 * m + v)
      if cell = 0 then acc else
        let col := cell / 512
        let hi := if 84 < v then 1 else 0
        let x := T (hi + 2 * col) +
          (if 18 < v ∧ v < 77 then algebraMap F F[X] u * T (2 * col + 2) + algebraMap F F[X] (u ^ 2) * T (2 * col + 4)
            else 0)
        acc * X + g ((cell % 512 + 512 * hi) % 1024) * x) 0) from this 87 le_rfl
  intro n hn
  induction n with
  | zero => simpa using band_zero
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have ih' := ih (by omega)
    simp only
    refine band_ite (fun _ => ih'.mono le_rfl (by omega)) (fun _ => ?_)
    have hx : Band 0 0 (T ((if 84 < 86 - n then 1 else 0) + 2 * (pinCell (87 * m + (86 - n)) / 512)) +
        (if 18 < 86 - n ∧ 86 - n < 77 then algebraMap F F[X] u * T (2 * (pinCell (87 * m + (86 - n)) / 512) + 2) +
          algebraMap F F[X] (u ^ 2) * T (2 * (pinCell (87 * m + (86 - n)) / 512) + 4) else 0)) :=
      (hT _).add (band_ite (fun _ => ((band_algebraMap _).mul (hT _)).add ((band_algebraMap _).mul (hT _)))
        (fun _ => band_zero))
    refine Band.add ?_ (((hg _).mul hx).mono le_rfl (by omega))
    rcases n with _ | n
    · simpa using band_zero
    · have hX : Band 1 1 (X : F[X]) := by simpa using band_X_pow 1
      exact (ih'.mul hX).mono (lo' := 0) (hi' := n + 1 + 1 - 1) (by omega) (by omega)

theorem band_zeroF (k : ℕ) : Band k k (zeroF m pb ((X : F[X]) ^ k) g T) := by
  unfold zeroF
  simp only
  refine Band.sum _ fun j _ => ?_
  have hq := band_rate hg hT
  have hz := band_pubR pb (14 + j)
  have hh : Band 0 0 (rate T 0 + pubR pb (14 + j) * (rate T 1 + pubR pb (14 + j) * (rate T 2 +
      pubR pb (14 + j) * rate T 3))) :=
    (hq 0).add (hz.mul ((hq 1).add (hz.mul ((hq 2).add (hz.mul (hq 3))))))
  have hall := (((hq 0).add (hq 1)).add (hq 2)).add (hq 3)
  refine ((band_X_pow k).mulC (Band.prod0 _ fun _ _ => band_pubR pb _)).mulC ?_
  refine ((hg _).mul ((hq 0).add (hz.mul (hh.sub (hall.add ((band_ofNat 2).mul (hq 0))))))).add
    ((hg _).mul (hz.mul (((hz.pow0 4).mul hh).sub hall)))

theorem band_rhoF (k : ℕ) : Band k k (rhoF pb ((X : F[X]) ^ k) g T) := by
  unfold rhoF
  have hw : Band k k ((X : F[X]) ^ k * ∏ j ∈ range 12, (pubR pb (14 + j) : F[X])) :=
    (band_X_pow k).mulC (Band.prod0 _ fun _ _ => band_pubR pb _)
  exact ((band_rate hg hT 0).mul (band_pubR pb 13)).Cmul ((hw.mulC (hg _)).sub ((band_X_pow k).mulC (hg _)))

theorem band_foldsF (k : ℕ) : Band k k (foldsF m pb ((X : F[X]) ^ k) g T) := by
  unfold foldsF
  simp only
  have hq := band_rate hg hT
  refine Band.sum _ fun ii _ => (((band_muAt m pb (band_X_pow k) ii).mulC (hg _))).mulC ?_
  have hc := band_coinR pb (15 + m - ii)
  have k2 := (((band_ofNat 3).mul (hq 0)).add (hq 1)).mul (band_algebraMap halfF)
  have k1 := (((band_ofNat 7).mul (hq 0)).add (hq 1)).mul (band_algebraMap halfF)
  exact (hq 0).add (hc.mul ((hc.mul k2).sub k1))

theorem band_tailF (k : ℕ) : Band (k + 1) (k + 2) (tailF m pb (X : F[X]) ((X : F[X]) ^ (k + 1)) g T) := by
  unfold tailF
  simp only
  have hq := band_rate hg hT
  have hw : Band (k + 1) (k + 1) ((X : F[X]) ^ (k + 1)) := band_X_pow (k + 1)
  have h1 : Band (k + 1) (k + 1) (muAt m pb ((X : F[X]) ^ (k + 1)) (11 + m) * pubR pb 48 *
      g (3 * (root1Of m + 1)) * rate T 0) :=
    (((band_muAt m pb hw _).mulC (band_pubR pb 48)).mulC (hg _)).mulC (hq 0)
  have h2 : Band (k + 1) (k + 1) ((m : F[X]) * (muAt m pb ((X : F[X]) ^ (k + 1)) (16 + m) * rate T 0 *
      pubR pb 29 ^ 8 * (g 18 + g 93 * pubR pb 26))) :=
    (band_natCast m).Cmul ((((band_muAt m pb hw _).mulC (hq 0)).mulC ((band_pubR pb 29).pow0 8)).mulC
      ((hg _).add ((hg _).mul (band_pubR pb 26))))
  have hX : Band 1 1 (X : F[X]) := by simpa using band_X_pow 1
  have hlo := (hq 0).add ((band_coinR pb 9).mul ((hq 1).sub (hq 0)))
  have hhi := (hq 2).add ((band_coinR pb 9).mul ((hq 3).sub (hq 2)))
  have h3 : Band (k + 2) (k + 2) ((X : F[X]) ^ (k + 1) * X * (rate T 0 + coinR pb 9 * (rate T 1 - rate T 0) +
      coinR pb 10 * (rate T 2 + coinR pb 9 * (rate T 3 - rate T 2) - (rate T 0 + coinR pb 9 * (rate T 1 - rate T 0))))) :=
    (hw.mul hX).mulC (hlo.add ((band_coinR pb 10).mul (hhi.sub hlo)))
  refine ((h1.mono le_rfl (by omega)).add (h2.mono le_rfl (by omega))).add ?_
  refine Band.sum _ fun i _ => ?_
  refine ((h3.mulC (Band.prod0 _ fun b _ => band_ite (fun _ => band_coinR pb _)
    (fun _ => band_one.sub (band_coinR pb _)))).mulC (hg _)).mono (by omega) le_rfl

theorem band_stageAF (hm : m ≤ 1) : Band 89 1768 (stageAF m pb (X : F[X]) g T) := by
  unfold stageAF
  simp only
  have e1 : (X : F[X]) ^ (173 + 3 * m) * X = X ^ (174 + 3 * m) := by
    rw [show 174 + 3 * m = 173 + 3 * m + 1 by omega, pow_succ]
  rw [e1]
  have b1 := (band_zeroF m pb hg hT (173 + 3 * m)).mono (lo' := 89) (hi' := 1768) (by omega) (by omega)
  have b2 := (band_rhoF pb hg hT (173 + 3 * m)).mono (lo' := 89) (hi' := 1768) (by omega) (by omega)
  have b3 := (band_foldsF m pb hg hT (174 + 3 * m)).mono (lo' := 89) (hi' := 1768) (by omega) (by omega)
  have b4 := (band_tailF m pb hg hT (173 + 3 * m)).mono (lo' := 89) (hi' := 1768) (by omega) (by omega)
  rw [show 173 + 3 * m + 1 = 174 + 3 * m by omega] at b4
  exact ((b1.add b2).add b3).add b4

theorem band_gg (a : ℕ) : Band 0 0 (gg g a) := hg _

theorem band_rowv (r : ℕ) (hr : r ≤ 1) (w1 : F[X]) (k : ℕ) (hk : k < 32) :
    Band 0 51 (rowv m r pb (X : F[X]) w1 T k) := by
  have hq := band_rate hg hT
  have hX : ∀ a, a ≤ 51 → Band 0 51 ((X : F[X]) ^ a) := fun a ha => (band_X_pow a).mono (by omega) ha
  have hcol : ∀ b n h, b ≤ 3 → n ≤ 12 → Band 0 51 ((X : F[X]) ^ (12 * b) * colSum (X : F[X]) T n h) :=
    fun b n h hb hn => ((band_X_pow (12 * b)).mul (band_colSum hg hT n h)).mono (by omega) (by omega)
  unfold rowv
  simp only
  split_ifs <;> (try omega)
  · exact (hX _ (by omega)).mulC (hT _)
  · exact (hX _ (by omega)).mulC (hT _)
  · exact band_zero
  · exact (hX _ (by omega)).mulC (hT _)
  · exact band_zero
  · exact (hX _ (by omega)).mulC (hq _)
  · exact hcol _ _ _ (by omega) (by omega)
  · exact hcol _ _ _ (by omega) (by omega)

theorem band_queryF (hm : m ≤ 1) (r : ℕ) (hr : r ≤ 1) (j : ℕ) (hj : j < qOf m r) :
    Band 89 1768 (queryF m r pb (X : F[X]) ((X : F[X]) ^ (174 + 3 * m)) ((X : F[X]) ^ (176 + 3 * m)) g T j) := by
  have hq := band_rate hg hT
  have hrw := band_rowv m pb hg hT r hr ((X : F[X]) ^ (174 + 3 * m))
  have hb : ∀ a c, c ≤ 28 → c + blk a < 32 := fun a c hc => by unfold blk; omega
  have hgr : ∀ a k, k < 32 → Band 0 51 (gg g a * rowv m r pb (X : F[X]) ((X : F[X]) ^ (174 + 3 * m)) T k) :=
    fun a k hk => (band_gg hg hT a).Cmul (hrw k hk)
  unfold queryF
  simp only
  have hW : Band (176 + 3 * m + (wStart m r + (32 + 16 * r + 4) * j)) (176 + 3 * m + (wStart m r + (32 + 16 * r + 4) * j))
      ((X : F[X]) ^ (176 + 3 * m) * X ^ (wStart m r + (32 + 16 * r + 4) * j)) :=
    (band_X_pow (176 + 3 * m)).mul (band_X_pow (wStart m r + (32 + 16 * r + 4) * j))
  have hfold : Band 0 51 (colSum (X : F[X]) T (32 + 16 * r) 1 + X ^ (32 + 16 * r) * trip (T 107) (T 109) (T 111)) :=
    ((band_colSum hg hT _ _).mono le_rfl (by omega)).add
      (((band_X_pow _).mono (Nat.zero_le _) (by omega)).mulC (band_trip hg hT (hT _) (hT _) (hT _)))
  have hterm : Band 0 51 ((X : F[X]) ^ (32 + 16 * r + 1) * T 1 - ((X : F[X]) ^ (32 + 16 * r + 2) * digSum T 32 +
      (X : F[X]) ^ (32 + 16 * r + 3) * digSum T (11 + m))) :=
    (((band_X_pow _).mono (by omega) (by omega)).mulC (hT _)).sub
      ((((band_X_pow _).mono (by omega) (by omega)).mulC (band_digSum hg hT _)).add
        (((band_X_pow _).mono (by omega) (by omega)).mulC (band_digSum hg hT _)))
  refine (hW.mul (Band.sub (lo := 0) (hi := 51) ?_ ?_)).mono ?_ ?_
  · exact (((((band_gg hg hT _).Cmul hfold).add ((band_gg hg hT _).Cmul hterm)).add
      (hgr _ _ (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)))).add (hgr _ _ (hb _ _ (by omega))))
  · refine (((((hgr _ _ (hb _ _ (by omega))).add (hgr _ _ (by omega))).add (hgr _ _ (hb _ _ (by omega)))).add
      (hgr _ _ (hb _ _ (by omega)))).add (hgr _ _ (hb _ _ (by omega)))).add ?_
    exact band_ite (fun _ => band_zero) (fun _ => hgr _ _ (hb _ _ (by omega)))
  · omega
  · have : wStart m r + (32 + 16 * r + 4) * j + 51 ≤ 1589 - 3 * m := by
      rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;>
        simp [wStart, qOf, Tarn.choose] at hj ⊢ <;> omega
    omega

theorem band_roundEndF (hm : m ≤ 1) (r : ℕ) (hr : r ≤ 1) :
    Band 89 1768 (roundEndF m r pb (X : F[X]) ((X : F[X]) ^ (174 + 3 * m)) ((X : F[X]) ^ (176 + 3 * m)) g T) := by
  have hq := band_rate hg hT
  have hw1 : Band (174 + 3 * m) (174 + 3 * m) ((X : F[X]) ^ (174 + 3 * m)) := band_X_pow _
  have h40 : Band (174 + 3 * m) (174 + 3 * m) (rowv m r pb (X : F[X]) ((X : F[X]) ^ (174 + 3 * m)) T (40 + r)) := by
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
    · rw [show rowv m 0 pb (X : F[X]) ((X : F[X]) ^ (174 + 3 * m)) T (40 + 0) =
        muAt m pb ((X : F[X]) ^ (174 + 3 * m)) (11 + m) from rfl]
      exact band_muAt m pb hw1 _
    · rw [show rowv m 1 pb (X : F[X]) ((X : F[X]) ^ (174 + 3 * m)) T (40 + 1) =
        muAt m pb ((X : F[X]) ^ (174 + 3 * m)) (7 + m) from rfl]
      exact band_muAt m pb hw1 _
  have h42 : Band (174 + 3 * m) (174 + 3 * m) (rowv m r pb (X : F[X]) ((X : F[X]) ^ (174 + 3 * m)) T 42) := by
    rw [show rowv m r pb (X : F[X]) ((X : F[X]) ^ (174 + 3 * m)) T 42 =
      (X : F[X]) ^ (174 + 3 * m) * pubR pb 68 * trip (T 109) (T 111) (T 113) from rfl]
    exact (hw1.mulC (band_pubR pb 68)).mulC (band_trip hg hT (hT _) (hT _) (hT _))
  have hpow : ∀ j, Band 0 0 (powR r pb j : F[X]) := fun j => by
    unfold powR; simp only
    exact (band_ite (fun _ => (band_pubR pb _).mul (band_pubR pb _)) (fun _ => band_pubR pb _)).mul
      ((band_pubR pb _).pow0 j)
  unfold roundEndF
  simp only
  have hS : Band 0 0 (∑ j ∈ range (qOf m r), powR r pb j * gg g (3 * (shiftOf m r + j / 4)) * rate T (j % 4)) :=
    Band.sum _ fun j _ => ((hpow j).mul (band_gg hg hT _)).mul (hq _)
  have hF : Band 0 0 (∑ j ∈ range (qOf m r), powR r pb j * gg g (rowStart m r + 2 * j + 1)) :=
    Band.sum _ fun j _ => (hpow j).mul (band_gg hg hT _)
  have hX : Band 1 1 (X : F[X]) := by simpa using band_X_pow 1
  have hW : Band (176 + 3 * m + (wStart m r + (32 + 16 * r + 4) * qOf m r))
      (176 + 3 * m + (wStart m r + (32 + 16 * r + 4) * qOf m r))
      ((X : F[X]) ^ (176 + 3 * m) * X ^ (wStart m r + (32 + 16 * r + 4) * qOf m r)) :=
    (band_X_pow (176 + 3 * m)).mul (band_X_pow (wStart m r + (32 + 16 * r + 4) * qOf m r))
  have hin : Band 0 1 (gg g (3 * nonceOf m r + 2) * T 64 + gg g (rowStart m r + 2 * qOf m r + 1) *
      ((X : F[X]) * digSum T (if m = 0 then 9 - r else 11) - digSum T 32)) :=
    (((band_gg hg hT _).mul (hT _)).mono le_rfl (by omega)).add ((band_gg hg hT _).Cmul
      (((hX.mulC (band_digSum hg hT _)).mono (Nat.zero_le _) le_rfl).sub
        ((band_digSum hg hT _).mono le_rfl (by omega))))
  have hnum : wStart m r + (32 + 16 * r + 4) * qOf m r + 1 ≤ 1592 - 3 * m := by
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;>
      simp [wStart, qOf, Tarn.choose]
  refine ((h40.mulC hS).mono (by omega) (by omega)).add ((h42.mulC (band_zero.sub hF)).mono (by omega) (by omega))
    |>.add ((hW.mul hin).mono (by omega) (by omega))

theorem band_queriesF (hm : m ≤ 1) : Band 89 1768 (queriesF m pb (X : F[X]) g T) := by
  unfold queriesF
  simp only
  refine Band.sum _ fun r hr => ?_
  have hr' : r ≤ 1 := by have := mem_range.1 hr; omega
  exact (Band.sum _ fun j hj => band_queryF m pb hg hT hm r hr' j (mem_range.1 hj)).add
    (band_roundEndF m pb hg hT hm r hr')

/-- **The claim part lies in degrees `89 .. 1768`.** -/
theorem claimsF_band (hm : m ≤ 1) : Band 89 1768 (claimsF m pb (X : F[X]) g T) := by
  unfold claimsF
  refine ((((band_X_pow 1768).mulC (hg 0)).mulC (hT 0)).mono (by omega) le_rfl |>.add
    (((band_pinsF m hg hT).mul (band_X_pow 89)).mono le_rfl (by omega))) |>.add
    (band_stageAF m pb hg hT hm) |>.add (band_queriesF m pb hg hT hm)

end Claims

end

end Refine.Band
