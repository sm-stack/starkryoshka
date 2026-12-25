import Refine.FunF
import Refine.Pins

/-!
# Bilinearity of the claim part (Phase B7c, Leg C)

`FunF.claimsF δ g T` is additive and homogeneous in the row weights `g` and
in the entries `T` (`claimsF_add_g`, `claimsF_smul_g`, `claimsF_add_T`,
`claimsF_smul_T`).
-/

namespace Refine.FunLin

open Finset Refine.FunF StageB

noncomputable section

variable {R : Type} [CommRing R] [Algebra F R]

theorem foldl_add {α : Type} [Add α] (f f1 f2 : α → ℕ → α) (h : ∀ a a' i, f (a + a') i = f1 a i + f2 a' i) :
    ∀ (L : List ℕ) (a a' : α), L.foldl f (a + a') = L.foldl f1 a + L.foldl f2 a'
  | [], _, _ => rfl
  | i :: L, a, a' => by simp only [List.foldl_cons]; rw [h, foldl_add f f1 f2 h L]

theorem foldl_mul (c : R) (f f1 : R → ℕ → R) (h : ∀ a i, f (c * a) i = c * f1 a i) :
    ∀ (L : List ℕ) (a : R), L.foldl f (c * a) = c * L.foldl f1 a
  | [], _ => rfl
  | i :: L, a => by simp only [List.foldl_cons]; rw [h, foldl_mul c f f1 h L]

variable (m : ℕ) (pb : ℕ → F) (δ : R)

/-- The pin step of `pinsF`. -/
def pinStep (g T : ℕ → R) (acc : R) (i : ℕ) : R :=
  let v := 86 - i
  let cell := pinCell (87 * m + v)
  if cell = 0 then acc else
    let col := cell / 512
    let hi := if 84 < v then 1 else 0
    let x := T (hi + 2 * col) +
      (if 18 < v ∧ v < 77 then algebraMap F R u * T (2 * col + 2) + algebraMap F R (u ^ 2) * T (2 * col + 4) else 0)
    acc * δ + g ((cell % 512 + 512 * hi) % 1024) * x

theorem pinsF_eq (g T : ℕ → R) : pinsF m δ g T = (List.range 87).foldl (pinStep m δ g T) 0 := rfl

/-! ### In the row weights -/

section G

variable (T : ℕ → R) (g g' : ℕ → R) (c : R)

theorem pinsF_add_g : pinsF m δ (g + g') T = pinsF m δ g T + pinsF m δ g' T := by
  have := foldl_add (pinStep m δ (g + g') T) (pinStep m δ g T) (pinStep m δ g' T)
    (fun a a' i => by unfold pinStep; simp only; split_ifs <;> simp only [Pi.add_apply] <;> ring) (List.range 87) 0 0
  rw [add_zero] at this
  rw [pinsF_eq, pinsF_eq, pinsF_eq, this]

theorem pinsF_smul_g : pinsF m δ (fun x => c * g x) T = c * pinsF m δ g T := by
  have := foldl_mul c (pinStep m δ (fun x => c * g x) T) (pinStep m δ g T)
    (fun a i => by unfold pinStep; simp only; split_ifs <;> ring) (List.range 87) 0
  rw [mul_zero] at this
  rw [pinsF_eq, pinsF_eq, this]

theorem zeroF_add_g (w : R) : zeroF m pb w (g + g') T = zeroF m pb w g T + zeroF m pb w g' T := by
  unfold zeroF; simp only; rw [← sum_add_distrib]; refine sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply]; ring

theorem zeroF_smul_g (w : R) : zeroF m pb w (fun x => c * g x) T = c * zeroF m pb w g T := by
  unfold zeroF; simp only; rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; ring

theorem rhoF_add_g (w : R) : rhoF pb w (g + g') T = rhoF pb w g T + rhoF pb w g' T := by
  unfold rhoF; simp only [Pi.add_apply]; ring

theorem rhoF_smul_g (w : R) : rhoF pb w (fun x => c * g x) T = c * rhoF pb w g T := by
  unfold rhoF; ring

theorem foldsF_add_g (w : R) : foldsF m pb w (g + g') T = foldsF m pb w g T + foldsF m pb w g' T := by
  unfold foldsF; simp only; rw [← sum_add_distrib]; refine sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply]; ring

theorem foldsF_smul_g (w : R) : foldsF m pb w (fun x => c * g x) T = c * foldsF m pb w g T := by
  unfold foldsF; simp only; rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; ring

theorem tailF_add_g (w : R) : tailF m pb δ w (g + g') T = tailF m pb δ w g T + tailF m pb δ w g' T := by
  unfold tailF; simp only [Pi.add_apply]
  rw [show ∀ a b c d e f : R, a + b + c + (d + e + f) = (a + d) + (b + e) + (c + f) from fun _ _ _ _ _ _ => by ring,
    ← sum_add_distrib]
  congr 1; · congr 1 <;> ring
  refine sum_congr rfl fun j _ => ?_; ring

theorem tailF_smul_g (w : R) : tailF m pb δ w (fun x => c * g x) T = c * tailF m pb δ w g T := by
  unfold tailF; simp only
  rw [show ∀ a b s : R, c * (a + b + s) = c * a + c * b + c * s from fun _ _ _ => by ring, mul_sum]
  congr 1; · congr 1 <;> ring
  refine sum_congr rfl fun j _ => ?_; ring

theorem stageAF_add_g : stageAF m pb δ (g + g') T = stageAF m pb δ g T + stageAF m pb δ g' T := by
  unfold stageAF; simp only [zeroF_add_g, rhoF_add_g, foldsF_add_g, tailF_add_g]; ring

theorem stageAF_smul_g : stageAF m pb δ (fun x => c * g x) T = c * stageAF m pb δ g T := by
  unfold stageAF; simp only [zeroF_smul_g, rhoF_smul_g, foldsF_smul_g, tailF_smul_g]; ring

theorem queryF_add_g (r : ℕ) (w1 w0 : R) (j : ℕ) :
    queryF m r pb δ w1 w0 (g + g') T j = queryF m r pb δ w1 w0 g T j + queryF m r pb δ w1 w0 g' T j := by
  unfold queryF gg; simp only [Pi.add_apply]; split_ifs <;> ring

theorem queryF_smul_g (r : ℕ) (w1 w0 : R) (j : ℕ) :
    queryF m r pb δ w1 w0 (fun x => c * g x) T j = c * queryF m r pb δ w1 w0 g T j := by
  unfold queryF gg; simp only; split_ifs <;> ring

theorem roundEndF_add_g (r : ℕ) (w1 w0 : R) :
    roundEndF m r pb δ w1 w0 (g + g') T = roundEndF m r pb δ w1 w0 g T + roundEndF m r pb δ w1 w0 g' T := by
  unfold roundEndF gg; simp only [Pi.add_apply]
  simp only [add_mul, mul_add, sum_add_distrib]; ring

theorem roundEndF_smul_g (r : ℕ) (w1 w0 : R) :
    roundEndF m r pb δ w1 w0 (fun x => c * g x) T = c * roundEndF m r pb δ w1 w0 g T := by
  unfold roundEndF gg; simp only
  have h1 : ∀ (A : ℕ → R) (B : ℕ → R), ∑ j ∈ range (qOf m r), A j * (c * B j) = c * ∑ j ∈ range (qOf m r), A j * B j :=
    fun A B => by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  have h2 : ∀ (A : ℕ → R) (B : ℕ → R) (C' : ℕ → R), ∑ j ∈ range (qOf m r), A j * (c * B j) * C' j =
      c * ∑ j ∈ range (qOf m r), A j * B j * C' j :=
    fun A B C' => by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [h1, h2]; ring

theorem queriesF_add_g : queriesF m pb δ (g + g') T = queriesF m pb δ g T + queriesF m pb δ g' T := by
  unfold queriesF; simp only [queryF_add_g, roundEndF_add_g, sum_add_distrib]; ring

theorem queriesF_smul_g : queriesF m pb δ (fun x => c * g x) T = c * queriesF m pb δ g T := by
  unfold queriesF; simp only [queryF_smul_g, roundEndF_smul_g, ← mul_sum, ← mul_add]

theorem claimsF_add_g : claimsF m pb δ (g + g') T = claimsF m pb δ g T + claimsF m pb δ g' T := by
  unfold claimsF; simp only [pinsF_add_g, stageAF_add_g, queriesF_add_g, Pi.add_apply]; ring

theorem claimsF_smul_g : claimsF m pb δ (fun x => c * g x) T = c * claimsF m pb δ g T := by
  unfold claimsF; simp only [pinsF_smul_g, stageAF_smul_g, queriesF_smul_g]; ring

end G

/-! ### In the entries -/

section TT

variable (g : ℕ → R) (T T' : ℕ → R) (c : R)

theorem rate_add (k : ℕ) : rate (T + T') k = rate T k + rate T' k := by
  unfold rate trip; simp only [Pi.add_apply]; ring

theorem rate_smul (k : ℕ) : rate (fun q => c * T q) k = c * rate T k := by
  unfold rate trip; ring

theorem colSum_add (n h : ℕ) : colSum δ (T + T') n h = colSum δ T n h + colSum δ T' n h := by
  unfold colSum; rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by simp only [Pi.add_apply]; ring

theorem colSum_smul (n h : ℕ) : colSum δ (fun q => c * T q) n h = c * colSum δ T n h := by
  unfold colSum; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring

theorem digSum_add (n : ℕ) : digSum (T + T') n = digSum T n + digSum T' n := by
  unfold digSum; rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by simp only [Pi.add_apply]; ring

theorem digSum_smul (n : ℕ) : digSum (fun q => c * T q) n = c * digSum T n := by
  unfold digSum; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring

theorem rowv_add (r : ℕ) (w1 : R) (k : ℕ) (hk : k < 32 ∨ k = 42) :
    rowv m r pb δ w1 (T + T') k = rowv m r pb δ w1 T k + rowv m r pb δ w1 T' k := by
  rcases hk with hk | rfl
  · unfold rowv; simp only
    by_cases h1 : k < 4
    · simp only [h1, ↓reduceIte, Pi.add_apply]; ring
    by_cases h2 : k < 6
    · simp only [h1, h2, ↓reduceIte, Pi.add_apply]; ring
    by_cases h3 : k < 8
    · simp only [h1, h2, h3, ↓reduceIte]; ring
    by_cases h4 : k < 10
    · simp only [h1, h2, h3, h4, ↓reduceIte, Pi.add_apply]; ring
    by_cases h5 : k < 12
    · simp only [h1, h2, h3, h4, h5, ↓reduceIte]; ring
    by_cases h6 : k < 16
    · simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, rate_add]; ring
    · simp only [h1, h2, h3, h4, h5, h6, hk, ↓reduceIte, colSum_add]; ring
  · show w1 * pubR pb 68 * trip ((T + T') 109) ((T + T') 111) ((T + T') 113) =
      w1 * pubR pb 68 * trip (T 109) (T 111) (T 113) + w1 * pubR pb 68 * trip (T' 109) (T' 111) (T' 113)
    simp only [trip, Pi.add_apply]; ring

theorem rowv_smul (r : ℕ) (w1 : R) (k : ℕ) (hk : k < 32 ∨ k = 42) :
    rowv m r pb δ w1 (fun q => c * T q) k = c * rowv m r pb δ w1 T k := by
  rcases hk with hk | rfl
  · unfold rowv; simp only
    by_cases h1 : k < 4
    · simp only [h1, ↓reduceIte]; ring
    by_cases h2 : k < 6
    · simp only [h1, h2, ↓reduceIte]; ring
    by_cases h3 : k < 8
    · simp only [h1, h2, h3, ↓reduceIte]; ring
    by_cases h4 : k < 10
    · simp only [h1, h2, h3, h4, ↓reduceIte]; ring
    by_cases h5 : k < 12
    · simp only [h1, h2, h3, h4, h5, ↓reduceIte]; ring
    by_cases h6 : k < 16
    · simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, rate_smul]; ring
    · simp only [h1, h2, h3, h4, h5, h6, hk, ↓reduceIte, colSum_smul]; ring
  · show w1 * pubR pb 68 * trip (c * T 109) (c * T 111) (c * T 113) = c * (w1 * pubR pb 68 * trip (T 109) (T 111) (T 113))
    simp only [trip]; ring

theorem rowv_const (r : ℕ) (w1 : R) (hr : r ≤ 1) : rowv m r pb δ w1 T (40 + r) = rowv m r pb δ w1 T' (40 + r) := by
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> rfl

theorem pinsF_add_T : pinsF m δ g (T + T') = pinsF m δ g T + pinsF m δ g T' := by
  have := foldl_add (pinStep m δ g (T + T')) (pinStep m δ g T) (pinStep m δ g T')
    (fun a a' i => by unfold pinStep; simp only; split_ifs <;> simp only [Pi.add_apply] <;> ring) (List.range 87) 0 0
  rw [add_zero] at this
  rw [pinsF_eq, pinsF_eq, pinsF_eq, this]

theorem pinsF_smul_T : pinsF m δ g (fun q => c * T q) = c * pinsF m δ g T := by
  have := foldl_mul c (pinStep m δ g (fun q => c * T q)) (pinStep m δ g T)
    (fun a i => by unfold pinStep; simp only; split_ifs <;> ring) (List.range 87) 0
  rw [mul_zero] at this
  rw [pinsF_eq, pinsF_eq, this]

theorem zeroF_add_T (w : R) : zeroF m pb w g (T + T') = zeroF m pb w g T + zeroF m pb w g T' := by
  unfold zeroF; simp only [rate_add]; rw [← sum_add_distrib]; refine sum_congr rfl fun j _ => ?_; ring

theorem zeroF_smul_T (w : R) : zeroF m pb w g (fun q => c * T q) = c * zeroF m pb w g T := by
  unfold zeroF; simp only [rate_smul]; rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; ring

theorem rhoF_add_T (w : R) : rhoF pb w g (T + T') = rhoF pb w g T + rhoF pb w g T' := by
  unfold rhoF; simp only [rate_add]; ring

theorem rhoF_smul_T (w : R) : rhoF pb w g (fun q => c * T q) = c * rhoF pb w g T := by
  unfold rhoF; simp only [rate_smul]; ring

theorem foldsF_add_T (w : R) : foldsF m pb w g (T + T') = foldsF m pb w g T + foldsF m pb w g T' := by
  unfold foldsF; simp only [rate_add]; rw [← sum_add_distrib]; refine sum_congr rfl fun j _ => ?_; ring

theorem foldsF_smul_T (w : R) : foldsF m pb w g (fun q => c * T q) = c * foldsF m pb w g T := by
  unfold foldsF; simp only [rate_smul]; rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; ring

theorem tailF_add_T (w : R) : tailF m pb δ w g (T + T') = tailF m pb δ w g T + tailF m pb δ w g T' := by
  unfold tailF; simp only [rate_add]
  rw [show ∀ a b c d e f : R, a + b + c + (d + e + f) = (a + d) + (b + e) + (c + f) from fun _ _ _ _ _ _ => by ring,
    ← sum_add_distrib]
  congr 1; · congr 1 <;> ring
  refine sum_congr rfl fun j _ => ?_; ring

theorem tailF_smul_T (w : R) : tailF m pb δ w g (fun q => c * T q) = c * tailF m pb δ w g T := by
  unfold tailF; simp only [rate_smul]
  rw [show ∀ a b s : R, c * (a + b + s) = c * a + c * b + c * s from fun _ _ _ => by ring, mul_sum]
  congr 1; · congr 1 <;> ring
  refine sum_congr rfl fun j _ => ?_; ring

theorem stageAF_add_T : stageAF m pb δ g (T + T') = stageAF m pb δ g T + stageAF m pb δ g T' := by
  unfold stageAF; simp only [zeroF_add_T, rhoF_add_T, foldsF_add_T, tailF_add_T]; ring

theorem stageAF_smul_T : stageAF m pb δ g (fun q => c * T q) = c * stageAF m pb δ g T := by
  unfold stageAF; simp only [zeroF_smul_T, rhoF_smul_T, foldsF_smul_T, tailF_smul_T]; ring

theorem blk_le (a : ℕ) : blk a ≤ 1 := by unfold blk; omega

theorem queryF_add_T (r : ℕ) (w1 w0 : R) (j : ℕ) :
    queryF m r pb δ w1 w0 g (T + T') j = queryF m r pb δ w1 w0 g T j + queryF m r pb δ w1 w0 g T' j := by
  have hrw : ∀ k, k < 32 → rowv m r pb δ w1 (T + T') k = rowv m r pb δ w1 T k + rowv m r pb δ w1 T' k :=
    fun k hk => rowv_add m pb δ T T' r w1 k (Or.inl hk)
  unfold queryF
  simp (disch := first | omega | (simp only [blk]; omega)) only [hrw, colSum_add, digSum_add, Pi.add_apply, trip]
  split_ifs <;> ring

theorem queryF_smul_T (r : ℕ) (w1 w0 : R) (j : ℕ) :
    queryF m r pb δ w1 w0 g (fun q => c * T q) j = c * queryF m r pb δ w1 w0 g T j := by
  have hrw : ∀ k, k < 32 → rowv m r pb δ w1 (fun q => c * T q) k = c * rowv m r pb δ w1 T k :=
    fun k hk => rowv_smul m pb δ T c r w1 k (Or.inl hk)
  unfold queryF
  simp (disch := first | omega | (simp only [blk]; omega)) only [hrw, colSum_smul, digSum_smul, trip]
  split_ifs <;> ring

theorem roundEndF_add_T (r : ℕ) (hr : r ≤ 1) (w1 w0 : R) :
    roundEndF m r pb δ w1 w0 g (T + T') = roundEndF m r pb δ w1 w0 g T + roundEndF m r pb δ w1 w0 g T' := by
  unfold roundEndF
  simp only
  rw [rowv_const m pb δ (T + T') T r w1 hr, rowv_add m pb δ T T' r w1 42 (Or.inr rfl)]
  rw [rowv_const m pb δ T' T r w1 hr]
  simp only [rate_add, digSum_add, Pi.add_apply, mul_add, sum_add_distrib]
  ring

theorem roundEndF_smul_T (r : ℕ) (hr : r ≤ 1) (w1 w0 : R) :
    roundEndF m r pb δ w1 w0 g (fun q => c * T q) = c * roundEndF m r pb δ w1 w0 g T := by
  unfold roundEndF
  simp only
  rw [rowv_const m pb δ (fun q => c * T q) T r w1 hr, rowv_smul m pb δ T c r w1 42 (Or.inr rfl)]
  simp only [rate_smul, digSum_smul]
  have h2 : ∀ (A : ℕ → R) (C' : ℕ → R), ∑ j ∈ range (qOf m r), A j * (c * C' j) =
      c * ∑ j ∈ range (qOf m r), A j * C' j :=
    fun A C' => by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [h2]; ring

theorem queriesF_add_T : queriesF m pb δ g (T + T') = queriesF m pb δ g T + queriesF m pb δ g T' := by
  unfold queriesF
  simp only
  rw [← sum_add_distrib]
  refine sum_congr rfl fun r hr => ?_
  have hr' : r ≤ 1 := by have := mem_range.1 hr; omega
  rw [roundEndF_add_T m pb δ g T T' r hr']
  simp only [queryF_add_T, sum_add_distrib]; ring

theorem queriesF_smul_T : queriesF m pb δ g (fun q => c * T q) = c * queriesF m pb δ g T := by
  unfold queriesF
  simp only
  rw [mul_sum]
  refine sum_congr rfl fun r hr => ?_
  have hr' : r ≤ 1 := by have := mem_range.1 hr; omega
  rw [roundEndF_smul_T m pb δ g T c r hr']
  simp only [queryF_smul_T, ← mul_sum]; ring

theorem claimsF_add_T : claimsF m pb δ g (T + T') = claimsF m pb δ g T + claimsF m pb δ g T' := by
  unfold claimsF; simp only [pinsF_add_T, stageAF_add_T, queriesF_add_T, Pi.add_apply]; ring

theorem claimsF_smul_T : claimsF m pb δ g (fun q => c * T q) = c * claimsF m pb δ g T := by
  unfold claimsF; simp only [pinsF_smul_T, stageAF_smul_T, queriesF_smul_T]; ring

end TT

/-! ### Reads -/

section Congr

variable {g g' T T' : ℕ → R} (hg : ∀ x, x < 1024 → g x = g' x) (hT : ∀ q, q < 128 → T q = T' q)
include hg hT

omit hg in
theorem rate_congr (k : ℕ) (hk : k < 4) : rate T k = rate T' k := by
  unfold rate; rw [hT _ (by omega), hT _ (by omega), hT _ (by omega)]

omit hg in
theorem colSum_congr (n h : ℕ) (hn : h + 2 * n ≤ 128) : colSum δ T n h = colSum δ T' n h := by
  unfold colSum; exact sum_congr rfl fun c hc => by rw [hT _ (by have := mem_range.1 hc; omega)]

omit hg in
theorem digSum_congr (n : ℕ) (hn : n ≤ 32) : digSum T n = digSum T' n := by
  unfold digSum; exact sum_congr rfl fun c hc => by rw [hT _ (by have := mem_range.1 hc; omega)]

omit hg in
theorem rowv_congr (r : ℕ) (hr : r ≤ 1) (w1 : R) (k : ℕ) : rowv m r pb δ w1 T k = rowv m r pb δ w1 T' k := by
  unfold rowv; simp only
  by_cases h1 : k < 4
  · simp only [h1, ↓reduceIte]; rw [hT _ (by omega)]
  by_cases h2 : k < 6
  · simp only [h1, h2, ↓reduceIte]; rw [hT _ (by omega)]
  by_cases h3 : k < 8
  · simp only [h1, h2, h3, ↓reduceIte]
  by_cases h4 : k < 10
  · simp only [h1, h2, h3, h4, ↓reduceIte]; rw [hT _ (by omega)]
  by_cases h5 : k < 12
  · simp only [h1, h2, h3, h4, h5, ↓reduceIte]
  by_cases h6 : k < 16
  · simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]; rw [rate_congr hT _ (by omega)]
  by_cases h7 : k < 32
  · simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]
    rw [colSum_congr δ hT _ _ (by split_ifs <;> omega)]
  · simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]
    split_ifs <;> first | rfl | (simp only [trip]; rw [hT 109 (by omega), hT 111 (by omega), hT 113 (by omega)])

omit hg hT in
theorem foldOf_le (hm : m ≤ 1) (i : ℕ) (hi : i ≤ 16) : foldOf m i ≤ 136 := by
  unfold foldOf; simp only [Tarn.choose, Tarn.wlt, Tarn.wadd, Tarn.wmul, Nat.reducePow]; split_ifs <;> omega

theorem pinsF_congr (hm : m ≤ 1) : pinsF m δ g T = pinsF m δ g' T' := by
  rw [pinsF_eq, pinsF_eq]
  suffices ∀ n, n ≤ 87 → (List.range n).foldl (pinStep m δ g T) 0 = (List.range n).foldl (pinStep m δ g' T') 0 from
    this 87 le_rfl
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil]
    have hc := pinCol_le (87 * m + (86 - n)) (by omega)
    generalize (List.range n).foldl (pinStep m δ g' T') 0 = A
    unfold pinStep; simp only
    by_cases h0 : pinCell (87 * m + (86 - n)) = 0
    · simp only [h0, ↓reduceIte]
    simp only [h0, ↓reduceIte]
    rw [hg _ (Nat.mod_lt _ (by decide))]
    by_cases hv : 84 < 86 - n
    · simp only [hv, ↓reduceIte]
      by_cases h18 : 18 < 86 - n ∧ 86 - n < 77
      · simp only [h18, ↓reduceIte]; rw [hT _ (by omega), hT _ (by omega), hT _ (by omega)]
      · simp only [h18, ↓reduceIte]; rw [hT _ (by omega)]
    · simp only [hv, ↓reduceIte]
      by_cases h18 : 18 < 86 - n ∧ 86 - n < 77
      · simp only [h18, ↓reduceIte]; rw [hT _ (by omega), hT _ (by omega), hT _ (by omega)]
      · simp only [h18, ↓reduceIte]; rw [hT _ (by omega)]

theorem zeroF_congr (hm : m ≤ 1) (w : R) : zeroF m pb w g T = zeroF m pb w g' T' := by
  unfold zeroF; simp only
  rw [rate_congr hT 0 (by decide), rate_congr hT 1 (by decide), rate_congr hT 2 (by decide), rate_congr hT 3 (by decide)]
  exact sum_congr rfl fun j hj => by
    have := mem_range.1 hj
    rw [hg _ (by omega), hg _ (by omega)]

theorem rhoF_congr (w : R) : rhoF pb w g T = rhoF pb w g' T' := by
  unfold rhoF; rw [rate_congr hT 0 (by decide), hg 18 (by decide), hg 93 (by decide)]

theorem foldsF_congr (hm : m ≤ 1) (w : R) : foldsF m pb w g T = foldsF m pb w g' T' := by
  unfold foldsF; simp only
  rw [rate_congr hT 0 (by decide), rate_congr hT 1 (by decide)]
  exact sum_congr rfl fun ii hii => by
    have := mem_range.1 hii
    rw [hg _ (by have := foldOf_le m hm (15 + m - ii) (by omega); omega)]

theorem tailF_congr (hm : m ≤ 1) (w : R) : tailF m pb δ w g T = tailF m pb δ w g' T' := by
  unfold tailF; simp only
  rw [rate_congr hT 0 (by decide), rate_congr hT 1 (by decide), rate_congr hT 2 (by decide),
    rate_congr hT 3 (by decide), hg 18 (by decide), hg 93 (by decide),
    hg _ (by unfold root1Of; simp only [Tarn.choose]; split_ifs <;> omega)]
  congr 1
  exact sum_congr rfl fun i hi => by
    have h1 := mem_range.1 hi
    have h2 : 2 ^ (5 + m) ≤ 64 := by rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> decide
    rw [hg _ (by unfold finalOf; omega)]

theorem stageAF_congr (hm : m ≤ 1) : stageAF m pb δ g T = stageAF m pb δ g' T' := by
  unfold stageAF; simp only
  rw [zeroF_congr m pb hg hT hm, rhoF_congr pb hg hT, foldsF_congr m pb hg hT hm, tailF_congr m pb δ hg hT hm]

omit hT in
theorem gg_congr (a : ℕ) : gg g a = gg g' a := by
  unfold gg; exact hg _ (Nat.mod_lt _ (by decide))

theorem queryF_congr (hm : m ≤ 1) (r : ℕ) (hr : r ≤ 1) (w1 w0 : R) (j : ℕ) :
    queryF m r pb δ w1 w0 g T j = queryF m r pb δ w1 w0 g' T' j := by
  unfold queryF; simp only [gg_congr hg, rowv_congr m pb δ hT r hr]
  rw [colSum_congr δ hT (32 + 16 * r) 1 (by omega), digSum_congr hT 32 (by omega), digSum_congr hT (11 + m) (by omega),
    hT 1 (by decide), hT 107 (by decide), hT 109 (by decide), hT 111 (by decide)]

theorem roundEndF_congr (hm : m ≤ 1) (r : ℕ) (hr : r ≤ 1) (w1 w0 : R) :
    roundEndF m r pb δ w1 w0 g T = roundEndF m r pb δ w1 w0 g' T' := by
  unfold roundEndF; simp only [gg_congr hg, rowv_congr m pb δ hT r hr]
  rw [digSum_congr hT (if m = 0 then 9 - r else 11) (by split_ifs <;> omega), digSum_congr hT 32 (by omega),
    hT 64 (by decide)]
  rw [sum_congr rfl fun j _ => by rw [rate_congr hT (j % 4) (Nat.mod_lt _ (by decide))]]

theorem queriesF_congr (hm : m ≤ 1) : queriesF m pb δ g T = queriesF m pb δ g' T' := by
  unfold queriesF; simp only
  exact sum_congr rfl fun r hr => by
    have hr' : r ≤ 1 := by have := mem_range.1 hr; omega
    rw [roundEndF_congr m pb δ hg hT hm r hr', sum_congr rfl fun j _ => queryF_congr m pb δ hg hT hm r hr' _ _ j]

/-- **The claim part reads row weights below 1024 and entries below 128.** -/
theorem claimsF_congr (hm : m ≤ 1) : claimsF m pb δ g T = claimsF m pb δ g' T' := by
  unfold claimsF
  rw [hg 0 (by decide), hT 0 (by decide), pinsF_congr m δ hg hT hm, stageAF_congr m pb δ hg hT hm,
    queriesF_congr m pb δ hg hT hm]

end Congr

/-! ### Decomposition -/

/-- The unit row weight / entry at `a`. -/
def eU (a x : ℕ) : R := if a = x then 1 else 0

theorem claimsF_zero_g (T : ℕ → R) : claimsF m pb δ (fun _ => (0 : R)) T = 0 := by
  have := claimsF_smul_g m pb δ T (fun _ => (0 : R)) 0
  simpa using this

theorem claimsF_zero_T (g : ℕ → R) : claimsF m pb δ g (fun _ => (0 : R)) = 0 := by
  have := claimsF_smul_T m pb δ g (fun _ => (0 : R)) 0
  simpa using this

theorem claimsF_sum_g (T : ℕ → R) (c : ℕ → R) (h : ℕ → ℕ → R) :
    ∀ s : Finset ℕ, claimsF m pb δ (fun x => ∑ a ∈ s, c a * h a x) T = ∑ a ∈ s, c a * claimsF m pb δ (h a) T := by
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using claimsF_zero_g m pb δ T
  | insert a s ha ih =>
    rw [sum_insert ha]
    have e : (fun x => ∑ a ∈ insert a s, c a * h a x) = (fun x => c a * h a x) + (fun x => ∑ a ∈ s, c a * h a x) := by
      funext x; rw [sum_insert ha]; rfl
    rw [e, claimsF_add_g, claimsF_smul_g, ih]

theorem claimsF_sum_T (g : ℕ → R) (c : ℕ → R) (h : ℕ → ℕ → R) :
    ∀ s : Finset ℕ, claimsF m pb δ g (fun x => ∑ a ∈ s, c a * h a x) = ∑ a ∈ s, c a * claimsF m pb δ g (h a) := by
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using claimsF_zero_T m pb δ g
  | insert a s ha ih =>
    rw [sum_insert ha]
    have e : (fun x => ∑ a ∈ insert a s, c a * h a x) = (fun x => c a * h a x) + (fun x => ∑ a ∈ s, c a * h a x) := by
      funext x; rw [sum_insert ha]; rfl
    rw [e, claimsF_add_T, claimsF_smul_T, ih]

theorem sum_eU (c : ℕ → R) (N x : ℕ) (hx : x < N) : ∑ a ∈ range N, c a * eU a x = c x := by
  rw [sum_eq_single x (fun b _ hb => by simp [eU, hb]) (fun h => absurd (mem_range.2 hx) h)]
  simp [eU]

/-- **The claim part is bilinear**: a sum over unit row weights and entries. -/
theorem claimsF_decomp (hm : m ≤ 1) (g T : ℕ → R) :
    claimsF m pb δ g T = ∑ a ∈ range 1024, ∑ q ∈ range 128, g a * T q * claimsF m pb δ (eU a) (eU q) := by
  rw [claimsF_congr m pb δ (g' := fun x => ∑ a ∈ range 1024, g a * eU a x)
    (T' := fun x => ∑ q ∈ range 128, T q * eU q x) (fun x hx => (sum_eU g 1024 x hx).symm)
    (fun x hx => (sum_eU T 128 x hx).symm) hm, claimsF_sum_g]
  refine sum_congr rfl fun a _ => ?_
  rw [claimsF_sum_T, mul_sum]
  exact sum_congr rfl fun q _ => by ring

end

end Refine.FunLin
