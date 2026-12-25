import Refine.FunF

/-!
# Naturality of the claim part (Phase B7c, Leg C)

`claimsF_map`: an `F`-algebra map commutes with `FunF.claimsF`. With the
evaluation `F[X] → F` at `δ` this turns the polynomial claim tables of the
model into the verifier's field computation.
-/

namespace Refine.FunNat

open Finset Refine.FunF StageB

noncomputable section

variable {R R' : Type} [CommRing R] [Algebra F R] [CommRing R'] [Algebra F R'] (φ : R →ₐ[F] R')

variable (m : ℕ) (pb : ℕ → F) (δ : R) (g T : ℕ → R)

theorem trip_map (a b c : R) : φ (trip a b c) = trip (φ a) (φ b) (φ c) := by
  simp [trip, map_add, map_mul, AlgHom.commutes]

theorem rate_map (k : ℕ) : φ (rate T k) = rate (fun q => φ (T q)) k := by
  simp only [rate, trip_map]

theorem pubR_map (i : ℕ) : φ (pubR pb i : R) = (pubR pb i : R') := by
  simp [pubR, AlgHom.commutes]

theorem coinR_map (i : ℕ) : φ (coinR pb i : R) = (coinR pb i : R') := pubR_map φ pb _

theorem muAt_map (w1 : R) (n : ℕ) : φ (muAt m pb w1 n) = muAt m pb (φ w1) n := by
  simp [muAt, map_mul, map_prod, map_sub, coinR_map, map_ofNat]

omit [CommRing R'] [Algebra F R'] in
theorem foldl_map {α β : Type} (ψ : α → β) (f : α → ℕ → α) (f' : β → ℕ → β)
    (h : ∀ a i, ψ (f a i) = f' (ψ a) i) : ∀ (L : List ℕ) (a : α), ψ (L.foldl f a) = L.foldl f' (ψ a)
  | [], _ => rfl
  | i :: L, a => by rw [List.foldl_cons, List.foldl_cons, foldl_map ψ f f' h L, h]

theorem pinsF_map : φ (pinsF m δ g T) = pinsF m (φ δ) (fun x => φ (g x)) (fun q => φ (T q)) := by
  unfold pinsF
  rw [foldl_map φ _ _ (fun a i => ?_), map_zero]
  simp only
  split_ifs <;> simp [map_add, map_mul, AlgHom.commutes]

theorem zeroF_map (w : R) : φ (zeroF m pb w g T) = zeroF m pb (φ w) (fun x => φ (g x)) (fun q => φ (T q)) := by
  simp only [zeroF, map_sum, map_mul, map_add, map_sub, map_prod, map_pow, pubR_map, rate_map, map_ofNat]

theorem rhoF_map (w : R) : φ (rhoF pb w g T) = rhoF pb (φ w) (fun x => φ (g x)) (fun q => φ (T q)) := by
  simp only [rhoF, map_mul, map_sub, map_prod, pubR_map, rate_map]

theorem foldsF_map (w1 : R) : φ (foldsF m pb w1 g T) = foldsF m pb (φ w1) (fun x => φ (g x)) (fun q => φ (T q)) := by
  simp only [foldsF, map_sum, map_mul, map_add, map_sub, coinR_map, rate_map, muAt_map, AlgHom.commutes,
    map_ofNat]

theorem tailF_map (w1 : R) :
    φ (tailF m pb δ w1 g T) = tailF m pb (φ δ) (φ w1) (fun x => φ (g x)) (fun q => φ (T q)) := by
  simp only [tailF, map_sum, map_mul, map_add, map_sub, map_prod, map_pow, coinR_map, pubR_map, rate_map,
    muAt_map, map_natCast, apply_ite φ, map_one]

theorem stageAF_map : φ (stageAF m pb δ g T) = stageAF m pb (φ δ) (fun x => φ (g x)) (fun q => φ (T q)) := by
  simp only [stageAF, map_add, map_mul, map_pow, zeroF_map, rhoF_map, foldsF_map, tailF_map]

theorem colSum_map (n h : ℕ) : φ (colSum δ T n h) = colSum (φ δ) (fun q => φ (T q)) n h := by
  simp only [colSum, map_sum, map_mul, map_pow]

theorem digSum_map (n : ℕ) : φ (digSum T n) = digSum (fun q => φ (T q)) n := by
  simp only [digSum, map_sum, map_mul, AlgHom.commutes]

theorem rowv_map (r : ℕ) (w1 : R) (k : ℕ) :
    φ (rowv m r pb δ w1 T k) = rowv m r pb (φ δ) (φ w1) (fun q => φ (T q)) k := by
  unfold rowv
  simp only [apply_ite φ, map_mul, map_pow, map_zero, rate_map, colSum_map, muAt_map, pubR_map, trip_map]

theorem queryF_map (r : ℕ) (w1 w0 : R) (j : ℕ) :
    φ (queryF m r pb δ w1 w0 g T j) = queryF m r pb (φ δ) (φ w1) (φ w0) (fun x => φ (g x)) (fun q => φ (T q)) j := by
  simp only [queryF, gg, map_mul, map_add, map_sub, map_pow, rowv_map, colSum_map, digSum_map, trip_map,
    apply_ite φ, map_zero]

theorem roundEndF_map (r : ℕ) (w1 w0 : R) :
    φ (roundEndF m r pb δ w1 w0 g T) = roundEndF m r pb (φ δ) (φ w1) (φ w0) (fun x => φ (g x)) (fun q => φ (T q)) := by
  simp only [roundEndF, powR, gg, map_mul, map_add, map_sub, map_pow, map_sum, rowv_map, digSum_map, rate_map,
    pubR_map, apply_ite φ, map_zero]

theorem queriesF_map : φ (queriesF m pb δ g T) = queriesF m pb (φ δ) (fun x => φ (g x)) (fun q => φ (T q)) := by
  simp only [queriesF, map_sum, map_add, map_pow, queryF_map, roundEndF_map]

/-- **Naturality of the claim part.** -/
theorem claimsF_map : φ (claimsF m pb δ g T) = claimsF m pb (φ δ) (fun x => φ (g x)) (fun q => φ (T q)) := by
  simp only [claimsF, map_add, map_mul, map_pow, pinsF_map, stageAF_map, queriesF_map]

end

end Refine.FunNat
