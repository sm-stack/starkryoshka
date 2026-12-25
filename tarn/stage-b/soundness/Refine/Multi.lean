import Refine.Deg
import Beep.Round

/-!
# Multilinear functions and folds (Phase B7c, Leg B)

`Aff G`: `G` is affine in every coordinate. Such a function is the
multilinear extension of its values at the Boolean points (`aff_mle`), so it
has degree one in every variable (`Aff.deg`), and folding the table of its
Boolean values at coins `ρ` gives `G ρ` (`foldAll_aff`). The closed forms the
verifier evaluates (selectors, row kernels, eq tables) are affine by
construction; `Indep` tracks the coordinates a factor does not read, so that
products of factors on disjoint coordinates stay affine.
-/

namespace Refine.Multi

open Finset Beep Function

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ℓ : ℕ}

/-- `G` does not read coordinate `i`. -/
def Indep (G : (Fin ℓ → F) → F) (i : Fin ℓ) : Prop := ∀ r x, G (update r i x) = G r

/-- `G` is affine in every coordinate. -/
def Aff (G : (Fin ℓ → F) → F) : Prop :=
  ∀ i r x, G (update r i x) = (1 - x) * G (update r i 0) + x * G (update r i 1)

theorem Indep.const (a : F) (i : Fin ℓ) : Indep (fun _ => a) i := fun _ _ => rfl

theorem Indep.coord {i j : Fin ℓ} (h : j ≠ i) : Indep (fun r : Fin ℓ → F => r j) i := fun r x => by
  simp [update_of_ne h]

theorem Indep.add {G H : (Fin ℓ → F) → F} {i : Fin ℓ} (hG : Indep G i) (hH : Indep H i) :
    Indep (fun r => G r + H r) i := fun r x => by simp only [hG r x, hH r x]

theorem Indep.sub {G H : (Fin ℓ → F) → F} {i : Fin ℓ} (hG : Indep G i) (hH : Indep H i) :
    Indep (fun r => G r - H r) i := fun r x => by simp only [hG r x, hH r x]

theorem Indep.mul {G H : (Fin ℓ → F) → F} {i : Fin ℓ} (hG : Indep G i) (hH : Indep H i) :
    Indep (fun r => G r * H r) i := fun r x => by simp only [hG r x, hH r x]

theorem Indep.sum {ι : Type*} (s : Finset ι) {G : ι → (Fin ℓ → F) → F} {i : Fin ℓ}
    (h : ∀ k ∈ s, Indep (G k) i) : Indep (fun r => ∑ k ∈ s, G k r) i := fun r x =>
  sum_congr rfl fun k hk => h k hk r x

theorem Indep.aff {G : (Fin ℓ → F) → F} {i : Fin ℓ} (h : Indep G i) (r : Fin ℓ → F) (x : F) :
    G (update r i x) = (1 - x) * G (update r i 0) + x * G (update r i 1) := by
  rw [h, h, h]; ring

theorem Aff.const (a : F) : Aff (ℓ := ℓ) (fun _ => a) := fun _ _ _ => by ring

theorem Aff.coord (j : Fin ℓ) : Aff (fun r : Fin ℓ → F => r j) := fun i r x => by
  by_cases h : j = i
  · subst h; simp
  · simp [update_of_ne h]; ring

theorem Aff.add {G H : (Fin ℓ → F) → F} (hG : Aff G) (hH : Aff H) : Aff (fun r => G r + H r) :=
  fun i r x => by simp only [hG i r x, hH i r x]; ring

theorem Aff.sub {G H : (Fin ℓ → F) → F} (hG : Aff G) (hH : Aff H) : Aff (fun r => G r - H r) :=
  fun i r x => by simp only [hG i r x, hH i r x]; ring

theorem Aff.cmul (a : F) {G : (Fin ℓ → F) → F} (hG : Aff G) : Aff (fun r => a * G r) :=
  fun i r x => by simp only [hG i r x]; ring

theorem Aff.sum {ι : Type*} (s : Finset ι) {G : ι → (Fin ℓ → F) → F} (h : ∀ k ∈ s, Aff (G k)) :
    Aff (fun r => ∑ k ∈ s, G k r) := fun i r x => by
  dsimp only
  rw [sum_congr rfl fun k hk => h k hk i r x, sum_add_distrib, mul_sum, mul_sum]

/-- Products of factors on disjoint coordinates are affine. -/
theorem Aff.mul {G H : (Fin ℓ → F) → F} (hG : Aff G) (hH : Aff H)
    (hd : ∀ i, Indep G i ∨ Indep H i) : Aff (fun r => G r * H r) := fun i r x => by
  dsimp only
  rcases hd i with h | h
  · rw [h r x, h r 0, h r 1, hH i r x]; ring
  · rw [h r x, h r 0, h r 1, hG i r x]; ring

theorem boolPt_cons (b : Bool) (y : Fin ℓ → Bool) :
    (boolPt (Fin.cons b y : Fin (ℓ + 1) → Bool) : Fin (ℓ + 1) → F) =
      Fin.cons (if b then 1 else 0) (boolPt y) := by
  funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [boolPt]

theorem update_cons_zero (a x : F) (r : Fin ℓ → F) :
    update (Fin.cons a r : Fin (ℓ + 1) → F) 0 x = Fin.cons x r := by
  funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [update]

theorem update_cons_succ (a x : F) (r : Fin ℓ → F) (i : Fin ℓ) :
    update (Fin.cons a r : Fin (ℓ + 1) → F) i.succ x = Fin.cons a (update r i x) := by
  funext j; refine Fin.cases ?_ (fun k => ?_) j
  · simp [update, (Fin.succ_ne_zero i).symm]
  · by_cases h : k = i
    · subst h; simp
    · simp [update, h, Fin.succ_inj]

/-- **An affine function is the multilinear extension of its Boolean
values.** -/
theorem aff_mle : ∀ {ℓ : ℕ} {G : (Fin ℓ → F) → F}, Aff G → ∀ r, G r = ∑ y, eqB r y * G (boolPt y)
  | 0, G, _, r => by
    have e : ∀ y : Fin 0 → Bool, (boolPt y : Fin 0 → F) = r := fun _ => funext fun i => i.elim0
    simp [eqB, e]
  | ℓ + 1, G, hG, r => by
    have h0 : Aff (fun pt => G (Fin.cons 0 pt)) := fun i pt x => by
      simpa only [update_cons_succ] using hG i.succ (Fin.cons 0 pt) x
    have h1 : Aff (fun pt => G (Fin.cons 1 pt)) := fun i pt x => by
      simpa only [update_cons_succ] using hG i.succ (Fin.cons 1 pt) x
    obtain ⟨a, t, rfl⟩ : ∃ a t, r = (Fin.cons a t : Fin (ℓ + 1) → F) :=
      ⟨r 0, Fin.tail r, (Fin.cons_self_tail r).symm⟩
    have ha := hG 0 (Fin.cons a t) a
    simp only [update_cons_zero] at ha
    rw [ha, aff_mle h0 t, aff_mle h1 t, sum_bool_succ, mul_sum, mul_sum]
    congr 1 <;> refine sum_congr rfl fun y _ => ?_ <;> rw [eqB_cons, boolPt_cons] <;> simp <;> ring

/-- **Affine functions have degree one in every variable.** -/
theorem Aff.deg {G : (Fin ℓ → F) → F} (h : Aff G) : Deg ℓ G 1 := by
  have e : G = fun r => ∑ y, eqB r y * G (boolPt y) := funext (aff_mle h)
  rw [e]; exact Deg.mle _

/-- **Folding every row is the `eq`-weighted sum.** -/
theorem foldAll_eq {β : Type*} [AddCommGroup β] [Module F β] :
    ∀ (k : ℕ) (ρ : Fin k → F) (f : Rows k → β) (i : Rows 0), foldAll k ρ f i = ∑ y, eqB ρ y • f y
  | 0, ρ, f, i => by
    have e : ∀ y : Rows 0, y = i := fun y => funext fun j => j.elim0
    simp [foldAll, eqB, e]
  | k + 1, ρ, f, i => by
    simp only [foldAll]
    rw [foldAll_eq k (Fin.tail ρ) (Beep.fold (ρ 0) f) i, sum_bool_succ]
    simp only [Beep.fold]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    have e : ρ = Fin.cons (ρ 0) (Fin.tail ρ) := (Fin.cons_self_tail ρ).symm
    rw [e, eqB_cons, eqB_cons]
    simp only [Fin.cons_zero, Fin.tail_cons, Bool.false_eq_true, if_false, if_true]
    simp only [smul_add, smul_sub, smul_smul, sub_mul, one_mul, sub_smul,
      mul_comm (eqB (Fin.tail ρ) y) (ρ 0)]
    abel

/-- **Folding the table of an affine function evaluates it.** -/
theorem foldAll_aff {k : ℕ} (ρ : Fin k → F) {G : (Fin k → F) → F} (h : Aff G) (i : Rows 0) :
    foldAll k ρ (fun y => G (boolPt y)) i = G ρ := by
  rw [foldAll_eq, aff_mle h ρ]; rfl

end Refine.Multi
