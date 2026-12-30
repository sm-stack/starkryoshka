import BeepRvm.Union

/-!
The first batch is the frozen PIOP with an additional independent coin.
The prover commits to both groups before learning either batching coin.
Only the folds and later messages may depend on the group coin. We keep
the direct terminal check as an intermediate game for the closing proof.
-/

open Finset Beep
open BeepRvm (Shape OodS OodS1 Mid ip_sum_left ip_smul_left')

namespace BeepVmless

set_option maxHeartbeats 1200000

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {P : Shape}

/-- Lookup copy equations, as in soundcalc's COPY_COUNT. Nine nodes each
have eight child fields, three draws and two inputs. Then come eight outputs,
nine sets of eight coordinates and two pins per zerocheck round. -/
def lookupCopies : ℕ := 9 * (8 + 3 + 2) + 8 + 8 * 9 + 2 * 13

/-- The core has no fixed claims and hence no copy terms. -/
def copies (P : Shape) := min lookupCopies P.Nc

structure Model (F : Type) [Field F] (P : Shape) extends BeepRvm.Model F P where
  copyW : Fin (copies P) → Rows P.k0 → Fin P.K0 → F
  copyV : Fin (copies P) → F

def Valid (M : Model F P) (c : Rows P.k0 → Fin P.K0 → F) : Prop :=
  BeepRvm.Valid M.toModel c ∧ ∀ j, ip (M.copyW j) c = M.copyV j

abbrev PiopCoins (F : Type) (P : Shape) := BeepRvm.PiopCoins F P × F
abbrev H0 (F : Type) (P : Shape) := OodS F P × PiopCoins F P × (Fin P.k0 → F)
abbrev Coins (F : Type) (P : Shape) :=
  OodS F P × PiopCoins F P × (Fin P.k0 → F) × OodS1 F P × Mid F P × (Fin P.k1 → F) ×
    Fin (2 ^ P.w1) × (Fin P.q1 → Fin P.n1)

structure Prover (F : Type) [Field F] (P : Shape) where
  /-- Only y0, zc and opens are used from this strategy. -/
  front : BeepRvm.Prover F P
  s0 : OodS F P → PiopCoins F P → (Fin P.k0 → F) → Fin P.k0 → Msg F P.m
  hs0 : ∀ z θ, Causal (s0 z θ)
  U1 : H0 F P → Fin P.n1 → Rows P.k1 → F
  y1 : H0 F P → OodS1 F P → Fin P.m → F
  s1 : H0 F P → OodS1 F P → Mid F P → (Fin P.k1 → F) → Fin P.k1 → Msg F P.m
  hs1 : ∀ h z μ, Causal (s1 h z μ)
  fin : H0 F P → OodS1 F P → Mid F P → (Fin P.k1 → F) → Fin P.K1 → F

variable (M : Model F P) (Pr : Prover F P)

def W0 (θ : PiopCoins F P) : Rows P.k0 → Fin P.K0 → F :=
  BeepRvm.W0 M.toModel θ.1 + θ.2 • ∑ j : Fin (copies P), θ.1.2.2.2 ^ (j : ℕ) • M.copyW j

def v0 (z : OodS F P) (θ : PiopCoins F P) : F :=
  BeepRvm.v0 M.toModel θ.1.2.2.2 (Pr.front.opens z θ.1.1 θ.1.2.1 θ.1.2.2.1) +
    θ.2 * ∑ j : Fin (copies P), θ.1.2.2.2 ^ (j : ℕ) * M.copyV j

abbrev piopOk (z : OodS F P) (θ : PiopCoins F P) :=
  BeepRvm.piopOk M.toModel Pr.front z θ.1

def piopCost (P : Shape) := P.C - 1 + P.ℓ + P.ℓ * P.Dz + (P.No + P.Nc - 1)

/-- At most one successful group challenge unless both polynomials vanish. -/
lemma group_count {T : Type} [Fintype T] [DecidableEq T] (A B : T → F) (ok : T → Prop) [DecidablePred ok]
    (win : T × F → Prop) [DecidablePred win]
    (hw : ∀ t g, win (t,g) → ok t ∧ A t + g * B t = 0) (d : ℕ)
    (hc : Fintype.card F * (univ.filter (fun t => ok t ∧ A t = 0 ∧ B t = 0)).card ≤
      d * Fintype.card T) :
    (univ.filter win).card ≤ (d + 1) * Fintype.card T := by
  let both := fun t => ok t ∧ A t = 0 ∧ B t = 0
  let single := fun θ : T × F => B θ.1 ≠ 0 ∧ A θ.1 + θ.2 * B θ.1 = 0
  have hs : (univ.filter single).card ≤ Fintype.card T := by
    refine (card_filter_prod_le single 1 fun t => ?_).trans (by simp)
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨hne, he⟩ := (mem_filter.mp ha).2
    exact mul_right_cancel₀ hne (add_left_cancel (he.trans (mem_filter.mp hb).2.2.symm))
  have hboth : (univ.filter (fun θ : T × F => both θ.1)).card ≤ d * Fintype.card T := by
    rw [card_filter_fst (β := F) both, mul_comm]
    exact hc
  have cover : ∀ θ, win θ → both θ.1 ∨ single θ := by
    rintro ⟨t,g⟩ h
    obtain ⟨ho, he⟩ := hw t g h
    by_cases hb : B t = 0
    · exact Or.inl ⟨ho, by simpa [hb] using he, hb⟩
    · exact Or.inr ⟨hb, he⟩
  rw [add_mul, one_mul]
  exact (card_filter_mono cover).trans ((card_filter_or_le _ _).trans (add_le_add hboth hs))

lemma copy_count (P : Shape) (b : Fin (copies P) → F) (hb : b ≠ 0) :
    Fintype.card F * (univ.filter (fun t : BeepRvm.PiopCoins F P =>
      ∑ j : Fin (copies P), t.2.2.2 ^ (j : ℕ) * b j = 0)).card ≤
        piopCost P * Fintype.card (BeepRvm.PiopCoins F P) := by
  have hd : copies P - 1 ≤ piopCost P := by
    unfold copies piopCost
    omega
  let R := fun t : BeepRvm.PiopCoins F P => ∑ j : Fin (copies P), t.2.2.2 ^ (j : ℕ) * b j = 0
  have hh := card_filter_prod_le R (Fintype.card (Fin P.ℓ → F) *
      (Fintype.card (Fin P.ℓ → F) * piopCost P)) fun _ =>
    card_filter_prod_le _ _ fun _ => card_filter_prod_le _ _ fun _ => (card_batch_le hb).trans hd
  refine (Nat.mul_le_mul_left _ hh).trans ?_
  simp only [BeepRvm.PiopCoins, Fintype.card_prod]
  exact le_of_eq (by ring)

omit [Fintype F] [DecidableEq F] in
lemma mix_eq (a b c d g : F) (h : a + g * b = c + g * d) :
    a - c + g * (b - d) = 0 := by linear_combination h

/-- Grouped PIOP soundness. If the first relation holds, a false copy
equation leaves a nonzero polynomial of degree at most 222. -/
theorem piop_bound (z : OodS F P) (c : Rows P.k0 → Fin P.K0 → F) (hc : ¬ Valid M c) :
    (univ.filter (fun θ : PiopCoins F P => piopOk M Pr z θ ∧
      ip (W0 M θ) c = v0 M Pr z θ)).card ≤
      (piopCost P + 1) * Fintype.card (BeepRvm.PiopCoins F P) := by
  classical
  let b := fun j => ip (M.copyW j) c - M.copyV j
  let B := fun t : BeepRvm.PiopCoins F P => ∑ j : Fin (copies P), t.2.2.2 ^ (j : ℕ) * b j
  let A := fun t : BeepRvm.PiopCoins F P => ip (BeepRvm.W0 M.toModel t) c -
    BeepRvm.v0 M.toModel t.2.2.2 (Pr.front.opens z t.1 t.2.1 t.2.2.1)
  refine group_count A B (BeepRvm.piopOk M.toModel Pr.front z) _ ?_ (piopCost P) ?_
  · rintro t g ⟨hok, he⟩
    refine ⟨hok, ?_⟩
    simp only [W0, v0, ip_add_left, ip_sum_left, ip_smul_left'] at he
    simp only [A, B, b, mul_sub, sum_sub_distrib]
    simpa only [mul_sub] using mix_eq _ _ _ _ _ he
  by_cases hv : BeepRvm.Valid M.toModel c
  · have hb : b ≠ 0 := fun h => hc ⟨hv, fun j => sub_eq_zero.mp (congrFun h j)⟩
    refine le_trans ?_ (copy_count P b hb)
    exact Nat.mul_le_mul_left _ (card_filter_mono fun _ h => h.2.2)
  · have he : Fintype.card (BeepRvm.PiopCoins F P) =
        Fintype.card F * (Fintype.card F ^ P.ℓ * (Fintype.card F ^ P.ℓ * Fintype.card F)) := by
      simp [BeepRvm.PiopCoins, Fintype.card_pi]
    rw [he]
    refine le_trans ?_ (BeepRvm.piop_bound M.toModel Pr.front z c hv)
    exact Nat.mul_le_mul_left _ (card_filter_mono fun t ht => ⟨ht.1, sub_eq_zero.mp ht.2.1⟩)

end BeepVmless
