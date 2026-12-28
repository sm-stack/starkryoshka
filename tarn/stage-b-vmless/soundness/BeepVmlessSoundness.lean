import BeepVmless.Budget
import BeepVmless.Leaves

/-!
# VM-less BEEP soundness and wrapper admission

We quantify over arbitrary causal strategies for both BEEP games.
The fixed-verifier reduction to the two games and the lower-layer
error estimates are the interface to this abstract composition result.
No independence between failure events is required.
-/

open Beep Finset BeepVmless.Params

namespace BeepVmless

set_option maxHeartbeats 1000000
set_option maxRecDepth 16000

variable {F I : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]
  (hF : Fintype.card F = extSize) (hI : Fintype.card I = 2 ^ domainBits)
  (embed : I ↪ F)

include hF hI in
theorem outer_n17 (M : Model F (shape .outer)) (hM : ∀ c, ¬ Valid M c)
    (ix : Rows 7 ≃ Fin (shape .outer).K1) (p : Strategy .outer F I) :
    rate .outer embed M ix p ≤ Pins.outer := by
  rw [← exact_outer]
  exact (sound .outer hF hI embed M hM ix p).trans (le_add_of_nonneg_right (by positivity))

include hF hI in
theorem core_n19 (M : Model F (shape .core)) (hM : ∀ c, ¬ Valid M c)
    (ix : Rows 7 ≃ Fin (shape .core).K1) (p : Strategy .core F I) :
    rate .core embed M ix p + (fixedCost : ℚ) / extSize ≤ Pins.core := by
  rw [← exact_core]
  exact add_le_add (sound .core hF hI embed M hM ix p) le_rfl

/-- A nonzero polynomial chosen before a fresh challenge. The prefix can
include other coins. This permits the different rounds to share a sample
space, without assuming that their bad events are independent. -/
structure RootEvent (Ω F : Type) [Field F] [Fintype Ω] (d : ℕ) where
  History : Type
  finite : Fintype History
  split : Ω ≃ History × F
  coeff : History → Fin (d+1) → F
  nonzero : ∀ t, coeff t ≠ 0

variable {Ω : Type} [Fintype Ω] {d : ℕ}

abbrev RootEvent.bad (e : RootEvent Ω F d) (x : Ω) :=
  evalC (e.coeff (e.split x).1) (e.split x).2 = 0

open Classical in
lemma RootEvent.bound (e : RootEvent Ω F d) :
    (univ.filter e.bad).card * Fintype.card F ≤ d * Fintype.card Ω := by
  let _ : Fintype e.History := e.finite
  let R := fun q : e.History × F => evalC (e.coeff q.1) q.2 = 0
  have h : (univ.filter R).card ≤ Fintype.card e.History * d :=
    card_filter_prod_le R d fun t => card_roots_le univ (e.nonzero t)
  have he : (univ.filter e.bad).card = (univ.filter R).card := by
    rw [← card_filter_equiv e.split R]
  rw [he, Fintype.card_congr e.split, Fintype.card_prod]
  exact (Nat.mul_le_mul_right _ h).trans (le_of_eq (by ring))

/- Union bound for any number of such rounds. -/
open Classical in
lemma roots_bound {n : ℕ} (events : Fin n → RootEvent Ω F d) :
    (univ.filter (fun x => ∃ j, (events j).bad x)).card * Fintype.card F ≤
      n * d * Fintype.card Ω := by
  have h : (univ.filter (fun x => ∃ j, (events j).bad x)) =
      univ.biUnion (fun j => univ.filter (events j).bad) := by ext; simp
  rw [h]
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [sum_mul]
  calc _ ≤ ∑ _j : Fin n, d * Fintype.card Ω := sum_le_sum fun j _ => (events j).bound
    _ = _ := by simp [mul_assoc]

/- The supplied proof obligations express the fixed verifier reduction.
The AIR, bridge and shrink are bounded externally. GKR has 72 quartic
and nine cubic challenges. LogUp first tests a nonzero coefficient
in beta. The specialized gamma polynomial includes the poles and the
cleared identity with a degree budget of 18 per denominator. -/
include hF hI in
theorem composed (air : ℚ) (ha : admitted air)
    (core : Model F (shape .core)) (hc : ∀ c, ¬ Valid core c)
    (outer : Model F (shape .outer)) (ho : ∀ c, ¬ Valid outer c)
    (ix : Rows 7 ≃ Fin width1) (pc : Strategy .core F I) (po : Strategy .outer F I)
    (g4 : Fin 72 → RootEvent Ω F 4) (g3 : Fin 9 → RootEvent Ω F 3)
    (logup : Fin 2 → RootEvent Ω F (18 * (40 * 8192)))
    (failure : ℚ) (hn : 0 ≤ failure)
    (h : failure ≤ air + Pins.bridge + Pins.shrink + rate .core embed core ix pc +
      ((univ.filter (fun x => ∃ j, (g4 j).bad x)).card : ℚ) / Fintype.card Ω +
      ((univ.filter (fun x => ∃ j, (g3 j).bad x)).card : ℚ) / Fintype.card Ω +
      ((univ.filter (fun x => ∃ j, (logup j).bad x)).card : ℚ) / Fintype.card Ω +
      rate .outer embed outer ix po) :
    failure ≤ union air ∧ 2 * failure ^ 2 ≤ limit ^ 2 := by
  have bound : ∀ {n d}, ∀ ev : Fin n → RootEvent Ω F d,
      ((univ.filter (fun x => ∃ j, (ev j).bad x)).card : ℚ) / Fintype.card Ω ≤
        (n : ℚ) * d / extSize := by
    intro n d ev
    have hb := roots_bound ev
    rw [hF] at hb
    have he : (0 : ℚ) < extSize := by unfold extSize goldilocks; positivity
    by_cases hz : Fintype.card Ω = 0
    · rw [hz, Nat.cast_zero, div_zero]; positivity
    rw [div_le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hz) he]
    exact_mod_cast hb
  have hcore := core_n19 hF hI embed core hc ix pc
  have hout := outer_n17 hF hI embed outer ho ix po
  have h4 := bound g4
  have h3 := bound g3
  have hl := bound logup
  have hu : failure ≤ union air := by
    unfold union
    rw [exact_core, exact_outer]
    unfold fixedCost at hcore
    push_cast at hcore h4 h3 hl
    simp only [div_eq_mul_inv] at h h4 h3 hl hcore
    linarith only [h, hcore, hout, h4, h3, hl]
  refine ⟨hu, le_trans ?_ ha.2.2.2.2.2⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hu 2) (by norm_num)

end BeepVmless

#print axioms BeepVmless.factored_leaf
#print axioms BeepVmless.degrees
#print axioms BeepVmless.closing_sound
#print axioms BeepVmless.core_n19
#print axioms BeepVmless.outer_n17
#print axioms BeepVmless.sharp
#print axioms BeepVmless.i4
#print axioms BeepVmless.composed
#print axioms BeepVmless.exact_core
#print axioms BeepVmless.exact_outer
#print axioms BeepVmless.piop_bound
#print axioms BeepVmless.leaf_index
