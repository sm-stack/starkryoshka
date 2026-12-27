import BeepVmless.Union
import BeepVmless.Closing

/-! Replace the direct check by the actual folded opening. -/

open Finset Beep
open BeepRvm (Shape ip_sum_left ip_smul_left')

namespace BeepVmless

set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {P : Shape}

abbrev Checks (P : Shape) := Fin (1 + P.m + P.q1)

/-- Column zero of the batch is the running claim. The remaining
columns are four DEEP and ten sampled point evaluations, in order. -/
structure Terminal (F : Type) (P : Shape) where
  coeff : Fin P.K1 → F
  weight : Checks P → Fin P.K1 → F
  value : Checks P → F

variable (M : Model F P) (Pr : Prover F P) (U : Fin P.n0 → Rows P.k0 → F)

def terminal (ω : Coins F P) : Terminal F P :=
  let x := (sh5 ω).1
  let q := (sh5 ω).2.1.2
  let W := foldAll P.k1 x.2.2.2 (W1e M x.1 x.2.2.1)
  let u := foldAllW P.k1 x.2.2.2 (Pr.U1 x.1)
  { coeff := Pr.fin x.1 x.2.1 x.2.2.1 x.2.2.2
    weight := Fin.append (Fin.append (fun _ : Fin 1 => W default)
      (fun t => fun j : Fin P.K1 => dpt x.2.1 t ^ (j : ℕ)))
      (fun a => fun j : Fin P.K1 => M.D1 (q a) ^ (j : ℕ))
    value := Fin.append (Fin.append (fun _ : Fin 1 => v1end M Pr U x) (y1end Pr x))
      (fun a => u (q a) default) }

def residual (t : Terminal F P) (i : Checks P) : F :=
  (∑ j, t.weight i j * t.coeff j) - t.value i

lemma residual_zero (ω : Coins F P) (h : residual (terminal M Pr U ω) = 0) :
    direct M Pr U ω := by
  have hs : ∀ i, (∑ j, (terminal M Pr U ω).weight i j * (terminal M Pr U ω).coeff j) =
      (terminal M Pr U ω).value i := fun i => sub_eq_zero.mp (congrFun h i)
  refine ⟨?_, fun t => ?_, fun a => ?_⟩
  · have hv := hs (Fin.castAdd P.q1 (Fin.castAdd P.m 0))
    simp only [terminal, Fin.append_left] at hv
    simp only [ip, Fintype.sum_unique]
    exact (sum_congr rfl fun j _ => by congr! 2).trans hv
  · have hv := hs (Fin.castAdd P.q1 (Fin.natAdd 1 t))
    simp only [terminal, Fin.append_left, Fin.append_right] at hv
    exact (sum_congr rfl fun j _ => mul_comm _ _).trans hv
  · have hv := hs (Fin.natAdd (1 + P.m) a)
    simp only [terminal, Fin.append_right] at hv
    exact (sum_congr rfl fun j _ => mul_comm _ _).trans hv

variable (ix : Rows 7 ≃ Fin P.K1)

def table (v : Fin P.K1 → F) : Table F 7 := fun i _ => v (ix i)

def weight (t : Terminal F P) (g : F) : Table F 7 :=
  ∑ i : Checks P, g ^ (i : ℕ) • table ix (t.weight i)

def claim (t : Terminal F P) (g : F) := ∑ i : Checks P, g ^ (i : ℕ) * t.value i

lemma batch_identity (t : Terminal F P) (g : F) :
    ip (weight ix t g) (table ix t.coeff) - claim t g =
      ∑ i : Checks P, g ^ (i : ℕ) * residual t i := by
  have hr : ∀ i, ip (table ix (t.weight i)) (table ix t.coeff) =
      ∑ j, t.weight i j * t.coeff j := by
    intro i
    simp only [ip, table, Fintype.sum_unique]
    exact Fintype.sum_equiv ix _ _ fun _ => rfl
  simp only [weight, claim, residual, ip_sum_left, ip_smul_left', hr, mul_sub, sum_sub_distrib]

abbrev AllCoins (F : Type) (P : Shape) := Coins F P × Extra F

variable (last : Coins F P → CloseProver F)

def folded (a : AllCoins F P) : Prop :=
  let t := terminal M Pr U a.1
  prefixOk M Pr U a.1 ∧ finish (last a.1) (weight ix t) (table ix t.coeff) (claim t) a.2

instance (a : AllCoins F P) : Decidable (folded M Pr U ix last a) := by
  unfold folded prefixOk
  infer_instance

def closingError (P : Shape) (N : ℕ) : ℚ := ((P.m + P.q1 + 14 : ℕ) : ℚ) / N

/-- A direct win carries over with no extra cost. For every other prefix,
count the false final batch and the seven quadratic rounds. -/
theorem folded_bound (ε : ℚ) (h : ((univ.filter (accept M Pr U)).card : ℚ) ≤
    ε * Fintype.card (Coins F P)) :
    ((univ.filter (folded M Pr U ix last)).card : ℚ) ≤
      (ε + closingError P (Fintype.card F)) * Fintype.card (AllCoins F P) := by
  classical
  let bad := fun a : AllCoins F P => ¬ accept M Pr U a.1 ∧ folded M Pr U ix last a
  have hb : (univ.filter bad).card ≤ Fintype.card (Coins F P) *
      ((P.m + P.q1 + 14) * Fintype.card F ^ 7) := by
    apply card_filter_prod_le
    intro ω
    by_cases hz : residual (terminal M Pr U ω) = 0
    · rw [filter_false_of_mem (fun q _ hq => hq.1 ⟨hq.2.1, residual_zero M Pr U ω hz⟩), card_empty]
      exact Nat.zero_le _
    have hf := finish_bound _ hz (last ω) _ _ _ (batch_identity ix (terminal M Pr U ω))
    rw [show 1 + P.m + P.q1 - 1 = P.m + P.q1 by omega] at hf
    exact (card_filter_mono fun _ hq => hq.2.2).trans hf
  have cover : ∀ a, folded M Pr U ix last a → accept M Pr U a.1 ∨ bad a := by
    intro a ha
    by_cases hw : accept M Pr U a.1
    · exact Or.inl hw
    · exact Or.inr ⟨hw, ha⟩
  have hc := (card_filter_mono cover).trans ((card_filter_or_le _ _).trans (add_le_add le_rfl hb))
  rw [card_filter_fst (β := Extra F) (accept M Pr U)] at hc
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_add, Nat.cast_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)) le_rfl).trans ?_
  rw [show Fintype.card (AllCoins F P) = Fintype.card (Coins F P) * Fintype.card (Extra F) from Fintype.card_prod _ _,
    show Fintype.card (Extra F) = Fintype.card F * Fintype.card F ^ 7 by
    simp [Extra, Fintype.card_pi]]
  have hn : (0 : ℚ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  unfold closingError
  push_cast
  apply le_of_eq
  field_simp

end BeepVmless
