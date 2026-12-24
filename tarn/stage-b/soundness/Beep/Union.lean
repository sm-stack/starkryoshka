import Beep.Main

/-!
# The Stage B union bound

`stage_b_sound`: if no codeword within the round-0 agreement of the committed
word `U` is a valid trace, then for every prover the accepting coin outcomes
make up at most an `epsB` fraction of all coins.

The bound splits into five events along the protocol, each of which a doomed
state must pass through to accept:

1. the round-0 out-of-domain sample `z0` fails to pin a unique consistent
   codeword (`pre`), or the PIOP accepts a pinned invalid codeword;
2. one of the `k` round-0 folds revives a doomed state (`round_bound`);
3. the round-1 commitment revives the doomed round-0 end state (`trans_bound`);
4. one of the `k` round-1 folds revives a doomed state (`round_bound`);
5. the final check passes on a doomed round-1 end state (`final_bound`).
-/

open Finset

namespace Beep

set_option linter.unusedSectionVars false

section Lift

lemma q_lift {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (e : γ ≃ α × β)
    (P : γ → Prop) (Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ x, P x ↔ Q (e x).1) (p : ℚ)
    (hQ : ((univ.filter Q).card : ℚ) ≤ p * Fintype.card α) :
    ((univ.filter P).card : ℚ) ≤ p * Fintype.card γ := by
  classical
  have h0 : univ.filter P = univ.filter (fun x => Q (e x).1) := filter_congr fun x _ => h x
  have h1 : (univ.filter P).card = (univ.filter Q).card * Fintype.card β := by
    rw [h0, card_filter_equiv e (fun q : α × β => Q q.1), card_filter_fst]
  rw [h1, Fintype.card_congr e, Fintype.card_prod]
  push_cast
  calc ((univ.filter Q).card : ℚ) * Fintype.card β ≤ p * Fintype.card α * Fintype.card β :=
        mul_le_mul_of_nonneg_right hQ (by positivity)
    _ = _ := by ring

lemma q_lift2 {α β δ γ : Type*} [Fintype α] [Fintype β] [Fintype δ] [Fintype γ]
    (e : γ ≃ α × (β × δ)) (P : γ → Prop) (R : α → β → Prop) [DecidablePred P]
    [∀ a, DecidablePred (R a)] (h : ∀ x, P x → R (e x).1 (e x).2.1) (b : ℕ)
    (hb : ∀ a, (univ.filter (R a)).card ≤ b) (p : ℚ) (hp : (b : ℚ) ≤ p * Fintype.card β) :
    ((univ.filter P).card : ℚ) ≤ p * Fintype.card γ := by
  classical
  have h1 : (univ.filter P).card ≤ Fintype.card α * (b * Fintype.card δ) := by
    refine (card_filter_mono (Q := fun x => R (e x).1 (e x).2.1) h).trans ?_
    rw [card_filter_equiv e (fun q : α × (β × δ) => R q.1 q.2.1)]
    refine card_filter_prod_le _ _ fun a => ?_
    rw [card_filter_fst (β := δ) (fun b' : β => R a b')]
    exact Nat.mul_le_mul_right _ (hb a)
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod]
  have h2 : ((univ.filter P).card : ℚ) ≤ Fintype.card α * (b * Fintype.card δ) := by
    exact_mod_cast h1
  refine h2.trans ?_
  push_cast
  calc (Fintype.card α : ℚ) * (b * Fintype.card δ) ≤
        Fintype.card α * (p * Fintype.card β * Fintype.card δ) := by gcongr
    _ = _ := by ring

end Lift

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {P : Shape}

instance accept.decidable (M : Model F P) (Pr : Prover F P) (U : Fin P.n0 → Rows P.k → F)
    (ω : Coins F P) : Decidable (accept M Pr U ω) := by
  unfold accept; infer_instance

/-- The Stage B soundness error, one summand per event. -/
def epsB (P : Shape) (N L e0 e1 : ℕ) : ℚ :=
  ((L * (L * (P.K0 - 1) ^ P.m) : ℕ) : ℚ) / ((N ^ P.m : ℕ) : ℚ) +
  ((P.C - 1 + P.ℓ + P.ℓ * P.Dz + (P.No + P.Nc - 1) : ℕ) : ℚ) / (N : ℚ) +
  ((P.k * stepCount N L P.K0 P.m P.n0 P.a0 e0 : ℕ) : ℚ) / ((N * N ^ P.m : ℕ) : ℚ) +
  ((L * (L * (P.K1 - 1) ^ P.m) : ℕ) : ℚ) / ((N ^ P.m : ℕ) : ℚ) +
  (((P.a0 - 1) ^ P.q0 : ℕ) : ℚ) / ((2 ^ P.w0 * P.n0 ^ P.q0 : ℕ) : ℚ) +
  ((1 + P.m + P.q0 - 1 : ℕ) : ℚ) / (N : ℚ) +
  ((P.k * stepCount N L P.K1 P.m P.n1 P.a1 e1 : ℕ) : ℚ) / ((N * N ^ P.m : ℕ) : ℚ) +
  (((P.a1 - 1) ^ P.q1 : ℕ) : ℚ) / ((2 ^ P.w1 * P.n1 ^ P.q1 : ℕ) : ℚ)

section Events

variable (M : Model F P) (Pr : Prover F P) (U : Fin P.n0 → Rows P.k → F)

/-- Round-0 end state, as functions of the history `(z0, θ, ρ0)`. -/
def u0e (h : H0 F P) : Fin P.n0 → Rows 0 → F := foldAllW P.k h.2.2 U

def W0e (h : H0 F P) : Rows 0 → Fin P.K0 → F := foldAll P.k h.2.2 (W0 M h.2.1)

def v0e (h : H0 F P) : F :=
  runV P.k (W0 M h.2.1) (v0 M h.2.1.2.2.2 (Pr.opens h.1 h.2.1.1 h.2.1.2.1 h.2.1.2.2.1))
    (Pr.s0 h.1 h.2.1 h.2.2) h.2.2

def y0e (h : H0 F P) : Fin P.m → Rows 0 → F := foldAllY P.k h.2.2 (Pr.y0 h.1)

/-- Round-1 start weight and value. -/
def W1e (h : H0 F P) (μ : Mid F P) : Rows P.k → Fin P.K1 → F := W1 M (W0e M h) h.1 μ

def v1e (h : H0 F P) (μ : Mid F P) : F := v1 (v0e M Pr h) (y0e Pr h) (u0e U h) μ

/-- Event 1a: the round-0 sample does not pin a unique codeword. -/
def E1a (ω : Coins F P) : Prop := pre M.D0 P.K0 P.a0 U ω.1

/-- Event 1b: the PIOP accepts the pinned (invalid) codeword. -/
def R1b (z : Fin P.m → F) (θ : PiopCoins F P) : Prop :=
  ¬ pre M.D0 P.K0 P.a0 U z ∧ ∃ c ∈ consistent M.D0 P.K0 P.a0 U z (Pr.y0 z),
    piopOk M Pr z θ ∧ ip (W0 M θ) c = v0 M θ.2.2.2 (Pr.opens z θ.1 θ.2.1 θ.2.2.1)

/-- Event 2: a round-0 fold revives a doomed state. -/
def Q2 (x : PiopCoins F P × (Fin P.m → F) × (Fin P.k → F)) : Prop :=
  roundBad M.D0 P.K0 P.a0 P.k U (W0 M x.1)
    (v0 M x.1.2.2.2 (Pr.opens x.2.1 x.1.1 x.1.2.1 x.1.2.2.1)) x.2.1 (Pr.y0 x.2.1)
    (Pr.s0 x.2.1 x.1 x.2.2) x.2.2

/-- The round-0 end state is doomed. -/
def doom0e (h : H0 F P) : Prop :=
  doom M.D0 P.K0 P.a0 (u0e U h) (W0e M h) (v0e M Pr h) h.1 (y0e Pr h)

/-- Event 3: the round-1 commitment revives a doomed round-0 end state. -/
def R3 (h : H0 F P) (q : (Fin P.m → F) × Mid F P) : Prop :=
  doom0e M Pr U h ∧ q.2.1 = 0 ∧
    ¬ doom M.D1 P.K1 P.a1 (Pr.U1 h) (W1e M h q.2) (v1e M Pr U h q.2) q.1 (Pr.y1 h q.1)

/-- Event 4: a round-1 fold revives a doomed state. -/
def Q4 (x : (H0 F P × Mid F P) × (Fin P.m → F) × (Fin P.k → F)) : Prop :=
  roundBad M.D1 P.K1 P.a1 P.k (Pr.U1 x.1.1) (W1e M x.1.1 x.1.2) (v1e M Pr U x.1.1 x.1.2) x.2.1
    (Pr.y1 x.1.1 x.2.1) (Pr.s1 x.1.1 x.2.1 x.1.2 x.2.2) x.2.2

/-- Prefix before the final proof of work. -/
abbrev Pfx (F : Type) (P : Shape) := H0 F P × (Fin P.m → F) × Mid F P × (Fin P.k → F)

/-- The round-1 end state is doomed. -/
def doom1e (x : Pfx F P) : Prop :=
  doom M.D1 P.K1 P.a1 (foldAllW P.k x.2.2.2 (Pr.U1 x.1)) (foldAll P.k x.2.2.2 (W1e M x.1 x.2.2.1))
    (runV P.k (W1e M x.1 x.2.2.1) (v1e M Pr U x.1 x.2.2.1) (Pr.s1 x.1 x.2.1 x.2.2.1 x.2.2.2)
      x.2.2.2) x.2.1 (foldAllY P.k x.2.2.2 (Pr.y1 x.1 x.2.1))

/-- Event 5: the final check passes on a doomed round-1 end state. -/
def R5 (x : Pfx F P) (q : Fin (2 ^ P.w1) × (Fin P.q1 → Fin P.n1)) : Prop :=
  doom1e M Pr U x ∧ q.1 = 0 ∧
    (ip (foldAll P.k x.2.2.2 (W1e M x.1 x.2.2.1)) (fun _ => Pr.fin x.1 x.2.1 x.2.2.1 x.2.2.2) =
        runV P.k (W1e M x.1 x.2.2.1) (v1e M Pr U x.1 x.2.2.1)
          (Pr.s1 x.1 x.2.1 x.2.2.1 x.2.2.2) x.2.2.2 ∧
      (∀ t, evalC (Pr.fin x.1 x.2.1 x.2.2.1 x.2.2.2) (x.2.1 t) =
        foldAllY P.k x.2.2.2 (Pr.y1 x.1 x.2.1) t default) ∧
      ∀ j, evalC (Pr.fin x.1 x.2.1 x.2.2.1 x.2.2.2) (M.D1 (q.2 j)) =
        foldAllW P.k x.2.2.2 (Pr.U1 x.1) (q.2 j) default)

instance (ω : Coins F P) : Decidable (E1a M U ω) := by unfold E1a; infer_instance
instance (z : Fin P.m → F) (θ : PiopCoins F P) : Decidable (R1b M Pr U z θ) := by
  unfold R1b; infer_instance
instance (x : PiopCoins F P × (Fin P.m → F) × (Fin P.k → F)) : Decidable (Q2 M Pr U x) := by
  unfold Q2; infer_instance
instance (h : H0 F P) : Decidable (doom0e M Pr U h) := by unfold doom0e; infer_instance
instance (h : H0 F P) (q : (Fin P.m → F) × Mid F P) : Decidable (R3 M Pr U h q) := by
  unfold R3; infer_instance
instance (x : (H0 F P × Mid F P) × (Fin P.m → F) × (Fin P.k → F)) : Decidable (Q4 M Pr U x) := by
  unfold Q4; infer_instance
instance (x : Pfx F P) : Decidable (doom1e M Pr U x) := by unfold doom1e; infer_instance
instance (x : Pfx F P) (q : Fin (2 ^ P.w1) × (Fin P.q1 → Fin P.n1)) :
    Decidable (R5 M Pr U x q) := by
  unfold R5; infer_instance

/-! Reorderings of the coins exposing each event's prefix. -/

/-- Rest of the coins after `z0`. -/
abbrev Rest1 (F : Type) (P : Shape) :=
  (Fin P.k → F) × (Fin P.m → F) × Mid F P × (Fin P.k → F) × Fin (2 ^ P.w1) × (Fin P.q1 → Fin P.n1)

def sh1 : Coins F P ≃ (Fin P.m → F) × (PiopCoins F P × Rest1 F P) := Equiv.refl _

def sh2 : Coins F P ≃ (PiopCoins F P × (Fin P.m → F) × (Fin P.k → F)) ×
    ((Fin P.m → F) × Mid F P × (Fin P.k → F) × Fin (2 ^ P.w1) × (Fin P.q1 → Fin P.n1)) where
  toFun ω := ((ω.2.1, ω.1, ω.2.2.1), ω.2.2.2)
  invFun p := (p.1.2.1, p.1.1, p.1.2.2, p.2)
  left_inv _ := rfl
  right_inv _ := rfl

def sh3 : Coins F P ≃ H0 F P × (((Fin P.m → F) × Mid F P) ×
    ((Fin P.k → F) × Fin (2 ^ P.w1) × (Fin P.q1 → Fin P.n1))) where
  toFun ω := ((ω.1, ω.2.1, ω.2.2.1), (ω.2.2.2.1, ω.2.2.2.2.1), ω.2.2.2.2.2)
  invFun p := (p.1.1, p.1.2.1, p.1.2.2, p.2.1.1, p.2.1.2, p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def sh4 : Coins F P ≃ ((H0 F P × Mid F P) × (Fin P.m → F) × (Fin P.k → F)) ×
    (Fin (2 ^ P.w1) × (Fin P.q1 → Fin P.n1)) where
  toFun ω := ((((ω.1, ω.2.1, ω.2.2.1), ω.2.2.2.2.1), ω.2.2.2.1, ω.2.2.2.2.2.1), ω.2.2.2.2.2.2)
  invFun p := (p.1.1.1.1, p.1.1.1.2.1, p.1.1.1.2.2, p.1.2.1, p.1.1.2, p.1.2.2, p.2)
  left_inv _ := rfl
  right_inv _ := rfl

def sh5 : Coins F P ≃ Pfx F P × ((Fin (2 ^ P.w1) × (Fin P.q1 → Fin P.n1)) × Unit) where
  toFun ω := (((ω.1, ω.2.1, ω.2.2.1), ω.2.2.2.1, ω.2.2.2.2.1, ω.2.2.2.2.2.1),
    ω.2.2.2.2.2.2, ())
  invFun p := (p.1.1.1, p.1.1.2.1, p.1.1.2.2, p.1.2.1, p.1.2.2.1, p.1.2.2.2, p.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Every accepting outcome of an invalid commitment lies in one of the events. -/
lemma cover (ω : Coins F P)
    (hacc : accept M Pr U ω) :
    E1a M U ω ∨ R1b M Pr U ω.1 ω.2.1 ∨ Q2 M Pr U (sh2 ω).1 ∨
      R3 M Pr U (sh3 ω).1 (sh3 ω).2.1 ∨ Q4 M Pr U (sh4 ω).1 ∨ R5 M Pr U (sh5 ω).1 (sh5 ω).2.1 := by
  obtain ⟨z0, θ, ρ0, z1, μ, ρ1, π1, Q1⟩ := ω
  obtain ⟨hpiop, hrun0, hμ, hrun1, hπ, hc1, hc2, hc3⟩ := hacc
  by_cases d0 : doom M.D0 P.K0 P.a0 U (W0 M θ) (v0 M θ.2.2.2 (Pr.opens z0 θ.1 θ.2.1 θ.2.2.1))
      z0 (Pr.y0 z0)
  swap
  · simp only [doom, not_forall, not_not, exists_prop] at d0
    obtain ⟨c, hcl, hcd, hcv⟩ := d0
    by_cases hp : pre M.D0 P.K0 P.a0 U z0
    · exact Or.inl hp
    · exact Or.inr (Or.inl ⟨hp, c, mem_filter.mpr ⟨hcl, hcd⟩, hpiop, hcv⟩)
  right; right
  by_cases e0 : doom0e M Pr U (z0, θ, ρ0)
  swap
  · exact Or.inl ⟨d0, hrun0, e0⟩
  right
  by_cases d1 : doom M.D1 P.K1 P.a1 (Pr.U1 (z0, θ, ρ0)) (W1e M (z0, θ, ρ0) μ)
      (v1e M Pr U (z0, θ, ρ0) μ) z1 (Pr.y1 (z0, θ, ρ0) z1)
  swap
  · exact Or.inl ⟨e0, hμ, d1⟩
  right
  by_cases e1 : doom1e M Pr U ((z0, θ, ρ0), z1, μ, ρ1)
  swap
  · exact Or.inl ⟨d1, hrun1, e1⟩
  exact Or.inr ⟨e1, hπ, hc1, hc2, hc3⟩

variable {M Pr U} in
lemma q_round {α Θ : Type*} [Fintype α] [Fintype Θ] (cnt k S N m : ℕ) (hN : 0 < N)
    (h : N * cnt ≤ Fintype.card Θ * (k * (S * N ^ k)))
    (hα : Fintype.card α = Fintype.card Θ * (N ^ m * N ^ k)) :
    (cnt : ℚ) ≤ ((k * S : ℕ) : ℚ) / ((N * N ^ m : ℕ) : ℚ) * Fintype.card α := by
  have hN' : (0 : ℚ) < N := by exact_mod_cast hN
  have hq : (N : ℚ) * cnt ≤ Fintype.card Θ * (k * (S * N ^ k)) := by exact_mod_cast h
  rw [hα, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  push_cast
  calc (cnt : ℚ) * (N * N ^ m) = (N * cnt) * N ^ m := by ring
    _ ≤ (Fintype.card Θ * (k * (S * N ^ k))) * N ^ m := by gcongr
    _ = _ := by ring

variable {M Pr U} in
lemma card_or_le {α : Type*} [Fintype α] (A B : α → Prop)
    [DecidablePred A] [DecidablePred B] :
    ((univ.filter (fun a => A a ∨ B a)).card : ℚ) ≤
      (univ.filter A).card + (univ.filter B).card := by
  classical
  exact_mod_cast card_filter_or_le A B

/-- **Stage B soundness.** Assume the list-decoding hypothesis `ListBound` for
both rounds and all row counts up to `k`, and that no codeword within the
round-0 agreement of the commitment `U` is a valid trace. Then for every prover
the fraction of accepting coin outcomes is at most `epsB`. -/
theorem stage_b_sound (L e0 e1 : ℕ) (hn0 : 0 < P.n0) (hn1 : 0 < P.n1)
    (hL0 : ∀ j ≤ P.k, ListBound M.D0 P.K0 P.a0 L (Rows j))
    (hL1 : ∀ j ≤ P.k, ListBound M.D1 P.K1 P.a1 L (Rows j))
    (he0 : Fintype.card F ^ 3 * (L ^ 3 * (P.K0 - 1) ^ P.m) ≤ e0 ^ 3 * Fintype.card F ^ P.m)
    (he1 : Fintype.card F ^ 3 * (L ^ 3 * (P.K1 - 1) ^ P.m) ≤ e1 ^ 3 * Fintype.card F ^ P.m)
    (hU : ∀ c ∈ lst M.D0 P.K0 P.a0 U, ¬ Valid M c) :
    ((univ.filter (accept M Pr U)).card : ℚ) ≤
      epsB P (Fintype.card F) L e0 e1 * Fintype.card (Coins F P) := by
  set N := Fintype.card F with hN
  have hN0 : (0 : ℚ) < N := by exact_mod_cast Fintype.card_pos
  have hNn : (N : ℚ) ≠ 0 := hN0.ne'
  have hNm : ((N ^ P.m : ℕ) : ℚ) ≠ 0 := by push_cast; exact pow_ne_zero _ hNn
  -- event 1a
  have c1a : ((univ.filter (E1a M U)).card : ℚ) ≤
      ((L * (L * (P.K0 - 1) ^ P.m) : ℕ) : ℚ) / ((N ^ P.m : ℕ) : ℚ) * Fintype.card (Coins F P) := by
    refine q_lift sh1 _ (fun z : Fin P.m → F => pre M.D0 P.K0 P.a0 U z)
      (fun _ => Iff.rfl) _ ?_
    have h := card_pre_le (m := P.m) M.D0 P.K0 P.a0 L (hL0 P.k le_rfl) U
    rw [Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, div_mul_cancel₀ _ (by exact_mod_cast hNm)]
    exact_mod_cast h
  -- event 1b
  have c1b : ((univ.filter (fun ω : Coins F P => R1b M Pr U ω.1 ω.2.1)).card : ℚ) ≤
      ((P.C - 1 + P.ℓ + P.ℓ * P.Dz + (P.No + P.Nc - 1) : ℕ) : ℚ) / (N : ℚ) *
        Fintype.card (Coins F P) := by
    set X := P.C - 1 + P.ℓ + P.ℓ * P.Dz + (P.No + P.Nc - 1)
    set Y := N ^ P.ℓ * (N ^ P.ℓ * N)
    refine q_lift2 sh1 _ (R1b M Pr U) (fun _ h => h) (1 * (X * Y)) (fun z => ?_) _ ?_
    · by_cases hp : pre M.D0 P.K0 P.a0 U z
      · rw [filter_false_of_mem fun θ _ h => h.1 hp, card_empty]; exact Nat.zero_le _
      have h1 := consistent_card_le_one M.D0 P.a0 U z (Pr.y0 z) hp
      have := card_filter_exists_le (consistent M.D0 P.K0 P.a0 U z (Pr.y0 z))
        (fun c (θ : PiopCoins F P) => piopOk M Pr z θ ∧
          ip (W0 M θ) c = v0 M θ.2.2.2 (Pr.opens z θ.1 θ.2.1 θ.2.2.1)) (X * Y) fun c hc => by
          have hb := piop_bound M Pr z c (hU c (mem_filter.mp hc).1)
          refine Nat.le_of_mul_le_mul_left ?_ (Fintype.card_pos (α := F))
          calc _ ≤ X * (N * Y) := hb
            _ = N * (X * Y) := by ring
      refine (card_filter_mono fun θ (hθ : R1b M Pr U z θ) => hθ.2).trans (this.trans ?_)
      exact Nat.mul_le_mul_right _ h1
    · simp only [Fintype.card_prod, Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, Y]
      push_cast
      field_simp
      ring_nf
      exact le_rfl
  -- event 2
  have c2 : ((univ.filter (fun ω : Coins F P => Q2 M Pr U (sh2 ω).1)).card : ℚ) ≤
      ((P.k * stepCount N L P.K0 P.m P.n0 P.a0 e0 : ℕ) : ℚ) / ((N * N ^ P.m : ℕ) : ℚ) *
        Fintype.card (Coins F P) := by
    refine q_lift sh2 _ (Q2 M Pr U) (fun _ => Iff.rfl) _ ?_
    have h := round_bound M.D0 P.K0 P.a0 L e0 P.k hL0 he0 (Θ := PiopCoins F P)
      (fun _ => U) (fun _ z => Pr.y0 z) (fun θ _ => W0 M θ)
      (fun θ z => v0 M θ.2.2.2 (Pr.opens z θ.1 θ.2.1 θ.2.2.1)) (fun θ z => Pr.s0 z θ)
      (fun θ z => Pr.hs0 z θ)
    refine q_round (Θ := PiopCoins F P) _ P.k _ N P.m Fintype.card_pos ?_ (by
      simp only [Fintype.card_prod, Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, N])
    exact (Nat.mul_le_mul_left _ (card_filter_mono fun x hx => hx)).trans h
  -- event 3
  have c3 : ((univ.filter (fun ω : Coins F P => R3 M Pr U (sh3 ω).1 (sh3 ω).2.1)).card : ℚ) ≤
      (((L * (L * (P.K1 - 1) ^ P.m) : ℕ) : ℚ) / ((N ^ P.m : ℕ) : ℚ) +
        (((P.a0 - 1) ^ P.q0 : ℕ) : ℚ) / ((2 ^ P.w0 * P.n0 ^ P.q0 : ℕ) : ℚ) +
        ((1 + P.m + P.q0 - 1 : ℕ) : ℚ) / (N : ℚ)) * Fintype.card (Coins F P) := by
    refine q_lift2 sh3 _ (R3 M Pr U) (fun _ h => h)
      (L * (L * (P.K1 - 1) ^ P.m) * Fintype.card (Mid F P) +
        N ^ P.m * ((P.a0 - 1) ^ P.q0 * N) +
        N ^ P.m * (2 ^ P.w0 * (P.n0 ^ P.q0 * (1 + P.m + P.q0 - 1)))) (fun h => ?_) _ ?_
    · by_cases d : doom0e M Pr U h
      · exact (card_filter_mono fun q hq => hq.2).trans (trans_bound M L (hL1 P.k le_rfl)
          (u0e U h) (W0e M h) (v0e M Pr h) h.1 (y0e Pr h) d (Pr.U1 h) (Pr.y1 h))
      · rw [filter_false_of_mem fun q _ hq => d hq.1, card_empty]; exact Nat.zero_le _
    · have h2 : ((2 ^ P.w0 * P.n0 ^ P.q0 : ℕ) : ℚ) ≠ 0 := by
        push_cast; exact mul_ne_zero (pow_ne_zero _ two_ne_zero)
          (pow_ne_zero _ (by exact_mod_cast hn0.ne'))
      simp only [Fintype.card_prod, Fintype.card_pi, prod_const, card_univ, Fintype.card_fin]
      push_cast at h2 ⊢
      rw [← hN]
      field_simp
      ring_nf
      exact le_rfl
  -- event 4
  have c4 : ((univ.filter (fun ω : Coins F P => Q4 M Pr U (sh4 ω).1)).card : ℚ) ≤
      ((P.k * stepCount N L P.K1 P.m P.n1 P.a1 e1 : ℕ) : ℚ) / ((N * N ^ P.m : ℕ) : ℚ) *
        Fintype.card (Coins F P) := by
    refine q_lift sh4 _ (Q4 M Pr U) (fun _ => Iff.rfl) _ ?_
    have h := round_bound M.D1 P.K1 P.a1 L e1 P.k hL1 he1 (Θ := H0 F P × Mid F P)
      (fun θ => Pr.U1 θ.1) (fun θ z => Pr.y1 θ.1 z) (fun θ _ => W1e M θ.1 θ.2)
      (fun θ _ => v1e M Pr U θ.1 θ.2) (fun θ z => Pr.s1 θ.1 z θ.2)
      (fun θ z => Pr.hs1 θ.1 z θ.2)
    refine q_round (Θ := H0 F P × Mid F P) _ P.k _ N P.m Fintype.card_pos ?_ (by
      simp only [Fintype.card_prod, Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, N])
    exact (Nat.mul_le_mul_left _ (card_filter_mono fun x hx => hx)).trans h
  -- event 5
  have c5 : ((univ.filter (fun ω : Coins F P => R5 M Pr U (sh5 ω).1 (sh5 ω).2.1)).card : ℚ) ≤
      (((P.a1 - 1) ^ P.q1 : ℕ) : ℚ) / ((2 ^ P.w1 * P.n1 ^ P.q1 : ℕ) : ℚ) *
        Fintype.card (Coins F P) := by
    refine q_lift2 sh5 _ (R5 M Pr U) (fun _ h => h) ((P.a1 - 1) ^ P.q1) (fun x => ?_) _ ?_
    · by_cases d : doom1e M Pr U x
      · exact (card_filter_mono fun q hq => hq.2).trans (final_bound M
          (foldAllW P.k x.2.2.2 (Pr.U1 x.1)) (foldAll P.k x.2.2.2 (W1e M x.1 x.2.2.1))
          (runV P.k (W1e M x.1 x.2.2.1) (v1e M Pr U x.1 x.2.2.1)
            (Pr.s1 x.1 x.2.1 x.2.2.1 x.2.2.2) x.2.2.2) x.2.1
          (foldAllY P.k x.2.2.2 (Pr.y1 x.1 x.2.1)) d (Pr.fin x.1 x.2.1 x.2.2.1 x.2.2.2))
      · rw [filter_false_of_mem fun q _ hq => d hq.1, card_empty]; exact Nat.zero_le _
    · have h2 : ((2 ^ P.w1 * P.n1 ^ P.q1 : ℕ) : ℚ) ≠ 0 := by
        push_cast; exact mul_ne_zero (pow_ne_zero _ two_ne_zero)
          (pow_ne_zero _ (by exact_mod_cast hn1.ne'))
      simp only [Fintype.card_prod, Fintype.card_pi, prod_const, card_univ, Fintype.card_fin]
      rw [div_mul_cancel₀ _ (by exact_mod_cast h2)]
  -- union
  have hc := card_filter_mono (cover M Pr U)
  refine (Nat.cast_le.mpr hc).trans ?_
  have o5 := card_or_le (fun ω : Coins F P => Q4 M Pr U (sh4 ω).1)
    (fun ω => R5 M Pr U (sh5 ω).1 (sh5 ω).2.1)
  have o4 := card_or_le (fun ω : Coins F P => R3 M Pr U (sh3 ω).1 (sh3 ω).2.1)
    (fun ω => Q4 M Pr U (sh4 ω).1 ∨ R5 M Pr U (sh5 ω).1 (sh5 ω).2.1)
  have o3 := card_or_le (fun ω : Coins F P => Q2 M Pr U (sh2 ω).1)
    (fun ω => R3 M Pr U (sh3 ω).1 (sh3 ω).2.1 ∨ Q4 M Pr U (sh4 ω).1 ∨
      R5 M Pr U (sh5 ω).1 (sh5 ω).2.1)
  have o2 := card_or_le (fun ω : Coins F P => R1b M Pr U ω.1 ω.2.1)
    (fun ω => Q2 M Pr U (sh2 ω).1 ∨ R3 M Pr U (sh3 ω).1 (sh3 ω).2.1 ∨ Q4 M Pr U (sh4 ω).1 ∨
      R5 M Pr U (sh5 ω).1 (sh5 ω).2.1)
  have o1 := card_or_le (E1a M U)
    (fun ω => R1b M Pr U ω.1 ω.2.1 ∨ Q2 M Pr U (sh2 ω).1 ∨ R3 M Pr U (sh3 ω).1 (sh3 ω).2.1 ∨
      Q4 M Pr U (sh4 ω).1 ∨ R5 M Pr U (sh5 ω).1 (sh5 ω).2.1)
  have total := o1.trans (add_le_add le_rfl (o2.trans (add_le_add le_rfl (o3.trans
    (add_le_add le_rfl (o4.trans (add_le_add le_rfl o5)))))))
  refine total.trans ?_
  refine (add_le_add c1a (add_le_add c1b (add_le_add c2 (add_le_add c3
    (add_le_add c4 c5))))).trans (le_of_eq ?_)
  unfold epsB
  ring

end Events

end Beep
