import Beep.Round
import Beep.Piop
import Beep.Weights

/-!
# The Stage B game with per-round fold counts

Coins, in protocol order:

1. `z0 : Ood F m k0`, out-of-domain samples of the committed word `U`: per
   point an evaluation point and `k0` row-combining coins; the prover answers
   one combined value per point;
2. the PIOP coins `(α, ρ, r, δ)`;
3. `ρ0 : Fin k0 → F`, round-0 fold coins; each fold message carries the
   sumcheck polynomial and one split value per point;
4. `z1 : Ood F m k1`, out-of-domain samples of the round-1 word `U1`;
5. `π0 : Fin (2 ^ w0)`, a proof-of-work draw that must be zero;
6. `Q0 : Fin q0 → Fin n0`, round-0 queries;
7. `γ : F`, batching of the round-1 constraints;
8. `ρ1 : Fin k1 → F`, round-1 fold coins;
9. `π1 : Fin (2 ^ w1)` and `Q1 : Fin q1 → Fin n1`.

The prover is any family of functions of the earlier coins. Proof of work is
modelled as a uniform `w`-bit draw that must be zero, independent of the
queries: the per-attempt success probability of grinding.

`stage_b_sound` bounds the accepting outcomes when no codeword within the
round-0 agreement of `U` encodes a valid trace.

This is `Beep.Protocol` of `tarn/stage-b/soundness` with the single fold
count `k` split into `k0` (round 0: `2 ^ k0` rows of `K0` coefficients) and
`k1` (round 1: `2 ^ k1` rows of `K1` coefficients). The fold, round, PIOP and
weight lemmas it uses are independent of the shape and are imported from
there unchanged.
-/

open Finset

namespace BeepRvm

open Beep

set_option linter.unusedSectionVars false

/-- Shape of the protocol. -/
structure Shape where
  n0 : ℕ
  n1 : ℕ
  K0 : ℕ
  K1 : ℕ
  m : ℕ
  k0 : ℕ
  k1 : ℕ
  q0 : ℕ
  q1 : ℕ
  w0 : ℕ
  w1 : ℕ
  a0 : ℕ
  a1 : ℕ
  ℓ : ℕ
  C : ℕ
  Dz : ℕ
  No : ℕ
  Nc : ℕ

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The public statement: domains, flattening, AIR and linear claims. -/
structure Model (F : Type) [Field F] (P : Shape) where
  D0 : Fin P.n0 → F
  D1 : Fin P.n1 → F
  fl : Rows P.k1 × Fin P.K1 ≃ Fin P.K0
  Cons : (Rows P.k0 → Fin P.K0 → F) → (Fin P.ℓ → Bool) → Fin P.C → F
  Op : (Fin P.ℓ → F) → Fin P.No → Rows P.k0 → Fin P.K0 → F
  Term : F → (Fin P.ℓ → F) → (Fin P.No → F) → F
  ClaimW : Fin P.Nc → Rows P.k0 → Fin P.K0 → F
  claimVal : Fin P.Nc → F
  hBool : ∀ c α x, Term α (boolPt x) (fun i => ip (Op (boolPt x) i) c) =
    ∑ j : Fin P.C, α ^ (j : ℕ) * Cons c x j
  hDeg : ∀ c α, Deg P.ℓ (fun r => Term α r (fun i => ip (Op r i) c)) P.Dz

variable {P : Shape}

/-- A valid trace: every AIR constraint vanishes and every linear claim holds. -/
def Valid (M : Model F P) (c : Rows P.k0 → Fin P.K0 → F) : Prop :=
  (∀ x j, M.Cons c x j = 0) ∧ ∀ j, ip (M.ClaimW j) c = M.claimVal j

/-- PIOP coins `(α, ρ, r, δ)`. -/
abbrev PiopCoins (F : Type) (P : Shape) := F × (Fin P.ℓ → F) × (Fin P.ℓ → F) × F

/-- Out-of-domain samples of round 0 and of round 1. -/
abbrev OodS (F : Type) (P : Shape) := Ood F P.m P.k0
abbrev OodS1 (F : Type) (P : Shape) := Ood F P.m P.k1

/-- History before the round-1 commitment. -/
abbrev H0 (F : Type) (P : Shape) := OodS F P × PiopCoins F P × (Fin P.k0 → F)

/-- Coins between the round-1 points and the round-1 folds. -/
abbrev Mid (F : Type) (P : Shape) := Fin (2 ^ P.w0) × (Fin P.q0 → Fin P.n0) × F

/-- All coins. -/
abbrev Coins (F : Type) (P : Shape) :=
  OodS F P × PiopCoins F P × (Fin P.k0 → F) × OodS1 F P × Mid F P × (Fin P.k1 → F) ×
    Fin (2 ^ P.w1) × (Fin P.q1 → Fin P.n1)

/-- A prover strategy. -/
structure Prover (F : Type) [Field F] (P : Shape) where
  y0 : OodS F P → Fin P.m → F
  zc : OodS F P → F → (Fin P.ℓ → F) → (Fin P.ℓ → F) → Fin P.ℓ → Fin P.Dz → F
  hzc : ∀ z α ρ, CausalZ (zc z α ρ)
  opens : OodS F P → F → (Fin P.ℓ → F) → (Fin P.ℓ → F) → Fin P.No → F
  s0 : OodS F P → PiopCoins F P → (Fin P.k0 → F) → Fin P.k0 → Msg F P.m
  hs0 : ∀ z θ, Causal (s0 z θ)
  U1 : H0 F P → Fin P.n1 → Rows P.k1 → F
  y1 : H0 F P → OodS1 F P → Fin P.m → F
  s1 : H0 F P → OodS1 F P → Mid F P → (Fin P.k1 → F) → Fin P.k1 → Msg F P.m
  hs1 : ∀ h z μ, Causal (s1 h z μ)
  fin : H0 F P → OodS1 F P → Mid F P → (Fin P.k1 → F) → Fin P.K1 → F

section Verifier

variable (M : Model F P)

/-- The batched round-0 claim weight. -/
def W0 (θ : PiopCoins F P) : Rows P.k0 → Fin P.K0 → F :=
  (∑ i : Fin P.No, θ.2.2.2 ^ (i : ℕ) • M.Op θ.2.2.1 i) +
    ∑ j : Fin P.Nc, θ.2.2.2 ^ (P.No + j : ℕ) • M.ClaimW j

/-- The batched round-0 claim value. -/
def v0 (δ : F) (o : Fin P.No → F) : F :=
  (∑ i : Fin P.No, δ ^ (i : ℕ) * o i) + ∑ j : Fin P.Nc, δ ^ (P.No + j : ℕ) * M.claimVal j

/-- The PIOP terminal check. -/
def piopOk (Pr : Prover F P) (z : OodS F P) (θ : PiopCoins F P) : Prop :=
  zcFinal P.ℓ θ.2.1 0 (Pr.zc z θ.1 θ.2.1 θ.2.2.1) θ.2.2.1 =
    M.Term θ.1 θ.2.2.1 (Pr.opens z θ.1 θ.2.1 θ.2.2.1)

instance (Pr : Prover F P) (z : OodS F P) (θ : PiopCoins F P) :
    Decidable (piopOk M Pr z θ) := by
  unfold piopOk; infer_instance

/-- Flatten a round-1 matrix into a single row of the round-0 width. -/
def flat (c : Rows P.k1 → Fin P.K1 → F) : Rows 0 → Fin P.K0 → F :=
  fun _ j => c (M.fl.symm j).1 (M.fl.symm j).2

/-- Round-1 constraint weights: the round-0 claim, the folded round-0 answers
at the round-0 points `z0` and the round-0 query values, as functionals of the
round-1 matrix. -/
def wvec (Wend : Rows 0 → Fin P.K0 → F) (z0 : Fin P.m → F) (Q0 : Fin P.q0 → Fin P.n0) :
    Fin (1 + P.m + P.q0) → Rows P.k1 → Fin P.K1 → F :=
  Fin.append (Fin.append (fun _ : Fin 1 => fun i j => Wend default (M.fl (i, j)))
    (fun t => fun i j => z0 t ^ (M.fl (i, j) : ℕ)))
    (fun q => fun i j => M.D0 (Q0 q) ^ (M.fl (i, j) : ℕ))

/-- Round-1 constraint values. -/
def valvec (vend : F) (yend : Fin P.m → F) (u : Fin P.n0 → Rows 0 → F)
    (Q0 : Fin P.q0 → Fin P.n0) : Fin (1 + P.m + P.q0) → F :=
  Fin.append (Fin.append (fun _ : Fin 1 => vend) (fun t => yend t))
    (fun q => u (Q0 q) default)

/-- Everything the verifier derives from the coins. -/
structure View where
  W0v : Rows P.k0 → Fin P.K0 → F
  v0v : F
  u0 : Fin P.n0 → Rows 0 → F
  Wend0 : Rows 0 → Fin P.K0 → F
  vend0 : F
  yend0 : Fin P.m → F
  W1v : Rows P.k1 → Fin P.K1 → F
  v1v : F
  u1 : Fin P.n1 → Rows 0 → F
  Wend1 : Rows 0 → Fin P.K1 → F
  vend1 : F
  yend1 : Fin P.m → F

/-- The verifier's view of an outcome. -/
def view (Pr : Prover F P) (U : Fin P.n0 → Rows P.k0 → F) (ω : Coins F P) : View (F := F) (P := P) :=
  let z0 := ω.1
  let θ := ω.2.1
  let ρ0 := ω.2.2.1
  let z1 := ω.2.2.2.1
  let μ := ω.2.2.2.2.1
  let ρ1 := ω.2.2.2.2.2.1
  let h : H0 F P := (z0, θ, ρ0)
  let W0v := W0 M θ
  let v0v := v0 M θ.2.2.2 (Pr.opens z0 θ.1 θ.2.1 θ.2.2.1)
  let ms0 := Pr.s0 z0 θ ρ0
  let u0 := foldAllW P.k0 ρ0 U
  let Wend0 := foldAll P.k0 ρ0 W0v
  let vend0 := runV P.k0 W0v v0v (fun j => (ms0 j).1) ρ0
  let yend0 := runY (fun j => dcn j z0) P.k0 (Pr.y0 z0) (fun j => (ms0 j).2) ρ0
  let W1v := ∑ s : Fin (1 + P.m + P.q0), μ.2.2 ^ (s : ℕ) • wvec M Wend0 (dpt z0) μ.2.1 s
  let v1v := ∑ s : Fin (1 + P.m + P.q0), μ.2.2 ^ (s : ℕ) * valvec vend0 yend0 u0 μ.2.1 s
  let ms1 := Pr.s1 h z1 μ ρ1
  { W0v, v0v, u0, Wend0, vend0, yend0, W1v, v1v,
    u1 := foldAllW P.k1 ρ1 (Pr.U1 h)
    Wend1 := foldAll P.k1 ρ1 W1v
    vend1 := runV P.k1 W1v v1v (fun j => (ms1 j).1) ρ1
    yend1 := runY (fun j => dcn j z1) P.k1 (Pr.y1 h z1) (fun j => (ms1 j).2) ρ1 }

/-- The Stage B verifier accepts. -/
def accept (Pr : Prover F P) (U : Fin P.n0 → Rows P.k0 → F) (ω : Coins F P) : Prop :=
  let V := view M Pr U ω
  let z0 := ω.1
  let θ := ω.2.1
  let ρ0 := ω.2.2.1
  let z1 := ω.2.2.2.1
  let μ := ω.2.2.2.2.1
  let ρ1 := ω.2.2.2.2.2.1
  let π1 := ω.2.2.2.2.2.2.1
  let Q1 := ω.2.2.2.2.2.2.2
  let h : H0 F P := (z0, θ, ρ0)
  let Pf := Pr.fin h z1 μ ρ1
  piopOk M Pr z0 θ ∧ runOk M.D0 P.k0 V.W0v V.v0v (fun j => (Pr.s0 z0 θ ρ0 j).1) ρ0 ∧
    μ.1 = 0 ∧ runOk M.D1 P.k1 V.W1v V.v1v (fun j => (Pr.s1 h z1 μ ρ1 j).1) ρ1 ∧ π1 = 0 ∧
    ip V.Wend1 (fun _ => Pf) = V.vend1 ∧ (∀ t, evalC Pf (dpt z1 t) = V.yend1 t) ∧
    ∀ j, evalC Pf (M.D1 (Q1 j)) = V.u1 (Q1 j) default

end Verifier

end BeepRvm
