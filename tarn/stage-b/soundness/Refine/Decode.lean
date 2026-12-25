import Refine.Claim0F
import Refine.Model
import Refine.Chain
import Refine.Sample
import Refine.Eval
import Refine.Leaves

/-!
# What an accepting run decodes to (Phase B7c, Leg C)

The arrays of an accepting `verify` (`Arr`) and the facts the bridge
reads off it (`Run`), and from them, as plain functions of the call data
and the arrays:

* `stmt`: the statement, as the verifier reads it: mode, publics, roots,
  pinned words, the slot-zero claim and the two Stage A claim values of
  `Claims.lean`;
* `x0`, `x1`: the domain words, `point round index = ptHash >>> 193` for
  every index of `D_0` and `D_1`;
* `coins`: every coin of `Beep.Coins` as the transcript derives it, the
  proof-of-work draws as the top 21 bits of their hashes and the queries as
  the drawn indices;
* `prover`: the messages the call carries, constant in the coins;
* `U0`, `U1w`: the committed words, at each opened index its leaf and zero
  elsewhere.
-/

namespace Refine.Decode

open Finset Beep BeepSoundness Refine.Model StageB.Params

noncomputable section

/-- The arrays of an accepting run. -/
structure Arr where
  c1 : Array ℕ
  c2 : Array ℕ
  c3 : Array ℕ
  c4 : Array ℕ
  c5 : Array ℕ
  s1 : Array ℕ
  s2 : Array ℕ
  s3 : Array ℕ
  s4 : Array ℕ
  s5 : Array ℕ
  s6 : Array ℕ
  s7 : Array ℕ
  s8 : Array ℕ
  s9 : Array ℕ
  s10 : Array ℕ
  s11 : Array ℕ
  s12 : Array ℕ
  s13 : Array ℕ
  s14 : Array ℕ
  t1 : Array ℕ
  tf : Array ℕ
  t2 : Array ℕ
  t3 : Array ℕ

/-- **An accepting run**: every stage of `verify` in order, every check of
the entry, and the array handed to `finalStage`. -/
structure Run (cd : Tarn.Call) (A : Arr) : Prop where
  hm : cd 68 < 2
  h1 : StageB.publics StageB.C.zeros (cd 68) cd = .ok A.c1
  h2 : StageB.deep0 A.c1 cd = .ok A.c2
  h3 : StageB.reduceRows A.c2 A.c2[99]! cd = .ok A.c3
  h4 : StageB.airStage A.c3 cd = .ok A.c4
  h5 : StageB.claimStage A.c4 cd = .ok A.c5
  h6 : StageB.opening StageB.S.zeros A.c5 cd = .ok A.s1
  ok1 : A.s1[98]! = 1
  h7 : StageB.sumcheck A.s1 0 5 cd = .ok A.s2
  h8 : StageB.round1 A.s2 cd = .ok A.s3
  h9 : StageB.weights A.s3 0 cd = .ok A.s4
  h10 : StageB.sampleQueries A.s4 0 cd = .ok A.s5
  h11 : StageB.leaves0 A.s5 A.s5[101]! cd = .ok A.s6
  h12 : StageB.ascend A.s6 0 A.s6[101]! cd = .ok A.s7
  ok7 : A.s7[98]! = 1
  h13 : StageB.combine A.s7 cd = .ok A.s8
  h14 : StageB.sumcheck A.s8 5 10 cd = .ok A.s9
  h15 : StageB.terminal A.s9 A.s9[101]! cd = .ok A.s10
  h16 : StageB.sampleQueries A.s10 1 cd = .ok A.s11
  h17 : StageB.weights A.s11 5 cd = .ok A.s12
  h18 : StageB.leaves1 A.s12 A.s12[101]! cd = .ok A.s13
  h19 : StageB.ascend A.s13 1 A.s13[101]! cd = .ok A.s14
  ok14 : A.s14[98]! = 1
  h20 : StageB.load StageB.P.zeros A.s9[101]! cd = .ok A.t1
  tsz : A.tf.size = 274
  tmode : A.tf[1]! = A.c5[101]!
  tdelta : A.tf[2]! = A.c5[103]!
  tpoint : ∀ i < 11, A.tf[3 + i]! = A.c5[104 + i]!
  tpub : ∀ k < 69, A.tf[14 + k]! = A.c5[135 + k]!
  tcoins : ∀ i < 10, A.tf[83 + i]! = A.s14[105 + i]!
  tslot : A.tf[93]! = A.s14[104]!
  tgamma : A.tf[98]! = A.s14[102]!
  tcount : A.tf[99]! = A.s14[195]!
  ty : ∀ k < 4, A.tf[100 + k]! = A.s14[139 + k]!
  tz0 : ∀ k < 4, A.tf[104 + k]! = A.c5[378 + k]!
  tz1 : ∀ k < 4, A.tf[108 + k]! = A.s14[115 + k]!
  txs : ∀ j < 14, A.tf[112 + j]! = A.s14[260 + j]!
  tpts : ∀ j < 10, A.tf[126 + j]! = A.s14[228 + j]! ∧ A.tf[136 + j]! = A.s14[244 + j]!
  tpoly : ∀ q, 146 ≤ q → A.tf[q]! = A.t1[q]!
  h21 : StageB.finalStage A.tf cd = .ok A.t2
  ok2 : A.t2[96]! = 1
  h22 : StageB.functionalStage A.t2 cd = .ok A.t3
  fin : StageB.scale (StageB.sub A.s14[100]! A.t3[97]!) 1 = StageB.scale A.t3[0]! 1

/-! ### The statement -/

/-- The claim fields of `Claims.claimValues`. -/
def cf1 (cd : Tarn.Call) (A : Arr) : Array ℕ :=
  Raw.pv (StageB.Claim.claimFields (Array.replicate 402 0) A.c4 cd) #[]
def cf3 (cd : Tarn.Call) (A : Arr) : Array ℕ :=
  Raw.pv (StageB.Claim.weightsAll (Raw.pv (StageB.Claim.diffusions (cf1 cd A) (cd 68) cd) #[]) (cd 68) cd) #[]

/-- The Stage A zerocheck value word. -/
def zvW (cd : Tarn.Call) (A : Arr) : ℕ := Raw.pv (StageB.Claim.zeroValue (cf3 cd A) cd) 0

/-- The WHIR chain value word. -/
def chainOf (cd : Tarn.Call) (A : Arr) : ℕ :=
  chainW A.c1[203]! (Raw.pv (StageB.Claim.noise (cf1 cd A) (cd 68) cd) 0)
    (Raw.pv (StageB.Claim.oodTerm (cf1 cd A) (cd 68) cd) 0)
    (Raw.pv (StageB.Claim.known8 (cf3 cd A) (Raw.pv (StageB.Claim.wiring (cf3 cd A) cd) 0) cd) 0)
    (cf3 cd A)[StageB.Claim.cLan]! (cf3 cd A)[183]!

/-- **The statement** the verifier reads. -/
def stmt (cd : Tarn.Call) (A : Arr) : Stmt where
  mode := cd 68 % 2
  hmode := Nat.lt_succ_iff.1 (Nat.mod_lt _ (by norm_num))
  pub k := toF A.c1[135 + k]!
  root i := toF A.c1[127 + i]!
  pin u := toF A.c1[116 + u]!
  slot0 := toF A.c1[115]!
  zv := toF (zvW cd A)
  chain := toF (chainOf cd A)

/-! ### Domains -/

/-- The domain words of `D_0`: `point 0 i`. -/
def x0 (cd : Tarn.Call) : Fin shape.n0 → Word63 :=
  fun i => ⟨Tarn.wshr 193 (Raw.ptHash 0 i cd) % 2 ^ domainBits, Nat.mod_lt _ (by positivity)⟩

/-- The domain words of `D_1`: `point 1 i`. -/
def x1 (cd : Tarn.Call) : Fin shape.n1 → Word63 :=
  fun i => ⟨Tarn.wshr 193 (Raw.ptHash 1 i cd) % 2 ^ domainBits, Nat.mod_lt _ (by positivity)⟩

/-! ### Coins -/

/-- The PIOP hash state the coins `ρ` are drawn from. -/
def h0 (cd : Tarn.Call) (A : Arr) : ℕ := (Raw.pv (StageB.challenge A.c2[99]! Raw.labAlpha 0 cd) (0, 0)).1

theorem n0_pos : 0 < shape.n0 := Nat.pos_of_ne_zero (by decide)
theorem n1_pos : 0 < shape.n1 := Nat.pos_of_ne_zero (by decide)

/-- **The coins** of the transcript. -/
def coins (cd : Tarn.Call) (A : Arr) : Coins F shape :=
  (fun t => (toF A.c5[378 + (t : ℕ)]!, fun j => toF A.s1[119 + 5 * (t : ℕ) + (4 - (j : ℕ))]!),
   (toF A.c3[102]!, fun i => toF (Raw.rhoW (h0 cd A) cd i), fun i => toF A.c3[104 + (i : ℕ)]!, toF A.c3[103]!),
   (fun j => toF A.s2[105 + (j : ℕ)]!),
   (fun t => (toF A.s3[115 + (t : ℕ)]!, fun j => toF A.s8[119 + 5 * (t : ℕ) + (4 - (j : ℕ))]!)),
   (⟨Tarn.wshr 235 (Raw.powHash A.s4 0 cd) % 2 ^ shape.w0, Nat.mod_lt _ (by positivity)⟩,
    fun j => ⟨Raw.qdraw (Raw.powHash A.s4 0 cd) 0 cd j % shape.n0, Nat.mod_lt _ n0_pos⟩,
    toF A.s8[102]!),
   (fun j => toF A.s9[110 + (j : ℕ)]!),
   ⟨Tarn.wshr 235 (Raw.powHash A.s10 1 cd) % 2 ^ shape.w1, Nat.mod_lt _ (by positivity)⟩,
   fun j => ⟨Raw.qdraw (Raw.powHash A.s10 1 cd) 1 cd j % shape.n1, Nat.mod_lt _ n1_pos⟩)

/-! ### Words -/

/-- The first `u < n` with `pos u = x`. -/
def idx (pos : ℕ → ℕ) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | n + 1, x => match idx pos n x with
    | some w => some w
    | none => if pos n = x then some n else none

theorem idx_some (pos : ℕ → ℕ) : ∀ n x v, idx pos n x = some v → v < n ∧ pos v = x
  | 0, _, _, h => by cases h
  | n + 1, x, v, h => by
    simp only [idx] at h
    split at h
    · rename_i w hw
      have := idx_some pos n x w hw
      cases h
      exact ⟨by omega, this.2⟩
    · split at h
      · cases h; exact ⟨by omega, by assumption⟩
      · cases h

theorem idx_eq {pos : ℕ → ℕ} (hinc : ∀ a b, a < b → pos a < pos b) : ∀ n i, i < n → idx pos n (pos i) = some i
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h => by
    simp only [idx]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
    · rw [idx_eq hinc n i h]
    · subst h
      cases e : idx pos i (pos i) with
      | some v =>
        obtain ⟨hv, he⟩ := idx_some pos i _ v e
        exact absurd he (Nat.ne_of_lt (hinc v i hv))
      | none => simp

/-- The round-zero positions in `[0, n)`, extended to be increasing. -/
def extPos (s : Array ℕ) (n : ℕ) (i : ℕ) : ℕ := if i < n then s[212 + i]! else 2 ^ 256 + i

/-- **The round-zero word**: the opened leaf of each distinct index. -/
def U0 (cd : Tarn.Call) (A : Arr) : Fin shape.n0 → Rows shape.k → F := fun x b =>
  match idx (extPos A.s5 A.s5[195]!) A.s5[195]! x with
  | some i => (Raw.limb8 cd (A.s5[101]! + 256 * i) (Sel.rowNum b) : F)
  | none => 0

/-- **The round-one word**: the opened leaf of each distinct index. -/
def U1w (cd : Tarn.Call) (A : Arr) : Fin shape.n1 → Rows shape.k → F := fun x b =>
  match idx (extPos A.s11 A.s11[195]!) A.s11[195]! x with
  | some i =>
    let w := Raw.leaf1 cd (A.s12[101]! + 768 * i) (Sel.rowNum b)
    lift3 (Raw.bl0 w) (Raw.bl1 w) (Raw.bl2 w)
  | none => 0

/-! ### The prover -/

/-- **The prover**: the messages of the call, constant in the coins. -/
def prover (cd : Tarn.Call) (A : Arr) : Prover F shape where
  y0 _ t := toF A.s1[139 + (t : ℕ)]!
  zc _ _ _ _ i m := zmsg cd (Raw.zpos cd i) m
  hzc _ _ _ _ _ _ _ := rfl
  opens _ _ _ _ i := ofWire (cd (Raw.zpos cd 11 + 24 * (i : ℕ)))
  s0 _ _ _ j := (sumMsgs (c0At cd A.s1[101]!) (c2At cd A.s1[101]!) (fun j => toF A.s2[105 + j]!)
    (toF A.s1[100]!) 5 j, eAt cd A.s1[101]! j)
  hs0 _ _ _ _ _ _ := rfl
  U1 _ := U1w cd A
  y1 _ _ t := toF A.s8[139 + (t : ℕ)]!
  s1 _ _ _ _ j := (sumMsgs (c0At cd A.s8[101]!) (c2At cd A.s8[101]!) (fun j => toF A.s9[110 + j]!)
    (toF A.s8[100]!) 5 j, eAt cd A.s8[101]! j)
  hs1 _ _ _ _ _ _ _ := rfl
  fin _ _ _ _ q := toF A.t1[146 + (q : ℕ)]!

end

end Refine.Decode
