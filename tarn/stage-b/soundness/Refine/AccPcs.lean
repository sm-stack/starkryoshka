import Refine.Decode
import Refine.Tail
import Refine.Wend
import Refine.PiopF
import Refine.V0F

/-!
# The PIOP and both rounds of an accepting run, in the game (Phase B7c)

For an accepting run (`Decode.Run`) and the decoded statement, domains,
prover, word and coins: the PIOP check, both sumcheck rounds, both proofs
of work, and the verifier's derived claims of `Beep.view` read as the
arrays of the run.
-/

namespace Refine.Acc

open Finset Beep BeepSoundness Refine.Model Refine.Decode Tarn Refine.Exec

noncomputable section

attribute [local irreducible] AirF.term

/-- The concrete model with the decoded domains. -/
abbrev mdl (cd : Tarn.Call) (A : Arr) : Model F shape :=
  withDomains (concreteModel (stmt cd A)) embed63 (x0 cd) (x1 cd)

theorem runY_congr {m : ℕ} (cn cn' : ℕ → Fin m → F) : ∀ (k : ℕ) (y : Fin m → F) (ss : Fin k → Fin m → F)
    (ρ : Fin k → F), (∀ j < k, cn j = cn' j) → runY cn k y ss ρ = runY cn' k y ss ρ
  | 0, _, _, _, _ => rfl
  | k + 1, y, ss, ρ, h => by
    simp only [runY]
    rw [h k (by omega)]
    exact runY_congr cn cn' k _ _ _ (fun j hj => h j (by omega))

theorem foldAllW_eq {n : ℕ} : ∀ (k : ℕ) (ρ : Fin k → F) (U : Fin n → Rows k → F) (x : Fin n),
    foldAllW k ρ U x = foldAll k ρ (U x)
  | 0, _, _, _ => rfl
  | k + 1, ρ, U, x => by
    simp only [foldAllW, foldAll]
    rw [foldAllW_eq k _ _ x]
    rfl

theorem mode_eq {cd : Tarn.Call} {A : Arr} (H : Run cd A) : (stmt cd A).mode = cd 68 :=
  Nat.mod_eq_of_lt H.hm

/-! ### The PIOP -/

theorem piop_ok {cd : Tarn.Call} {A : Arr} (H : Run cd A) :
    piopOk (mdl cd A) (prover cd A) (coins cd A).1 (coins cd A).2.1 := by
  obtain ⟨h0', hch, -, -, hz⟩ := piop_F H.hm H.h1 H.h2 H.h3 H.h4 H.h5 H.h6 H.ok1
    (O := oN fun i => ofWire (cd (Raw.zpos cd 11 + 24 * (i : ℕ)))) (fun j hj => by simp only [oN, dif_pos hj])
  have e0 : h0 cd A = h0' := by unfold h0; rw [Raw.pv_of hch]
  have eA : airSt (stmt cd A) = ⟨cd 68, fun i => toF A.c1[165 + i]!, fun i => toF A.c1[127 + i]!⟩ := by
    have : (fun i => toF A.c1[135 + (30 + i)]!) = fun i => toF A.c1[165 + i]! :=
      funext fun i => by rw [show 135 + (30 + i) = 165 + i by omega]
    show (⟨cd 68 % 2, fun i => toF A.c1[135 + (30 + i)]!, fun i => toF A.c1[127 + i]!⟩ : AirF.St) = _
    rw [Nat.mod_eq_of_lt H.hm, this]
  unfold piopOk
  rw [show (mdl cd A).Term = fun α r o => AirF.term (airSt (stmt cd A)) α (Sel.selF (stmt cd A).mode r) (oN o)
    from rfl]
  dsimp only [coins, prover]
  rw [e0, eA, mode_eq H]
  exact hz

/-! ### Round zero -/

theorem v0_eq {cd : Tarn.Call} {A : Arr} (H : Run cd A) :
    Beep.v0 (mdl cd A) (toF A.c3[103]!) (fun i => ofWire (cd (Raw.zpos cd 11 + 24 * (i : ℕ)))) = toF A.s1[100]! := by
  obtain ⟨f1, f2, f3, mu, ot, wired, known, zv, e1, e2, e3, e4, e5, e6, e7, e8, hv⟩ :=
    claim0_F H.hm H.h1 H.h2 H.h3 H.h4 H.h5 H.h6
  have hz : zvW cd A = zv := by
    unfold zvW cf3 cf1; rw [Raw.pv_of e1, Raw.pv_of e4, Raw.pv_of e5, Raw.pv_of e8]
  have hc : chainOf cd A = chainW A.c1[203]! mu ot known f3[StageB.Claim.cLan]! f3[183]! := by
    unfold chainOf cf3 cf1
    rw [Raw.pv_of e1, Raw.pv_of e2, Raw.pv_of e3, Raw.pv_of e4, Raw.pv_of e5, Raw.pv_of e6, Raw.pv_of e7]
  rw [show Beep.v0 (mdl cd A) = Beep.v0 (concreteModel (stmt cd A)) from rfl,
    V0.v0_concrete (stmt cd A) _ _ (c := A.c1) (fun u hu => rfl), hv, mode_eq H]
  have hs : ∑ i : Fin shape.No, toF A.c3[103]! ^ (i : ℕ) * ofWire (cd (Raw.zpos cd 11 + 24 * (i : ℕ))) =
      ∑ i ∈ range 89, toF (StageB.wide (cd (Raw.zpos cd 11 + 24 * i))) * toF A.c3[103]! ^ i := by
    rw [show shape.No = 89 from rfl,
      Fin.sum_univ_eq_sum_range (fun i => toF A.c3[103]! ^ i * ofWire (cd (Raw.zpos cd 11 + 24 * i))) 89]
    refine sum_congr rfl fun i _ => ?_
    rw [(lim_wide (word_lt cd _)).2, mul_comm]
  rw [hs]
  show _ + pinH A.c1 (cd 68) (toF A.c3[103]!) (toF A.c1[135 + 68]! * toF A.c3[103]! ^ 2 +
      toF (chainOf cd A) * toF A.c3[103]! + toF (zvW cd A)) 87 * toF A.c3[103]! ^ 89 +
      toF A.c1[115]! * toF A.c3[103]! ^ 1768 = _
  rw [hz, hc]
  ring

theorem round0_ok {cd : Tarn.Call} {A : Arr} (H : Run cd A) :
    runOk (mdl cd A).D0 shape.k (W0 (mdl cd A) (coins cd A).2.1) (toF A.s1[100]!)
        (fun j => ((prover cd A).s0 (coins cd A).1 (coins cd A).2.1 (coins cd A).2.2.1 j).1) (coins cd A).2.2.1 ∧
      runV shape.k (W0 (mdl cd A) (coins cd A).2.1) (toF A.s1[100]!)
        (fun j => ((prover cd A).s0 (coins cd A).1 (coins cd A).2.1 (coins cd A).2.2.1 j).1) (coins cd A).2.2.1 =
        toF A.s2[100]! ∧
      runY (fun j => dcn j (coins cd A).1) shape.k ((prover cd A).y0 (coins cd A).1)
        (fun j => ((prover cd A).s0 (coins cd A).1 (coins cd A).2.1 (coins cd A).2.2.1 j).2) (coins cd A).2.2.1 =
        fun t : Fin shape.m => toF A.s2[139 + (t : ℕ)]! := by
  obtain ⟨-, -, hok, hv, hy, -⟩ :=
    round0_F H.hm H.h1 H.h2 H.h3 H.h4 H.h5 H.h6 H.h7 (mdl cd A).D0 (W0 (mdl cd A) (coins cd A).2.1)
  refine ⟨hok, hv, Eq.trans ?_ hy⟩
  refine runY_congr _ _ 5 _ _ _ (fun j hj => funext fun t => ?_)
  simp only [dcn, coin, coins]; exact dif_pos hj

theorem n0_eq : shape.n0 = 2 ^ 22 := rfl
theorem n1_eq : shape.n1 = 2 ^ 21 := rfl

/-- Positions extended past the count are increasing. -/
theorem ext_inc {s : Array ℕ} {n : ℕ} (hinc : ∀ u v, u < v → v < n → s[212 + u]! < s[212 + v]!)
    (hb : ∀ u < n, s[212 + u]! < 2 ^ 256) : ∀ a b, a < b → extPos s n a < extPos s n b := by
  intro a b hab
  unfold extPos
  by_cases hb' : b < n
  · rw [if_pos (by omega), if_pos hb']; exact hinc a b hab hb'
  · rw [if_neg hb']
    by_cases ha : a < n
    · rw [if_pos ha]; have := hb a ha; omega
    · rw [if_neg ha]; omega

theorem u0_eq {cd : Tarn.Call} {A : Arr} (H : Run cd A) (q : Fin shape.q0) :
    let k : ℕ := q
    foldAllW shape.k (coins cd A).2.2.1 (U0 cd A) ((coins cd A).2.2.2.2.1.2.1 q) default =
      ∑ q ∈ range 32, (Raw.limb8 cd (A.s5[101]! + 256 * A.s5[179 + k]!) q : F) *
        eqW (fun t => toF A.s2[105 + t]!) q := by
  intro k
  have hk : k < 14 := q.2
  obtain ⟨-, -, -, -, -, -, c1, c2, hpl, hinc, hdr, -⟩ := Raw.sampleQueries_spec (by decide) H.h10
  have hch : choose 0 10 14 = 14 := by decide
  rw [hch] at c2 hpl
  have hb : ∀ u < A.s5[195]!, A.s5[212 + u]! < 2 ^ 256 := fun u hu => by
    obtain ⟨i, -, hi⟩ := hdr u hu
    rw [hi]; have := Raw.qdraw_lt (h0 := Raw.powHash A.s4 0 cd) (cd := cd) (round := 0) (by decide) i; omega
  have hx : (((coins cd A).2.2.2.2.1.2.1 q : Fin shape.n0) : ℕ) = extPos A.s5 A.s5[195]! A.s5[179 + k]! := by
    show Raw.qdraw (Raw.powHash A.s4 0 cd) 0 cd k % shape.n0 = _
    rw [n0_eq, Nat.mod_eq_of_lt (Raw.qdraw_lt (by decide) k), extPos, if_pos (hpl k hk).1, (hpl k hk).2]
  have hu := idx_eq (ext_inc hinc hb) A.s5[195]! A.s5[179 + k]! (hpl k hk).1
  rw [foldAllW_eq, Multi.foldAll_eq]
  have e : ∀ y : Rows shape.k, eqB (coins cd A).2.2.1 y • U0 cd A ((coins cd A).2.2.2.2.1.2.1 q) y =
      eqB (coins cd A).2.2.1 y * (Raw.limb8 cd (A.s5[101]! + 256 * A.s5[179 + k]!) (Sel.rowNum y) : F) := by
    intro y
    unfold U0
    rw [hx, hu, smul_eq_mul]
  rw [sum_congr rfl fun y _ => e y]
  refine (Wend.sum_eqB_eqW (coins cd A).2.2.1 (fun q => (Raw.limb8 cd (A.s5[101]! + 256 * A.s5[179 + k]!) q : F))).trans ?_
  refine sum_congr rfl fun q _ => ?_
  rw [mul_comm]
  congr 1

theorem v1v_eq {cd : Tarn.Call} {A : Arr} (H : Run cd A) :
    ∑ s : Fin (1 + shape.m + shape.q0), (coins cd A).2.2.2.2.1.2.2 ^ (s : ℕ) *
        valvec (toF A.s2[100]!) (fun t => toF A.s2[139 + (t : ℕ)]!) (foldAllW shape.k (coins cd A).2.2.1 (U0 cd A))
          (coins cd A).2.2.2.2.1.2.1 s = toF A.s8[100]! := by
  obtain ⟨⟨hp2, hc2, hy2, -⟩, -, -, -, -, hρ2⟩ :=
    round0_F H.hm H.h1 H.h2 H.h3 H.h4 H.h5 H.h6 H.h7 (mdl cd A).D0 (W0 (mdl cd A) (coins cd A).2.1)
  obtain ⟨-, ⟨-, -, -, -, -, -, h8⟩, -, -⟩ := round1_F hp2 hc2 (fun t ht => hy2 ⟨t, ht⟩) hρ2 H.h8 H.h9 H.h10 H.h11
    H.h12 H.h13 H.h14 (mdl cd A).D1 (fun (_ : Rows 5) (_ : Fin 128) => (0 : F))
  rw [h8, Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_one]
  simp only [valvec, Fin.append_left, Fin.append_right, Fin.castAdd_zero, Fin.coe_castAdd, Fin.coe_natAdd,
    Fin.val_zero, pow_zero, one_mul]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
  · exact Fin.sum_univ_eq_sum_range (fun t => toF A.s8[102]! ^ (1 + t) * toF A.s2[139 + t]!) 4
  · refine Eq.trans ?_ (Fin.sum_univ_eq_sum_range (fun k => toF A.s8[102]! ^ (5 + k) * ∑ q ∈ range 32,
      (Raw.limb8 cd (A.s5[101]! + 256 * A.s5[179 + k]!) q : F) * eqW (fun t => toF A.s2[105 + t]!) q) 14)
    refine Fintype.sum_congr _ _ fun q => ?_
    rw [u0_eq H q]
    show toF A.s8[102]! ^ (1 + 4 + (q : ℕ)) * _ = toF A.s8[102]! ^ (5 + (q : ℕ)) * _
    rw [show 1 + 4 + (q : ℕ) = 5 + q by omega]

theorem round1_ok {cd : Tarn.Call} {A : Arr} (H : Run cd A) (W : Rows shape.k → Fin shape.K1 → F) :
    let ω := coins cd A
    let h : H0 F shape := (ω.1, ω.2.1, ω.2.2.1)
    runOk (mdl cd A).D1 shape.k W (toF A.s8[100]!)
        (fun j => ((prover cd A).s1 h ω.2.2.2.1 ω.2.2.2.2.1 ω.2.2.2.2.2.1 j).1) ω.2.2.2.2.2.1 ∧
      runV shape.k W (toF A.s8[100]!)
        (fun j => ((prover cd A).s1 h ω.2.2.2.1 ω.2.2.2.2.1 ω.2.2.2.2.2.1 j).1) ω.2.2.2.2.2.1 = toF A.s9[100]! ∧
      runY (fun j => dcn j ω.2.2.2.1) shape.k ((prover cd A).y1 h ω.2.2.2.1)
        (fun j => ((prover cd A).s1 h ω.2.2.2.1 ω.2.2.2.2.1 ω.2.2.2.2.2.1 j).2) ω.2.2.2.2.2.1 =
        fun t : Fin shape.m => toF A.s9[139 + (t : ℕ)]! := by
  intro ω h
  obtain ⟨⟨hp2, hc2, hy2, -⟩, -, -, -, -, hρ2⟩ :=
    round0_F H.hm H.h1 H.h2 H.h3 H.h4 H.h5 H.h6 H.h7 (mdl cd A).D0 (W0 (mdl cd A) (coins cd A).2.1)
  obtain ⟨-, -, ⟨-, -, e119, -⟩, hok, hv, hy, -⟩ := round1_F hp2 hc2 (fun t ht => hy2 ⟨t, ht⟩) hρ2 H.h8 H.h9 H.h10
    H.h11 H.h12 H.h13 H.h14 (mdl cd A).D1 W
  refine ⟨hok, hv, Eq.trans ?_ hy⟩
  refine runY_congr _ _ 5 _ _ _ (fun j hj => funext fun t => ?_)
  simp only [dcn, coin, ω, coins]; exact dif_pos hj

theorem pow0_zero {cd : Tarn.Call} {A : Arr} (H : Run cd A) : (coins cd A).2.2.2.2.1.1 = 0 := by
  obtain ⟨⟨hp2, hc2, hy2, -⟩, -, -, -, -, hρ2⟩ :=
    round0_F H.hm H.h1 H.h2 H.h3 H.h4 H.h5 H.h6 H.h7 (mdl cd A).D0 (W0 (mdl cd A) (coins cd A).2.1)
  obtain ⟨⟨-, pow0, -⟩, -⟩ := round1_F hp2 hc2 (fun t ht => hy2 ⟨t, ht⟩) hρ2 H.h8 H.h9 H.h10
    H.h11 H.h12 H.h13 H.h14 (mdl cd A).D1 (fun (_ : Rows 5) (_ : Fin 128) => (0 : F))
  apply Fin.ext
  show Tarn.wshr 235 (Raw.powHash A.s4 0 cd) % 2 ^ shape.w0 = 0
  rw [pow0 H.ok7]; rfl

end

end Refine.Acc
