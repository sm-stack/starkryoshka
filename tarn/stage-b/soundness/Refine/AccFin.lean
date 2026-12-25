import Refine.AccPcs
import Refine.FunProj
import Refine.RestF

/-!
# The final checks of an accepting run, in the game (Phase B7c)

For an accepting run and the decoded objects: the round-one proof of work,
the terminal weight check `ip(Wend1, Pf) = vend1` (the round-zero weight
folded twice is `Functional.project`'s value by `S0.s0_F` and `project_spec`;
the point and query terms are `Final.final`'s `rest` by `Wend.ip_wend` and
`RestF.rest_F`; the entry's last `require!` subtracts them), the final
polynomial at the round-one points and at the round-one queries.
-/

namespace Refine.Acc

open Finset Beep BeepSoundness Refine.Model Refine.Decode Tarn Refine.Exec StageB.Bounds

noncomputable section

attribute [local irreducible] AirF.term

theorem kd_congr_r (k : ℕ) (r r' c : ℕ → F) : ∀ b, (∀ t < b, r t = r' t) → ∀ h,
    Sel.kd k r c b h = Sel.kd k r' c b h
  | 0, _, h => rfl
  | b + 1, hr, h => by
    have ih := kd_congr_r k r r' c b (fun t ht => hr t (by omega))
    have e : r b = r' b := hr b (by omega)
    cases h <;> simp only [Sel.kd, Sel.same, Sel.up, Sel.down, ih, e]

theorem kern_congr_r (k : ℕ) (r r' c : ℕ → F) (hr : ∀ t ≤ 10, r t = r' t) (h : Bool) :
    Sel.kern k r c h = Sel.kern k r' c h := by
  unfold Sel.kern
  rw [kd_congr_r k r r' c 10 (fun t ht => hr t (by omega)) false,
    kd_congr_r k r r' c 10 (fun t ht => hr t (by omega)) true, hr 10 le_rfl]

theorem g10_congr (c c' : ℕ → F) (hc : ∀ t < 10, c t = c' t) : ProjK.g10 c = ProjK.g10 c' :=
  funext fun a => prod_congr rfl fun t ht => by rw [hc t (mem_range.1 ht)]

theorem functional_spec {t t' : Array ℕ} {cd : Tarn.Call} (e : StageB.functionalStage t cd = .ok t') :
    ∃ r, StageB.Functional.project (Array.replicate 682 0) t cd = .ok r ∧ t' = t.set! 0 r[0]! := by
  unfold StageB.functionalStage at e
  cases h : StageB.Functional.project (Array.replicate StageB.T.size 0) t cd with
  | error err => rw [h] at e; cases e
  | ok r =>
    rw [h] at e
    injection e with e
    exact ⟨r, h, e.symm⟩

/-- The context array of an accepting run. -/
theorem cfacts {cd : Tarn.Call} {A : Arr} (H : Run cd A) :
    A.c5[101]! = cd 68 ∧ A.c5[103]! = A.c3[103]! ∧ Lim 0xffffffff00000001 A.c3[103]! ∧
      (∀ j < 11, A.c5[104 + j]! = A.c3[104 + j]!) ∧
      (∀ k, 115 ≤ k → k < 204 → A.c5[k]! = A.c1[k]! ∧ Lim 0x10000000000000000 A.c1[k]!) ∧
      (∀ t < 4, A.c5[378 + t]! = A.c2[378 + t]! ∧ Lim 0xffffffff00000001 A.c2[378 + t]!) := by
  have p1 := publics_lim H.hm pubOK_zeros H.h1
  have m1 := publics_mode H.h1
  obtain ⟨-, -, hz0, -, -, -, df⟩ := Raw.deep0_spec H.h2
  obtain ⟨-, -, -, -, -, -, -, -, ⟨tδ, hδ⟩, -, rf⟩ := Raw.reduceRows_spec H.h3
  obtain ⟨ra, -, ea⟩ := Raw.airStage_spec H.h4
  obtain ⟨rc, -, ec⟩ := Raw.claimStage_spec H.h5
  have f4 : ∀ k, k ≠ 98 → A.c4[k]! = A.c3[k]! := fun k hk => by rw [ea]; exact get_set_ne _ _ _ _ (Ne.symm hk)
  have f5 : ∀ k, k ≠ 100 → A.c5[k]! = A.c4[k]! := fun k hk => by rw [ec]; exact get_set_ne _ _ _ _ (Ne.symm hk)
  refine ⟨?_, by rw [f5 _ (by decide), f4 _ (by decide)], (challenge_coin hδ).1,
    fun j hj => by rw [f5 _ (by omega), f4 _ (by omega)], fun k k1 k2 => ⟨?_, p1 k k1 k2⟩, fun t ht => ?_⟩
  · rw [f5 _ (by decide), f4 _ (by decide), rf 101 (Or.inl rfl), df 101 (by omega)]; exact m1.2
  · rw [f5 _ (by omega), f4 _ (by omega), rf _ (Or.inr (Or.inl ⟨k1, k2⟩)), df _ (by omega)]
  · rw [f5 _ (by omega), f4 _ (by omega), rf _ (Or.inr (Or.inr (by omega)))]
    exact ⟨rfl, (challenge_coin (hz0 t ht)).1⟩

/-- The round-zero and round-one facts the final checks read. -/
theorem rfacts {cd : Tarn.Call} {A : Arr} (H : Run cd A) :
    A.s2[104]! = Raw.slotOf A.c3[103]! ∧ (∀ j < 5, Lim 0xffffffff00000001 A.s2[105 + j]!) ∧
      (∀ i < 14, A.s8[260 + i]! = Tarn.wshr 193 (Raw.ptHash 0 (Raw.qdraw (Raw.powHash A.s4 0 cd) 0 cd i) cd)) ∧
      (∀ k, 104 ≤ k → k < 115 → A.s8[k]! = A.s2[k]!) ∧ A.s9[101]! < 2 ^ 32 ∧
      Lim 0x40000000000000000 A.s9[100]! ∧ (∀ t < 4, Lim 0x4000000000000000000 A.s9[139 + t]!) ∧
      (∀ k, ((102 ≤ k ∧ k < 110) ∨ (115 ≤ k ∧ k < 139) ∨ 143 ≤ k) → A.s9[k]! = A.s8[k]!) ∧
      Lim 0xffffffff00000001 A.s8[102]! ∧ (∀ t < 4, A.s8[115 + t]! = A.s3[115 + t]!) ∧
      (∀ t < 4, Lim 0xffffffff00000001 A.s3[115 + t]!) ∧ (∀ j < 5, Lim 0xffffffff00000001 A.s9[110 + j]!) := by
  obtain ⟨⟨hp2, hc2, hy2, hs104⟩, -, -, -, -, hρ2⟩ :=
    round0_F H.hm H.h1 H.h2 H.h3 H.h4 H.h5 H.h6 H.h7 (mdl cd A).D0 (W0 (mdl cd A) (coins cd A).2.1)
  obtain ⟨⟨xs8, -, fr8, p9, l9, hy9, fs9⟩, ⟨lγ, -⟩, ⟨p8, e115, -, -, -, lz3, -⟩, -, -, -, hρ9⟩ :=
    round1_F hp2 hc2 (fun t ht => hy2 ⟨t, ht⟩) hρ2 H.h8 H.h9 H.h10 H.h11 H.h12 H.h13 H.h14 (mdl cd A).D1
      (fun (_ : Rows 5) (_ : Fin 128) => (0 : F))
  exact ⟨hs104, hρ2, xs8, fr8, by omega, l9, fun t ht => hy9 ⟨t, ht⟩, fs9, lγ, e115, lz3, hρ9⟩

/-- **The array handed to `finalStage`**, read as the arrays of the run. -/
theorem tf_vals {cd : Tarn.Call} {A : Arr} (H : Run cd A) :
    A.tf[1]! = cd 68 ∧ A.tf[2]! = A.c3[103]! ∧ Lim 0xffffffff00000001 A.c3[103]! ∧
      (∀ b < 11, A.tf[3 + b]! = A.c3[104 + b]!) ∧
      (∀ k < 69, A.tf[14 + k]! = A.c1[135 + k]! ∧ Lim 0x10000000000000000 A.c1[135 + k]!) ∧
      (∀ b < 5, A.tf[83 + b]! = A.s2[105 + b]! ∧ Lim 0xffffffff00000001 A.s2[105 + b]!) ∧
      (∀ b < 5, A.tf[88 + b]! = A.s9[110 + b]! ∧ Lim 0xffffffff00000001 A.s9[110 + b]!) ∧
      A.tf[93]! = Raw.slotOf A.c3[103]! ∧
      A.tf[98]! = A.s8[102]! ∧ Lim 0xffffffff00000001 A.s8[102]! ∧
      (∀ k < 4, A.tf[100 + k]! = A.s9[139 + k]! ∧ Lim 0x4000000000000000000 A.s9[139 + k]!) ∧
      (∀ k < 4, A.tf[104 + k]! = A.c2[378 + k]! ∧ Lim 0xffffffff00000001 A.c2[378 + k]!) ∧
      (∀ k < 4, A.tf[108 + k]! = A.s3[115 + k]! ∧ Lim 0xffffffff00000001 A.s3[115 + k]!) ∧
      (∀ j < 14, A.tf[112 + j]! = Tarn.wshr 193 (Raw.ptHash 0 (Raw.qdraw (Raw.powHash A.s4 0 cd) 0 cd j) cd)) ∧
      (∀ q < 128, A.tf[146 + q]! = A.t1[146 + q]! ∧ Lim 0x10000000000000000 A.t1[146 + q]!) ∧
      A.s14[100]! = A.s9[100]! ∧ Lim 0x40000000000000000 A.s9[100]! := by
  obtain ⟨m5, d5, ld, pt5, e51, z5⟩ := cfacts H
  obtain ⟨hs104, hρ2, xs8, fr8, p9, l9, hy9, fs9, lγ, e115, lz3, hρ9⟩ := rfacts H
  obtain ⟨fr14, -⟩ := tail_F p9 hρ9 H.h15 H.h16 H.h17 H.h18 H.h19
  obtain ⟨-, -, lt1, -, -⟩ := Raw.load_spec (by omega) H.h20
  refine ⟨by rw [H.tmode, m5], by rw [H.tdelta, d5], ld, fun b hb => by rw [H.tpoint b hb, pt5 b hb],
    fun k hk => ?_, fun b hb => ?_, fun b hb => ?_, ?_, ?_, lγ, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_,
    fun j hj => ?_, fun q hq => ?_, fr14 100 (Or.inl rfl), l9⟩
  · obtain ⟨e, l⟩ := e51 (135 + k) (by omega) (by omega)
    exact ⟨by rw [H.tpub k hk, e], l⟩
  · refine ⟨?_, hρ2 b hb⟩
    rw [H.tcoins b (by omega), fr14 _ (by omega), fs9 _ (by omega), fr8 _ (by omega) (by omega)]
  · refine ⟨?_, hρ9 b hb⟩
    rw [show 88 + b = 83 + (5 + b) by omega, H.tcoins _ (by omega), fr14 _ (by omega),
      show 105 + (5 + b) = 110 + b by omega]
  · rw [H.tslot, fr14 _ (by omega), fs9 _ (by omega), fr8 _ (by omega) (by omega), hs104]
  · rw [H.tgamma, fr14 _ (by omega), fs9 _ (by omega)]
  · exact ⟨by rw [H.ty k hk, fr14 _ (by omega)], hy9 k hk⟩
  · obtain ⟨e, l⟩ := z5 k hk
    exact ⟨by rw [H.tz0 k hk, e], l⟩
  · exact ⟨by rw [H.tz1 k hk, fr14 _ (by omega), fs9 _ (by omega), e115 k hk], lz3 k hk⟩
  · rw [H.txs j hj, fr14 _ (by omega), fs9 _ (by omega), xs8 j hj]
  · rw [lt1 q hq]
    exact ⟨by rw [H.tpoly _ (by omega), lt1 q hq], (lim_wide (word_lt cd _)).1⟩

theorem co_append (C0 C1 : Fin 5 → F) (t : ℕ) (ht : t < 10) :
    Sel.co (Fin.append C0 C1) t = if t < 5 then Sel.co C0 t else Sel.co C1 (t - 5) := by
  rw [Sel.co, dif_pos ht]
  by_cases h5 : t < 5
  · rw [if_pos h5, Sel.co, dif_pos h5, show (⟨t, ht⟩ : Fin (5 + 5)) = Fin.castAdd 5 ⟨t, h5⟩ from rfl,
      Fin.append_left]
  · rw [if_neg h5, Sel.co, dif_pos (by omega),
      show (⟨t, ht⟩ : Fin (5 + 5)) = Fin.natAdd 5 ⟨t - 5, by omega⟩ from Fin.ext (by simp; omega),
      Fin.append_right]

theorem pt_lt (round i : ℕ) (cd : Tarn.Call) : Tarn.wshr 193 (Raw.ptHash round i cd) < 2 ^ 63 := by
  have := keccakOf_lt cd [(0x737461726b72796f73686b612f626565702f646f6d61696e2f7631, 5, 27),
    (round, 31, 1), (i, 24, 8)]
  unfold Raw.ptHash Tarn.wshr
  rw [if_pos (by norm_num)]
  exact Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact this)

theorem embed_pt (round i : ℕ) (cd : Tarn.Call) :
    ((Tarn.wshr 193 (Raw.ptHash round i cd) % 2 ^ StageB.Params.domainBits : ℕ) : F) =
      (Tarn.wshr 193 (Raw.ptHash round i cd) : F) := by
  rw [Nat.mod_eq_of_lt (show _ < 2 ^ StageB.Params.domainBits from pt_lt round i cd)]

theorem pow1_zero {cd : Tarn.Call} {A : Arr} (H : Run cd A) : (coins cd A).2.2.2.2.2.2.1 = 0 := by
  obtain ⟨-, -, -, -, p9, -, -, -, -, -, -, hρ9⟩ := rfacts H
  obtain ⟨-, pow1, -⟩ := tail_F p9 hρ9 H.h15 H.h16 H.h17 H.h18 H.h19
  apply Fin.ext
  show Tarn.wshr 235 (Raw.powHash A.s10 1 cd) % 2 ^ shape.w1 = 0
  rw [pow1 H.ok14]; rfl

/-- `final_F` for an accepting run. -/
theorem ffacts {cd : Tarn.Call} {A : Arr} (H : Run cd A) :
    (∀ k < 4, toF A.s9[139 + k]! = ∑ q ∈ range 128, toF A.t1[146 + q]! * toF A.s3[115 + k]! ^ q) ∧
    (∀ u < A.s11[195]!, toF A.s14[244 + u]! =
      ∑ q ∈ range 128, toF A.t1[146 + q]! * (Tarn.wshr 193 (Raw.ptHash 1 A.s11[212 + u]! cd) : F) ^ q) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hy, -, hz, -, hpoly, -⟩ := tf_vals H
  obtain ⟨-, -, -, -, p9, -, -, -, -, -, -, hρ9⟩ := rfacts H
  obtain ⟨-, -, -, c2, n14, -, -, -, hval⟩ := tail_F p9 hρ9 H.h15 H.h16 H.h17 H.h18 H.h19
  have hcnt : A.tf[99]! = A.s11[195]! := by rw [H.tcount, n14]
  obtain ⟨F1, F2⟩ := final_F H.tsz H.h21 H.ok2 (fun q hq => by rw [(hpoly q hq).1]; exact (hpoly q hq).2)
    (fun k hk => by rw [(hz k hk).1]; exact (hz k hk).2)
    (fun k hk => by rw [(hy k hk).1]; exact (hy k hk).2.wide (by norm_num))
    (fun j hj hn => by
      rw [hcnt] at hn
      rw [(H.tpts j hj).1, (hval j hn).1]
      have := pt_lt 1 A.s11[212 + j]! cd
      exact Nat.lt_of_lt_of_le this (by decide))
    (fun j hj hn => by
      rw [hcnt] at hn
      rw [(H.tpts j hj).2]; exact (hval j hn).2.1.wide (by norm_num))
  refine ⟨fun k hk => ?_, fun u hu => ?_⟩
  · have := F1 k hk
    rw [(hy k hk).1, (hz k hk).1] at this
    rw [this]
    exact sum_congr rfl fun q hq => by rw [(hpoly q (mem_range.1 hq)).1]
  · have hu10 : u < 10 := by omega
    have := F2 u hu10 (by rw [hcnt]; exact hu)
    rw [(H.tpts u hu10).1, (H.tpts u hu10).2, (hval u hu).1] at this
    rw [this]
    exact sum_congr rfl fun q hq => by rw [(hpoly q (mem_range.1 hq)).1]

theorem evalC_eq (A : Arr) (y : F) :
    evalC (fun q : Fin shape.K1 => toF A.t1[146 + (q : ℕ)]!) y = ∑ q ∈ range 128, toF A.t1[146 + q]! * y ^ q :=
  Fin.sum_univ_eq_sum_range (fun q => toF A.t1[146 + q]! * y ^ q) 128

/-- The final polynomial at the round-one points. -/
theorem z1_eq {cd : Tarn.Call} {A : Arr} (H : Run cd A) (t : Fin shape.m) :
    evalC (fun q : Fin shape.K1 => toF A.t1[146 + (q : ℕ)]!) (dpt (coins cd A).2.2.2.1 t) = toF A.s9[139 + (t : ℕ)]! := by
  rw [evalC_eq, (ffacts H).1 t t.2]
  rfl

/-- The final polynomial at the round-one queries. -/
theorem q1_eq {cd : Tarn.Call} {A : Arr} (H : Run cd A) (j : Fin shape.q1) :
    evalC (fun q : Fin shape.K1 => toF A.t1[146 + (q : ℕ)]!) ((mdl cd A).D1 ((coins cd A).2.2.2.2.2.2.2 j)) =
      foldAllW shape.k (coins cd A).2.2.2.2.2.1 (U1w cd A) ((coins cd A).2.2.2.2.2.2.2 j) default := by
  obtain ⟨-, -, -, -, p9, -, -, -, -, -, -, hρ9⟩ := rfacts H
  obtain ⟨-, -, -, c2, n14, hpl, hinc, -, hval⟩ := tail_F p9 hρ9 H.h15 H.h16 H.h17 H.h18 H.h19
  have hj : (j : ℕ) < 10 := j.2
  set u := A.s11[179 + (j : ℕ)]! with hu
  have hun : u < A.s11[195]! := (hpl j hj).1
  have hb : ∀ v < A.s11[195]!, A.s11[212 + v]! < 2 ^ 256 := fun v hv => by
    have := hval v hv
    obtain ⟨-, -, -, -, -, -, c1', c2', hpl', hinc', hdr', -⟩ := Raw.sampleQueries_spec (by decide) H.h16
    obtain ⟨i, -, hi⟩ := hdr' v hv
    rw [hi]; have := Raw.qdraw_lt (h0 := Raw.powHash A.s10 1 cd) (cd := cd) (round := 1) (by decide) i; omega
  have hx : (((coins cd A).2.2.2.2.2.2.2 j : Fin shape.n1) : ℕ) = A.s11[212 + u]! := by
    show Raw.qdraw (Raw.powHash A.s10 1 cd) 1 cd j % shape.n1 = _
    rw [n1_eq, Nat.mod_eq_of_lt (Raw.qdraw_lt (by decide) j), (hpl j hj).2]
  have hx' : (((coins cd A).2.2.2.2.2.2.2 j : Fin shape.n1) : ℕ) = extPos A.s11 A.s11[195]! u := by
    rw [hx, extPos, if_pos hun]
  have hi := idx_eq (ext_inc hinc hb) A.s11[195]! u hun
  -- the left side: the folded leaf
  have hL : evalC (fun q : Fin shape.K1 => toF A.t1[146 + (q : ℕ)]!) ((mdl cd A).D1 ((coins cd A).2.2.2.2.2.2.2 j)) =
      toF A.s14[244 + u]! := by
    rw [evalC_eq, (ffacts H).2 u hun]
    show ∑ q ∈ range 128, toF A.t1[146 + q]! *
        ((Tarn.wshr 193 (Raw.ptHash 1 ((coins cd A).2.2.2.2.2.2.2 j) cd) % 2 ^ StageB.Params.domainBits : ℕ) : F) ^ q = _
    rw [embed_pt, hx]
  rw [hL, (hval u hun).2.2, foldAllW_eq, Multi.foldAll_eq]
  have e : ∀ y : Rows shape.k, eqB (coins cd A).2.2.2.2.2.1 y • U1w cd A ((coins cd A).2.2.2.2.2.2.2 j) y =
      eqB (coins cd A).2.2.2.2.2.1 y * lift3 (Raw.bl0 (Raw.leaf1 cd (A.s12[101]! + 768 * u) (Sel.rowNum y)))
        (Raw.bl1 (Raw.leaf1 cd (A.s12[101]! + 768 * u) (Sel.rowNum y)))
        (Raw.bl2 (Raw.leaf1 cd (A.s12[101]! + 768 * u) (Sel.rowNum y))) := by
    intro y
    unfold U1w
    rw [hx', hi, smul_eq_mul]
  rw [sum_congr rfl fun y _ => e y]
  refine Eq.symm ((Wend.sum_eqB_eqW (coins cd A).2.2.2.2.2.1 (fun k => lift3 (Raw.bl0 (Raw.leaf1 cd (A.s12[101]! + 768 * u) k))
    (Raw.bl1 (Raw.leaf1 cd (A.s12[101]! + 768 * u) k)) (Raw.bl2 (Raw.leaf1 cd (A.s12[101]! + 768 * u) k)))).trans ?_)
  refine sum_congr rfl fun k _ => ?_
  congr 1

set_option maxHeartbeats 400000 in
/-- **The terminal weight check**: `ip(Wend1, Pf)` is the round-one claim. -/
theorem wend_eq {cd : Tarn.Call} {A : Arr} (H : Run cd A) :
    ip (foldAll shape.k (coins cd A).2.2.2.2.2.1
        (∑ s : Fin (1 + shape.m + shape.q0), (coins cd A).2.2.2.2.1.2.2 ^ (s : ℕ) •
          wvec (mdl cd A) (foldAll shape.k (coins cd A).2.2.1 (W0 (mdl cd A) (coins cd A).2.1))
            (dpt (coins cd A).1) (coins cd A).2.2.2.2.1.2.1 s))
      (fun _ => fun q : Fin shape.K1 => toF A.t1[146 + (q : ℕ)]!) = toF A.s9[100]! := by
  obtain ⟨tm, td, ld, tpt, tpub, tc0, tc1, tsl, tg, lg, ty, tz0, tz1, txs, tpoly, e100, l100⟩ := tf_vals H
  obtain ⟨m5, d5, -, pt5, e51, z5⟩ := cfacts H
  obtain ⟨-, -, -, lpt, -⟩ := piop_F H.hm H.h1 H.h2 H.h3 H.h4 H.h5 H.h6 H.ok1
    (O := oN fun i => ofWire (cd (Raw.zpos cd 11 + 24 * (i : ℕ)))) (fun j hj => by simp only [oN, dif_pos hj])
  -- the arrays after `finalStage` and `functionalStage`
  obtain ⟨r2, -, ht2⟩ := Raw.finalStage_spec H.h21
  have t2k : ∀ k, k ≠ 96 → k ≠ 97 → A.t2[k]! = A.tf[k]! := fun k a b => by
    rw [ht2, get_set_ne _ _ _ _ (Ne.symm b), get_set_ne _ _ _ _ (Ne.symm a)]
  have t2s : A.t2.size = 274 := by rw [ht2, Exec.size_set, Exec.size_set, H.tsz]
  obtain ⟨r, hr, ht3⟩ := functional_spec H.h22
  have t30 : A.t3[0]! = r[0]! := by rw [ht3]; exact get_set_eq _ _ _ (by omega)
  have t397 : A.t3[97]! = A.t2[97]! := by rw [ht3]; exact get_set_ne _ _ _ _ (by decide)
  -- names
  set θ := (coins cd A).2.1 with hθ
  set ρ0 := (coins cd A).2.2.1 with hρ0
  set ρ1 := (coins cd A).2.2.2.2.2.1 with hρ1
  set Pf : Fin shape.K1 → F := fun q => toF A.t1[146 + (q : ℕ)]! with hPf
  -- the functional value
  have P := FunProj.project_spec (s := Array.replicate 682 0) (t := A.t2) (cd := cd) (by simp)
    (by rw [t2k 1 (by decide) (by decide), tm]; exact Nat.lt_succ_iff.mp H.hm)
    (by rw [t2k 2 (by decide) (by decide), td]; exact ld)
    (fun b hb => by rw [t2k _ (by omega) (by omega), tpt b (by omega)]; exact lpt b (by omega))
    (pb := (stmt cd A).pub)
    (fun i hi => by
      rw [t2k _ (by omega) (by omega), (tpub i hi).1]; exact ⟨(tpub i hi).2, rfl⟩)
    (fun b hb => by
      rw [t2k _ (by omega) (by omega)]
      by_cases h5 : b < 5
      · rw [(tc0 b h5).1]; exact (tc0 b h5).2
      · rw [show 83 + b = 88 + (b - 5) by omega, (tc1 _ (by omega)).1]; exact (tc1 _ (by omega)).2)
    (by
      rw [t2k 93 (by decide) (by decide), tsl, t2k 2 (by decide) (by decide), td]
      exact ⟨lim_slotOf _, toF_slotOf (ld.wide (by norm_num))⟩)
    (fun q hq => by rw [t2k _ (by omega) (by omega), (tpoly q hq).1]; exact (tpoly q hq).2)
    hr
  have hr' : ∀ b ≤ 10, toF A.t2[3 + b]! = Sel.co θ.2.2.1 b := fun b hb => by
    rw [t2k (3 + b) (by omega) (by omega), tpt b (by omega), Sel.co, dif_pos (show b < shape.ℓ from (Nat.lt_succ_of_le hb : b < 11))]
    rfl
  have hc' : ∀ b < 10, toF A.t2[83 + b]! = Sel.co (Fin.append ρ0 ρ1) b := fun b hb => by
    rw [t2k (83 + b) (by omega) (by omega)]
    refine Eq.trans ?_ (co_append ρ0 ρ1 b hb).symm
    by_cases h5 : b < 5
    · rw [if_pos h5, (tc0 b h5).1]
      show _ = (if h : b < 5 then ρ0 ⟨b, h⟩ else 0)
      rw [dif_pos h5]; rfl
    · rw [if_neg h5, show 83 + b = 88 + (b - 5) by omega, (tc1 _ (by omega)).1]
      show _ = (if h : b - 5 < 5 then ρ1 ⟨b - 5, h⟩ else 0)
      rw [dif_pos (by omega)]; rfl
  have hT : (fun q => toF A.t2[146 + q]!) = S0.colT Pf := by
    funext q
    unfold S0.colT
    by_cases hq : q < 128
    · rw [dif_pos hq, t2k _ (by omega) (by omega), (tpoly q hq).1]
    · rw [dif_neg hq, getElem!_neg _ _ (by omega)]
      exact rep_zero.2
  have hδ : toF A.t2[2]! = θ.2.2.2 := by rw [t2k 2 (by decide) (by decide), td]; rfl
  have hm : A.t2[1]! = (stmt cd A).mode := by rw [t2k 1 (by decide) (by decide), tm, mode_eq H]
  have hP : toF r[0]! = ∑ i ∈ range 89, θ.2.2.2 ^ i *
          (Sel.kern (Sel.kOf i) (Sel.co θ.2.2.1) (Sel.co (Fin.append ρ0 ρ1)) false * S0.colT Pf (2 * Sel.colOf i) +
            Sel.kern (Sel.kOf i) (Sel.co θ.2.2.1) (Sel.co (Fin.append ρ0 ρ1)) true *
              S0.colT Pf (2 * Sel.colOf i + 1)) +
        FunF.claimsF (stmt cd A).mode (stmt cd A).pub θ.2.2.2 (ProjK.g10 (Sel.co (Fin.append ρ0 ρ1))) (S0.colT Pf) := by
    rw [P.2, hm, hδ, g10_congr _ _ hc', hT]
    refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => ?_) rfl
    have hc2 : 2 * Sel.colOf i + 1 < 128 := by have := S0.colOf_lt i (mem_range.1 hi); omega
    rw [kern_congr_r _ _ _ _ hr', kern_congr_r _ _ _ _ hr', ProjK.kern_congr _ _ _ _ hc',
      ProjK.kern_congr _ _ _ _ hc', ← congrFun hT, ← congrFun hT]
  -- the rest
  have hx : ∀ k < 14, A.tf[112 + k]! < StageB.p := fun k hk => by
    rw [txs k hk]; exact Nat.lt_of_lt_of_le (pt_lt 0 _ cd) (by decide)
  have R := RestF.rest_F H.tsz H.h21 (fun q hq => by rw [(tpoly q hq).1]; exact (tpoly q hq).2)
    (by rw [tg]; exact lg) (fun k hk => by rw [(tz0 k hk).1]; exact (tz0 k hk).2) hx
    (fun b hb => by rw [(tc1 b hb).1]; exact (tc1 b hb).2)
  have heP : ∀ z, Wend.eP ρ1 z = RestF.eP (fun b => toF A.tf[88 + b]!) z := fun z =>
    prod_congr rfl fun t ht => by
      show 1 + Sel.co ρ1 t * _ = 1 + toF A.tf[88 + t]! * _
      rw [(tc1 t (mem_range.1 ht)).1, Sel.co, dif_pos (show t < shape.k from mem_range.1 ht)]
      rfl
  have hev : ∀ y, evalC Pf y = RestF.fP (fun q => toF A.tf[146 + q]!) y := fun y => by
    rw [evalC_eq, RestF.fP]
    exact sum_congr rfl fun q hq => by rw [(tpoly q (mem_range.1 hq)).1]
  have hz0 : ∀ t : Fin shape.m, dpt (coins cd A).1 t = toF A.tf[104 + (t : ℕ)]! := fun t => by
    rw [(tz0 t t.2).1, ← (z5 t t.2).1]; rfl
  have hD0 : ∀ q : Fin shape.q0, (mdl cd A).D0 ((coins cd A).2.2.2.2.1.2.1 q) = (A.tf[112 + (q : ℕ)]! : F) := fun q => by
    rw [txs q q.2]
    show ((Tarn.wshr 193 (Raw.ptHash 0 ((coins cd A).2.2.2.2.1.2.1 q) cd) % 2 ^ StageB.Params.domainBits : ℕ) : F) = _
    rw [embed_pt]
    show ((Tarn.wshr 193 (Raw.ptHash 0 (Raw.qdraw (Raw.powHash A.s4 0 cd) 0 cd q % shape.n0) cd) : ℕ) : F) = _
    rw [n0_eq, Nat.mod_eq_of_lt (Raw.qdraw_lt (by decide) q)]
  have hγ : (coins cd A).2.2.2.2.1.2.2 = toF A.tf[98]! := by rw [tg]; rfl
  have s1 : ∑ t : Fin shape.m, (coins cd A).2.2.2.2.1.2.2 ^ (1 + (t : ℕ)) *
        (Wend.eP ρ1 (dpt (coins cd A).1 t) * evalC Pf (dpt (coins cd A).1 t ^ 32)) =
      ∑ k ∈ range 4, toF A.tf[98]! ^ (1 + k) * RestF.eP (fun b => toF A.tf[88 + b]!) (toF A.tf[104 + k]!) *
        RestF.fP (fun q => toF A.tf[146 + q]!) (toF A.tf[104 + k]! ^ 32) := by
    refine Eq.trans (Fintype.sum_congr _ (fun t : Fin shape.m => toF A.tf[98]! ^ (1 + (t : ℕ)) *
      RestF.eP (fun b => toF A.tf[88 + b]!) (toF A.tf[104 + (t : ℕ)]!) *
        RestF.fP (fun q => toF A.tf[146 + q]!) (toF A.tf[104 + (t : ℕ)]! ^ 32)) fun t => ?_)
      (Fin.sum_univ_eq_sum_range (fun k => toF A.tf[98]! ^ (1 + k) *
        RestF.eP (fun b => toF A.tf[88 + b]!) (toF A.tf[104 + k]!) *
          RestF.fP (fun q => toF A.tf[146 + q]!) (toF A.tf[104 + k]! ^ 32)) shape.m)
    rw [heP, hev, hz0, hγ]; ring
  have s2 : ∑ q : Fin shape.q0, (coins cd A).2.2.2.2.1.2.2 ^ (1 + shape.m + (q : ℕ)) *
        (Wend.eP ρ1 ((mdl cd A).D0 ((coins cd A).2.2.2.2.1.2.1 q)) *
          evalC Pf ((mdl cd A).D0 ((coins cd A).2.2.2.2.1.2.1 q) ^ 32)) =
      ∑ k ∈ range 14, toF A.tf[98]! ^ (5 + k) * RestF.eP (fun b => toF A.tf[88 + b]!) (A.tf[112 + k]! : F) *
        RestF.fP (fun q => toF A.tf[146 + q]!) ((A.tf[112 + k]! : F) ^ 32) := by
    refine Eq.trans (Fintype.sum_congr _ (fun k : Fin shape.q0 => toF A.tf[98]! ^ (5 + (k : ℕ)) *
      RestF.eP (fun b => toF A.tf[88 + b]!) (A.tf[112 + (k : ℕ)]! : F) *
        RestF.fP (fun q => toF A.tf[146 + q]!) ((A.tf[112 + (k : ℕ)]! : F) ^ 32)) fun q => ?_)
      (Fin.sum_univ_eq_sum_range (fun k => toF A.tf[98]! ^ (5 + k) *
        RestF.eP (fun b => toF A.tf[88 + b]!) (A.tf[112 + k]! : F) *
          RestF.fP (fun q => toF A.tf[146 + q]!) ((A.tf[112 + k]! : F) ^ 32)) shape.q0)
    rw [heP, hev, hD0, hγ, show 1 + shape.m + (q : ℕ) = 5 + q from rfl]; ring
  -- the entry's last check
  have hfin : toF A.s9[100]! - toF A.t2[97]! = toF r[0]! := by
    have f := congrArg toF H.fin
    have rs := rep_sub ⟨l100, rfl⟩ ⟨R.1, rfl⟩ (by norm_num) (by norm_num)
    rw [e100, t397, t30] at f
    rw [show StageB.scale = StageB.times1 from rfl, toF_times1 (rs.wide (by norm_num)) (by norm_num),
      toF_times1 ((P.1.wide (by norm_num))) (by norm_num), rs.2, Nat.cast_one, mul_one, mul_one] at f
    exact f
  have hs0 := S0.s0_F (stmt cd A) θ ρ0 ρ1 Pf
  rw [Wend.ip_wend (mdl cd A) (fun b x => Sel.fl_val b x), add_assoc]
  refine (congrArg₂ (· + ·) (hs0.trans hP.symm) ((congrArg₂ (· + ·) s1 s2).trans R.2.symm)).trans ?_
  linear_combination (-1 : F) * hfin

end

end Refine.Acc
