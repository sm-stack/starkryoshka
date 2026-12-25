import Refine.AirF
import Refine.Deg

/-!
# Every batched constraint has degree at most eight (Phase B7c, Leg B)

`AirF.airList st s o` is a list of 252 field elements. When the selectors
`s` and the openings `o` are functions of the zerocheck point `r` of degree
at most one in every variable (multilinear extensions), every entry has
degree at most eight in every variable of `r`, and so has the batch
`AirF.term` (`term_deg`). The bound counts the selector: the permutation
rounds are `x^7` of linear forms, the chain transitions and the folds stay
below seven before their selector.
-/

namespace Refine.AirF

open Finset Beep Refine.Deg

variable {ℓ : ℕ}

/-- Every entry of a list of fixed length has degree at most `d`. -/
def LDeg (L : (Fin ℓ → F) → List F) (d : ℕ) : Prop :=
  ∃ n, (∀ r, (L r).length = n) ∧ ∀ j < n, Deg ℓ (fun r => (L r).getD j 0) d

theorem LDeg.mono {L : (Fin ℓ → F) → List F} {d e : ℕ} (h : LDeg L d) (hde : d ≤ e) : LDeg L e := by
  obtain ⟨n, hn, hd⟩ := h
  exact ⟨n, hn, fun j hj => Deg.mono hde (hd j hj)⟩

theorem LDeg.append {L M : (Fin ℓ → F) → List F} {d : ℕ} (hL : LDeg L d) (hM : LDeg M d) :
    LDeg (fun r => L r ++ M r) d := by
  obtain ⟨n, hn, hl⟩ := hL
  obtain ⟨m, hm, hk⟩ := hM
  refine ⟨n + m, fun r => by simp [hn, hm], fun j hj => ?_⟩
  by_cases h : j < n
  · have e : ∀ r, (L r ++ M r).getD j 0 = (L r).getD j 0 := fun r =>
      List.getD_append _ _ _ _ (by rw [hn]; exact h)
    simp only [e]; exact hl j h
  · have e : ∀ r, (L r ++ M r).getD j 0 = (M r).getD (j - n) 0 := fun r => by
      rw [List.getD_append_right _ _ _ _ (by rw [hn]; omega), hn]
    simp only [e]; exact hk (j - n) (by omega)

theorem LDeg.range {n d : ℕ} {g : (Fin ℓ → F) → ℕ → F} (h : ∀ l < n, Deg ℓ (fun r => g r l) d) :
    LDeg (fun r => (List.range n).map (g r)) d := by
  refine ⟨n, fun r => by simp, fun j hj => ?_⟩
  have e : ∀ r, ((List.range n).map (g r)).getD j 0 = g r j := fun r => by
    rw [List.getD_eq_getElem _ _ (by simpa using hj)]; simp
  simp only [e]; exact h j hj

theorem LDeg.single {d : ℕ} {g : (Fin ℓ → F) → F} (h : Deg ℓ g d) : LDeg (fun r => [g r]) d :=
  ⟨1, fun _ => rfl, fun j hj => by
    obtain rfl : j = 0 := by omega
    simpa using h⟩

theorem LDeg.cons {d : ℕ} {g : (Fin ℓ → F) → F} {L : (Fin ℓ → F) → List F} (h : Deg ℓ g d)
    (hL : LDeg L d) : LDeg (fun r => g r :: L r) d := by
  have := (LDeg.single h).append hL
  simpa using this

theorem LDeg.mapMul {d e : ℕ} {c : (Fin ℓ → F) → F} {L : (Fin ℓ → F) → List F} (hc : Deg ℓ c e)
    (hL : LDeg L d) : LDeg (fun r => (L r).map (c r * ·)) (e + d) := by
  obtain ⟨n, hn, hl⟩ := hL
  refine ⟨n, fun r => by simp [hn], fun j hj => ?_⟩
  have e : ∀ r, ((L r).map (c r * ·)).getD j 0 = c r * (L r).getD j 0 := fun r => by
    rw [List.getD_eq_getElem _ _ (by simp [hn, hj]), List.getD_eq_getElem _ _ (by simp [hn, hj])]
    simp
  simp only [e]; exact Deg.mul hc (hl j hj)

theorem horner_deg {d : ℕ} (α : F) {L : (Fin ℓ → F) → List F} (h : LDeg L d) :
    Deg ℓ (fun r => horner α (L r)) d := by
  obtain ⟨n, hn, hl⟩ := h
  simp only [horner_eq_sum, hn]
  exact Deg.sum _ fun j hj => Deg.cmul _ (hl j (mem_range.1 hj))

/-! ### The building blocks -/

variable {O S : (Fin ℓ → F) → ℕ → F}

theorem mds_deg {d : ℕ} {x : (Fin ℓ → F) → ℕ → F} (hx : ∀ l, Deg ℓ (fun r => x r l) d) (j : ℕ) :
    Deg ℓ (fun r => mds (x r) j) d := by
  unfold mds
  have t := Deg.add (Deg.add (Deg.add (hx (4 * (j / 4))) (hx (4 * (j / 4) + 1))) (hx (4 * (j / 4) + 2)))
    (hx (4 * (j / 4) + 3))
  split_ifs
  · exact Deg.add (Deg.add t (hx _)) (Deg.cmul 2 (hx _))
  · exact Deg.add (Deg.add t (hx _)) (Deg.cmul 2 (hx _))
  · exact Deg.add (Deg.add t (hx _)) (Deg.cmul 2 (hx _))
  · exact Deg.add (Deg.add t (hx _)) (Deg.cmul 2 (hx _))

theorem ext_deg {d : ℕ} {x : (Fin ℓ → F) → ℕ → F} (hx : ∀ l, Deg ℓ (fun r => x r l) d) (i : ℕ) :
    Deg ℓ (fun r => ext (x r) i) d := by
  unfold ext
  exact Deg.add (mds_deg hx i) (Deg.add (Deg.add (Deg.add (mds_deg hx _) (mds_deg hx _)) (mds_deg hx _))
    (mds_deg hx _))

theorem rnd_deg {x : (Fin ℓ → F) → ℕ → F} (hx : ∀ l, Deg ℓ (fun r => x r l) 1) (k i : ℕ) :
    Deg ℓ (fun r => rnd (x r) k i) 7 := by
  unfold rnd
  refine ext_deg (fun l => ?_) i
  have := Deg.pow (Deg.add (hx l) (Deg.const (key (k + l)) ℓ 1)) 7
  simpa using this

theorem pstate_deg (hO : ∀ i, Deg ℓ (fun r => O r i) 1) :
    ∀ j l, Deg ℓ (fun r => pstate (O r) j l) 1
  | 0, l => by simpa [pstate] using hO l
  | j + 1, l => by
    have hs : Deg ℓ (fun r => O r (16 + j) + ∑ l ∈ Ico 1 16, pstate (O r) j l) 1 :=
      Deg.add (hO _) (Deg.sum _ fun l _ => pstate_deg hO j l)
    simp only [pstate]
    by_cases h : l = 0
    · simp only [h, if_true]
      exact Deg.add hs (by simpa [mul_comm] using Deg.cmul (diag 0) (hO (16 + j)))
    · simp only [h, if_false]
      exact Deg.add hs (by simpa [mul_comm] using Deg.cmul (diag l) (pstate_deg hO j l))

theorem lin (hO : ∀ i, Deg ℓ (fun r => O r i) 1) {d : ℕ} (hd : 1 ≤ d) (i : ℕ) :
    Deg ℓ (fun r => O r i) d := Deg.mono hd (hO i)

theorem g0_deg (hO : ∀ i, Deg ℓ (fun r => O r i) 1) : LDeg (fun r => g0 (O r)) 7 := by
  unfold g0
  have hl := @lin ℓ O hO
  refine LDeg.append (LDeg.append (LDeg.append (LDeg.append ?_ ?_) ?_) ?_) ?_ <;>
    refine LDeg.range fun l _ => ?_
  · exact Deg.sub (hl (by omega) _) (rnd_deg (ext_deg hO) _ _)
  · exact Deg.sub (hl (by omega) _) (rnd_deg (fun l => hO _) _ _)
  · exact Deg.sub (hl (by omega) _) (rnd_deg (fun l => hO _) _ _)
  · exact Deg.sub (hl (by omega) _) (rnd_deg (fun l => hO _) _ _)
  · exact Deg.sub (hl (by omega) _) (hl (by omega) _)

theorem g1_deg (hO : ∀ i, Deg ℓ (fun r => O r i) 1) : LDeg (fun r => g1 (O r)) 7 := by
  unfold g1
  have hl := @lin ℓ O hO
  refine LDeg.append (LDeg.append (LDeg.append ?_ ?_) ?_) ?_ <;> refine LDeg.range fun l _ => ?_
  · have := Deg.pow (Deg.add (pstate_deg hO l 0) (Deg.const (key (64 + l)) ℓ 1)) 7
    exact Deg.sub (hl (by omega) _) (by simpa using this)
  · exact Deg.sub (hl (by omega) _) (rnd_deg (pstate_deg hO 22) _ _)
  · exact Deg.sub (hl (by omega) _) (rnd_deg (fun l => hO _) _ _)
  · exact Deg.sub (hl (by omega) _) (hl (by omega) _)

theorem g2_deg (hO : ∀ i, Deg ℓ (fun r => O r i) 1) : LDeg (fun r => g2 (O r)) 7 := by
  unfold g2
  have hl := @lin ℓ O hO
  refine LDeg.append ?_ ?_ <;> refine LDeg.range fun l _ => ?_
  · exact Deg.sub (hl (by omega) _) (rnd_deg (fun l => hO _) _ _)
  · exact Deg.sub (hl (by omega) _) (rnd_deg (fun l => hO _) _ _)

theorem g3_deg (hO : ∀ i, Deg ℓ (fun r => O r i) 1) : LDeg (fun r => g3 (O r)) 1 :=
  LDeg.range fun l _ => Deg.sub (hO _) (hO _)

/-- Products of openings: degrees add. -/
theorem mul2 (hO : ∀ i, Deg ℓ (fun r => O r i) 1) (i j : ℕ) : Deg ℓ (fun r => O r i * O r j) 2 :=
  Deg.mul (hO i) (hO j)

theorem fe_deg (hO : ∀ i, Deg ℓ (fun r => O r i) 1) : Deg ℓ (fun r => fe (O r)) 1 := by
  unfold fe
  exact Deg.sub (Deg.const 1 ℓ 1) (Deg.add (hO _) (hO _))

theorem child_deg (hO : ∀ i, Deg ℓ (fun r => O r i) 1) (l : ℕ) : Deg ℓ (fun r => child (O r) l) 3 := by
  unfold child
  have hl := @lin ℓ O hO
  have h3 : Deg ℓ (fun r => O r (76 + l) + ((l / 3 : ℕ) : F) * node) 1 :=
    Deg.add (hO _) (Deg.const _ ℓ 1)
  refine Deg.add (Deg.add (Deg.add (hl (by omega) _) ?_) ?_) ?_
  · exact Deg.mono (by omega) (Deg.mul (hO 59) (Deg.sub (hO _) (hO _)))
  · exact Deg.mono (by omega) (Deg.mul (hO 60) (Deg.sub (hO _) (hO _)))
  · exact Deg.mul (Deg.mul (hO 59) (hO 60)) (Deg.sub (Deg.add (hO _) h3) (Deg.add (hO _) (hO _)))

theorem g4_deg (hO : ∀ i, Deg ℓ (fun r => O r i) 1) : LDeg (fun r => g4 (O r)) 4 := by
  unfold g4
  have hl := @lin ℓ O hO
  have hfe := fe_deg hO
  refine LDeg.append (LDeg.append ?_ ?_) ?_
  · refine LDeg.cons ?_ (LDeg.cons ?_ (LDeg.cons ?_ (LDeg.cons ?_ (LDeg.cons ?_ (LDeg.cons ?_
      (LDeg.cons ?_ (LDeg.single ?_)))))))
    · exact Deg.mono (by omega) (Deg.sub (mul2 hO _ _) (hl (by omega) _))
    · exact Deg.mono (by omega) (Deg.sub (mul2 hO _ _) (hl (by omega) _))
    · exact Deg.mono (by omega) (Deg.sub (mul2 hO _ _) (hl (by omega) _))
    · exact Deg.mono (by omega) (Deg.sub (mul2 hO _ _) (hl (by omega) _))
    · exact Deg.mono (by omega) (mul2 hO _ _)
    · exact Deg.mono (by omega) (Deg.mul (Deg.sub (Deg.const 1 ℓ 1) (hO _)) (hO _))
    · exact Deg.mono (by omega) (Deg.mul hfe (hO _))
    · exact Deg.mono (by omega) (Deg.mul hfe (hO _))
  · exact LDeg.range fun l _ => Deg.mono (by omega) (Deg.mul (hO _) (Deg.sub (hO _) (hO _)))
  · exact LDeg.range fun l _ => Deg.mul (hO _) (Deg.sub (Deg.mono (by omega) (Deg.add (hO _) (hO _)))
      (child_deg hO l))

theorem g5_deg (st : St) (hO : ∀ i, Deg ℓ (fun r => O r i) 1) (k : ℕ) : LDeg (fun r => g5 st (O r) k) 2 :=
  LDeg.range fun l _ => Deg.mul (fe_deg hO) (Deg.sub (Deg.add (hO _) (hO _)) (Deg.const _ ℓ 1))

theorem cmulR {D : ℕ} (a : F) {G : (Fin ℓ → F) → F} (h : Deg ℓ G D) : Deg ℓ (fun r => G r * a) D := by
  simpa [mul_comm] using Deg.cmul a h

theorem g7_deg (st : St) (hO : ∀ i, Deg ℓ (fun r => O r i) 1) (hS : ∀ k, Deg ℓ (fun r => S r k) 1) :
    LDeg (fun r => g7 st (S r) (O r)) 8 := by
  unfold g7
  dsimp only
  have hfe := fe_deg hO
  have hc : ∀ (a : F) (d : ℕ), Deg ℓ (fun _ : Fin ℓ → F => a) d := fun a d => Deg.const a ℓ d
  have hsfe : Deg ℓ (fun r => S r 7 * fe (O r)) 2 := Deg.mul (hS 7) hfe
  have hpw2 : Deg ℓ (fun r => O r 52 * O r 52) 2 := mul2 hO _ _
  have hstep : Deg ℓ (fun r => O r 51 * (1 + O r 59 * (O r 52 - 1)) * (1 + O r 60 * (O r 52 * O r 52 - 1))) 6 :=
    Deg.mul (Deg.mul (hO 51) (Deg.add (hc 1 2) (Deg.mul (hO 59) (Deg.sub (hO 52) (hc 1 1)))))
      (Deg.add (hc 1 3) (Deg.mul (hO 60) (Deg.sub hpw2 (hc 1 2))))
  have hsf : Deg ℓ (fun r => S r 4 * fe (O r)) 2 := Deg.mul (hS 4) hfe
  have e1 : Deg ℓ (fun r => S r 4 * ((O r 85 + O r 53) - (O r 49 + 2 * fe (O r))) - S r 7 * fe (O r)) 2 :=
    Deg.sub (Deg.mul (hS 4) (Deg.sub (Deg.add (hO 85) (hO 53)) (Deg.add (hO 49) (Deg.cmul 2 hfe)))) hsfe
  have e2 : Deg ℓ (fun r => S r 4 * ((O r 86 + O r 58) - (O r 50 + ((11 + st.mode : ℕ) : F) * fe (O r)))) 2 :=
    Deg.mul (hS 4) (Deg.sub (Deg.add (hO 86) (hO 58)) (Deg.add (hO 50) (Deg.cmul _ hfe)))
  have e3 : Deg ℓ (fun r => S r 4 * O r 58 * (O r 48 - (4 * O r 84 + O r 59 + 2 * O r 60))) 3 :=
    Deg.mul (Deg.mul (hS 4) (hO 58)) (Deg.sub (hO 48)
      (Deg.add (Deg.add (Deg.cmul 4 (hO 84)) (hO 59)) (Deg.cmul 2 (hO 60))))
  have e4 : Deg ℓ (fun r => S r 4 * O r 53 * (O r 84 - O r 48)) 3 :=
    Deg.mul (Deg.mul (hS 4) (hO 53)) (Deg.sub (hO 84) (hO 48))
  have e5 : Deg ℓ (fun r => S r 4 * (O r 87 - (O r 53 * O r 51 + O r 58 *
      (O r 51 * (1 + O r 59 * (O r 52 - 1)) * (1 + O r 60 * (O r 52 * O r 52 - 1))) + 7 * fe (O r)))) 8 :=
    Deg.mul (hS 4) (Deg.sub (Deg.mono (D' := 7) (by omega) (hO 87))
      (Deg.add (Deg.add (Deg.mono (D' := 7) (by omega) (mul2 hO 53 51)) (Deg.mul (hO 58) hstep))
        (Deg.mono (D' := 7) (by omega) (Deg.cmul 7 hfe))))
  have e6a : Deg ℓ (fun r => O r 53 * O r 52 + O r 58 * (O r 52 * O r 52 * (O r 52 * O r 52)) +
      fe (O r) * key (170 + 6 * st.mode)) 5 :=
    Deg.add (Deg.add (Deg.mono (D' := 5) (by omega) (mul2 hO 53 52)) (Deg.mul (hO 58) (Deg.mul hpw2 hpw2)))
      (Deg.mono (D' := 5) (by omega) (cmulR _ hfe))
  have e6 : Deg ℓ (fun r => S r 4 * (O r 88 - (O r 53 * O r 52 + O r 58 * (O r 52 * O r 52 * (O r 52 * O r 52)) +
      fe (O r) * key (170 + 6 * st.mode))) - S r 7 * fe (O r) * key (171 + 6 * st.mode)) 6 :=
    Deg.sub (Deg.mul (hS 4) (Deg.sub (Deg.mono (D' := 5) (by omega) (hO 88)) e6a))
      (Deg.mono (D' := 6) (by omega) (cmulR _ hsfe))
  have e7 : Deg ℓ (fun r => S r 4 * fe (O r) * (O r 76 - ((0x4c45414600000001 : ℕ) : F))) 3 :=
    Deg.mul hsf (Deg.sub (hO 76) (hc _ 1))
  have e8 : ∀ i, Deg ℓ (fun r => S r 4 * fe (O r) * O r i) 3 := fun i => Deg.mul hsf (hO i)
  refine LDeg.cons (Deg.mono (by omega) e1) (LDeg.cons (Deg.mono (by omega) e2) (LDeg.cons
    (Deg.mono (by omega) e3) (LDeg.cons (Deg.mono (by omega) e4) (LDeg.cons e5 (LDeg.cons
    (Deg.mono (by omega) e6) (LDeg.cons (Deg.mono (by omega) e7) (LDeg.cons (Deg.mono (by omega) (e8 _))
    (LDeg.cons (Deg.mono (by omega) (e8 _)) (LDeg.single (Deg.mono (by omega) (e8 _)))))))))))

theorem foldLvl_deg {d : ℕ} {L : (Fin ℓ → F) → ℕ → F} {t : (Fin ℓ → F) → F} (hL : ∀ j, Deg ℓ (fun r => L r j) d)
    (ht : Deg ℓ t 1) (half : ℕ) (left step : F) (j : ℕ) :
    Deg ℓ (fun r => foldLvl (L r) half left (t r) step j) (d + 1) := by
  unfold foldLvl
  split
  · refine Deg.add (Deg.mono (by omega) (Deg.cmul _ (Deg.add (hL _) (hL _)))) ?_
    have := Deg.mul (Deg.mul ht (Deg.const (step ^ j) ℓ 0)) (Deg.sub (hL j) (hL (j + half)))
    simpa [Nat.add_comm] using this
  · exact Deg.mono (by omega) (hL j)

theorem foldF_deg (st : St) (hO : ∀ i, Deg ℓ (fun r => O r i) 1) {L : (Fin ℓ → F) → ℕ → F}
    (hL : ∀ j, Deg ℓ (fun r => L r j) 1) (c0 size : ℕ) (step0 : F) :
    ∀ i j, Deg ℓ (fun r => foldF st (O r) c0 size step0 i (L r) j) (i + 1)
  | 0, j => by simpa [foldF] using hL j
  | i + 1, j => by
    simp only [foldF]
    exact foldLvl_deg (foldF_deg st hO hL c0 size step0 i) (Deg.cmul _ (hO _)) _ _ _ _

theorem triple_deg {d : ℕ} {a b c : (Fin ℓ → F) → F} (ha : Deg ℓ a d) (hb : Deg ℓ b d) (hc : Deg ℓ c d) :
    Deg ℓ (fun r => triple (a r) (b r) (c r)) d := by
  unfold triple
  exact Deg.add (Deg.add ha (Deg.cmul _ hb)) (Deg.cmul _ hc)

theorem g8_deg (hO : ∀ i, Deg ℓ (fun r => O r i) 1) : LDeg (fun r => g8 (O r)) 2 := by
  unfold g8
  refine LDeg.append (LDeg.range fun l _ => Deg.sub (lin hO (by omega) _) (mul2 hO _ _)) (LDeg.single ?_)
  exact Deg.sub (mul2 hO _ _) (Deg.const 1 ℓ 2)

theorem e8_deg (st : St) (hO : ∀ i, Deg ℓ (fun r => O r i) 1) (hS : ∀ k, Deg ℓ (fun r => S r k) 1) :
    Deg ℓ (fun r => e8 st (S r) (O r)) 7 := by
  unfold e8 f0 f1
  have hv := triple_deg (hO 53) (hO 54) (hO 55)
  have h0 := foldF_deg st hO hO 0 16 ((0xfffffffefffc0001 : ℕ) : F) 5 0
  have h1 := foldF_deg st hO (L := fun r i => triple (O r (3 * i)) (O r (3 * i + 1)) (O r (3 * i + 2)))
    (fun j => triple_deg (hO _) (hO _) (hO _)) 5 8 ((0x1000000000 : ℕ) : F) 5 0
  dsimp only
  exact Deg.add (Deg.mul (hS 8) (Deg.sub (Deg.mono (D' := 6) (by omega) hv) (cmulR _ h0)))
    (Deg.mul (hS 9) (Deg.sub (Deg.mono (D' := 6) (by omega) hv) (cmulR _ h1)))

theorem top_deg (hO : ∀ i, Deg ℓ (fun r => O r i) 1) : Deg ℓ (fun r => top (O r)) 1 := by
  unfold top
  exact Deg.sum _ fun i _ => by simpa [mul_comm] using Deg.cmul (((2 ^ (2 * i - 32) : ℕ) : F)) (hO (15 + i))

theorem g9_deg (hO : ∀ i, Deg ℓ (fun r => O r i) 1) : LDeg (fun r => g9 (O r)) 4 := by
  unfold g9
  have hl := @lin ℓ O hO
  refine LDeg.append (LDeg.append ?_ ?_) (LDeg.cons ?_ (LDeg.single ?_))
  · refine LDeg.range fun m _ => Deg.sub (hl (by omega) _) ?_
    split
    · simpa using Deg.pow (mul2 hO m m) 2
    · exact Deg.mono (by omega) (mul2 hO m m)
  · refine LDeg.range fun i _ => ?_
    have he : Deg ℓ (fun r => O r (15 + i) * O r (15 + i) - 3 * O r (15 + i)) 2 :=
      Deg.sub (mul2 hO _ _) (Deg.mono (by omega) (Deg.cmul 3 (hO _)))
    exact Deg.mul he (Deg.add he (Deg.const 2 ℓ 2))
  · exact Deg.mono (by omega) (Deg.sub (Deg.mul (hO 47) (Deg.sub (top_deg hO) (Deg.const _ ℓ 1)))
      (Deg.const 1 ℓ 2))
  · exact Deg.mono (by omega) (Deg.sub (Deg.mono (by omega) (triple_deg (hO _) (hO _) (hO _)))
      (Deg.mul (triple_deg (hO _) (hO _) (hO _)) (triple_deg (hO _) (hO _) (hO _))))

theorem eqPow_deg (st : St) (hO : ∀ i, Deg ℓ (fun r => O r i) 1) (c0 o0 lo : ℕ) :
    ∀ n, Deg ℓ (fun r => eqPow st (O r) c0 o0 lo n) n
  | 0 => by simpa [eqPow] using Deg.const (1 : F) ℓ 0
  | n + 1 => by
    simp only [eqPow, prod_range_succ]
    have := Deg.mul (eqPow_deg st hO c0 o0 lo n) (Deg.add (Deg.const 1 ℓ 1)
      (Deg.cmul (st.coin (c0 + lo + n)) (Deg.sub (hO (o0 + lo + n)) (Deg.const 1 ℓ 1))))
    simpa [eqPow] using this

theorem e9_deg (st : St) (hm : st.mode ≤ 1) (hO : ∀ i, Deg ℓ (fun r => O r i) 1)
    (hS : ∀ k, Deg ℓ (fun r => S r k) 1) : LDeg (fun r => e9 st (S r) (O r)) 7 := by
  unfold e9
  have ha := triple_deg (hO 48) (hO 49) (hO 50)
  have hb := triple_deg (hO 51) (hO 52) (hO 53)
  have p := eqPow_deg st hO
  have hp6 : ∀ c0 o0 lo n, n ≤ 6 → Deg ℓ (fun r => eqPow st (O r) c0 o0 lo n) 6 :=
    fun c0 o0 lo n hn => Deg.mono hn (p c0 o0 lo n)
  refine LDeg.cons ?_ (LDeg.single ?_)
  · exact Deg.add (Deg.mul (hS 10) (Deg.sub (Deg.mono (D' := 6) (by omega) ha) (hp6 _ _ _ 6 le_rfl)))
      (Deg.mul (hS 11) (Deg.sub (Deg.mono (D' := 6) (by omega) ha) (hp6 _ _ _ 6 le_rfl)))
  · exact Deg.add (Deg.mul (hS 10) (Deg.sub (Deg.mono (D' := 6) (by omega) hb) (hp6 _ _ _ _ (by omega))))
      (Deg.mul (hS 11) (Deg.sub (Deg.mono (D' := 6) (by omega) hb) (hp6 _ _ _ _ (by omega))))

/-- **The batch has degree at most eight in every variable.** -/
theorem term_deg (st : St) (hm : st.mode ≤ 1) (α : F) (hO : ∀ i, Deg ℓ (fun r => O r i) 1)
    (hS : ∀ k, Deg ℓ (fun r => S r k) 1) : Deg ℓ (fun r => term st α (S r) (O r)) 8 := by
  unfold term airList
  refine horner_deg α ?_
  have hs2 : ∀ a b, Deg ℓ (fun r => S r a + S r b) 1 := fun a b => Deg.add (hS a) (hS b)
  refine LDeg.append (LDeg.append (LDeg.append (LDeg.append (LDeg.append (LDeg.append (LDeg.append
    (LDeg.append (LDeg.append (LDeg.append (LDeg.append ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact LDeg.mapMul (hS 0) (g0_deg hO)
  · exact LDeg.mapMul (hS 1) (g1_deg hO)
  · exact LDeg.mapMul (hS 2) (g2_deg hO)
  · exact (LDeg.mapMul (hS 3) (g3_deg hO)).mono (by omega)
  · exact (LDeg.mapMul (hs2 5 6) (g4_deg hO)).mono (by omega)
  · exact (LDeg.mapMul (hS 5) (g5_deg st hO 0)).mono (by omega)
  · exact (LDeg.mapMul (hS 6) (g5_deg st hO 1)).mono (by omega)
  · exact g7_deg st hO hS
  · exact (LDeg.mapMul (hs2 8 9) (g8_deg hO)).mono (by omega)
  · exact (LDeg.single (e8_deg st hO hS)).mono (by omega)
  · exact (LDeg.mapMul (hs2 10 11) (g9_deg hO)).mono (by omega)
  · exact (e9_deg st hm hO hS).mono (by omega)

end Refine.AirF
