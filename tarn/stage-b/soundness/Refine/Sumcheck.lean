import Refine.Transcript
import Refine.Seq

/-!
# Sumcheck refinement (Phase B7b)

`StageB.sumcheck s first (first + 5)` runs five folds of one BEEP round. Fold
`i` reads `c0`, `c2` and the four split answers `e_t` at
`pos0 + 144 i`, derives `c1 = claim - 2 c0 - c2`, draws its coin `r_i`, and
folds the claim and the four combined answers.

`sumcheck_spec`: on success, with `ρ i` the element of coin slot `first + i`,

* the coins are canonical registers;
* the final claim is `vSeq c0 c2 ρ v 5`, where `v` is the initial claim, so
  by `runOk_sumMsgs` the round polynomials with derived `c1` pass every check
  of `Beep.runOk` and the claim is `Beep.runV`;
* the answers are `ySeq b e ρ y 5` (`Beep.runY` by `runY_ySeq`), with `b`
  the row coins `beta (5 t + i)`;
* the cursor advances by `720` and no other slot changes except `ok`, `h`.

Limb bounds in and out: claim and answers below `2^78`, coins and row coins
registers. The canonicity flag `ok` is tracked only as `ok ∧ clean acc`.
-/

namespace Refine

open Tarn Tarn.Surface Refine.Exec StageB.Bounds

/-- One answer update of a fold. -/
def updY (s : Array ℕ) (t b e r r1 : ℕ) : Array ℕ :=
  s.set! (StageB.S.y t) (StageB.foldY s[StageB.S.y t]! s[StageB.S.beta b]! e r r1)

/-- One turn of the fold loop of `sumcheck`, after its challenge `x`. -/
def sumBody (cd : Call) (first i : ℕ) (st : Array ℕ × ℕ × ℕ × ℕ × ℕ) (x : ℕ × ℕ) :
    Array ℕ × ℕ × ℕ × ℕ × ℕ :=
  let s := st.1
  let claim := st.2.1
  let pos := st.2.2.1
  let acc := st.2.2.2.2
  let j := Tarn.wadd first (0 + i * 1)
  let a := StageB.wide (cd pos)
  let c := StageB.wide (cd (Tarn.wadd pos 24))
  let acc := Tarn.wor (Tarn.wor acc (StageB.carry a)) (StageB.carry c)
  let w := StageB.thin (StageB.sub claim (Tarn.wadd (Tarn.wmul 2 a) c))
  let b := unthin w
  let s := s.set! (StageB.S.coins j) x.2
  let claim := Tarn.wadd a (StageB.mul x.2 (Tarn.wadd b (StageB.mul x.2 c)))
  let r1 := StageB.less StageB.one x.2
  let e0 := StageB.wide (cd (Tarn.wadd pos 48))
  let e1 := StageB.wide (cd (Tarn.wadd pos 72))
  let e2 := StageB.wide (cd (Tarn.wadd pos 96))
  let e3 := StageB.wide (cd (Tarn.wadd pos 120))
  let acc := Tarn.wor (Tarn.wor (Tarn.wor (Tarn.wor acc (StageB.carry e0)) (StageB.carry e1))
    (StageB.carry e2)) (StageB.carry e3)
  let s := updY s 0 (0 + i * 1) e0 x.2 r1
  let s := updY s 1 (Tarn.wadd 5 (0 + i * 1)) e1 x.2 r1
  let s := updY s 2 (Tarn.wadd 10 (0 + i * 1)) e2 x.2 r1
  let s := updY s 3 (Tarn.wadd 15 (0 + i * 1)) e3 x.2 r1
  (s, claim, Tarn.wadd pos 144, x.1, acc)

theorem size_updY (s : Array ℕ) (t b e r r1 : ℕ) : (updY s t b e r r1).size = s.size :=
  Exec.size_set _ _ _

theorem get_updY_ne (s : Array ℕ) {t b e r r1 k : ℕ} (ht : t < 4) (hk : k ≠ 139 + t) :
    (updY s t b e r r1)[k]! = s[k]! :=
  get_set_ne _ _ _ _ (by unfold StageB.S.y; rw [wadd_small (by omega)]; omega)

theorem get_updY_eq (s : Array ℕ) {t b e r r1 : ℕ} (ht : t < 4) (hb : b < 20) (hs : s.size = 370) :
    (updY s t b e r r1)[139 + t]! = StageB.foldY s[139 + t]! s[119 + b]! e r r1 := by
  unfold updY StageB.S.y StageB.S.beta
  rw [wadd_small (by omega), wadd_small (by omega), get_set_eq _ _ _ (by omega)]

/-- The elements a round reads at `pos0`. -/
noncomputable def c0At (cd : Call) (pos0 i : ℕ) : F := ofWire (cd (pos0 + 144 * i))
noncomputable def c2At (cd : Call) (pos0 i : ℕ) : F := ofWire (cd (pos0 + 144 * i + 24))
noncomputable def eAt (cd : Call) (pos0 i : ℕ) (t : Fin 4) : F :=
  ofWire (cd (pos0 + 144 * i + 48 + 24 * (t : ℕ)))

/-- The loop invariant of `sumcheck` after `i` folds. -/
def SumInv (cd : Call) (s0 : Array ℕ) (first pos0 i : ℕ) (st : Array ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  st.1.size = 370 ∧ st.2.2.1 = pos0 + 144 * i ∧ Lim 0x4000000000000000000 st.2.1 ∧
    toF st.2.1 = vSeq (c0At cd pos0) (c2At cd pos0) (fun j => toF st.1[105 + first + j]!)
      (toF s0[100]!) i ∧
    (∀ t : Fin 4, Lim 0x4000000000000000000 st.1[139 + (t : ℕ)]! ∧
      toF st.1[139 + (t : ℕ)]! = ySeq (fun j t => toF s0[119 + 5 * (t : ℕ) + j]!) (eAt cd pos0)
        (fun j => toF st.1[105 + first + j]!) (fun t => toF s0[139 + (t : ℕ)]!) i t) ∧
    (∀ j < i, Lim 0xffffffff00000001 st.1[105 + first + j]!) ∧
    (∀ k, (k < 105 + first + i → k < 105 + first) → (k < 139 ∨ 143 ≤ k) → st.1[k]! = s0[k]!) ∧
    (0 < i → Lim 0x40000000000000000 st.2.1)

/-- Four answer updates: each reads only slots the others leave alone. -/
theorem chain4 (s : Array ℕ) (hs : s.size = 370) {b0 b1 b2 b3 e0 e1 e2 e3 r r1 : ℕ}
    (h0 : b0 < 20) (h1 : b1 < 20) (h2 : b2 < 20) (h3 : b3 < 20) :
    (updY (updY (updY (updY s 0 b0 e0 r r1) 1 b1 e1 r r1) 2 b2 e2 r r1) 3 b3 e3 r r1).size = 370 ∧
    (updY (updY (updY (updY s 0 b0 e0 r r1) 1 b1 e1 r r1) 2 b2 e2 r r1) 3 b3 e3 r r1)[139 + 0]! =
      StageB.foldY s[139 + 0]! s[119 + b0]! e0 r r1 ∧
    (updY (updY (updY (updY s 0 b0 e0 r r1) 1 b1 e1 r r1) 2 b2 e2 r r1) 3 b3 e3 r r1)[139 + 1]! =
      StageB.foldY s[139 + 1]! s[119 + b1]! e1 r r1 ∧
    (updY (updY (updY (updY s 0 b0 e0 r r1) 1 b1 e1 r r1) 2 b2 e2 r r1) 3 b3 e3 r r1)[139 + 2]! =
      StageB.foldY s[139 + 2]! s[119 + b2]! e2 r r1 ∧
    (updY (updY (updY (updY s 0 b0 e0 r r1) 1 b1 e1 r r1) 2 b2 e2 r r1) 3 b3 e3 r r1)[139 + 3]! =
      StageB.foldY s[139 + 3]! s[119 + b3]! e3 r r1 ∧
    ∀ k, (k < 139 ∨ 143 ≤ k) →
      (updY (updY (updY (updY s 0 b0 e0 r r1) 1 b1 e1 r r1) 2 b2 e2 r r1) 3 b3 e3 r r1)[k]! = s[k]! := by
  have z1 : (updY s 0 b0 e0 r r1).size = 370 := by rw [size_updY, hs]
  have z2 : (updY (updY s 0 b0 e0 r r1) 1 b1 e1 r r1).size = 370 := by rw [size_updY, z1]
  have z3 : (updY (updY (updY s 0 b0 e0 r r1) 1 b1 e1 r r1) 2 b2 e2 r r1).size = 370 := by
    rw [size_updY, z2]
  refine ⟨by rw [size_updY, z3], ?_, ?_, ?_, ?_, ?_⟩
  · rw [get_updY_ne _ (by omega) (by omega), get_updY_ne _ (by omega) (by omega),
      get_updY_ne _ (by omega) (by omega), get_updY_eq _ (by omega) h0 hs]
  · rw [get_updY_ne _ (by omega) (by omega), get_updY_ne _ (by omega) (by omega),
      get_updY_eq _ (by omega) h1 z1, get_updY_ne _ (by omega) (by omega),
      get_updY_ne _ (by omega) (by omega)]
  · rw [get_updY_ne _ (by omega) (by omega), get_updY_eq _ (by omega) h2 z2,
      get_updY_ne _ (by omega) (by omega), get_updY_ne _ (by omega) (by omega),
      get_updY_ne _ (by omega) (by omega), get_updY_ne _ (by omega) (by omega)]
  · rw [get_updY_eq _ (by omega) h3 z3]
    rw [get_updY_ne _ (by omega) (by omega), get_updY_ne _ (by omega) (by omega),
      get_updY_ne _ (by omega) (by omega), get_updY_ne _ (by omega) (by omega),
      get_updY_ne _ (by omega) (by omega), get_updY_ne _ (by omega) (by omega)]
  · intro k hk
    rw [get_updY_ne _ (by omega) (by omega), get_updY_ne _ (by omega) (by omega),
      get_updY_ne _ (by omega) (by omega), get_updY_ne _ (by omega) (by omega)]

/-- The label of the fold coins, `"beep/fold"` with its length byte. -/
abbrev foldLabel : ℕ := 44316385634369705831524

/-- **One fold keeps the invariant.** -/
theorem sum_step {cd : Call} {s0 : Array ℕ} {first pos0 i a : ℕ} {st : Array ℕ × ℕ × ℕ × ℕ × ℕ}
    {x : ℕ × ℕ} (hf : first ≤ 5) (hpos0 : pos0 < 2 ^ 64) (hi : i < 5)
    (hb : ∀ j < 20, Wide s0[119 + j]!) (hI : SumInv cd s0 first pos0 i st)
    (hx : StageB.challenge a foldLabel (Tarn.wadd first (0 + i * 1)) cd = .ok x) :
    SumInv cd s0 first pos0 (i + 1) (sumBody cd first i st x) := by
  obtain ⟨s, claim, pos, h, acc⟩ := st
  obtain ⟨h1, r⟩ := x
  obtain ⟨hsz, hpos, hcl, hclv, hy, hco, hfr, -⟩ := hI
  simp only at hsz hpos hcl hclv hy hco hfr
  subst hpos
  obtain ⟨hr, hrv, -⟩ := challenge_coin hx
  have hj : Tarn.wadd first (0 + i * 1) = first + i := by rw [wadd_small (by omega)]; omega
  -- The words of the fold.
  have q24 : Tarn.wadd (pos0 + 144 * i) 24 = pos0 + 144 * i + 24 := wadd_small (by omega)
  have q48 : Tarn.wadd (pos0 + 144 * i) 48 = pos0 + 144 * i + 48 + 24 * 0 := wadd_small (by omega)
  have q72 : Tarn.wadd (pos0 + 144 * i) 72 = pos0 + 144 * i + 48 + 24 * 1 := wadd_small (by omega)
  have q96 : Tarn.wadd (pos0 + 144 * i) 96 = pos0 + 144 * i + 48 + 24 * 2 := wadd_small (by omega)
  have q120 : Tarn.wadd (pos0 + 144 * i) 120 = pos0 + 144 * i + 48 + 24 * 3 := wadd_small (by omega)
  have q144 : Tarn.wadd (pos0 + 144 * i) 144 = pos0 + 144 * (i + 1) := by
    rw [wadd_small (by omega)]; ring
  obtain ⟨la, ta⟩ := lim_wide (word_lt cd (pos0 + 144 * i))
  obtain ⟨lc, tc⟩ := lim_wide (word_lt cd (pos0 + 144 * i + 24))
  obtain ⟨l2a, t2a⟩ := lim_wmul (k := 2) la (by norm_num) (by norm_num)
  obtain ⟨lac, tac⟩ := lim_wadd l2a lc (by norm_num)
  obtain ⟨lX, tX⟩ := lim_sub (hcl.mono (by norm_num)) (lac.mono (by norm_num))
  obtain ⟨lB, tB⟩ := lim_unthin_thin (StageB.sub claim (Tarn.wadd (Tarn.wmul 2
    (StageB.wide (cd (pos0 + 144 * i)))) (StageB.wide (cd (pos0 + 144 * i + 24)))))
  have wr : Wide r := hr.wide (by norm_num)
  obtain ⟨lrc, trc⟩ := lim_mul wr (lc.wide (by norm_num))
  obtain ⟨lBrc, tBrc⟩ := lim_wadd lB lrc (by norm_num)
  obtain ⟨lm, tm⟩ := lim_mul wr (lBrc.wide (by norm_num))
  obtain ⟨lcl, tcl⟩ := lim_wadd la lm (by norm_num)
  obtain ⟨lr1, tr1⟩ := lim_less_one hr
  -- The arrays.
  set s1 := s.set! (105 + first + i) r with hs1
  have hs1sz : s1.size = 370 := by rw [hs1, Exec.size_set, hsz]
  have g1 : ∀ k, k ≠ 105 + first + i → s1[k]! = s[k]! := fun k hk => get_set_ne _ _ _ _ hk.symm
  have g1r : s1[105 + first + i]! = r := get_set_eq _ _ _ (by omega)
  have hb0 : 0 + i * 1 < 20 := by omega
  have hb1 : Tarn.wadd 5 (0 + i * 1) = 5 + i := by rw [wadd_small (by omega)]; omega
  have hb2 : Tarn.wadd 10 (0 + i * 1) = 10 + i := by rw [wadd_small (by omega)]; omega
  have hb3 : Tarn.wadd 15 (0 + i * 1) = 15 + i := by rw [wadd_small (by omega)]; omega
  obtain ⟨z5, y0, y1, y2, y3, fr5⟩ := chain4 s1 hs1sz (b0 := 0 + i * 1) (b1 := 5 + i)
    (b2 := 10 + i) (b3 := 15 + i) (e0 := StageB.wide (cd (pos0 + 144 * i + 48 + 24 * 0)))
    (e1 := StageB.wide (cd (pos0 + 144 * i + 48 + 24 * 1)))
    (e2 := StageB.wide (cd (pos0 + 144 * i + 48 + 24 * 2)))
    (e3 := StageB.wide (cd (pos0 + 144 * i + 48 + 24 * 3)))
    (r := r) (r1 := StageB.less StageB.one r) hb0 (by omega) (by omega) (by omega)
  set S5 := (updY (updY (updY (updY s1 0 (0 + i * 1) (StageB.wide (cd (pos0 + 144 * i + 48 + 24 * 0))) r
        (StageB.less StageB.one r)) 1 (5 + i) (StageB.wide (cd (pos0 + 144 * i + 48 + 24 * 1))) r
        (StageB.less StageB.one r)) 2 (10 + i) (StageB.wide (cd (pos0 + 144 * i + 48 + 24 * 2))) r
        (StageB.less StageB.one r)) 3 (15 + i) (StageB.wide (cd (pos0 + 144 * i + 48 + 24 * 3))) r
        (StageB.less StageB.one r)) with hS5def
  have e1 : (sumBody cd first i (s, claim, pos0 + 144 * i, h, acc) (h1, r)).1 = S5 := by
    simp only [sumBody, hj, q48, q72, q96, q120, hb1, hb2, hb3, hs1, hS5def]
    unfold StageB.S.coins; rw [wadd_small (by omega), show 105 + (first + i) = 105 + first + i by omega]
  have e2 : (sumBody cd first i (s, claim, pos0 + 144 * i, h, acc) (h1, r)).2.1 =
      Tarn.wadd (StageB.wide (cd (pos0 + 144 * i))) (StageB.mul r (Tarn.wadd (unthin (StageB.thin
        (StageB.sub claim (Tarn.wadd (Tarn.wmul 2 (StageB.wide (cd (pos0 + 144 * i))))
          (StageB.wide (cd (pos0 + 144 * i + 24))))))) (StageB.mul r (StageB.wide (cd (pos0 + 144 * i + 24)))))) := by
    simp only [sumBody, q24]
  have e3 : (sumBody cd first i (s, claim, pos0 + 144 * i, h, acc) (h1, r)).2.2.1 = pos0 + 144 * (i + 1) := by
    simp only [sumBody, q144]
  unfold SumInv
  rw [e1, e2, e3]
  -- Slots of the new array.
  have hS5 : ∀ k, (k < 139 ∨ 143 ≤ k) → k ≠ 105 + first + i → S5[k]! = s[k]! :=
    fun k hk hne => by rw [fr5 k hk, g1 k hne]
  have hρ : ∀ j < i, toF S5[105 + first + j]! = toF s[105 + first + j]! :=
    fun j hj => by rw [hS5 _ (by omega) (by omega)]
  have hρi : S5[105 + first + i]! = r := by rw [fr5 _ (by omega), g1r]
  refine ⟨z5, rfl, lcl.mono (by norm_num), ?_, ?_, ?_, ?_, ?_⟩
  · -- The claim.
    simp only [vSeq]
    rw [vSeq_congr i hρ, ← hclv, hρi, tcl, tm, tBrc, tB, tX, trc, tac, t2a, ta, tc, hrv]
    simp only [c0At, c2At]; push_cast; ring
  · intro t
    have hyt := hy t
    have gen : ∀ bt : ℕ, bt = 5 * (t : ℕ) + i →
        S5[139 + (t : ℕ)]! = StageB.foldY s[139 + (t : ℕ)]! s0[119 + bt]!
          (StageB.wide (cd (pos0 + 144 * i + 48 + 24 * (t : ℕ)))) r (StageB.less StageB.one r) →
        Lim 0x4000000000000000000 S5[139 + (t : ℕ)]! ∧
          toF S5[139 + (t : ℕ)]! = ySeq (fun j t => toF s0[119 + 5 * (t : ℕ) + j]!) (eAt cd pos0)
            (fun j => toF S5[105 + first + j]!) (fun t => toF s0[139 + (t : ℕ)]!) (i + 1) t := by
      intro bt hbt heq
      obtain ⟨le, te⟩ := lim_wide (word_lt cd (pos0 + 144 * i + 48 + 24 * (t : ℕ)))
      obtain ⟨lf, tf⟩ := lim_foldY (hyt.1.mono (by norm_num)) (hb bt (by omega))
        (le.wide (by norm_num)) wr (lr1.wide (by norm_num))
      rw [heq]
      refine ⟨lf.mono (by norm_num), ?_⟩
      rw [tf, tr1, ySeq]; dsimp only; rw [ySeq_congr i hρ, ← hyt.2, hρi, te, hrv, hbt, ← Nat.add_assoc]
      simp only [eAt]
    rcases t with ⟨t, ht⟩
    simp only [Fin.val_mk] at gen ⊢
    obtain rfl | rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    · exact gen (0 + i * 1) (by omega) (by
        rw [y0, g1 _ (by omega), g1 _ (by omega), hfr (119 + (0 + i * 1)) (by omega) (by omega)])
    · exact gen (5 + i) (by omega) (by
        rw [y1, g1 _ (by omega), g1 _ (by omega), hfr (119 + (5 + i)) (by omega) (by omega)])
    · exact gen (10 + i) (by omega) (by
        rw [y2, g1 _ (by omega), g1 _ (by omega), hfr (119 + (10 + i)) (by omega) (by omega)])
    · exact gen (15 + i) (by omega) (by
        rw [y3, g1 _ (by omega), g1 _ (by omega), hfr (119 + (15 + i)) (by omega) (by omega)])
  · intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [hS5 _ (by omega) (by omega)]; exact hco j hj
    · rw [hρi]; exact hr
  · intro k hk1 hk2
    rw [hS5 _ hk2 (by omega)]
    exact hfr k (by omega) hk2
  · exact fun _ => lcl.mono (by norm_num)

/-- **Sumcheck refinement.** One round of five folds from coin slot `first`:
coins canonical, claim `vSeq` (hence `runOk`/`runV`, `runOk_sumMsgs`),
answers `ySeq` (hence `runY`, `runY_ySeq`), cursor `+720`, frame. -/
theorem sumcheck_spec {s s' : Array ℕ} {first : ℕ} {cd : Call} (hf : first = 0 ∨ first = 5)
    (hpos : s[101]! < 2 ^ 64) (hcl : Lim 0x4000000000000000000 s[100]!)
    (hy : ∀ t : Fin 4, Lim 0x4000000000000000000 s[139 + (t : ℕ)]!)
    (hb : ∀ j < 20, Wide s[119 + j]!)
    (e : StageB.sumcheck s first (first + 5) cd = .ok s') :
    let ρ := fun j => toF s'[105 + first + j]!
    s.size = 370 ∧ s'.size = 370 ∧ (∀ j < 5, Lim 0xffffffff00000001 s'[105 + first + j]!) ∧
      Lim 0x40000000000000000 s'[100]! ∧
      toF s'[100]! = vSeq (c0At cd s[101]!) (c2At cd s[101]!) ρ (toF s[100]!) 5 ∧
      (∀ t : Fin 4, Lim 0x4000000000000000000 s'[139 + (t : ℕ)]! ∧
        toF s'[139 + (t : ℕ)]! = ySeq (fun j t => toF s[119 + 5 * (t : ℕ) + j]!) (eAt cd s[101]!) ρ
          (fun t => toF s[139 + (t : ℕ)]!) 5 t) ∧
      s'[101]! = s[101]! + 720 ∧ (∃ acc, s'[98]! = Tarn.wand s[98]! (StageB.clean acc)) ∧
      ∀ k, (k < 98 ∨ 102 ≤ k) → (k < 105 + first ∨ 110 + first ≤ k) → (k < 139 ∨ 143 ≤ k) →
        s'[k]! = s[k]! := by
  have hn : Tarn.wand (Tarn.wsub (first + 5) first) 7 = 5 := by
    rcases hf with rfl | rfl <;> decide
  have hf5 : first ≤ 5 := by omega
  unfold StageB.sumcheck Pure.withCall StdDo.run at e
  delta StdDo.Action at e
  simp only [bind, pure, StdDo.run, Pure.runIf, seq_run, ret_run, throw, throwThe, forIn,
    forLoop_run, finish_run, bind_ok_step, keccakPacked_run, loadWord_eq, read_eq, hn] at e
  split at e
  · obtain ⟨_, he, _⟩ := bind_eq_ok.1 e
    delta StdDo.instMonadExceptOfListNatAction Core.fail at he
    cases he
  rename_i hsz
  have hsz' : s.size = 370 := by simpa [StageB.S.size] using hsz
  obtain ⟨v, hv, e⟩ := bind_eq_ok.1 e
  simp only [Std.Legacy.Range.size] at hv
  have hI : SumInv cd s first s[101]! 5 v := by
    refine loopExc_inv 5 _ (SumInv cd s first s[101]!) ?_ 5 _ le_rfl ?_ v hv
    · intro i st hi hI r hr
      subst hr
      simp only [show 5 - min (5 - i) 5 = i by omega]
      refine ⟨fun t ht => ?_, fun t ht => ?_⟩
      · obtain ⟨_, _, ht⟩ := bind_eq_ok.1 ht
        obtain ⟨_, _, ht⟩ := bind_eq_ok.1 ht
        cases ht
      · obtain ⟨_, _, ht⟩ := bind_eq_ok.1 ht
        obtain ⟨x, hx, ht⟩ := bind_eq_ok.1 ht
        simp only [Except.ok.injEq, ForInStep.yield.injEq] at ht
        subst ht
        exact sum_step hf5 hpos hi hb hI hx
    · refine ⟨hsz', by simp only [Nat.mul_zero, Nat.add_zero]; rfl, hcl, rfl, fun t => ⟨hy t, rfl⟩, fun j hj => absurd hj (by omega),
        fun k _ _ => rfl, fun h => absurd h (by omega)⟩
  obtain ⟨vs, claim, pos, h, acc⟩ := v
  obtain ⟨hvs, hp, -, hcv, hyv, hco, hfr, hc⟩ := hI
  replace hc := hc (by omega)
  simp only at hvs hp hc hcv hyv hco hfr
  simp only [Except.ok.injEq] at e
  subst e
  -- The four final writes: ok 98, h 99, claim 100, cursor 101.
  simp only [show StageB.S.ok = 98 from rfl, show StageB.S.h = 99 from rfl,
    show StageB.S.claim = 100 from rfl, show StageB.S.cursor = 101 from rfl]
  have gw : ∀ k, (k < 98 ∨ 102 ≤ k) →
      ((((vs.set! 98 (Tarn.wand vs[98]! (StageB.clean acc))).set! 99 h).set! 100 claim).set! 101 pos)[k]! =
        vs[k]! := by
    intro k hk
    rw [get_set_ne _ 101 _ k (by omega), get_set_ne _ 100 _ k (by omega),
      get_set_ne _ 99 _ k (by omega), get_set_ne _ 98 _ k (by omega)]
  have z1 : (vs.set! 98 (Tarn.wand vs[98]! (StageB.clean acc))).size = 370 := by
    rw [Exec.size_set, hvs]
  have z2 : ((vs.set! 98 (Tarn.wand vs[98]! (StageB.clean acc))).set! 99 h).size = 370 := by
    rw [Exec.size_set, z1]
  have z3 : (((vs.set! 98 (Tarn.wand vs[98]! (StageB.clean acc))).set! 99 h).set! 100 claim).size = 370 := by
    rw [Exec.size_set, z2]
  have hρ : (fun j => toF ((((vs.set! 98 (Tarn.wand vs[98]! (StageB.clean acc))).set! 99 h).set!
      100 claim).set! 101 pos)[105 + first + j]!) = fun j => toF vs[105 + first + j]! := by
    funext j; rw [gw _ (by omega)]
  have g100 : ((((vs.set! 98 (Tarn.wand vs[98]! (StageB.clean acc))).set! 99 h).set! 100 claim).set! 101 pos)[100]! =
      claim := by
    rw [get_set_ne _ 101 _ 100 (by omega), get_set_eq _ 100 _ (by rw [z2]; omega)]
  have g101 : ((((vs.set! 98 (Tarn.wand vs[98]! (StageB.clean acc))).set! 99 h).set! 100 claim).set! 101 pos)[101]! =
      pos := get_set_eq _ 101 _ (by rw [z3]; omega)
  have g98 : ((((vs.set! 98 (Tarn.wand vs[98]! (StageB.clean acc))).set! 99 h).set! 100 claim).set! 101 pos)[98]! =
      Tarn.wand vs[98]! (StageB.clean acc) := by
    rw [get_set_ne _ 101 _ 98 (by omega), get_set_ne _ 100 _ 98 (by omega), get_set_ne _ 99 _ 98 (by omega),
      get_set_eq _ 98 _ (by rw [hvs]; omega)]
  rw [hρ]
  refine ⟨hsz', by rw [Exec.size_set, z3], fun j hj => by rw [gw _ (by omega)]; exact hco j hj,
    by rw [g100]; exact hc, by rw [g100]; exact hcv,
    fun t => by rw [gw _ (by omega)]; exact hyv t, by rw [g101, hp], ⟨acc, ?_⟩, fun k hk h1 h2 => ?_⟩
  · rw [g98, hfr 98 (by omega) (by omega)]
  · rw [gw _ hk]; exact hfr k (by omega) h2

end Refine
