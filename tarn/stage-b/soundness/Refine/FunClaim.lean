import Refine.FunRow
import Refine.Pins

/-!
# The claim terms of the functional over `F` (Phase B7c, Leg C)

`claimTerms_spec`: `Functional.claimTerms` adds to `value` the pin terms from
`δ^89` and the Stage A terms of `FunF.claimsF`, at the row weights `gR s` of
the row tables and the final polynomial entries `colT s`.
-/

namespace Refine.FunClaim

open Tarn Tarn.Surface Refine.Exec StageB.Bounds Finset Refine.FunCol Refine.FunRow

attribute [local irreducible] StageB.times StageB.sub StageB.wsub StageB.times1 StageB.sum2 StageB.square
  StageB.triple StageB.mulU

theorem rep_mulU {A a : ℕ} {x : F} (ha : Rep A a x) (hA : 2 * A ≤ 0x100000000000000000000) :
    Rep (2 * A) (StageB.mulU a) (u * x) := by
  obtain ⟨a0, a1, a2⟩ := ha.1
  obtain ⟨e, t⟩ := toF_mulU (a := a) (by omega)
  refine ⟨?_, by rw [t, ha.2]⟩
  rw [e]; exact lim_reg (by omega) (by omega) (by omega) hA

theorem rep_triple {a b c : ℕ} {x y z : F} (ha : Rep 0x10000000000000000 a x) (hb : Rep 0x10000000000000000 b y)
    (hc : Rep 0x10000000000000000 c z) :
    Rep (7 * 0x10000000000000000) (StageB.triple a b c) (FunF.trip x y z) := by
  have e : StageB.triple a b c = Tarn.wadd a (StageB.mulU (Tarn.wadd b (StageB.mulU c))) := by
    unfold StageB.triple; rfl
  rw [e]
  exact (rep_wadd ha (rep_mulU (rep_wadd hb (rep_mulU hc (by norm_num)) (by norm_num)) (by norm_num))
    (by norm_num)).mono (by norm_num) |>.congr (by unfold FunF.trip; simp; ring)

/-- The row weight of row `a` read from the row tables. -/
noncomputable def gR (s : Array ℕ) (a : ℕ) : F := toF (StageB.times s[453 + a % 32]! s[485 + a / 32 % 32]!)

theorem rep_gR {s : Array ℕ} (hp : ∀ y < 32, Lim (2 + 5 * 0xffffffff00000001) s[453 + y]! ∧
    Lim (2 + 5 * 0xffffffff00000001) s[485 + y]!) (a : ℕ) :
    Rep 0xffffffff00000001 (StageB.times s[453 + a % 32]! s[485 + a / 32 % 32]!) (gR s a) :=
  ⟨(lim_times ((hp _ (Nat.mod_lt _ (by decide))).1.wide (by norm_num))
    ((hp _ (Nat.mod_lt _ (by decide))).2.wide (by norm_num))).1, rfl⟩

/-- The pin Horner step of `FunF.pinsF`. -/
noncomputable def pinStep (m : ℕ) (δ : F) (g T : ℕ → F) (acc : F) (i : ℕ) : F :=
  let v := 86 - i
  let cell := StageB.pinCell (87 * m + v)
  if cell = 0 then acc else
    let col := cell / 512
    let hi := if 84 < v then 1 else 0
    let x := T (hi + 2 * col) +
      (if 18 < v ∧ v < 77 then algebraMap F F u * T (2 * col + 2) + algebraMap F F (u ^ 2) * T (2 * col + 4) else 0)
    acc * δ + g ((cell % 512 + 512 * hi) % 1024) * x

theorem pinsF_eq (m : ℕ) (δ : F) (g T : ℕ → F) :
    FunF.pinsF m δ g T = (List.range 87).foldl (pinStep m δ g T) 0 := rfl

theorem triple_eq (a b c : ℕ) : StageB.triple a b c = wadd a (StageB.mulU (wadd b (StageB.mulU c))) := by
  unfold StageB.triple; rfl

theorem pack_ix (a : ℕ) : wadd (StageB.T.pack 0) (wand a 31) = 453 + a % 32 := by
  rw [show (31 : ℕ) = 2 ^ 5 - 1 from rfl, wand_mask, show StageB.T.pack 0 = 453 from rfl,
    wadd_lit (by have := Nat.mod_lt a (show 2 ^ 5 > 0 by decide); omega)]; rfl

theorem pack32_ix (a : ℕ) : wadd (StageB.T.pack 32) (wand (wshr 5 a) 31) = 485 + a / 32 % 32 := by
  rw [show (31 : ℕ) = 2 ^ 5 - 1 from rfl, wand_mask, wshr_eq _ _ (by decide), show StageB.T.pack 32 = 485 from rfl,
    wadd_lit (by have := Nat.mod_lt (a / 2 ^ 5) (show 2 ^ 5 > 0 by decide); omega)]; rfl

/-- The inputs of `claimTerms`. -/
structure Inp (s : Array ℕ) (mode : ℕ) : Prop where
  size : s.size = 682
  mode : mode ≤ 1
  delta : Lim 0xffffffff00000001 s[2]!
  poly : ∀ q < 128, Lim 0x10000000000000000 s[96 + q]!
  pub : ∀ i < 69, Lim 0xffffffff00000001 s[14 + i]!
  dp : ∀ c < 65, Rep 0xffffffff00000001 s[224 + c]! (toF s[2]! ^ c)
  pack : ∀ y < 32, Lim (2 + 5 * 0xffffffff00000001) s[453 + y]! ∧ Lim (2 + 5 * 0xffffffff00000001) s[485 + y]!

theorem pk0 (a : ℕ) : wadd 453 (wand a 31) = 453 + a % 32 := by
  rw [show (31 : ℕ) = 2 ^ 5 - 1 from rfl, wand_mask,
    wadd_lit (by have := Nat.mod_lt a (show 2 ^ 5 > 0 by decide); omega)]; rfl

theorem pk32 (a : ℕ) : wadd 485 (wand (wshr 5 a) 31) = 485 + a / 32 % 32 := by
  rw [show (31 : ℕ) = 2 ^ 5 - 1 from rfl, wand_mask, wshr_eq _ _ (by decide),
    wadd_lit (by have := Nat.mod_lt (a / 2 ^ 5) (show 2 ^ 5 > 0 by decide); omega)]; rfl

/-- The zerocheck term of message `j`. -/
noncomputable def zt (pb : ℕ → F) (m : ℕ) (W : F) (g : ℕ → F) (Q : ℕ → F) (j : ℕ) : F :=
  let z := pb (14 + j)
  let aft := W * ∏ j' ∈ Ico (j + 1) 12, pb (14 + j')
  let all := Q 0 + Q 1 + Q 2 + Q 3
  let h := Q 0 + z * (Q 1 + z * (Q 2 + z * Q 3))
  let lo := Q 0 + z * (h - (all + 2 * Q 0))
  let hi := z * (z ^ 4 * h - all)
  let row := 3 * (6 + m + 2 * j)
  aft * (g row * lo + g (row + 3) * hi)

theorem zeroF_eq (m : ℕ) (pb : ℕ → F) (W : F) (g T : ℕ → F) :
    FunF.zeroF m pb W g T = ∑ j ∈ range 12, zt pb m W g (FunF.rate T) j := by
  unfold FunF.zeroF zt FunF.pubR
  simp only [Algebra.algebraMap_self, RingHom.id_apply]

theorem coinR_F (pb : ℕ → F) (i : ℕ) : (FunF.coinR pb i : F) = pb (30 + i) := by
  simp [FunF.coinR, FunF.pubR]

/-- The fold term of turn `ii`. -/
noncomputable def fT (pb : ℕ → F) (m : ℕ) (W1 : F) (g Q : ℕ → F) (ii : ℕ) : F :=
  let c := pb (30 + (15 + m - ii))
  FunF.muAt m pb W1 ii * g (3 * StageB.foldOf m (15 + m - ii)) *
    (Q 0 + c * (c * ((3 * Q 0 + Q 1) * FunF.halfF) - (7 * Q 0 + Q 1) * FunF.halfF))

theorem foldsF_eq (m : ℕ) (pb : ℕ → F) (W1 : F) (g T : ℕ → F) :
    FunF.foldsF m pb W1 g T = ∑ ii ∈ range (16 + m), fT pb m W1 g (FunF.rate T) ii := by
  unfold FunF.foldsF fT
  simp only [coinR_F, Algebra.algebraMap_self, RingHom.id_apply]

theorem muAt_succ (m : ℕ) (pb : ℕ → F) (W1 : F) (n : ℕ) :
    FunF.muAt m pb W1 (n + 1) = FunF.muAt m pb W1 n *
      (pb (30 + (15 + m - n)) * (2 - pb (30 + (15 + m - n)))) := by
  unfold FunF.muAt; rw [prod_range_succ, coinR_F]; ring

theorem rep_wmul01 {A a k : ℕ} {x : F} (ha : Rep A a x) (hk : k ≤ 1) (h1 : 1 ≤ A)
    (hA : A ≤ 0x100000000000000000000) :
    Rep A (wmul a k) (if k = 1 then x else 0) := by
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · simp only [Nat.zero_ne_one, if_false]
    have : wmul a 0 = 0 := by unfold Tarn.wmul; simp
    rw [this]
    exact rep_zero.mono h1
  · simp only [if_true]
    have hw := ha.wide hA
    have : wmul a 1 = a := by unfold Tarn.wmul; rw [Nat.mul_one]; exact Nat.mod_eq_of_lt (by omega)
    rw [this]; exact ha

set_option maxHeartbeats 1000000 in
/-- **The claim terms**: `claimTerms` adds to `value` the pins from `δ^89` and
the Stage A terms at the weight `W`, and leaves the rate cells and the row
slots 40..42 that `queryTerms` reads. -/
theorem claimTerms_spec {s s' : Array ℕ} {mode w0 : ℕ} {W : F} {cd : Call} (H : Inp s mode)
    (hw0 : Rep 0xffffffff00000001 w0 W)
    (e : StageB.Functional.claimTerms s mode w0 cd = .ok s') :
    s'.size = 682 ∧
      (∀ j, j ≠ 0 → (j < 289 ∨ 353 ≤ j) → (j < 441 ∨ 444 ≤ j) → (j < 449 ∨ 453 ≤ j) → s'[j]! = s[j]!) ∧
      (∀ k < 4, Rep (7 * 0x10000000000000000) s'[449 + k]! (FunF.rate (colT s) k)) ∧
      Rep 0xffffffff00000001 s'[441]! (FunF.muAt mode (fun k => toF s[14 + k]!) (W * toF s[2]!) (11 + mode)) ∧
      Rep 0xffffffff00000001 s'[442]! (FunF.muAt mode (fun k => toF s[14 + k]!) (W * toF s[2]!) (7 + mode)) ∧
      Rep 0xffffffff00000001 s'[443]!
        (W * toF s[2]! * toF s[82]! * FunF.trip (colT s 109) (colT s 111) (colT s 113)) ∧
      ∃ acc, Rep (97 * 0xffffffff00000001) acc
        (FunF.pinsF mode (toF s[2]!) (gR s) (colT s) * toF s[2]! ^ 89 +
          FunF.zeroF mode (fun k => toF s[14 + k]!) W (gR s) (colT s) +
          FunF.rhoF (fun k => toF s[14 + k]!) W (gR s) (colT s) +
          FunF.foldsF mode (fun k => toF s[14 + k]!) (W * toF s[2]!) (gR s) (colT s) +
          FunF.tailF mode (fun k => toF s[14 + k]!) (toF s[2]!) (W * toF s[2]!) (gR s) (colT s)) ∧
        s'[0]! = wadd s[0]! acc := by
  set δ := toF s[2]!
  unfold StageB.Functional.claimTerms at e
  obtain ⟨A, h1, e⟩ := run_bind_ok e
  have hD : StageB.T.delta = 2 := rfl
  simp only [read_eq, hD] at h1
  have P1 := forIn_inv0 (fun i (acc : ℕ) => Rep 0xffffffff00000001 acc
      ((List.range i).foldl (pinStep mode δ (gR s) (colT s)) 0))
    (by simpa using rep_zero.mono (show 1 ≤ 0xffffffff00000001 by norm_num)) ?_ h1
  case refine_1 =>
    intro i acc q hi hI hq
    have hu : wsub 86 i = 86 - i := by unfold Tarn.wsub; omega
    simp only [hu] at hq
    obtain ⟨at0, hat, hq⟩ := run_bind_ok hq
    have hk : wadd (wmul 87 mode) (86 - i) = 87 * mode + (86 - i) := by
      rw [wmul_lit (by have := H.mode; omega), wadd_lit (by have := H.mode; omega)]
    have hat2 : StageB.Functional.pinAt (wadd (wmul 87 mode) (86 - i)) cd = .ok at0 := hat
    rw [hk] at hat2
    have hp : StageB.Functional.pinAt (87 * mode + (86 - i)) cd =
      .ok StageB.pins[(87 * mode + (86 - i)) % 174]! := rfl
    rw [hp] at hat2
    have hm := H.mode
    have hpc : StageB.pins[(87 * mode + (86 - i)) % 174]! = StageB.pinCell (87 * mode + (86 - i)) := by
      rw [Nat.mod_eq_of_lt (by omega)]; exact pins_eq _ (by omega)
    have ha : at0 = StageB.pinCell (87 * mode + (86 - i)) := by
      rw [← hpc]; exact (Except.ok.inj hat2).symm
    subst ha
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set acc0 := (List.range i).foldl (pinStep mode δ (gR s) (colT s)) 0
    by_cases h0 : StageB.pinCell (87 * mode + (86 - i)) = 0
    · rw [h0] at hq
      simp only [bne_self_eq_false, Bool.false_eq_true, if_false] at hq
      have hq := run_pure_ok hq
      subst hq
      refine ⟨acc, rfl, ?_⟩
      unfold pinStep; simp only [h0, if_true]; exact hI
    · have hne : (StageB.pinCell (87 * mode + (86 - i)) != 0) = true := by simpa using h0
      simp only [hne, if_true] at hq
      have hcol : StageB.pinCell (87 * mode + (86 - i)) / 512 ≤ 58 := pinCol_le _ (by omega)
      generalize hcg : StageB.pinCell (87 * mode + (86 - i)) = c at hq h0 hcol
      have hw9 : wshr 9 c = c / 512 := by rw [wshr_eq _ _ (by decide)]; rfl
      have hwl : wlt 84 (86 - i) = if 84 < 86 - i then 1 else 0 := by unfold Tarn.wlt; rfl
      set hi' := if 84 < 86 - i then 1 else 0 with hhi
      have hh1 : hi' ≤ 1 := by rw [hhi]; split_ifs <;> omega
      have i0 : StageB.T.poly (wadd hi' (wmul 2 (c / 512))) = 96 + (hi' + 2 * (c / 512)) := by
        rw [wmul_lit (by omega), wadd_lit (by omega)]; exact wadd_lit (by omega)
      have i2 : StageB.T.poly (wadd (wmul 2 (c / 512)) 2) = 96 + (2 * (c / 512) + 2) := by
        rw [wmul_lit (by omega), wadd_lit (by omega)]; exact wadd_lit (by omega)
      have i4 : StageB.T.poly (wadd (wmul 2 (c / 512)) 4) = 96 + (2 * (c / 512) + 4) := by
        rw [wmul_lit (by omega), wadd_lit (by omega)]; exact wadd_lit (by omega)
      have ia : wadd (wand c 511) (wmul 512 hi') = c % 512 + 512 * hi' := by
        rw [show (511 : ℕ) = 2 ^ 9 - 1 from rfl, wand_mask, wmul_lit (by omega),
          wadd_lit (by have := Nat.mod_lt c (show 2 ^ 9 > 0 by decide); omega)]; rfl
      simp only [hw9, hwl, i0, i2, i4, ia, pack_ix, pack32_ix, read_eq, hD] at hq
      have hg := rep_gR H.pack (c % 512 + 512 * hi')
      have hd : Rep 0xffffffff00000001 s[2]! δ := ⟨H.delta, rfl⟩
      have ha1024 : (c % 512 + 512 * hi') % 1024 = c % 512 + 512 * hi' := Nat.mod_eq_of_lt (by
        have := Nat.mod_lt c (show 512 > 0 by decide); omega)
      have hT : ∀ q < 128, Rep 0x10000000000000000 s[96 + q]! (colT s q) := fun q hq => ⟨H.poly q hq, rfl⟩
      by_cases hc : (decide (86 - i > 18) && decide (86 - i < 77)) = true
      · simp only [hc, if_true] at hq
        have hq := run_pure_ok hq
        subst hq
        refine ⟨_, rfl, ?_⟩
        rw [← triple_eq]
        have hx := rep_triple (hT (hi' + 2 * (c / 512)) (by omega)) (hT (2 * (c / 512) + 2) (by omega))
          (hT (2 * (c / 512) + 4) (by omega))
        refine (rep_sum2 hI hd hg hx (by norm_num) (by norm_num) (by norm_num) (by norm_num)).congr ?_
        have hc' : 18 < 86 - i ∧ 86 - i < 77 := by simpa using hc
        unfold pinStep
        simp only [hcg, h0, if_false, hc', and_self, if_true, ← hhi, ha1024]
        unfold FunF.trip; simp only [Algebra.algebraMap_self, RingHom.id_apply]; ring
      · simp only [hc, Bool.false_eq_true, if_false] at hq
        have hq := run_pure_ok hq
        subst hq
        refine ⟨_, rfl, ?_⟩
        have hx := hT (hi' + 2 * (c / 512)) (by omega)
        refine (rep_sum2 hI hd hg hx (by norm_num) (by norm_num) (by norm_num) (by norm_num)).congr ?_
        have hc' : ¬ (18 < 86 - i ∧ 86 - i < 77) := by simpa using hc
        unfold pinStep
        simp only [hcg, h0, if_false, hc', ← hhi, ha1024, add_zero]
  have tp : ∀ k, k < 128 → StageB.T.poly k = 96 + k := fun k hk => wadd_lit (by omega)
  have tr : ∀ k, k < 4 → StageB.T.rate k = 449 + k := fun k hk => wadd_lit (by omega)
  have tw : ∀ k, k < 48 → StageB.T.row k = 401 + k := fun k hk => wadd_lit (by omega)
  have tu : ∀ k, k < 69 → StageB.T.pub k = 14 + k := fun k hk => wadd_lit (by omega)
  have td : ∀ k, k < 65 → StageB.T.dp k = 224 + k := fun k hk => wadd_lit (by omega)
  have tk : ∀ k, k < 64 → StageB.T.pack k = 453 + k := fun k hk => wadd_lit (by omega)
  simp (disch := decide) only [read_eq, hD, tp, tr, tw, td, tk, Nat.reduceAdd] at e
  generalize hq0 : StageB.triple s[96]! s[98]! s[100]! = q0 at e
  generalize hq1 : StageB.triple s[102]! s[104]! s[106]! = q1 at e
  generalize hq2 : StageB.triple s[108]! s[110]! s[112]! = q2 at e
  generalize hq3 : StageB.triple s[114]! s[116]! s[118]! = q3 at e
  generalize hs1 : (((s.set! 449 q0).set! 450 q1).set! 451 q2).set! 452 q3 = s1 at e
  obtain ⟨B, h2, e⟩ := run_bind_ok e
  have hm := H.mode
  have hT : ∀ q < 128, Rep 0x10000000000000000 s[96 + q]! (colT s q) := fun q hq => ⟨H.poly q hq, rfl⟩
  have hd : Rep 0xffffffff00000001 s[2]! δ := ⟨H.delta, rfl⟩
  set Q : ℕ → F := FunF.rate (colT s) with hQ
  have rq0 : Rep (7 * 0x10000000000000000) q0 (Q 0) := hq0 ▸ rep_triple (hT 0 (by decide)) (hT 2 (by decide)) (hT 4 (by decide))
  have rq1 : Rep (7 * 0x10000000000000000) q1 (Q 1) := hq1 ▸ rep_triple (hT 6 (by decide)) (hT 8 (by decide)) (hT 10 (by decide))
  have rq2 : Rep (7 * 0x10000000000000000) q2 (Q 2) := hq2 ▸ rep_triple (hT 12 (by decide)) (hT 14 (by decide)) (hT 16 (by decide))
  have rq3 : Rep (7 * 0x10000000000000000) q3 (Q 3) := hq3 ▸ rep_triple (hT 18 (by decide)) (hT 20 (by decide)) (hT 22 (by decide))
  have hr1 : ∀ j, (j < 449 ∨ 453 ≤ j) → s1[j]! = s[j]! := fun j hj => by
    rw [← hs1, get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega),
      get_set_ne _ _ _ _ (by omega)]
  set pb : ℕ → F := fun k => toF s[14 + k]! with hpbd
  have hpb : ∀ k < 69, Rep 0xffffffff00000001 s[14 + k]! (pb k) := fun k hk => ⟨H.pub k hk, rfl⟩
  have hgR : ∀ a, Rep 0xffffffff00000001 (StageB.times s1[453 + a % 32]! s1[485 + a / 32 % 32]!) (gR s a) := fun a => by
    rw [hr1 _ (by omega), hr1 _ (by omega)]; exact rep_gR H.pack a
  set g : ℕ → F := gR s
  have init : Rep 0xffffffff00000001 (StageB.Functional.mul A (StageB.Functional.mul s[288]! s[249]!))
      (FunF.pinsF mode δ g (colT s) * δ ^ 89) := by
    have := rep_times P1 (rep_times (H.dp 64 (by decide)) (H.dp 25 (by decide)) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)
    refine this.congr ?_
    rw [pinsF_eq, ← pow_add]
  have P2 := forIn_inv0 (fun i (st : ℕ × ℕ) => Rep ((i + 1) * 0xffffffff00000001) st.1
      (FunF.pinsF mode δ g (colT s) * δ ^ 89 + ∑ i' ∈ range i, zt pb mode W g Q (11 - i')) ∧
      Rep 0xffffffff00000001 st.2 (W * ∏ j ∈ Ico (12 - i) 12, pb (14 + j)))
    ⟨by simpa using init, by simpa using hw0⟩ ?_ h2
  case refine_1 =>
    intro i st q hi ⟨g1, g2⟩ hq
    have hq := run_pure_ok hq
    subst hq
    refine ⟨_, rfl, ?_⟩
    have hj : wsub 11 i = 11 - i := by unfold Tarn.wsub; omega
    have hz : StageB.T.pub (wadd StageB.pZ (11 - i)) = 14 + (14 + (11 - i)) := by
      rw [show StageB.pZ = 14 from rfl, wadd_lit (by omega)]; exact tu _ (by omega)
    have hrow : wmul 3 (wadd (wadd 6 mode) (wmul 2 (11 - i))) = 3 * (6 + mode + 2 * (11 - i)) := by
      rw [wmul_lit (show 2 * (11 - i) < 2 ^ 256 by omega), wadd_lit (show 6 + mode < 2 ^ 256 by omega),
        wadd_lit (show 6 + mode + 2 * (11 - i) < 2 ^ 256 by omega),
        wmul_lit (show 3 * (6 + mode + 2 * (11 - i)) < 2 ^ 256 by omega)]
    have hrow3 : wadd (3 * (6 + mode + 2 * (11 - i))) 3 = 3 * (6 + mode + 2 * (11 - i)) + 3 := wadd_lit (by omega)
    simp only [hj, hz, hrow, hrow3, pk0, pk32, hr1 (14 + (14 + (11 - i))) (by omega)]
    have rz := hpb (14 + (11 - i)) (by omega)
    set r := s[14 + (14 + (11 - i))]!
    set z := toF r
    have a2 := rep_wadd rq2 (rep_times rz rq3 (by norm_num) (by norm_num)) (by norm_num)
    have a1 := rep_wadd rq1 (rep_times rz a2 (by norm_num) (by norm_num)) (by norm_num)
    have hh := rep_wadd rq0 (rep_times rz a1 (by norm_num) (by norm_num)) (by norm_num)
    have al := rep_wadd (rep_wadd (rep_wadd rq0 rq1 (by norm_num)) rq2 (by norm_num)) rq3 (by norm_num)
    have al2 := rep_wadd al (rep_wmul rq0 (k := 2) (by norm_num) (by norm_num)) (by norm_num)
    have lo := rep_wadd rq0 (rep_times rz (rep_sub hh al2 (by norm_num) (by norm_num)) (by norm_num)
      (by norm_num)) (by norm_num)
    have r4 := rep_times (rep_times rz rz (by norm_num) (by norm_num)) (rep_times rz rz (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)
    have hi' := rep_times rz (rep_sub (rep_times r4 hh (by norm_num) (by norm_num)) al (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)
    have s2 := rep_sum2 (hgR (3 * (6 + mode + 2 * (11 - i)))) lo (hgR (3 * (6 + mode + 2 * (11 - i)) + 3)) hi'
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have tm := rep_times g2 s2 (by norm_num) (by norm_num)
    have ac := rep_wadd g1 tm (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _
      (show i + 1 ≤ 12 by omega)) _) (by norm_num))
    have e12 : 12 - (i + 1) = 11 - i := by omega
    refine ⟨(ac.mono (le_of_eq (by ring))).congr ?_, (rep_times g2 rz (by norm_num) (by norm_num)).congr ?_⟩
    · rw [sum_range_succ]
      generalize (∑ i' ∈ range i, zt pb mode W g Q (11 - i')) = S
      unfold zt
      simp only [show 11 - i + 1 = 12 - i by omega]
      push_cast
      ring
    · rw [e12, prod_eq_prod_Ico_succ_bot (show 11 - i < 12 by omega), show 11 - i + 1 = 12 - i by omega]
      ring
  obtain ⟨b1, b2⟩ := P2
  simp only [Nat.sub_self] at b1 b2
  obtain ⟨C, h3, e⟩ := run_bind_ok e
  have hn16 : wand (wadd 16 mode) 31 = 16 + mode := by
    rw [wadd_lit (by omega), show (31 : ℕ) = 2 ^ 5 - 1 from rfl, wand_mask]; omega
  have hrho : StageB.T.pub StageB.pRho = 27 := rfl
  simp only [hn16, hrho, hr1 27 (by omega), hr1 471 (by omega), hr1 485 (by omega), hr1 482 (by omega),
    hr1 487 (by omega)] at h3
  set W1 := W * δ
  have rW1 : Rep 0xffffffff00000001 (StageB.Functional.mul w0 s[2]!) W1 := rep_times hw0 hd (by norm_num) (by norm_num)
  have g18 : Rep 0xffffffff00000001 (StageB.times s[471]! s[485]!) (g 18) := by
    have := rep_gR H.pack 18; simpa using this
  have g93 : Rep 0xffffffff00000001 (StageB.times s[482]! s[487]!) (g 93) := by
    have := rep_gR H.pack 93; simpa using this
  have rho := rep_wadd b1 (rep_times (rep_times rq0 (hpb 13 (by decide)) (by norm_num) (by norm_num))
    (rep_sub (rep_times b2 g18 (by norm_num) (by norm_num)) (rep_times hw0 g93 (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num)
  set acc1 := FunF.pinsF mode δ g (colT s) * δ ^ 89 + ∑ i' ∈ range 12, zt pb mode W g Q (11 - i') +
    Q 0 * pb 13 * (W * (∏ j ∈ Ico 0 12, pb (14 + j)) * g 18 - W * g 93) with hacc1
  have rho' : Rep (14 * 0xffffffff00000001) (wadd B.1 (StageB.Functional.mul (StageB.Functional.mul q0 s[27]!)
      (StageB.sub (StageB.Functional.mul B.2 (StageB.times s[471]! s[485]!))
        (StageB.Functional.mul w0 (StageB.times s[482]! s[487]!))))) acc1 :=
    (rho.mono (by norm_num)).congr (by rw [hacc1])
  have r2 : Rep 4 (wmul 2 StageB.one) 2 := by
    have := rep_wmul rep_one (k := 2) (by norm_num) (by norm_num); simpa using this
  have rk2 : Rep 0xffffffff00000001 (StageB.Functional.scale (wadd (wmul 3 q0) q1) StageB.half)
      ((3 * Q 0 + Q 1) * FunF.halfF) := by
    have := rep_times1 (rep_wadd (rep_wmul rq0 (k := 3) (by norm_num) (by norm_num)) rq1 (by norm_num))
      (by norm_num) (show StageB.half < 0x100000000000000000000 by decide)
    exact this.congr (by unfold FunF.halfF; push_cast; ring)
  have rk1 : Rep 0xffffffff00000001 (StageB.Functional.scale (wadd (wmul 7 q0) q1) StageB.half)
      ((7 * Q 0 + Q 1) * FunF.halfF) := by
    have := rep_times1 (rep_wadd (rep_wmul rq0 (k := 7) (by norm_num) (by norm_num)) rq1 (by norm_num))
      (by norm_num) (show StageB.half < 0x100000000000000000000 by decide)
    exact this.congr (by unfold FunF.halfF; push_cast; ring)
  have P3 := forIn_inv0 (fun ii (st : ℕ × ℕ × ℕ × ℕ) =>
      Rep ((14 + ii) * 0xffffffff00000001) st.1 (acc1 + ∑ ii' ∈ range ii, fT pb mode W1 g Q ii') ∧
      Rep 0xffffffff00000001 st.2.1 (FunF.muAt mode pb W1 ii) ∧
      (ii ≤ 10 + mode → st.2.2.1 = 0) ∧ (10 + mode < ii → Rep 0xffffffff00000001 st.2.2.1 (FunF.muAt mode pb W1 (11 + mode))) ∧
      (ii ≤ 6 + mode → st.2.2.2 = 0) ∧ (6 + mode < ii → Rep 0xffffffff00000001 st.2.2.2 (FunF.muAt mode pb W1 (7 + mode))))
    ⟨by rw [Nat.add_zero, sum_range_zero, add_zero]; exact rho', by simpa [FunF.muAt] using rW1,
      fun _ => rfl, fun h => absurd h (by omega), fun _ => rfl, fun h => absurd h (by omega)⟩ ?_ h3
  case refine_1 =>
    intro ii st q hii ⟨g1, g2, g3, g3', g4, g4'⟩ hq
    have hq := run_pure_ok hq
    subst hq
    refine ⟨_, rfl, ?_⟩
    have hi : wsub (wadd 15 mode) ii = 15 + mode - ii := by
      rw [wadd_lit (by omega)]; unfold Tarn.wsub; omega
    have hc : StageB.T.pub (wadd StageB.pCoins (15 + mode - ii)) = 14 + (30 + (15 + mode - ii)) := by
      rw [show StageB.pCoins = 30 from rfl, wadd_lit (by omega)]; exact tu _ (by omega)
    have hfo : StageB.foldOf mode (15 + mode - ii) ≤ 200 := by
      unfold StageB.foldOf Tarn.choose Tarn.wlt; split_ifs <;> simp only [Tarn.wadd, Tarn.wmul] <;> omega
    have hfi : wmul 3 (StageB.foldOf mode (15 + mode - ii)) = 3 * StageB.foldOf mode (15 + mode - ii) :=
      wmul_lit (by omega)
    simp only [hi, hc, hfi, pk0, pk32, hr1 (14 + (30 + (15 + mode - ii))) (by omega)]
    have rc : Rep 0xffffffff00000001 s[14 + (30 + (15 + mode - ii))]! (pb (30 + (15 + mode - ii))) :=
      hpb (30 + (15 + mode - ii)) (by omega)
    have gg := hgR (3 * StageB.foldOf mode (15 + mode - ii))
    have mu' := rep_times g2 (rep_times rc (rep_sub r2 rc (by norm_num) (by norm_num)) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)
    have tm := rep_times (rep_times g2 gg (by norm_num) (by norm_num))
      (rep_wadd rq0 (rep_times rc (rep_sub (rep_times rc rk2 (by norm_num) (by norm_num)) rk1 (by norm_num)
        (by norm_num)) (by norm_num) (by norm_num)) (by norm_num)) (by norm_num) (by norm_num)
    have ac := rep_wadd g1 tm (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _
      (show 14 + ii ≤ 31 by omega)) _) (by norm_num))
    have muv : toF s[14 + (30 + (15 + mode - ii))]! = pb (30 + (15 + mode - ii)) := rfl
    have hmu : FunF.muAt mode pb W1 (ii + 1) = FunF.muAt mode pb W1 ii *
        (pb (30 + (15 + mode - ii)) * (2 - pb (30 + (15 + mode - ii)))) := muAt_succ _ _ _ _
    have hwz : ∀ x, wadd 0 x = x % 2 ^ 256 := fun x => by unfold Tarn.wadd; simp
    have hzw : ∀ x, wadd x 0 = x % 2 ^ 256 := fun x => by unfold Tarn.wadd; simp
    have mw : StageB.Functional.mul st.2.1 (StageB.Functional.mul s[14 + (30 + (15 + mode - ii))]!
        (StageB.sub (wmul 2 StageB.one) s[14 + (30 + (15 + mode - ii))]!)) < 2 ^ 256 :=
      lt_trans (mu'.wide (by norm_num)) (by norm_num)
    have hmw : ∀ k, (k = 15 + mode - ii → wmul (StageB.Functional.mul st.2.1 (StageB.Functional.mul
        s[14 + (30 + (15 + mode - ii))]! (StageB.sub (wmul 2 StageB.one) s[14 + (30 + (15 + mode - ii))]!)))
        (weq (15 + mode - ii) k) = StageB.Functional.mul st.2.1 (StageB.Functional.mul
        s[14 + (30 + (15 + mode - ii))]! (StageB.sub (wmul 2 StageB.one) s[14 + (30 + (15 + mode - ii))]!))) ∧
        (k ≠ 15 + mode - ii → wmul (StageB.Functional.mul st.2.1 (StageB.Functional.mul
        s[14 + (30 + (15 + mode - ii))]! (StageB.sub (wmul 2 StageB.one) s[14 + (30 + (15 + mode - ii))]!)))
        (weq (15 + mode - ii) k) = 0) := fun k => by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [show weq (15 + mode - ii) k = 1 by unfold Tarn.weq; rw [if_pos h.symm]]
        unfold Tarn.wmul; rw [Nat.mul_one]; exact Nat.mod_eq_of_lt mw
      · rw [show weq (15 + mode - ii) k = 0 by unfold Tarn.weq; rw [if_neg (Ne.symm h)]]
        unfold Tarn.wmul; simp
    refine ⟨(ac.mono (le_of_eq (by ring))).congr ?_, mu'.congr (by rw [hmu]), fun h => ?_, fun h => ?_,
      fun h => ?_, fun h => ?_⟩
    · rw [sum_range_succ, ← add_assoc]; unfold fT; ring
    · rw [(hmw 5).2 (by omega), g3 (by omega), hzw]; rfl
    · by_cases h5 : ii = 10 + mode
      · rw [(hmw 5).1 (by omega), g3 (by omega), hwz, Nat.mod_eq_of_lt mw]
        refine mu'.congr ?_
        rw [← hmu, h5, show 10 + mode + 1 = 11 + mode by omega]
      · have g5 := g3' (by omega)
        rw [(hmw 5).2 (by omega), hzw, Nat.mod_eq_of_lt (lt_trans (g5.wide (by norm_num)) (by norm_num))]
        exact g3' (by omega)
    · rw [(hmw 9).2 (by omega), g4 (by omega), hzw]; rfl
    · by_cases h9 : ii = 6 + mode
      · rw [(hmw 9).1 (by omega), g4 (by omega), hwz, Nat.mod_eq_of_lt mw]
        refine mu'.congr ?_
        rw [← hmu, h9, show 6 + mode + 1 = 7 + mode by omega]
      · have g5 := g4' (by omega)
        rw [(hmw 9).2 (by omega), hzw, Nat.mod_eq_of_lt (lt_trans (g5.wide (by norm_num)) (by norm_num))]
        exact g4' (by omega)
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := P3
  have c3' := c4 (by omega)
  have c4' := c6 (by omega)
  clear c3 c4 c5 c6
  obtain ⟨D, h4, e⟩ := run_bind_ok e
  have hpv : StageB.T.pub StageB.pV = 82 := rfl
  have hpg : StageB.T.pub StageB.pGamma = 62 := rfl
  have hpbeta : StageB.T.pub StageB.pBeta = 43 := rfl
  have hpeta : StageB.T.pub StageB.pEta = 40 := rfl
  have hc9 : StageB.T.pub (wadd StageB.pCoins 9) = 53 := rfl
  have hc10 : StageB.T.pub (wadd StageB.pCoins 10) = 54 := rfl
  have he0 : StageB.T.eq 0 = 289 := rfl
  simp (disch := decide) only [hpv, hpg, hpbeta, hpeta, hc9, hc10, he0, get_set_ne] at h4 e
  simp (disch := omega) only [hr1] at h4 e
  generalize hr42 : StageB.Functional.mul (StageB.Functional.mul (StageB.Functional.mul w0 s[2]!) s[82]!)
    (StageB.triple s[205]! s[207]! s[209]!) = r42 at h4 e
  generalize hs2 : (((s1.set! 441 C.2.2.1).set! 442 C.2.2.2).set! 443 r42) = s2 at h4 e
  have s2z : s2.size = 682 := by rw [← hs2, ← hs1]; simp only [Exec.size_set, H.size]
  have hs2r : ∀ j, (j < 441 ∨ 453 ≤ j) → s2[j]! = s[j]! := fun j hj => by
    rw [← hs2, get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega),
      hr1 j (by omega)]
  set E0 : F := W1 * δ * ((Q 0 + pb 39 * (Q 1 - Q 0)) + pb 40 * ((Q 2 + pb 39 * (Q 3 - Q 2)) -
    (Q 0 + pb 39 * (Q 1 - Q 0)))) with hE0
  have lo := rep_wadd rq0 (rep_times (hpb 39 (by decide)) (rep_sub rq1 rq0 (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)) (by norm_num)
  have hi := rep_wadd rq2 (rep_times (hpb 39 (by decide)) (rep_sub rq3 rq2 (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)) (by norm_num)
  have re0 := rep_times (rep_times rW1 hd (by norm_num) (by norm_num)) (rep_wadd lo (rep_times (hpb 40 (by decide))
    (rep_sub hi lo (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num))
    (by norm_num) (by norm_num)
  generalize heq0 : StageB.Functional.mul (StageB.Functional.mul (StageB.Functional.mul w0 s[2]!) s[2]!)
    (wadd (wadd q0 (StageB.Functional.mul s[53]! (StageB.sub q1 q0)))
      (StageB.Functional.mul s[54]! (StageB.sub (wadd q2 (StageB.Functional.mul s[53]! (StageB.sub q3 q2)))
        (wadd q0 (StageB.Functional.mul s[53]! (StageB.sub q1 q0)))))) = eq0w at h4
  have re0' : Rep 0xffffffff00000001 eq0w E0 := heq0 ▸ re0
  have hn5 : wand (wadd 5 mode) 7 = 5 + mode := by
    rw [wadd_lit (by omega), show (7 : ℕ) = 2 ^ 3 - 1 from rfl, wand_mask]; omega
  rw [hn5] at h4
  set Cc : ℕ → F := fun t => pb (30 + (11 + t)) with hCc
  have teq : ∀ k, k < 64 → StageB.T.eq k = 289 + k := fun k hk => wadd_lit (by omega)
  have P4 := forIn_inv0 (fun b (st : Array ℕ × ℕ) => st.2 = 2 ^ b ∧ st.1.size = 682 ∧
      (∀ j, (j < 289 ∨ 353 ≤ j) → st.1[j]! = s2[j]!) ∧
      ∀ i < 2 ^ b, Rep (0xffffffff00000001 + b * 0xffffffff0000000100) st.1[289 + i]! (E0 * tab Cc b i))
    ⟨rfl, by simp only [Exec.size_set, s2z], fun j hj => by rw [get_set_ne _ _ _ _ (by omega)],
      fun i hi => by
        rw [show i = 0 by simpa using hi, Nat.add_zero, get_set_eq _ _ _ (by rw [s2z]; omega)]
        simpa [tab] using re0'⟩ ?_ h4
  case refine_1 =>
    intro b st q hb ⟨g1, g2, g3, g4⟩ hq
    obtain ⟨arr, ha, hq⟩ := run_bind_ok hq
    have hq := run_pure_ok hq
    subst hq
    have pb32 : 2 ^ b ≤ 32 := by
      calc 2 ^ b ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 32 := by norm_num
    have hn : wand st.2 63 = 2 ^ b := by
      rw [g1, show (63 : ℕ) = 2 ^ 6 - 1 from rfl, wand_mask]; omega
    have hx : StageB.T.pub (wadd (wadd StageB.pCoins 11) b) = 14 + (30 + (11 + b)) := by
      rw [show wadd StageB.pCoins 11 = 41 from rfl, wadd_lit (show 41 + b < 2 ^ 256 by omega),
        tu (41 + b) (by omega)]; omega
    have xv : st.1[14 + (30 + (11 + b))]! = s[14 + (30 + (11 + b))]! := by
      rw [g3 _ (by omega), hs2r _ (by omega)]
    rw [hn, hx, xv, g1] at ha
    have rx : Rep 0xffffffff00000001 s[14 + (30 + (11 + b))]! (Cc b) := hpb _ (by omega)
    have L := forIn_inv0 (fun i (y : Array ℕ) => y.size = 682 ∧
        (∀ j, (j < 289 ∨ 289 + 2 * 2 ^ b ≤ j) → y[j]! = st.1[j]!) ∧
        (∀ i' < 2 ^ b, i ≤ i' → y[289 + i']! = st.1[289 + i']!) ∧
        ∀ i' < i, Rep (0xffffffff00000001 + (b + 1) * 0xffffffff0000000100) y[289 + i']!
          (E0 * tab Cc b i' * (1 - Cc b)) ∧
          Rep 0xffffffff00000001 y[289 + 2 ^ b + i']! (E0 * tab Cc b i' * Cc b))
      ⟨g2, fun _ _ => rfl, fun _ _ _ => rfl, fun _ h => absurd h (by omega)⟩ ?_ ha
    case refine_1 =>
      intro i y q hi ⟨f1, f2, f3, f4⟩ hq
      have hq := run_pure_ok hq
      subst hq
      refine ⟨_, rfl, ?_⟩
      rw [teq i (by omega), wadd_lit (show i + 2 ^ b < 2 ^ 256 by omega), teq _ (by omega)]
      have yv : y[289 + i]! = st.1[289 + i]! := f3 i hi le_rfl
      rw [yv]
      have rv := g4 i hi
      have bb : 0xffffffff00000001 + b * 0xffffffff0000000100 ≤ 0xffffffff00000001 + 5 * 0xffffffff0000000100 :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (show b ≤ 5 by omega)) _
      have rm := rep_times rv rx (Nat.le_trans bb (by norm_num)) (by norm_num)
      have rs := rep_sub rv rm (Nat.le_trans bb (by norm_num)) (by norm_num)
      have z0 : 289 + (i + 2 ^ b) < y.size := by rw [f1]; omega
      have z1 : ∀ v, 289 + i < (y.set! (289 + (i + 2 ^ b)) v).size := fun v => by
        simp only [Exec.size_set, f1]; omega
      refine ⟨by simp only [Exec.size_set, f1], fun j hj => ?_, fun i' hi' hii => ?_, fun i' hi' => ?_⟩
      · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega)]; exact f2 j hj
      · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega)]; exact f3 i' hi' (by omega)
      · by_cases hc : i' < i
        · obtain ⟨a1, a2⟩ := f4 i' hc
          exact ⟨by rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega)]; exact a1,
            by rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega)]; exact a2⟩
        · have h1 : i' = i := by omega
          subst h1
          refine ⟨?_, ?_⟩
          · rw [get_set_eq _ _ _ (z1 _)]
            exact (rs.mono (le_of_eq (by ring))).congr (by ring)
          · rw [get_set_ne _ _ _ _ (by omega), show 289 + 2 ^ b + i' = 289 + (i' + 2 ^ b) by omega,
              get_set_eq _ _ _ z0]
            exact rm.congr (by ring)
    obtain ⟨l1, l2, -, l4⟩ := L
    have hsh : wshl 1 (2 ^ b) = 2 ^ (b + 1) := by
      rw [wshl_eq _ _ (by decide), Nat.mod_eq_of_lt (by
        calc 2 ^ b * 2 ^ 1 ≤ 32 * 2 := Nat.mul_le_mul pb32 (by norm_num)
          _ < 2 ^ 256 := by norm_num)]; ring
    refine ⟨_, rfl, by simp only [g1]; exact hsh, l1, fun j hj => ?_, fun i hi => ?_⟩
    · rw [l2 j (by rw [pow_succ] at *; omega)]; exact g3 j hj
    · by_cases hc : i < 2 ^ b
      · rw [tab_lo Cc b i hc]
        exact ((l4 i hc).1).congr (by ring)
      · obtain ⟨w, rfl⟩ : ∃ w, i = 2 ^ b + w := ⟨i - 2 ^ b, by omega⟩
        have hw : w < 2 ^ b := by rw [pow_succ] at hi; omega
        rw [tab_hi Cc b w hw, ← Nat.add_assoc]
        exact ((l4 w hw).2.mono (by omega)).congr (by ring)
  obtain ⟨d1, d2, d3, d4⟩ := P4
  obtain ⟨Z, h5, e⟩ := run_bind_ok e
  have e := run_pure_ok e
  subst e
  have hr1o : StageB.root1Of mode ≤ 41 := by unfold StageB.root1Of Tarn.choose; split_ifs <;> omega
  have hro : wmul 3 (wadd (StageB.root1Of mode) 1) = 3 * (StageB.root1Of mode + 1) := by
    rw [wadd_lit (show StageB.root1Of mode + 1 < 2 ^ 256 by omega), wmul_lit (by omega)]
  have hfin : ∀ i, i < 64 → wmul 3 (wadd (StageB.finalOf mode) i) = 3 * (57 + i) := fun i hi => by
    rw [show StageB.finalOf mode = 57 from rfl, wadd_lit (show 57 + i < 2 ^ 256 by omega), wmul_lit (by omega)]
  rw [d1, show (127 : ℕ) = 2 ^ 7 - 1 from rfl, wand_mask,
    Nat.mod_eq_of_lt (show 2 ^ (5 + mode) < 2 ^ 7 from Nat.pow_lt_pow_right (by norm_num) (by omega))] at h5
  simp only [hro, pk0, pk32] at h5
  have gro := hgR (3 * (StageB.root1Of mode + 1))
  have ood := rep_times (rep_times (rep_times c3' (hpb 48 (by decide)) (by norm_num) (by norm_num)) gro
    (by norm_num) (by norm_num)) rq0 (by norm_num) (by norm_num)
  have rb := hpb 29 (by decide)
  have b2 := rep_times rb rb (by norm_num) (by norm_num)
  have b4 := rep_times b2 b2 (by norm_num) (by norm_num)
  have msk := rep_times (rep_times (rep_times c2 rq0 (by norm_num) (by norm_num)) (rep_times b4 b4 (by norm_num)
    (by norm_num)) (by norm_num) (by norm_num)) (rep_wadd g18 (rep_times g93 (hpb 26 (by decide)) (by norm_num)
      (by norm_num)) (by norm_num)) (by norm_num) (by norm_num)
  have msk' := rep_wmul01 msk (k := mode) hm (by norm_num) (by norm_num)
  rw [show ∀ a k, Tarn.wmul a k = Tarn.wmul k a from fun a k => by unfold Tarn.wmul; rw [Nat.mul_comm]] at msk'
  have c1' : Rep (31 * 0xffffffff00000001) C.1 (acc1 + ∑ ii' ∈ range (16 + mode), fT pb mode W1 g Q ii') :=
    c1.mono (Nat.mul_le_mul_right _ (by omega))
  have ini := rep_wadd (rep_wadd c1' ood (by norm_num)) msk' (by norm_num)
  set acc2 := acc1 + ∑ ii' ∈ range (16 + mode), fT pb mode W1 g Q ii' +
    FunF.muAt mode pb W1 (11 + mode) * pb 48 * gR s (3 * (StageB.root1Of mode + 1)) * Q 0 +
    (if mode = 1 then FunF.muAt mode pb W1 (16 + mode) * Q 0 * (pb 29 * pb 29 * (pb 29 * pb 29) *
      (pb 29 * pb 29 * (pb 29 * pb 29))) * (gR s 18 + gR s 93 * pb 26) else 0) with hacc2
  have ini' : Rep (33 * 0xffffffff00000001) _ acc2 := (ini.mono (by norm_num)).congr (by rw [hacc2])
  have hD1 : ∀ j, 453 ≤ j → D.1[j]! = s[j]! := fun j hj => by rw [d3 j (by omega), hs2r j (by omega)]
  have P5 := forIn_inv0 (fun i (a : ℕ) => Rep ((33 + i) * 0xffffffff00000001) a
      (acc2 + ∑ i' ∈ range i, E0 * tab Cc (5 + mode) i' * gR s (3 * (57 + i'))))
    (by rw [Nat.add_zero, sum_range_zero, add_zero]; exact ini') ?_ h5
  case refine_1 =>
    intro i a q hi ga hq
    have hq := run_pure_ok hq
    subst hq
    refine ⟨_, rfl, ?_⟩
    have p64 : 2 ^ (5 + mode) ≤ 64 := by
      calc 2 ^ (5 + mode) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 64 := by norm_num
    rw [hfin i (by omega), teq i (by omega), hD1 (453 + 3 * (57 + i) % 32) (by omega), hD1 (485 + 3 * (57 + i) / 32 % 32) (by omega)]
    have gg := rep_gR H.pack (3 * (57 + i))
    have tm := rep_times ((d4 i hi).mono (show _ ≤ 0x100000000000000000000 by
      calc _ ≤ 0xffffffff00000001 + 6 * 0xffffffff0000000100 := Nat.add_le_add_left
            (Nat.mul_le_mul_right _ (by omega)) _
        _ ≤ _ := by norm_num)) gg le_rfl (by norm_num)
    have ac := rep_wadd ga tm (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _
      (show 33 + i ≤ 97 by omega)) _) (by norm_num))
    exact (ac.mono (le_of_eq (by ring))).congr (by rw [sum_range_succ]; ring)
  have hval : StageB.T.value = 0 := rfl
  rw [hval]
  have D0 : D.1[0]! = s[0]! := by rw [d3 0 (by omega), hs2r 0 (by omega)]
  have D1z : D.1.size = 682 := d2
  refine ⟨by simp only [Exec.size_set, D1z], fun j j0 j1 j2 j3 => ?_, fun k hk => ?_, ?_, ?_, ?_, ?_⟩
  · rw [get_set_ne _ _ _ _ (Ne.symm j0), d3 j j1, ← hs2, get_set_ne _ _ _ _ (by omega),
      get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), hr1 j (by omega)]
  · rw [get_set_ne _ _ _ _ (by omega), d3 _ (by omega), ← hs2, get_set_ne _ _ _ _ (by omega),
      get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), ← hs1]
    have z : 452 < s.size := by rw [H.size]; omega
    interval_cases k
    · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega),
        get_set_eq _ _ _ (by rw [H.size]; omega)]; exact rq0
    · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega),
        get_set_eq _ _ _ (by simp only [Exec.size_set, H.size]; omega)]; exact rq1
    · rw [get_set_ne _ _ _ _ (by omega), get_set_eq _ _ _ (by simp only [Exec.size_set, H.size]; omega)]; exact rq2
    · rw [get_set_eq _ _ _ (by simp only [Exec.size_set, H.size]; omega)]; exact rq3
  · have z1 : 441 < s1.size := by rw [← hs1]; simp only [Exec.size_set, H.size]; omega
    rw [get_set_ne _ _ _ _ (by omega), d3 _ (by omega), ← hs2, get_set_ne _ _ _ _ (by omega),
      get_set_ne _ _ _ _ (by omega), get_set_eq _ _ _ z1]
    exact c3'
  · have z1 : 442 < (s1.set! 441 C.2.2.1).size := by rw [← hs1]; simp only [Exec.size_set, H.size]; omega
    rw [get_set_ne _ _ _ _ (by omega), d3 _ (by omega), ← hs2, get_set_ne _ _ _ _ (by omega),
      get_set_eq _ _ _ z1]
    exact c4'
  · have z1 : 443 < ((s1.set! 441 C.2.2.1).set! 442 C.2.2.2).size := by
      rw [← hs1]; simp only [Exec.size_set, H.size]; omega
    rw [get_set_ne _ _ _ _ (by omega), d3 _ (by omega), ← hs2, get_set_eq _ _ _ z1, ← hr42]
    exact (rep_times (rep_times rW1 (hpb 68 (by decide)) (by norm_num) (by norm_num))
      (rep_triple (hT 109 (by decide)) (hT 111 (by decide)) (hT 113 (by decide))) (by norm_num)
      (by norm_num)).congr rfl
  · have p64 : 2 ^ (5 + mode) ≤ 64 := by
      calc 2 ^ (5 + mode) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 64 := by norm_num
    refine ⟨Z, (P5.mono (Nat.mul_le_mul_right _ (by omega))).congr ?_, by rw [get_set_eq _ _ _ (by
      rw [D1z]; omega), D0]⟩
    have hz : ∑ i' ∈ range 12, zt pb mode W g Q (11 - i') = ∑ j ∈ range 12, zt pb mode W g Q j := by
      rw [← sum_range_reflect (fun j => zt pb mode W g Q j) 12]
    rw [hacc2, hacc1, zeroF_eq, foldsF_eq, hz]
    unfold FunF.rhoF FunF.tailF
    simp only [coinR_F, FunF.pubR, Algebra.algebraMap_self, RingHom.id_apply, ← range_eq_Ico]
    have hfo : StageB.finalOf mode = 57 := rfl
    have es : ∑ i ∈ range (2 ^ (5 + mode)), W1 * δ * (Q 0 + pb 39 * (Q 1 - Q 0) +
          pb 40 * (Q 2 + pb 39 * (Q 3 - Q 2) - (Q 0 + pb 39 * (Q 1 - Q 0)))) *
          (∏ b ∈ range (5 + mode), if i.testBit b then pb (30 + (11 + b)) else 1 - pb (30 + (11 + b))) *
          g (3 * (StageB.finalOf mode + i)) =
        ∑ i' ∈ range (2 ^ (5 + mode)), E0 * tab Cc (5 + mode) i' * gR s (3 * (57 + i')) :=
      sum_congr rfl fun i _ => by rw [hfo, hE0]; rfl
    rw [es]
    rcases (show mode = 0 ∨ mode = 1 by omega) with h0 | h0
    · subst h0; simp only [Nat.zero_ne_one, if_false, Nat.cast_zero, zero_mul, add_zero]; ring
    · subst h0; simp only [if_true, Nat.cast_one, one_mul]; ring

end Refine.FunClaim
