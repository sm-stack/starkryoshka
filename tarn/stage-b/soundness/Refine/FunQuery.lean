import Refine.FunClaim

/-!
# The query terms of the functional over `F` (Phase B7c, Leg C)

`queryTerms_spec`: `Functional.queryTerms` adds to `value` the two rounds of
query terms of `FunF.queriesF`, at the row weights `gR s` of the row tables,
the final polynomial entries `colT s` and the row slots of each round.
-/

namespace Refine.FunQuery

open Tarn Tarn.Surface Refine.Exec StageB.Bounds Finset Refine.FunCol Refine.FunRow Refine.FunClaim

attribute [local irreducible] StageB.times StageB.sub StageB.wsub StageB.times1 StageB.sum2 StageB.square
  StageB.triple StageB.mulU

theorem w31 (x : Nat) : wand x 31 = x % 32 := by rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, wand_mask]; rfl
theorem w3 (x : Nat) : wand x 3 = x % 4 := by rw [show (3 : Nat) = 2 ^ 2 - 1 from rfl, wand_mask]; rfl
theorem wa1 (x : Nat) : wand x 1 = x % 2 := by
  have := wand_mask x 1; simpa using this
theorem s5 (x : Nat) : wshr 5 x = x / 32 := wshr_eq _ _ (by decide)
theorem s10 (x : Nat) : wshr 10 x = x / 1024 := wshr_eq _ _ (by decide)
theorem d4 (x : Nat) : wdiv x 4 = x / 4 := by unfold Tarn.wdiv; simp

theorem tRow (k : Nat) : StageB.T.row k = wadd 401 k := rfl
theorem tSum (k : Nat) : StageB.T.sum k = wadd 517 k := rfl
theorem tDp (k : Nat) : StageB.T.dp k = wadd 224 k := rfl
theorem tRate (k : Nat) : StageB.T.rate k = wadd 449 k := rfl
theorem tPoly (k : Nat) : StageB.T.poly k = wadd 96 k := rfl
theorem tPub (k : Nat) : StageB.T.pub k = wadd 14 k := rfl
theorem tPack (k : Nat) : StageB.T.pack k = wadd 453 k := rfl
theorem tDelta : StageB.T.delta = 2 := rfl
theorem tValue : StageB.T.value = 0 := rfl

theorem qOf_le (m r : Nat) : StageB.qOf m r ≤ 21 := by
  unfold StageB.qOf Tarn.choose; split_ifs <;> omega
theorem qOf_and (m r : Nat) : wand (StageB.qOf m r) 31 = StageB.qOf m r := by
  rw [w31]; exact Nat.mod_eq_of_lt (by have := qOf_le m r; omega)
theorem nonce_le (m r : Nat) : StageB.nonceOf m r ≤ 121 := by
  unfold StageB.nonceOf Tarn.choose; split_ifs <;> omega
theorem shift_le (m r : Nat) : StageB.shiftOf m r ≤ 125 := by
  unfold StageB.shiftOf Tarn.choose; split_ifs <;> omega
theorem nT_le (m : Nat) : StageB.nT m ≤ 137 := by
  unfold StageB.nT Tarn.choose; split_ifs <;> omega
theorem nP_le (m : Nat) : StageB.nP m ≤ 646 := by
  unfold StageB.nP Tarn.choose; split_ifs <;> omega

theorem rep_wmul01' {A a k : Nat} {x : F} (ha : Rep A a x) (hk : k ≤ 1) (h1 : 1 ≤ A)
    (hA : A ≤ 0x100000000000000000000) :
    Rep A (wmul k a) (if k = 1 then x else 0) := by
  rw [show wmul k a = wmul a k by unfold Tarn.wmul; rw [Nat.mul_comm]]
  exact rep_wmul01 ha hk h1 hA

theorem ok_blk (c y : Nat) (hc : c = 16 ∨ c = 20 ∨ c = 24 ∨ c = 28) (hy : y < 2) :
    c + y < 6 ∨ (8 ≤ c + y ∧ c + y < 10) ∨ (12 ≤ c + y ∧ c + y < 16) ∨
      (16 ≤ c + y ∧ c + y < 32 ∧ (c + y) % 4 < 2) ∨ (40 ≤ c + y ∧ c + y < 43) := by
  rcases hc with rfl | rfl | rfl | rfl <;> interval_cases y <;> decide

theorem h485 : (453 + 32 : Nat) = 485 := rfl
theorem hpG : StageB.pGamma = 48 := rfl

theorem gR_mod (s : Array Nat) (a : Nat) : gR s (a % 1024) = gR s a := by
  unfold gR
  rw [show a % 1024 % 32 = a % 32 by omega, show a % 1024 / 32 % 32 = a / 32 % 32 by omega]

theorem ch_eq (b r : Nat) (hb : b < 4) (hr : r ≤ 1) :
    Tarn.choose (weq (wadd b (wmul 4 r)) 2) 16 24 = if b + 4 * r = 2 then 16 else 24 := by
  rw [wmul_lit (by omega), wadd_lit (by omega)]
  unfold Tarn.choose Tarn.weq
  by_cases h : b + 4 * r = 2 <;> simp [h]

/-- The first row loop of a round: rows `0..3` and `12..15`. -/
theorem rowsA {x y : Array Nat} {sk s2 : Nat} {cd : Call} (hx : x.size = 682)
    (e : StdDo.run (forIn [:4] x fun h __s =>
      have s := __s
      have s := s.set! (StageB.T.row h)
        (StageB.Functional.mul s2 (StdDo.uncheckedRead s (StageB.T.poly (wadd 64 (wmul 6 h)))))
      have s := s.set! (StageB.T.row (wadd 12 h))
        (StageB.Functional.mul sk (StdDo.uncheckedRead s (StageB.T.rate h)))
      pure (ForInStep.yield s)) cd = .ok y) :
    y.size = 682 ∧ (∀ j, (j < 401 ∨ 405 ≤ j) → (j < 413 ∨ 417 ≤ j) → y[j]! = x[j]!) ∧
      ∀ h < 4, y[401 + h]! = StageB.Functional.mul s2 x[160 + 6 * h]! ∧
        y[413 + h]! = StageB.Functional.mul sk x[449 + h]! := by
  have P := forIn_inv0 (fun i (z : Array Nat) => z.size = 682 ∧
      (∀ j, (j < 401 ∨ 401 + i ≤ j) → (j < 413 ∨ 413 + i ≤ j) → z[j]! = x[j]!) ∧
      ∀ h < i, z[401 + h]! = StageB.Functional.mul s2 x[160 + 6 * h]! ∧
        z[413 + h]! = StageB.Functional.mul sk x[449 + h]!)
    ⟨hx, fun _ _ _ => rfl, fun h hh => absurd hh (Nat.not_lt_zero _)⟩ ?_ e
  case refine_1 =>
    intro i z q hi ⟨z1, z2, z3⟩ hq
    have hq := run_pure_ok hq
    subst hq
    refine ⟨_, rfl, ?_⟩
    have i1 : StageB.T.row i = 401 + i := wadd_lit (by omega)
    have i2 : StageB.T.row (wadd 12 i) = 413 + i := by
      rw [wadd_lit (show 12 + i < 2 ^ 256 by omega), tRow, wadd_lit (by omega)]; omega
    have i3 : StageB.T.poly (wadd 64 (wmul 6 i)) = 160 + 6 * i := by
      rw [wmul_lit (show 6 * i < 2 ^ 256 by omega), wadd_lit (show 64 + 6 * i < 2 ^ 256 by omega), tPoly,
        wadd_lit (by omega)]; omega
    have i4 : StageB.T.rate i = 449 + i := wadd_lit (by omega)
    simp only [read_eq, i1, i2, i3, i4]
    refine ⟨by simp only [Exec.size_set, z1], fun j j1 j2 => ?_, fun h hh => ?_⟩
    · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), z2 j (by omega) (by omega)]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hh with hh | rfl
      · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega),
          get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega)]
        exact z3 h hh
      · rw [get_set_ne _ _ _ _ (by omega), get_set_eq _ _ _ (by omega), get_set_eq _ _ _ (by
          simp only [Exec.size_set]; omega), get_set_ne _ _ _ _ (by omega), z2 _ (by omega) (by omega),
          z2 _ (by omega) (by omega)]
        exact ⟨rfl, rfl⟩
  exact P

/-- The second row loop of a round: rows `4, 5, 8, 9` and the column-sum rows `16..31`. -/
theorem rowsB {x y : Array Nat} {s1 s3 r : Nat} {cd : Call} (hx : x.size = 682) (hr : r ≤ 1)
    (e : StdDo.run (forIn [:2] x fun h __s =>
      have s := __s
      have s := s.set! (StageB.T.row (wadd 4 h))
        (StageB.Functional.mul s3 (StdDo.uncheckedRead s (StageB.T.poly (wadd 96 h))))
      have s := s.set! (StageB.T.row (wadd 8 h))
        (StageB.Functional.mul s1 (StdDo.uncheckedRead s (StageB.T.poly (wadd 102 h))))
      do
      let __s ← forIn [:4] s fun b __s =>
        have s := __s
        have s := s.set! (StageB.T.row (wadd (wadd 16 (wmul 4 b)) h))
          (StageB.Functional.mul (StdDo.uncheckedRead s (StageB.T.dp (wmul 12 b)))
            (StdDo.uncheckedRead s (StageB.T.sum (wadd (Tarn.choose (weq (wadd b (wmul 4 r)) 2) 16 24) h))))
        pure (ForInStep.yield s)
      have s : Array Nat := __s
      pure (ForInStep.yield s)) cd = .ok y) :
    y.size = 682 ∧ (∀ j, (j < 405 ∨ 407 ≤ j) → (j < 409 ∨ 411 ≤ j) → (j < 417 ∨ 433 ≤ j) → y[j]! = x[j]!) ∧
      ∀ h < 2, y[405 + h]! = StageB.Functional.mul s3 x[192 + h]! ∧
        y[409 + h]! = StageB.Functional.mul s1 x[198 + h]! ∧
        ∀ b < 4, y[417 + 4 * b + h]! =
          StageB.Functional.mul x[224 + 12 * b]! x[517 + (if b + 4 * r = 2 then 16 else 24) + h]! := by
  have P := forIn_inv0 (fun i (z : Array Nat) => z.size = 682 ∧
      (∀ j, (∀ h < i, j ≠ 405 + h ∧ j ≠ 409 + h ∧ ∀ b < 4, j ≠ 417 + 4 * b + h) → z[j]! = x[j]!) ∧
      ∀ h < i, z[405 + h]! = StageB.Functional.mul s3 x[192 + h]! ∧
        z[409 + h]! = StageB.Functional.mul s1 x[198 + h]! ∧
        ∀ b < 4, z[417 + 4 * b + h]! =
          StageB.Functional.mul x[224 + 12 * b]! x[517 + (if b + 4 * r = 2 then 16 else 24) + h]!)
    ⟨hx, fun _ _ => rfl, fun h hh => absurd hh (Nat.not_lt_zero _)⟩ ?_ e
  case refine_1 =>
    intro i z q hi ⟨z1, z2, z3⟩ hq
    have i1 : StageB.T.row (wadd 4 i) = 405 + i := by
      rw [wadd_lit (show 4 + i < 2 ^ 256 by omega), tRow, wadd_lit (by omega)]; omega
    have i2 : StageB.T.row (wadd 8 i) = 409 + i := by
      rw [wadd_lit (show 8 + i < 2 ^ 256 by omega), tRow, wadd_lit (by omega)]; omega
    have i3 : StageB.T.poly (wadd 96 i) = 192 + i := by
      rw [wadd_lit (show 96 + i < 2 ^ 256 by omega), tPoly, wadd_lit (by omega)]; omega
    have i4 : StageB.T.poly (wadd 102 i) = 198 + i := by
      rw [wadd_lit (show 102 + i < 2 ^ 256 by omega), tPoly, wadd_lit (by omega)]; omega
    obtain ⟨y0, hy0, hq⟩ := run_bind_ok hq
    have hq := run_pure_ok hq
    subst hq
    refine ⟨_, rfl, ?_⟩
    simp only [read_eq, i1, i2, i3, i4] at hy0
    generalize hz0 : ((z.set! (405 + i) (StageB.Functional.mul s3 z[192 + i]!)).set! (409 + i)
      (StageB.Functional.mul s1 (z.set! (405 + i) (StageB.Functional.mul s3 z[192 + i]!))[198 + i]!)) = z0 at hy0
    have z0s : z0.size = 682 := by rw [← hz0]; simp only [Exec.size_set, z1]
    have z0x : ∀ j, (∀ h < i, j ≠ 405 + h ∧ j ≠ 409 + h ∧ ∀ b < 4, j ≠ 417 + 4 * b + h) →
        j ≠ 405 + i → j ≠ 409 + i → z0[j]! = x[j]! := fun j hj a1 a2 => by
      rw [← hz0, get_set_ne _ _ _ _ (Ne.symm a2), get_set_ne _ _ _ _ (Ne.symm a1), z2 j hj]
    have Q := forIn_inv0 (fun bb (w : Array Nat) => w.size = 682 ∧
        (∀ j, (∀ b < bb, j ≠ 417 + 4 * b + i) → w[j]! = z0[j]!) ∧
        ∀ b < bb, w[417 + 4 * b + i]! =
          StageB.Functional.mul x[224 + 12 * b]! x[517 + (if b + 4 * r = 2 then 16 else 24) + i]!)
      ⟨z0s, fun _ _ => rfl, fun b hb => absurd hb (Nat.not_lt_zero _)⟩ ?_ hy0
    case refine_1 =>
      intro b w q hb ⟨w1', w2, w3'⟩ hq
      have hq := run_pure_ok hq
      subst hq
      refine ⟨_, rfl, ?_⟩
      have j1 : StageB.T.row (wadd (wadd 16 (wmul 4 b)) i) = 417 + 4 * b + i := by
        rw [wmul_lit (show 4 * b < 2 ^ 256 by omega), wadd_lit (show 16 + 4 * b < 2 ^ 256 by omega),
          wadd_lit (show 16 + 4 * b + i < 2 ^ 256 by omega), tRow, wadd_lit (by omega)]; omega
      have j2 : StageB.T.dp (wmul 12 b) = 224 + 12 * b := by
        rw [wmul_lit (show 12 * b < 2 ^ 256 by omega), tDp, wadd_lit (by omega)]
      have j3 : StageB.T.sum (wadd (Tarn.choose (weq (wadd b (wmul 4 r)) 2) 16 24) i) =
          517 + (if b + 4 * r = 2 then 16 else 24) + i := by
        rw [ch_eq b r (by omega) hr, wadd_lit (by split_ifs <;> omega), tSum, wadd_lit (by split_ifs <;> omega)]
        omega
      simp only [read_eq, j1, j2, j3]
      have r1 : w[224 + 12 * b]! = x[224 + 12 * b]! := by
        rw [w2 _ (fun b' _ => by omega), z0x _ (fun h' _ => ⟨by omega, by omega, fun b' _ => by omega⟩)
          (by omega) (by omega)]
      have r2 : w[517 + (if b + 4 * r = 2 then 16 else 24) + i]! =
          x[517 + (if b + 4 * r = 2 then 16 else 24) + i]! := by
        rw [w2 _ (fun b' _ => by split_ifs <;> omega), z0x _ (fun h' _ => ⟨by split_ifs <;> omega,
          by split_ifs <;> omega, fun b' _ => by split_ifs <;> omega⟩) (by split_ifs <;> omega)
          (by split_ifs <;> omega)]
      refine ⟨by simp only [Exec.size_set, w1'], fun j hj => ?_, fun b' hb' => ?_⟩
      · rw [get_set_ne _ _ _ _ (Ne.symm (hj b (by omega))), w2 j (fun b'' hb'' => hj b'' (by omega))]
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hb' with hb' | rfl
        · rw [get_set_ne _ _ _ _ (by omega)]; exact w3' b' hb'
        · rw [get_set_eq _ _ _ (by omega), r1, r2]
    obtain ⟨y1, y2, y3⟩ := Q
    refine ⟨y1, fun j hj => ?_, fun h hh => ?_⟩
    · rw [y2 j (fun b hb => (hj i (by omega)).2.2 b hb), z0x j (fun h hh' => hj h (by omega))
        (hj i (by omega)).1 (hj i (by omega)).2.1]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hh with hh | rfl
      · rw [y2 _ (fun b hb => by omega), y2 _ (fun b hb => by omega), ← hz0, get_set_ne _ _ _ _ (by omega),
          get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega)]
        refine ⟨(z3 h hh).1, (z3 h hh).2.1, fun b hb => ?_⟩
        rw [y2 _ (fun b' hb' => by omega), ← hz0, get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega)]
        exact (z3 h hh).2.2 b hb
      · refine ⟨?_, ?_, fun b hb => y3 b hb⟩
        · rw [y2 _ (fun b hb => by omega), ← hz0, get_set_ne _ _ _ _ (by omega), get_set_eq _ _ _ (by omega),
            z2 _ (fun h' _ => ⟨by omega, by omega, fun b' _ => by omega⟩)]
        · rw [y2 _ (fun b hb => by omega), ← hz0, get_set_eq _ _ _ (by simp only [Exec.size_set]; omega),
            get_set_ne _ _ _ _ (by omega), z2 _ (fun h' _ => ⟨by omega, by omega, fun b' _ => by omega⟩)]
  obtain ⟨p1, p2, p3⟩ := P
  exact ⟨p1, fun j a1 a2 a3 => p2 j (fun h hh => ⟨by omega, by omega, fun b hb => by omega⟩), p3⟩

/-- What `queryTerms` reads: the state left by `columnSums`, `rowTable` and
`claimTerms`. -/
structure QInp (s : Array Nat) (mode : Nat) (w1 : F) : Prop where
  size : s.size = 682
  hmode : mode ≤ 1
  delta : Lim 0xffffffff00000001 s[2]!
  poly : ∀ q < 128, Lim 0x10000000000000000 s[96 + q]!
  pub : ∀ i < 69, Lim 0xffffffff00000001 s[14 + i]!
  dp : ∀ c < 65, Rep 0xffffffff00000001 s[224 + c]! (toF s[2]! ^ c)
  pack : ∀ y < 32, Lim (2 + 5 * 0xffffffff00000001) s[453 + y]! ∧ Lim (2 + 5 * 0xffffffff00000001) s[485 + y]!
  rate : ∀ k < 4, Rep (7 * 0x10000000000000000) s[449 + k]! (FunF.rate (colT s) k)
  col : ∀ n h, (n = 8 ∨ n = 12 ∨ n = 32 ∨ n = 48) → h < 2 →
    Rep (1 + 9 * 0xffffffff00000001) s[517 + 2 * n + h]! (FunF.colSum (toF s[2]!) (colT s) n h)
  dig : ∀ n ≤ 32, Rep (1 + 32 * 0xffffffff00000001) s[649 + n]! (FunF.digSum (colT s) n)
  hi : ∀ k, 40 ≤ k → k < 43 →
    Rep 0xffffffff00000001 s[401 + k]! (FunF.rowv mode 0 (fun k => toF s[14 + k]!) (toF s[2]!) w1 (colT s) k)

theorem rowv_hi (m r : Nat) (pb : Nat → F) (δ w1 : F) (T : Nat → F) (k : Nat) (hk : 40 ≤ k) :
    FunF.rowv m r pb δ w1 T k = FunF.rowv m 0 pb δ w1 T k := by
  unfold FunF.rowv
  simp only [show ¬ k < 4 by omega, show ¬ k < 6 by omega, show ¬ k < 8 by omega, show ¬ k < 10 by omega,
    show ¬ k < 12 by omega, show ¬ k < 16 by omega, show ¬ k < 32 by omega, if_false]

/-- The row slots of a round, from the two row loops. -/
theorem round_rows {s x S1 S2 : Array Nat} {mode r sk s1 s2 s3 : Nat} {w1 : F} (H : QInp s mode w1)
    (hr : r ≤ 1) (xs : ∀ j, (j < 401 ∨ 433 ≤ j) → x[j]! = s[j]!)
    (hsk : Rep 0xffffffff00000001 sk (toF s[2]! ^ (32 + 16 * r)))
    (hs1 : Rep 0xffffffff00000001 s1 (toF s[2]! ^ (32 + 16 * r + 1)))
    (hs2 : Rep 0xffffffff00000001 s2 (toF s[2]! ^ (32 + 16 * r + 2)))
    (hs3 : Rep 0xffffffff00000001 s3 (toF s[2]! ^ (32 + 16 * r + 3)))
    (a2 : ∀ j, (j < 401 ∨ 405 ≤ j) → (j < 413 ∨ 417 ≤ j) → S1[j]! = x[j]!)
    (a3 : ∀ h < 4, S1[401 + h]! = StageB.Functional.mul s2 x[160 + 6 * h]! ∧
        S1[413 + h]! = StageB.Functional.mul sk x[449 + h]!)
    (b2 : ∀ j, (j < 405 ∨ 407 ≤ j) → (j < 409 ∨ 411 ≤ j) → (j < 417 ∨ 433 ≤ j) → S2[j]! = S1[j]!)
    (b3 : ∀ h < 2, S2[405 + h]! = StageB.Functional.mul s3 S1[192 + h]! ∧
        S2[409 + h]! = StageB.Functional.mul s1 S1[198 + h]! ∧
        ∀ b < 4, S2[417 + 4 * b + h]! =
          StageB.Functional.mul S1[224 + 12 * b]! S1[517 + (if b + 4 * r = 2 then 16 else 24) + h]!) :
    (∀ j, (j < 401 ∨ 433 ≤ j) → S2[j]! = s[j]!) ∧
      ∀ k, (k < 6 ∨ (8 ≤ k ∧ k < 10) ∨ (12 ≤ k ∧ k < 16) ∨ (16 ≤ k ∧ k < 32 ∧ k % 4 < 2) ∨
        (40 ≤ k ∧ k < 43)) →
        Rep 0xffffffff00000001 S2[401 + k]!
          (FunF.rowv mode r (fun k => toF s[14 + k]!) (toF s[2]!) w1 (colT s) k) := by
  have fr : ∀ j, (j < 401 ∨ 433 ≤ j) → S2[j]! = s[j]! := fun j hj => by
    rw [b2 j (by omega) (by omega) (by omega), a2 j (by omega) (by omega), xs j hj]
  have hT : ∀ q < 128, Rep 0x10000000000000000 s[96 + q]! (colT s q) := fun q hq => ⟨H.poly q hq, rfl⟩
  refine ⟨fr, fun k hk => ?_⟩
  rcases hk with hk | ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2, k3⟩ | ⟨k1, k2⟩
  · rcases (show k < 4 ∨ (4 ≤ k ∧ k < 6) by omega) with hk | ⟨k1, k2⟩
    · rw [b2 _ (by omega) (by omega) (by omega), (a3 k hk).1, xs _ (by omega)]
      have t := hT (64 + 6 * k) (by omega)
      rw [show 96 + (64 + 6 * k) = 160 + 6 * k by omega] at t
      refine (rep_times hs2 t (by norm_num) (by norm_num)).congr ?_
      unfold FunF.rowv; simp only [hk, if_true]
    · obtain ⟨h, rfl⟩ : ∃ h, k = 4 + h := ⟨k - 4, by omega⟩
      rw [show 401 + (4 + h) = 405 + h by omega, (b3 h (by omega)).1, a2 _ (by omega) (by omega),
        xs _ (by omega)]
      have t := hT (96 + h) (by omega)
      rw [show 96 + (96 + h) = 192 + h by omega] at t
      refine (rep_times hs3 t (by norm_num) (by norm_num)).congr ?_
      unfold FunF.rowv
      simp only [show ¬ 4 + h < 4 by omega, show 4 + h < 6 by omega, if_true, if_false,
        show 4 + h - 4 = h by omega]
  · obtain ⟨h, rfl⟩ : ∃ h, k = 8 + h := ⟨k - 8, by omega⟩
    rw [show 401 + (8 + h) = 409 + h by omega, (b3 h (by omega)).2.1, a2 _ (by omega) (by omega),
      xs _ (by omega)]
    have t := hT (102 + h) (by omega)
    rw [show 96 + (102 + h) = 198 + h by omega] at t
    refine (rep_times hs1 t (by norm_num) (by norm_num)).congr ?_
    unfold FunF.rowv
    simp only [show ¬ 8 + h < 4 by omega, show ¬ 8 + h < 6 by omega, show ¬ 8 + h < 8 by omega,
      show 8 + h < 10 by omega, if_true, if_false, show 8 + h - 8 = h by omega]
  · obtain ⟨h, rfl⟩ : ∃ h, k = 12 + h := ⟨k - 12, by omega⟩
    rw [b2 _ (by omega) (by omega) (by omega), show 401 + (12 + h) = 413 + h by omega, (a3 h (by omega)).2,
      xs _ (by omega)]
    refine (rep_times hsk (H.rate h (by omega)) (by norm_num) (by norm_num)).congr ?_
    unfold FunF.rowv
    simp only [show ¬ 12 + h < 4 by omega, show ¬ 12 + h < 6 by omega, show ¬ 12 + h < 8 by omega,
      show ¬ 12 + h < 10 by omega, show ¬ 12 + h < 12 by omega, show 12 + h < 16 by omega, if_true, if_false,
      show 12 + h - 12 = h by omega]
  · obtain ⟨b, h, hb, hh, rfl⟩ : ∃ b h, b < 4 ∧ h < 2 ∧ k = 16 + 4 * b + h :=
      ⟨(k - 16) / 4, k % 4, by omega, k3, by omega⟩
    rw [show 401 + (16 + 4 * b + h) = 417 + 4 * b + h by omega, (b3 h hh).2.2 b hb,
      a2 _ (by omega) (by omega), xs _ (by omega), a2 _ (by split_ifs <;> omega) (by split_ifs <;> omega),
      xs _ (by split_ifs <;> omega)]
    have hc : Rep (1 + 9 * 0xffffffff00000001) s[517 + (if b + 4 * r = 2 then 16 else 24) + h]!
        (FunF.colSum (toF s[2]!) (colT s) (if b + 4 * r = 2 then 8 else 12) h) := by
      by_cases hb2 : b + 4 * r = 2
      · simp only [hb2, if_true]; exact H.col 8 h (by omega) hh
      · simp only [hb2, if_false]; exact H.col 12 h (by omega) hh
    refine (rep_times (H.dp (12 * b) (by omega)) hc (by norm_num) (by norm_num)).congr ?_
    unfold FunF.rowv
    simp only [show ¬ 16 + 4 * b + h < 4 by omega, show ¬ 16 + 4 * b + h < 6 by omega,
      show ¬ 16 + 4 * b + h < 8 by omega, show ¬ 16 + 4 * b + h < 10 by omega,
      show ¬ 16 + 4 * b + h < 12 by omega, show ¬ 16 + 4 * b + h < 16 by omega,
      show 16 + 4 * b + h < 32 by omega, if_true, if_false,
      show (16 + 4 * b + h - 16) / 4 = b by omega, show (16 + 4 * b + h - 16) % 4 = h by omega]
  · rw [fr _ (by omega), rowv_hi _ _ _ _ _ _ _ k1]
    exact H.hi k k1 k2

theorem rowStart_le (m r : Nat) : FunF.rowStart m r ≤ 1982 := by
  unfold FunF.rowStart; have := nP_le m; have := qOf_le m 0; split_ifs <;> omega
theorem fStart_le (m r : Nat) (hm : m ≤ 1) : FunF.fStart m r ≤ 452 := by
  unfold FunF.fStart; have := nT_le m
  have : StageB.qOf m 0 * (11 + m + 3) ≤ 21 * 15 :=
    Nat.mul_le_mul (qOf_le m 0) (by omega)
  split_ifs <;> omega

theorem queryTerms_spec {s s' : Array Nat} {mode w0 : Nat} {w1 W0 : F} {cd : Call}
    (H : QInp s mode w1) (hw0 : Rep 0xffffffff00000001 w0 W0)
    (e : StageB.Functional.queryTerms s mode w0 cd = .ok s') :
    s'.size = 682 ∧ (∀ j, j ≠ 0 → (j < 401 ∨ 433 ≤ j) → s'[j]! = s[j]!) ∧
      ∃ acc, Rep (49 * 0xffffffff00000001) acc
        (∑ r ∈ range 2, ((∑ j ∈ range (StageB.qOf mode r),
          FunF.queryF mode r (fun k => toF s[14 + k]!) (toF s[2]!) w1 W0 (gR s) (colT s) j) +
          FunF.roundEndF mode r (fun k => toF s[14 + k]!) (toF s[2]!) w1 W0 (gR s) (colT s))) ∧
        s'[0]! = wadd s[0]! acc := by
  set δ := toF s[2]!
  set pb : Nat → F := fun k => toF s[14 + k]! with hpbd
  set T := colT s
  set g := gR s
  set RF : Nat → F := fun r => (∑ j ∈ range (StageB.qOf mode r), FunF.queryF mode r pb δ w1 W0 g T j) +
     FunF.roundEndF mode r pb δ w1 W0 g T with hRF
  have hm := H.hmode
  have hd : Rep 0xffffffff00000001 s[2]! δ := ⟨H.delta, rfl⟩
  have hT : ∀ q < 128, Rep 0x10000000000000000 s[96 + q]! (T q) := fun q hq => ⟨H.poly q hq, rfl⟩
  have hpb : ∀ k < 69, Rep 0xffffffff00000001 s[14 + k]! (pb k) := fun k hk => ⟨H.pub k hk, rfl⟩
  have hgR : ∀ a, Rep 0xffffffff00000001 (StageB.times s[453 + a % 32]! s[485 + a / 32 % 32]!) (g a) :=
    fun a => rep_gR H.pack a
  have hdp : ∀ c < 65, Rep 0xffffffff00000001 s[224 + c]! (δ ^ c) := H.dp
  have hrate : ∀ k < 4, Rep (7 * 0x10000000000000000) s[449 + k]! (FunF.rate T k) := H.rate
  have hcol : ∀ n h, (n = 8 ∨ n = 12 ∨ n = 32 ∨ n = 48) → h < 2 →
      Rep (1 + 9 * 0xffffffff00000001) s[517 + 2 * n + h]! (FunF.colSum δ T n h) := H.col
  have hdig : ∀ n ≤ 32, Rep (1 + 32 * 0xffffffff00000001) s[649 + n]! (FunF.digSum T n) := H.dig
  have hgm : ∀ a, g (a % 1024) = g a := gR_mod s
  unfold StageB.Functional.queryTerms at e
  obtain ⟨A, h1, e⟩ := run_bind_ok e
  have P := forIn_inv0 (fun r (st : Array Nat × Nat × Nat × Nat × Nat) =>
      st.1.size = 682 ∧ (∀ j, (j < 401 ∨ 433 ≤ j) → st.1[j]! = s[j]!) ∧
      Rep ((1 + 24 * r) * 0xffffffff00000001) st.2.2.1 (∑ r' ∈ range r, RF r') ∧
      (r ≤ 1 → Rep 0xffffffff00000001 st.2.1 (W0 * δ ^ FunF.wStart mode r) ∧
        st.2.2.2.1 = FunF.rowStart mode r ∧ st.2.2.2.2 = FunF.fStart mode r))
    ⟨H.size, fun _ _ => rfl, by simpa using rep_zero.mono (show 1 ≤ 0xffffffff00000001 by norm_num),
      fun _ => ⟨by simpa [FunF.wStart] using hw0,
        by simp only [FunF.rowStart, if_true, Nat.add_zero]; exact wmul_lit (by have := nP_le mode; omega),
        by simp only [FunF.fStart, if_true, Nat.add_zero]⟩⟩ ?_ h1
  case refine_1 =>
    intro r ⟨x, w, acc, row, f⟩ q hr ⟨xz, xs, hacc, hwrf⟩ hq
    obtain ⟨hw, hrow0, hf0⟩ := hwrf (by omega)
    dsimp only at xz xs hacc hw hrow0 hf0
    obtain ⟨S1, hS1, hq⟩ := run_bind_ok hq
    obtain ⟨a1, a2, a3⟩ := rowsA xz hS1
    obtain ⟨S2, hS2, hq⟩ := run_bind_ok hq
    obtain ⟨b1, b2, b3⟩ := rowsB a1 (show r ≤ 1 by omega) hS2
    obtain ⟨J, hJ, hq⟩ := run_bind_ok hq
    have hq := run_pure_ok hq
    subst hq
    refine ⟨_, rfl, ?_⟩
    have he : wadd 32 (wmul 16 r) = 32 + 16 * r := by
      rw [wmul_lit (show 16 * r < 2 ^ 256 by omega), wadd_lit (by omega)]
    have rdp : ∀ c, c < 65 → Rep 0xffffffff00000001 x[224 + c]! (δ ^ c) := fun c hc => by
      rw [xs _ (by omega)]; exact H.dp c hc
    obtain ⟨fr, hR⟩ := round_rows H (show r ≤ 1 by omega) xs
      (by rw [read_eq, he, tDp, wadd_lit (by omega)]; exact rdp _ (by omega))
      (by rw [read_eq, he, wadd_lit (show 32 + 16 * r + 1 < 2 ^ 256 by omega), tDp, wadd_lit (by omega)];
          exact rdp _ (by omega))
      (by rw [read_eq, he, wadd_lit (show 32 + 16 * r + 2 < 2 ^ 256 by omega), tDp, wadd_lit (by omega)];
          exact rdp _ (by omega))
      (by rw [read_eq, he, wadd_lit (show 32 + 16 * r + 3 < 2 ^ 256 by omega), tDp, wadd_lit (by omega)];
          exact rdp _ (by omega))
      a2 a3 b2 b3
    have hR' : ∀ k, (k < 6 ∨ (8 ≤ k ∧ k < 10) ∨ (12 ≤ k ∧ k < 16) ∨ (16 ≤ k ∧ k < 32 ∧ k % 4 < 2) ∨
        (40 ≤ k ∧ k < 43)) → Rep 0xffffffff00000001 S2[401 + k]! (FunF.rowv mode r pb δ w1 T k) := hR
    clear hR
    rw [qOf_and] at hJ
    have hga : StageB.T.pub (wadd StageB.pGamma r) = 14 + (48 + r) := by
      rw [show StageB.pGamma = 48 from rfl, wadd_lit (show 48 + r < 2 ^ 256 by omega), tPub,
        wadd_lit (by omega)]
    have rga : Rep 0xffffffff00000001 S2[14 + (48 + r)]! (pb (48 + r)) := by
      rw [fr _ (by omega)]; exact hpb _ (by omega)
    have PJ := forIn_inv0 (fun j (st : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) =>
        Rep 0xffffffff00000001 st.1 (W0 * δ ^ (FunF.wStart mode r + (32 + 16 * r + 4) * j)) ∧
        Rep ((1 + 24 * r + j) * 0xffffffff00000001) st.2.1
          (∑ r' ∈ range r, RF r' + ∑ j' ∈ range j, FunF.queryF mode r pb δ w1 W0 g T j') ∧
        st.2.2.1 = FunF.rowStart mode r + 2 * j ∧
        st.2.2.2.1 = FunF.fStart mode r + (11 + mode + 3 + r) * j ∧
        st.2.2.2.2.1 = 4 * StageB.nonceOf mode r + 1 + j ∧
        Rep 0xffffffff00000001 st.2.2.2.2.2.1 (FunF.powR r pb j) ∧
        Rep ((1 + j) * 0xffffffff00000001) st.2.2.2.2.2.2.1 (∑ j' ∈ range j, FunF.powR r pb j' *
          FunF.gg g (3 * (StageB.shiftOf mode r + j' / 4)) * FunF.rate T (j' % 4)) ∧
        Rep ((1 + j) * 0xffffffff00000001) st.2.2.2.2.2.2.2
          (∑ j' ∈ range j, FunF.powR r pb j' * FunF.gg g (FunF.rowStart mode r + 2 * j' + 1)))
      ⟨by simpa using hw, by simpa using hacc, by simpa using hrow0, by simpa using hf0,
        by rw [wmul_lit (by have := nonce_le mode r; omega), wadd_lit (by have := nonce_le mode r; omega)],
        ?_, by simpa using rep_zero.mono (show 1 ≤ 0xffffffff00000001 by norm_num),
        by simpa using rep_zero.mono (show 1 ≤ 0xffffffff00000001 by norm_num)⟩ ?_ hJ
    case refine_1 =>
      simp only [read_eq, hga]
      unfold Tarn.choose FunF.powR FunF.pubR
      simp only [Algebra.algebraMap_self, RingHom.id_apply, pow_zero, mul_one]
      split_ifs
      · exact rep_times rga rga (by norm_num) (by norm_num)
      · exact rga
    case refine_2 =>
      intro j ⟨w', acc', row', f', dr', pw', sh', fo'⟩ q hj ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ hq
      dsimp only at g1 g2 g3 g4 g5 g6 g7 g8
      have hq := run_pure_ok hq
      subst hq
      refine ⟨_, rfl, ?_⟩
      have hq21 := qOf_le mode r
      have hrb : row' < 2100 := by have := rowStart_le mode r; omega
      have hfb : f' < 1000 := by
        have := fStart_le mode r hm
        have : (11 + mode + 3 + r) * j ≤ 16 * 21 := Nat.mul_le_mul (by omega) (by omega)
        omega
      have hdb : dr' < 600 := by have := nonce_le mode r; omega
      have hsb := shift_le mode r
      simp (disch := omega) only [read_eq, tRow, tSum, tDp, tRate, tPoly, tPub, tPack, tDelta, w31, w3, wa1,
        s5, s10, d4, wadd_lit, wmul_lit, Nat.add_zero, fr, xs, h485, hpG]
      have e1 : (32 + 16 * r + 1) < 65 := by omega
      have rA : Rep (1 + 9 * 0xffffffff00000001) s[517 + (65 + 32 * r)]!
          (FunF.colSum δ T (32 + 16 * r) 1) := by
        have := hcol (32 + 16 * r) 1 (by omega) (by omega)
        rwa [show 517 + 2 * (32 + 16 * r) + 1 = 517 + (65 + 32 * r) by omega] at this
      have rD32 : Rep (1 + 32 * 0xffffffff00000001) s[517 + 164]! (FunF.digSum T 32) := hdig 32 le_rfl
      have rDl : Rep (1 + 32 * 0xffffffff00000001) s[517 + (132 + (11 + mode))]! (FunF.digSum T (11 + mode)) := by
        have := hdig (11 + mode) (by omega)
        rwa [show 649 + (11 + mode) = 517 + (132 + (11 + mode)) by omega] at this
      have atF := rep_wadd rA (rep_times (hdp (32 + 16 * r) (by omega))
        (rep_triple (hT 107 (by decide)) (hT 109 (by decide)) (hT 111 (by decide))) (by norm_num) (by norm_num))
        (by norm_num)
      have atT := rep_wsub (rep_times (hdp (32 + 16 * r + 1) (by omega)) (hT 1 (by decide)) (by norm_num)
        (by norm_num)) (rep_wadd (rep_times (hdp (32 + 16 * r + 2) (by omega)) rD32 (by norm_num) (by norm_num))
          (rep_times (hdp (32 + 16 * r + 3) (by omega)) rDl (by norm_num) (by norm_num)) (by norm_num))
        (by norm_num) (by norm_num)
      have rw0 := hR' (dr' % 4) (by omega)
      have rw4 := hR' (4 + (3 * f' + 2) / 1024 % 2) (by omega)
      have rw8 := hR' (8 + (3 * (f' + (11 + mode) + 2 + r) + 2) / 1024 % 2) (by omega)
      have rw12 := hR' (12 + j % 4) (by omega)
      have rw16 := hR' (16 + 3 * f' / 1024 % 2) (ok_blk _ _ (by omega) (Nat.mod_lt _ (by decide)))
      have rw20 := hR' (20 + (3 * f' + 3) / 1024 % 2) (ok_blk _ _ (by omega) (Nat.mod_lt _ (by decide)))
      have rw24 := hR' (24 + (3 * f' + 6) / 1024 % 2) (ok_blk _ _ (by omega) (Nat.mod_lt _ (by decide)))
      have rw28 := hR' (28 + (3 * f' + 9) / 1024 % 2) (ok_blk _ _ (by omega) (Nat.mod_lt _ (by decide)))
      have v1 := rep_sum2 (hgR row') atF (hgR (row' + 1)) atT (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
      have v2 := rep_sum2 (hgR (3 * (dr' / 4) + 2)) rw0 (hgR (3 * f' + 2)) rw4 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have m1 := rep_sum2 (hgR (3 * (f' + (11 + mode) + 2 + r) + 2)) rw8 (hgR (3 * (StageB.shiftOf mode r + j / 4)))
        rw12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have m2 := rep_sum2 (hgR (3 * f')) rw16 (hgR (3 * f' + 3)) rw20 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
      have m3 := rep_sum2 (hgR (3 * f' + 6)) rw24
        (rep_wmul01' (hgR (3 * f' + 9)) (show r ≤ 1 by omega) (by norm_num) (by norm_num)) rw28
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have vm := rep_times g1 (rep_sub (rep_wadd v1 v2 (by norm_num)) (rep_wadd (rep_wadd m1 m2 (by norm_num)) m3
        (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
      have ac := rep_wadd g2 vm (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _
        (show 1 + 24 * r + j ≤ 46 by omega)) _) (by norm_num))
      have sh := rep_wadd g7 (rep_times (rep_times g6 (hgR (3 * (StageB.shiftOf mode r + j / 4))) (by norm_num)
        (by norm_num)) (hrate (j % 4) (by omega)) (by norm_num) (by norm_num))
        (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (show 1 + j ≤ 22 by omega)) _) (by norm_num))
      have fo := rep_wadd g8 (rep_times g6 (hgR (row' + 1)) (by norm_num) (by norm_num))
        (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (show 1 + j ≤ 22 by omega)) _) (by norm_num))
      have pw := rep_times g6 (hpb (48 + r) (by omega))
        (by norm_num) (by norm_num)
      have ww := rep_times g1 (rep_times (hdp (32 + 16 * r + 3) (by omega)) hd (by norm_num) (by norm_num))
        (by norm_num) (by norm_num)
      refine ⟨ww.congr ?_, (ac.mono (le_of_eq (by ring))).congr ?_, by omega, by rw [g4]; ring, by omega,
        pw.congr ?_, (sh.mono (le_of_eq (by ring))).congr ?_, (fo.mono (le_of_eq (by ring))).congr ?_⟩
      · rw [show FunF.wStart mode r + (32 + 16 * r + 4) * (j + 1) =
          (FunF.wStart mode r + (32 + 16 * r + 4) * j) + (32 + 16 * r + 3) + 1 by ring]
        simp only [pow_add, pow_one]; ring
      · rw [sum_range_succ, ← add_assoc]
        subst g3 g4 g5
        have hif : ∀ A B : F, (if r = 1 then A else 0) * B = if r = 0 then 0 else A * B := fun A B => by
          rcases (show r = 0 ∨ r = 1 by omega) with h | h <;> simp [h]
        rw [hif]
        unfold FunF.queryF
        simp only [FunF.gg, FunF.blk, hgm]
        ring
      · unfold FunF.powR FunF.pubR
        simp only [Algebra.algebraMap_self, RingHom.id_apply, pow_succ]
        ring
      · rw [sum_range_succ]; simp only [FunF.gg, hgm]
      · rw [sum_range_succ, g3]; simp only [FunF.gg, hgm]
    obtain ⟨j1, j2, j3, j4, j5, j6, j7, j8⟩ := PJ
    have hq21 := qOf_le mode r
    have hrs := rowStart_le mode r
    have hnb := nonce_le mode r
    have hw141 : wsub 141 r = 141 - r := by unfold Tarn.wsub; omega
    have hch : Tarn.choose mode 143 (141 - r) = 132 + (if mode = 0 then 9 - r else 11) := by
      unfold Tarn.choose; split_ifs <;> omega
    simp only [hw141, hch]
    have hnn : (if mode = 0 then 9 - r else 11) ≤ 11 := by split_ifs <;> omega
    generalize hn : (if mode = 0 then 9 - r else 11) = n at hnn ⊢
    simp (disch := omega) only [read_eq, tRow, tSum, tDp, tPoly, tPack, tDelta, w31,
      s5, d4, wadd_lit, wmul_lit, Nat.add_zero, fr, xs, h485]
    have hhi : ∀ k, 40 ≤ k → k < 43 → Rep 0xffffffff00000001 s[401 + k]! (FunF.rowv mode r pb δ w1 T k) :=
      fun k a b => (H.hi k a b).congr (rowv_hi _ _ _ _ _ _ _ a).symm
    have rD32 : Rep (1 + 32 * 0xffffffff00000001) s[517 + 164]! (FunF.digSum T 32) := hdig 32 le_rfl
    have rDn : Rep (1 + 32 * 0xffffffff00000001) s[517 + (132 + n)]! (FunF.digSum T n) := by
      have := hdig n (by omega)
      rwa [show 649 + n = 517 + (132 + n) by omega] at this
    have hq1 : (1 + StageB.qOf mode r) * 0xffffffff00000001 ≤ 0xffffffff0000000101 :=
      Nat.le_trans (Nat.mul_le_mul_right _ (show 1 + StageB.qOf mode r ≤ 22 by omega)) (by norm_num)
    have a1 := rep_wadd (rep_wadd j2 (rep_times (hhi (40 + r) (by omega) (by omega)) j7 (by norm_num)
      (Nat.le_trans hq1 (by norm_num))) (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _
        (show 1 + 24 * r + StageB.qOf mode r ≤ 46 by omega)) _) (by norm_num)))
      (rep_times (hhi 42 (by omega) (by omega)) (rep_sub rep_zero j8 (by norm_num) hq1) (by norm_num)
        (by norm_num)) (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _
        (show 1 + 24 * r + StageB.qOf mode r ≤ 46 by omega)) _) _) (by norm_num))
    have tl := rep_times j1 (rep_wadd (rep_times (hgR (3 * StageB.nonceOf mode r + 2)) (hT 64 (by decide))
      (by norm_num) (by norm_num)) (rep_times (hgR (J.2.2.1 + 1)) (rep_sub (rep_times hd rDn (by norm_num)
        (by norm_num)) rD32 (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num))
      (by norm_num) (by norm_num)
    have a2 := rep_wadd a1 tl (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (show 1 + 24 * r + StageB.qOf mode r ≤ 46 by omega)) _) _) _)
      (by norm_num))
    refine ⟨b1, fr, (a2.mono ?_).congr ?_, fun h0 => ?_⟩
    · have : (1 + 24 * r + StageB.qOf mode r) * 0xffffffff00000001 + 0xffffffff00000001 +
          0xffffffff00000001 + 0xffffffff00000001 = (1 + 24 * r + StageB.qOf mode r + 3) * 0xffffffff00000001 := by
        ring
      rw [this]; exact Nat.mul_le_mul_right _ (by omega)
    · rw [sum_range_succ, hRF]
      dsimp only
      unfold FunF.roundEndF
      rw [j3, ← hn]
      simp only [FunF.gg, hgm]
      ring
    · obtain rfl : r = 0 := by omega
      refine ⟨(rep_times j1 (hdp 2 (by decide)) (by norm_num) (by norm_num)).congr ?_, ?_, ?_⟩
      · unfold FunF.wStart
        rw [if_pos rfl, if_neg (by decide), pow_add, pow_add]; ring
      · rw [j3]; unfold FunF.rowStart; simp; omega
      · rw [j4]; unfold FunF.fStart; simp; ring
  obtain ⟨p1, p2, p3, -⟩ := P
  have e := run_pure_ok e
  subst e
  simp only [read_eq, tValue]
  refine ⟨by simp only [Exec.size_set, p1], fun j j0 hj => by rw [get_set_ne _ _ _ _ (Ne.symm j0), p2 j hj],
    ⟨_, p3.mono (by norm_num), by rw [get_set_eq _ _ _ (by rw [p1]; omega), p2 0 (by omega)]⟩⟩

end Refine.FunQuery
