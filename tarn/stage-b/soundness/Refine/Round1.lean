import Refine.Transcript

/-!
# The round-one commitment and its points (Phase B7b)

`StageB.round1` reads the root of `U1`, draws the four round-one points `z1`
and twenty row coins `beta` (all canonical registers), moves the folded
round-zero answers to `y0` and reads the four round-one answers into `y`.
-/

namespace Refine

open Tarn Tarn.Surface Refine.Exec StageB.Bounds

/-- **A loop of challenges** into the slots `base + j`. -/
theorem chal_loop (n base label : ℕ) (slot : ℕ → ℕ) {cd : Call} {s s' : Array ℕ} {h h' : ℕ}
    (hslot : ∀ i < n, slot i = base + i) (hsz : s.size = 370) (hb : base + n ≤ 370)
    (e : Tarn.loopExc (fun r st => (StageB.challenge st.2 label (0 + (n - min r n) * 1) cd).bind
      fun a => Except.ok (ForInStep.yield (st.1.set! (slot (0 + (n - min r n) * 1)) a.2, a.1)))
      n (s, h) = .ok (s', h')) :
    s'.size = 370 ∧ (∀ j < n, Lim 0xffffffff00000001 s'[base + j]!) ∧
      ∀ k, (k < base ∨ base + n ≤ k) → s'[k]! = s[k]! := by
  have := loopExc_inv n _ (fun i (st : Array ℕ × ℕ) => st.1.size = 370 ∧
      (∀ j < i, Lim 0xffffffff00000001 st.1[base + j]!) ∧
      ∀ k, (k < base ∨ base + i ≤ k) → st.1[k]! = s[k]!) ?_ n (s, h) le_rfl
    ⟨hsz, fun j hj => absurd hj (by omega), fun k _ => rfl⟩ (s', h') e
  · exact ⟨this.1, this.2.1, this.2.2⟩
  · intro i st hi hI r hr
    subst hr
    have hidx : 0 + (n - min (n - i) n) * 1 = i := by omega
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · obtain ⟨_, _, ht⟩ := bind_eq_ok.1 ht; cases ht
    · obtain ⟨⟨h1, z⟩, hx, ht⟩ := bind_eq_ok.1 ht
      simp only [Except.ok.injEq, ForInStep.yield.injEq] at ht
      subst ht
      rw [hidx] at hx ⊢
      obtain ⟨hz, -, -⟩ := challenge_coin hx
      obtain ⟨z0, z1, z2⟩ := hI
      rw [hslot i hi]
      refine ⟨by rw [Exec.size_set, z0], fun j hj => ?_, fun k hk => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · rw [get_set_ne _ _ _ _ (by omega)]; exact z1 j hj
        · rw [get_set_eq _ _ _ (by rw [z0]; omega)]; exact hz
      · rw [get_set_ne _ _ _ _ (by omega)]; exact z2 k (by omega)

/-- **The answer move** of `round1`: `y0 t := y t`, `y t := wide (word)`. -/
theorem ymove_loop {cd : Call} {s s' : Array ℕ} {pos acc : ℕ} (hpos : pos < 2 ^ 64) (hsz : s.size = 370)
    (e : Tarn.loopExc (fun r st => Except.ok (ForInStep.yield
      ((st.1.set! (StageB.S.y0 (0 + (4 - min r 4) * 1)) st.1[StageB.S.y (0 + (4 - min r 4) * 1)]!).set!
        (StageB.S.y (0 + (4 - min r 4) * 1))
        (StageB.wide (cd (Tarn.wadd (Tarn.wadd pos 32) (Tarn.wmul 24 (0 + (4 - min r 4) * 1))))),
       Tarn.wor st.2 (StageB.carry (StageB.wide
        (cd (Tarn.wadd (Tarn.wadd pos 32) (Tarn.wmul 24 (0 + (4 - min r 4) * 1))))))))) 4 (s, 0) =
      (.ok (s', acc) : Except (List ℕ) (Array ℕ × ℕ))) :
    s'.size = 370 ∧ (∀ t < 4, s'[143 + t]! = s[139 + t]! ∧ s'[139 + t]! = StageB.wide (cd (pos + 32 + 24 * t))) ∧
      ∀ k, (k < 139 ∨ 147 ≤ k) → s'[k]! = s[k]! := by
  have := loopExc_inv 4 _ (fun i (st : Array ℕ × ℕ) => st.1.size = 370 ∧
      (∀ t < i, st.1[143 + t]! = s[139 + t]! ∧ st.1[139 + t]! = StageB.wide (cd (pos + 32 + 24 * t))) ∧
      ∀ k, (k < 139 ∨ (139 + i ≤ k ∧ k < 143) ∨ 143 + i ≤ k) → st.1[k]! = s[k]!) ?_ 4 (s, 0) le_rfl
    ⟨hsz, fun t ht => absurd ht (by omega), fun k _ => rfl⟩ (s', acc) e
  · exact ⟨this.1, this.2.1, fun k hk => this.2.2 k (by omega)⟩
  · intro i st hi hI r hr
    subst hr
    have hidx : 0 + (4 - min (4 - i) 4) * 1 = i := by omega
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · cases ht
    simp only [Except.ok.injEq, ForInStep.yield.injEq] at ht
    subst ht
    rw [hidx]
    obtain ⟨z0, z1, z2⟩ := hI
    have ey0 : StageB.S.y0 i = 143 + i := by unfold StageB.S.y0; exact wadd_small (by omega)
    have ey : StageB.S.y i = 139 + i := by unfold StageB.S.y; exact wadd_small (by omega)
    have ew : Tarn.wadd (Tarn.wadd pos 32) (Tarn.wmul 24 i) = pos + 32 + 24 * i := by
      rw [wadd_small (a := pos) (b := 32) (by omega), show Tarn.wmul 24 i = 24 * i by
        unfold Tarn.wmul; exact Nat.mod_eq_of_lt (by omega), wadd_small (by omega)]
    simp only [ey0, ey, ew]
    have zs : (st.1.set! (143 + i) st.1[139 + i]!).size = 370 := by rw [Exec.size_set, z0]
    refine ⟨by rw [Exec.size_set, zs], fun t ht => ?_, fun k hk => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
      · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega),
          get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega)]
        exact z1 t ht
      · rw [get_set_ne _ _ _ _ (by omega), get_set_eq _ _ _ (by rw [z0]; omega),
          get_set_eq _ _ _ (by rw [zs]; omega), z2 _ (by omega)]
        exact ⟨rfl, rfl⟩
    · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega)]; exact z2 k (by omega)

/-- The labels of the round-one points and row coins. -/
abbrev z1Label : ℕ := 532099192331401777
abbrev b1Label : ℕ := 532099192331395633

/-- **Round-one commitment.** -/
theorem round1_spec {s s' : Array ℕ} {cd : Call} (hpos : s[101]! < 2 ^ 64)
    (e : StageB.round1 s cd = .ok s') :
    s.size = 370 ∧ s'.size = 370 ∧ (∀ t < 4, Lim 0xffffffff00000001 s'[115 + t]!) ∧
      (∀ j < 20, Lim 0xffffffff00000001 s'[119 + j]!) ∧
      (∀ t < 4, s'[143 + t]! = s[139 + t]! ∧ s'[139 + t]! = StageB.wide (cd (s[101]! + 32 + 24 * t))) ∧
      s'[103]! = cd s[101]! ∧ s'[101]! = s[101]! + 128 ∧
      (∃ acc, s'[98]! = Tarn.wand s[98]! (StageB.clean acc)) ∧
      ∀ k, (k < 98 ∨ k = 100 ∨ k = 102 ∨ (104 ≤ k ∧ k < 115) ∨ 147 ≤ k) → s'[k]! = s[k]! := by
  unfold StageB.round1 Pure.withCall StdDo.run at e
  delta StdDo.Action at e
  simp only [bind, pure, StdDo.run, Pure.runIf, seq_run, ret_run, throw, throwThe, forIn,
    forLoop_run, finish_run, bind_ok_step, keccakPacked_run, loadWord_eq, read_eq,
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at e
  split at e
  · obtain ⟨_, he, _⟩ := bind_eq_ok.1 e
    delta StdDo.instMonadExceptOfListNatAction Core.fail at he
    cases he
  rename_i hsz
  have hsz' : s.size = 370 := by simpa [StageB.S.size] using hsz
  obtain ⟨x, -, e⟩ := bind_eq_ok.1 e
  obtain ⟨⟨s1, h1⟩, hv, e⟩ := bind_eq_ok.1 e
  obtain ⟨⟨s2, h2⟩, hw, e⟩ := bind_eq_ok.1 e
  obtain ⟨nx, -, e⟩ := bind_eq_ok.1 e
  obtain ⟨⟨s3, acc⟩, hy, e⟩ := bind_eq_ok.1 e
  simp only [Except.ok.injEq] at e
  subst e
  obtain ⟨z1, c1, f1⟩ := chal_loop 4 115 z1Label StageB.S.z1 (fun i hi => by
    unfold StageB.S.z1; exact wadd_small (by omega)) hsz' (by norm_num) hv
  obtain ⟨z2, c2, f2⟩ := chal_loop 20 119 b1Label StageB.S.beta (fun i hi => by
    unfold StageB.S.beta; exact wadd_small (by omega)) z1 (by norm_num) hw
  obtain ⟨z3, y3, f3⟩ := ymove_loop (s := s2) (cd := cd) (pos := s[StageB.S.cursor]!) hpos z2 hy
  simp only [show StageB.S.ok = 98 from rfl, show StageB.S.h = 99 from rfl,
    show StageB.S.root1 = 103 from rfl, show StageB.S.cursor = 101 from rfl]
  have w1 : (s3.set! 98 (Tarn.wand s3[98]! (StageB.clean acc))).size = 370 := by rw [Exec.size_set, z3]
  have w2 : ((s3.set! 98 (Tarn.wand s3[98]! (StageB.clean acc))).set! 99 nx).size = 370 := by
    rw [Exec.size_set, w1]
  have w3 : (((s3.set! 98 (Tarn.wand s3[98]! (StageB.clean acc))).set! 99 nx).set! 103 (cd s[101]!)).size
      = 370 := by rw [Exec.size_set, w2]
  have gw : ∀ k, k ≠ 98 → k ≠ 99 → k ≠ 101 → k ≠ 103 →
      ((((s3.set! 98 (Tarn.wand s3[98]! (StageB.clean acc))).set! 99 nx).set! 103 (cd s[101]!)).set! 101
        (Tarn.wadd (Tarn.wadd s[101]! 32) 96))[k]! = s3[k]! := fun k a b c d => by
    rw [get_set_ne _ 101 _ k (by omega), get_set_ne _ 103 _ k (by omega),
      get_set_ne _ 99 _ k (by omega), get_set_ne _ 98 _ k (by omega)]
  refine ⟨hsz', by rw [Exec.size_set, w3], fun t ht => ?_, fun j hj => ?_, fun t ht => ?_, ?_, ?_,
    ⟨acc, ?_⟩, fun k hk => ?_⟩
  · rw [gw _ (by omega) (by omega) (by omega) (by omega), f3 _ (by omega), f2 _ (by omega)]
    exact c1 t ht
  · rw [gw _ (by omega) (by omega) (by omega) (by omega), f3 _ (by omega)]
    exact c2 j hj
  · rw [gw _ (by omega) (by omega) (by omega) (by omega), gw _ (by omega) (by omega) (by omega) (by omega),
      (y3 t ht).1, (y3 t ht).2, f2 _ (by omega), f1 _ (by omega)]
    exact ⟨rfl, rfl⟩
  · rw [get_set_ne _ 101 _ 103 (by omega), get_set_eq _ 103 _ (by rw [w2]; omega)]
  · rw [get_set_eq _ 101 _ (by rw [w3]; omega), wadd_small (a := s[101]!) (b := 32) (by omega),
      wadd_small (by omega)]
  · rw [get_set_ne _ 101 _ 98 (by omega), get_set_ne _ 103 _ 98 (by omega), get_set_ne _ 99 _ 98 (by omega),
      get_set_eq _ 98 _ (by rw [z3]; omega), f3 98 (by omega), f2 98 (by omega), f1 98 (by omega)]
  · rw [gw _ (by omega) (by omega) (by omega) (by omega), f3 _ (by omega), f2 _ (by omega), f1 _ (by omega)]

end Refine
