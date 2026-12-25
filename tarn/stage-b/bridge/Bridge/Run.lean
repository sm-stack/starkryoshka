import Bridge.Trace
import Refine.Decode

/-!
# An accepting `verify` is a `Decode.Run`

`verify_run`: an accepting run of `verify` returns `[1]` and is a run of
every stage in order (`Refine.Decode.Run`), including the full contents of
the array handed to `finalStage`: every copy loop of the entry is tracked
slot by slot (`loop_copy`), not only its frame.
-/

namespace Bridge

open Tarn Tarn.Surface Refine.Exec

/-- A loop whose turn `i` writes `val i m` at `pos i m` (`m < M`), at
distinct in-range positions, and keeps every other slot and the size. -/
theorem loop_copy {n M : Nat} {init t : Array Nat} {f : Nat → Array Nat → StdDo.Action (ForInStep (Array Nat))}
    {cd : Call} (pos val : Nat → Nat → Nat)
    (inj : ∀ i i' m m', i < n → i' < n → m < M → m' < M → pos i m = pos i' m' → i = i' ∧ m = m')
    (step : ∀ i st r, i < n → st.size = init.size → StdDo.run (f i st) cd = .ok r →
      ∃ u, r = .yield u ∧ u.size = st.size ∧ (∀ m < M, u[pos i m]! = val i m) ∧
        ∀ k, (∀ m < M, k ≠ pos i m) → u[k]! = st[k]!)
    (h : StdDo.run (forIn [:n] init f) cd = .ok t) :
    t.size = init.size ∧ (∀ i < n, ∀ m < M, t[pos i m]! = val i m) ∧
      ∀ k, (∀ i < n, ∀ m < M, k ≠ pos i m) → t[k]! = init[k]! := by
  have L := forIn_inv0 (fun i st => st.size = init.size ∧ (∀ i' < i, ∀ m < M, st[pos i' m]! = val i' m) ∧
      ∀ k, (∀ i' < i, ∀ m < M, k ≠ pos i' m) → st[k]! = init[k]!)
    ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩ ?st h
  case st =>
    intro i st r hi ⟨g1, g2, g3⟩ hr
    obtain ⟨u, rfl, u1, u2, u3⟩ := step i st r hi g1 hr
    refine ⟨_, rfl, by rw [u1, g1], fun i' hi' m hm => ?_, fun k hk => ?_⟩
    · by_cases e : i' = i
      · subst e; exact u2 m hm
      · rw [u3 _ (fun m' hm' he => e (inj i' i m m' (by omega) hi hm hm' he).1), g2 i' (by omega) m hm]
    · rw [u3 k (fun m hm => hk i (by omega) m hm), g3 k (fun i' hi' m hm => hk i' (by omega) m hm)]
  exact L

/-- **An accepting `verify` is a run of every stage** (`Decode.Run`), with
the whole array handed to `finalStage`, and returns `[1]`. -/
theorem verify_run {cd : Call} {r : List Nat} (e : verify cd = .ok r) :
    r = [1] ∧ ∃ A : Refine.Decode.Arr, Refine.Decode.Run cd A := by
  unfold verify at e
  rw [withCall_run] at e
  obtain ⟨v, hv, e⟩ := run_bind_ok e
  obtain ⟨g1, e⟩ := run_guard_ok e
  obtain ⟨g2, e⟩ := run_guard_ok e
  obtain ⟨g3, e⟩ := run_guard_ok e
  obtain ⟨g4, e⟩ := run_guard_ok e
  obtain ⟨n, hn, e⟩ := run_bind_ok e
  obtain ⟨g5, e⟩ := run_guard_ok e
  obtain ⟨g6, e⟩ := run_guard_ok e
  obtain ⟨g7, e⟩ := run_guard_ok e
  obtain ⟨c1, hc1, e⟩ := run_bind_ok e
  obtain ⟨fine, hfine, e⟩ := run_bind_ok e
  obtain ⟨g8, e⟩ := run_guard_ok e
  obtain ⟨c2, hc2, e⟩ := run_bind_ok e
  obtain ⟨c3, hc3, e⟩ := run_bind_ok e
  obtain ⟨c4, hc4, e⟩ := run_bind_ok e
  obtain ⟨c5, hc5, e⟩ := run_bind_ok e
  obtain ⟨s1, hs1, e⟩ := run_bind_ok e
  obtain ⟨g9, e⟩ := run_guard_ok e
  obtain ⟨s2, hs2, e⟩ := run_bind_ok e
  obtain ⟨s3, hs3, e⟩ := run_bind_ok e
  obtain ⟨s4, hs4, e⟩ := run_bind_ok e
  obtain ⟨s5, hs5, e⟩ := run_bind_ok e
  obtain ⟨s6, hs6, e⟩ := run_bind_ok e
  obtain ⟨s7, hs7, e⟩ := run_bind_ok e
  obtain ⟨g10, e⟩ := run_guard_ok e
  obtain ⟨g11, e⟩ := run_guard_ok e
  obtain ⟨s8, hs8, e⟩ := run_bind_ok e
  obtain ⟨s9, hs9, e⟩ := run_bind_ok e
  obtain ⟨s10, hs10, e⟩ := run_bind_ok e
  obtain ⟨s11, hs11, e⟩ := run_bind_ok e
  obtain ⟨s12, hs12, e⟩ := run_bind_ok e
  obtain ⟨s13, hs13, e⟩ := run_bind_ok e
  obtain ⟨s14, hs14, e⟩ := run_bind_ok e
  obtain ⟨g12, e⟩ := run_guard_ok e
  obtain ⟨g13, e⟩ := run_guard_ok e
  obtain ⟨g14, e⟩ := run_guard_ok e
  obtain ⟨t1, ht1, e⟩ := run_bind_ok e
  obtain ⟨g15, e⟩ := run_guard_ok e
  obtain ⟨ta, hta, e⟩ := run_bind_ok e
  obtain ⟨tb, htb, e⟩ := run_bind_ok e
  obtain ⟨tc, htc, e⟩ := run_bind_ok e
  obtain ⟨td, htd, e⟩ := run_bind_ok e
  obtain ⟨te, hte, e⟩ := run_bind_ok e
  obtain ⟨tf, htf, e⟩ := run_bind_ok e
  obtain ⟨t2, ht2, e⟩ := run_bind_ok e
  obtain ⟨g16, e⟩ := run_guard_ok e
  obtain ⟨t3, ht3, e⟩ := run_bind_ok e
  obtain ⟨g17, e⟩ := run_guard_ok e
  obtain ⟨an, han, e⟩ := run_bind_ok e
  have er := run_pure_ok e
  clear e
  have t1s := load_size (one_ok (f := fun st => StageB.load st s9[101]!) ht1)
  -- the copies into the array handed to `finalStage`, slot by slot
  have ka := loop_copy (M := 1) (fun i _ => 112 + i) (fun i _ => s14[260 + i]!)
    (fun i i' m m' _ _ hm hm' he => ⟨by omega, by omega⟩) (fun i st r hi hs hr => by
      have hr := run_pure_ok hr; subst hr
      rw [show StageB.P.xs0 i = 112 + i from slot _ _ (by omega), read_eq,
        show StageB.S.xs i = 260 + i from slot _ _ (by omega)]
      exact ⟨_, rfl, by simp only [Refine.Exec.size_set], fun m hm => get_set_eq _ _ _ (by rw [hs, t1s]; omega),
        fun k hk => get_set_ne _ _ _ _ (Ne.symm (hk 0 (by omega)))⟩) hta
  have kb := loop_copy (M := 2) (fun i m => 126 + 10 * m + i) (fun i m => s14[228 + 16 * m + i]!)
    (fun i i' m m' _ _ hm hm' he => ⟨by omega, by omega⟩) (fun i st r hi hs hr => by
      have hr := run_pure_ok hr; subst hr
      rw [show StageB.P.xs1 i = 126 + i from slot _ _ (by omega), show StageB.P.val1 i = 136 + i from slot _ _ (by omega),
        read_eq, read_eq, show StageB.S.pts i = 228 + i from slot _ _ (by omega),
        show StageB.S.val i = 244 + i from slot _ _ (by omega)]
      have ss : st.size = 274 := by rw [hs, ka.1, t1s]
      refine ⟨_, rfl, by simp only [Refine.Exec.size_set], fun m hm => ?_, fun k hk => ?_⟩
      · rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
        · show _ = s14[228 + i]!
          rw [show 126 + 10 * 0 + i = 126 + i by omega, get_set_ne _ _ _ _ (by omega), get_set_eq _ _ _ (by omega)]
        · show _ = s14[244 + i]!
          rw [show 126 + 10 * 1 + i = 136 + i by omega,
            get_set_eq _ _ _ (by simp only [Refine.Exec.size_set]; omega)]
      · rw [get_set_ne _ _ _ _ (Ne.symm (by have := hk 1 (by omega); omega)),
          get_set_ne _ _ _ _ (Ne.symm (by have := hk 0 (by omega); omega))]) htb
  have kc := loop_copy (M := 3) (fun i m => 100 + 4 * ((m + 1) % 3) + i)
    (fun i m => if m = 0 then c5[378 + i]! else s14[115 + 24 * (m - 1) + i]!)
    (fun i i' m m' _ _ hm hm' he => ⟨by omega, by omega⟩) (fun i st r hi hs hr => by
      have hr := run_pure_ok hr; subst hr
      rw [show StageB.P.z0 i = 104 + i from slot _ _ (by omega), show StageB.P.z1 i = 108 + i from slot _ _ (by omega),
        show StageB.P.y1v i = 100 + i from slot _ _ (by omega), read_eq, read_eq, read_eq,
        show StageB.C.z0 i = 378 + i from slot _ _ (by omega), show StageB.S.z1 i = 115 + i from slot _ _ (by omega),
        show StageB.S.y i = 139 + i from slot _ _ (by omega)]
      have ss : st.size = 274 := by rw [hs, kb.1, ka.1, t1s]
      refine ⟨_, rfl, by simp only [Refine.Exec.size_set], fun m hm => ?_, fun k hk => ?_⟩
      · rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl
        · show _ = c5[378 + i]!
          rw [show 100 + 4 * ((0 + 1) % 3) + i = 104 + i by omega, get_set_ne _ _ _ _ (by omega),
            get_set_ne _ _ _ _ (by omega), get_set_eq _ _ _ (by omega)]
        · show _ = s14[115 + i]!
          rw [show 100 + 4 * ((1 + 1) % 3) + i = 108 + i by omega, get_set_ne _ _ _ _ (by omega),
            get_set_eq _ _ _ (by simp only [Refine.Exec.size_set]; omega)]
        · show _ = s14[139 + i]!
          rw [show 100 + 4 * ((2 + 1) % 3) + i = 100 + i by omega,
            get_set_eq _ _ _ (by simp only [Refine.Exec.size_set]; omega)]
      · rw [get_set_ne _ _ _ _ (Ne.symm (by have := hk 2 (by omega); omega)),
          get_set_ne _ _ _ _ (Ne.symm (by have := hk 1 (by omega); omega)),
          get_set_ne _ _ _ _ (Ne.symm (by have := hk 0 (by omega); omega))]) htc
  have kd := loop_copy (M := 1) (fun i _ => 3 + i) (fun i _ => c5[104 + i]!)
    (fun i i' m m' _ _ hm hm' he => ⟨by omega, by omega⟩) (fun i st r hi hs hr => by
      have hr := run_pure_ok hr; subst hr
      rw [show StageB.P.point i = 3 + i from slot _ _ (by omega), read_eq,
        show StageB.C.point i = 104 + i from slot _ _ (by omega)]
      refine ⟨_, rfl, by simp only [Refine.Exec.size_set], fun m hm => get_set_eq _ _ _ ?_,
        fun k hk => get_set_ne _ _ _ _ (Ne.symm (hk 0 (by omega)))⟩
      rw [hs]; simp only [Refine.Exec.size_set]; rw [kc.1, kb.1, ka.1, t1s]; omega) htd
  have m127 : ∀ i, i < 18 → wand (4 * i) 127 = 4 * i := by decide
  have ke := loop_copy (M := 4) (fun i m => 14 + m + 4 * i) (fun i m => c5[135 + m + 4 * i]!)
    (fun i i' m m' _ _ hm hm' he => ⟨by omega, by omega⟩) (fun i st r hi hs hr => by
      have hr := run_pure_ok hr; subst hr
      have k4 : wmul 4 i = 4 * i := by unfold wmul; exact Nat.mod_eq_of_lt (by omega)
      rw [k4, m127 i hi, show StageB.P.pub 0 = 14 from rfl, show StageB.P.pub 1 = 15 from rfl,
        show StageB.P.pub 2 = 16 from rfl, show StageB.P.pub 3 = 17 from rfl, slot 14 _ (by omega),
        slot 15 _ (by omega), slot 16 _ (by omega), slot 17 _ (by omega),
        show StageB.C.pub 0 = 135 from rfl, show StageB.C.pub 1 = 136 from rfl,
        show StageB.C.pub 2 = 137 from rfl, show StageB.C.pub 3 = 138 from rfl, slot 135 _ (by omega),
        slot 136 _ (by omega), slot 137 _ (by omega), slot 138 _ (by omega), read_eq, read_eq, read_eq, read_eq]
      have ss : st.size = 274 := by rw [hs, kd.1]; simp only [Refine.Exec.size_set]; rw [kc.1, kb.1, ka.1, t1s]
      refine ⟨_, rfl, by simp only [Refine.Exec.size_set], fun m hm => ?_, fun k hk => ?_⟩
      · rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl | rfl | rfl | rfl
        · show _ = c5[135 + 4 * i]!
          rw [show 14 + 0 + 4 * i = 14 + 4 * i by omega, get_set_ne _ _ _ _ (by omega),
            get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_eq _ _ _ (by omega)]
        · show _ = c5[136 + 4 * i]!
          rw [show 14 + 1 + 4 * i = 15 + 4 * i by omega, get_set_ne _ _ _ _ (by omega),
            get_set_ne _ _ _ _ (by omega), get_set_eq _ _ _ (by simp only [Refine.Exec.size_set]; omega)]
        · show _ = c5[137 + 4 * i]!
          rw [show 14 + 2 + 4 * i = 16 + 4 * i by omega, get_set_ne _ _ _ _ (by omega),
            get_set_eq _ _ _ (by simp only [Refine.Exec.size_set]; omega)]
        · show _ = c5[138 + 4 * i]!
          rw [show 14 + 3 + 4 * i = 17 + 4 * i by omega, get_set_eq _ _ _ (by simp only [Refine.Exec.size_set]; omega)]
      · rw [get_set_ne _ _ _ _ (Ne.symm (by have := hk 3 (by omega); omega)),
          get_set_ne _ _ _ _ (Ne.symm (by have := hk 2 (by omega); omega)),
          get_set_ne _ _ _ _ (Ne.symm (by have := hk 1 (by omega); omega)),
          get_set_ne _ _ _ _ (Ne.symm (by have := hk 0 (by omega); omega))]) hte
  have kf := loop_copy (M := 1) (fun i _ => 83 + i) (fun i _ => s14[105 + i]!)
    (fun i i' m m' _ _ hm hm' he => ⟨by omega, by omega⟩) (fun i st r hi hs hr => by
      have hr := run_pure_ok hr; subst hr
      rw [show StageB.P.coins i = 83 + i from slot _ _ (by omega), read_eq,
        show StageB.S.coins i = 105 + i from slot _ _ (by omega)]
      refine ⟨_, rfl, by simp only [Refine.Exec.size_set], fun m hm => get_set_eq _ _ _ ?_,
        fun k hk => get_set_ne _ _ _ _ (Ne.symm (hk 0 (by omega)))⟩
      rw [hs, ke.1, kd.1]; simp only [Refine.Exec.size_set]; rw [kc.1, kb.1, ka.1, t1s]; omega) htf
  simp only [show StageB.P.count = 99 from rfl, show StageB.P.gamma = 98 from rfl,
    show StageB.P.slot = 93 from rfl, show StageB.P.mode = 1 from rfl, show StageB.P.delta = 2 from rfl] at kd
  have csz : tc.size = 274 := by rw [kc.1, kb.1, ka.1, t1s]
  -- the frame of the last three loops
  have fr : ∀ k, (k < 3 ∨ 93 ≤ k) → tf[k]! = td[k]! := fun k hk => by
    rw [kf.2.2 k (fun i hi m hm => by omega), ke.2.2 k (fun i hi m hm => by omega)]
  have fd : ∀ k, (k < 3 ∨ 14 ≤ k) → td[k]! = (((((tc.set! 99 (StdDo.uncheckedRead s14 StageB.S.count)).set! 98
      (StdDo.uncheckedRead s14 StageB.S.gamma)).set! 93 (StdDo.uncheckedRead s14 StageB.S.slot)).set! 1
      (StdDo.uncheckedRead c5 StageB.C.mode)).set! 2 (StdDo.uncheckedRead c5 StageB.C.delta))[k]! := fun k hk =>
    kd.2.2 k (fun i hi m hm => by omega)
  have frs : ∀ k, k ≠ 99 → k ≠ 98 → k ≠ 93 → k ≠ 1 → k ≠ 2 → (k < 3 ∨ 14 ≤ k) → td[k]! = tc[k]! :=
    fun k a1 a2 a3 a4 a5 a6 => by
      rw [fd k a6, get_set_ne _ _ _ _ (Ne.symm a5), get_set_ne _ _ _ _ (Ne.symm a4),
        get_set_ne _ _ _ _ (Ne.symm a3), get_set_ne _ _ _ _ (Ne.symm a2), get_set_ne _ _ _ _ (Ne.symm a1)]
  have hv := lift_ok hv
  injection hv with hv
  have hn := lift_ok hn
  injection hn with hn
  subst hv hn er
  refine ⟨by rw [show wand an 0 = 0 from Nat.and_zero an]; rfl,
    ⟨c1, c2, c3, c4, c5, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, t1, tf, t2, t3⟩, ?_⟩
  exact {
    hm := guard_lt g7
    h1 := one_ok (f := fun st => StageB.publics st (cd 68)) hc1
    h2 := one_ok (f := fun st => StageB.deep0 st) hc2
    h3 := one_ok (f := fun st => StageB.reduceRows st st[99]!) hc3
    h4 := lift_ok hc4
    h5 := lift_ok hc5
    h6 := one_ok (f := fun st => StageB.opening st c5) hs1
    ok1 := guard_eq g9
    h7 := one_ok (f := fun st => StageB.sumcheck st 0 5) hs2
    h8 := one_ok (f := fun st => StageB.round1 st) hs3
    h9 := one_ok (f := fun st => StageB.weights st 0) hs4
    h10 := one_ok (f := fun st => StageB.sampleQueries st 0) hs5
    h11 := one_ok (f := fun st => StageB.leaves0 st st[101]!) hs6
    h12 := one_ok (f := fun st => StageB.ascend st 0 s6[101]!) hs7
    ok7 := guard_eq g10
    h13 := one_ok (f := fun st => StageB.combine st) hs8
    h14 := one_ok (f := fun st => StageB.sumcheck st 5 10) hs9
    h15 := one_ok (f := fun st => StageB.terminal st s9[101]!) hs10
    h16 := one_ok (f := fun st => StageB.sampleQueries st 1) hs11
    h17 := one_ok (f := fun st => StageB.weights st 5) hs12
    h18 := one_ok (f := fun st => StageB.leaves1 st st[101]!) hs13
    h19 := one_ok (f := fun st => StageB.ascend st 1 s13[101]!) hs14
    ok14 := guard_eq g12
    h20 := one_ok (f := fun st => StageB.load st s9[101]!) ht1
    tsz := by rw [kf.1, ke.1, kd.1]; simp only [Refine.Exec.size_set]; exact csz
    tmode := by
      rw [fr 1 (by omega), fd 1 (by omega), get_set_ne _ _ _ _ (by decide),
        get_set_eq _ _ _ (by simp only [Refine.Exec.size_set]; rw [csz]; decide)]
      rfl
    tdelta := by
      rw [fr 2 (by omega), fd 2 (by omega), get_set_eq _ _ _ (by simp only [Refine.Exec.size_set]; rw [csz]; decide)]
      rfl
    tpoint := fun i hi => by
      rw [kf.2.2 _ (fun i' _ m _ => by omega), ke.2.2 _ (fun i' _ m _ => by omega)]
      exact kd.2.1 i hi 0 (by omega)
    tpub := fun k hk => by
      rw [kf.2.2 _ (fun i' _ m _ => by omega), show 14 + k = 14 + k % 4 + 4 * (k / 4) by omega,
        ke.2.1 (k / 4) (by omega) (k % 4) (by omega), show 135 + k % 4 + 4 * (k / 4) = 135 + k by omega]
    tcoins := fun i hi => kf.2.1 i hi 0 (by omega)
    tslot := by
      rw [fr 93 (by omega), fd 93 (by omega), get_set_ne _ _ _ _ (by decide), get_set_ne _ _ _ _ (by decide),
        get_set_eq _ _ _ (by simp only [Refine.Exec.size_set]; rw [csz]; decide)]
      rfl
    tgamma := by
      rw [fr 98 (by omega), fd 98 (by omega), get_set_ne _ _ _ _ (by decide), get_set_ne _ _ _ _ (by decide),
        get_set_ne _ _ _ _ (by decide), get_set_eq _ _ _ (by simp only [Refine.Exec.size_set]; rw [csz]; decide)]
      rfl
    tcount := by
      rw [fr 99 (by omega), fd 99 (by omega), get_set_ne _ _ _ _ (by decide), get_set_ne _ _ _ _ (by decide),
        get_set_ne _ _ _ _ (by decide), get_set_ne _ _ _ _ (by decide), get_set_eq _ _ _ (by rw [csz]; decide)]
      rfl
    ty := fun k hk => by
      rw [fr _ (by omega), frs _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        show 100 + k = 100 + 4 * ((2 + 1) % 3) + k by omega, kc.2.1 k hk 2 (by omega)]
      rfl
    tz0 := fun k hk => by
      rw [fr _ (by omega), frs _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        show 104 + k = 100 + 4 * ((0 + 1) % 3) + k by omega, kc.2.1 k hk 0 (by omega)]
      rfl
    tz1 := fun k hk => by
      rw [fr _ (by omega), frs _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        show 108 + k = 100 + 4 * ((1 + 1) % 3) + k by omega, kc.2.1 k hk 1 (by omega)]
      rfl
    txs := fun j hj => by
      rw [fr _ (by omega), frs _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        kc.2.2 _ (fun i _ m hm => by omega), kb.2.2 _ (fun i _ m hm => by omega)]
      exact ka.2.1 j hj 0 (by omega)
    tpts := fun j hj => by
      have k0 := kb.2.1 j hj 0 (by omega)
      have k1 := kb.2.1 j hj 1 (by omega)
      simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at k0 k1
      rw [fr _ (by omega), fr _ (by omega), frs _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        frs _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        kc.2.2 _ (fun i _ m hm => by omega), kc.2.2 _ (fun i _ m hm => by omega)]
      exact ⟨k0, k1⟩
    tpoly := fun q hq => by
      rw [fr _ (by omega), frs _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        kc.2.2 _ (fun i _ m hm => by omega), kb.2.2 _ (fun i _ m hm => by omega),
        ka.2.2 _ (fun i _ m hm => by omega)]
    h21 := lift_ok ht2
    ok2 := guard_eq g16
    h22 := lift_ok ht3
    fin := guard_eq g17 }

end Bridge
