import Statements
import Refine.Eval

/-!
# The trace of an accepting `verify` (Layer C, word level)

`verify` is the entry the shipped bytecode is proved against
(`Verified.bytecode`, through `verify.asWords cd = verify cd`). `verify_trace`
takes an accepting run apart one bind at a time: the ABI checks, every
stage run with its input and output arrays, every `require!` of the entry,
the array handed to `finalStage`, and the result `[1]`.
-/

namespace Bridge

open Tarn Tarn.Surface Refine.Exec

/-- A loop of one turn that runs one frame. -/
theorem one_ok {f : Array Nat → Pure (Array Nat)} {init x : Array Nat} {cd : Call}
    (h : StdDo.run (forIn [:1] init (fun _ st => (do
      let y ← (monadLift (f st) : StdDo.Action (Array Nat))
      pure (ForInStep.yield y) : StdDo.Action (ForInStep (Array Nat))))) cd = .ok x) :
    f init cd = .ok x := by
  have L := forIn_inv0 (fun i st => (i = 0 ∧ st = init) ∨ (i = 1 ∧ f init cd = .ok st))
    (Or.inl ⟨rfl, rfl⟩) ?st h
  case st =>
    intro i st r hi hs hr
    obtain ⟨y, hy, hr⟩ := run_bind_ok hr
    have hr := run_pure_ok hr
    subst hr
    refine ⟨_, rfl, Or.inr ⟨by omega, ?_⟩⟩
    rcases hs with ⟨_, rfl⟩ | ⟨h1, _⟩
    · exact hy
    · omega
  rcases L with ⟨h1, _⟩ | ⟨_, h2⟩
  · cases h1
  · exact h2

theorem lift_ok {α : Type} {f : Pure α} {a : α} {cd : Call}
    (h : StdDo.run (monadLift f : StdDo.Action α) cd = .ok a) : f cd = .ok a := h

theorem guard_eq {α : Type} [BEq α] [LawfulBEq α] {x y : α} (h : (!x == y) = false) : x = y := by
  simpa using h

theorem guard_le {x y : Nat} (h : (!decide (x ≤ y)) = false) : x ≤ y := by simpa using h

theorem guard_lt {x y : Nat} (h : (!decide (x < y)) = false) : x < y := by simpa using h

/-- A loop whose turns keep the size and every slot outside `W`. -/
theorem loop_keep {n : Nat} {init t : Array Nat} {f : Nat → Array Nat → StdDo.Action (ForInStep (Array Nat))}
    {cd : Call} (W : Nat → Prop)
    (step : ∀ i st r, i < n → StdDo.run (f i st) cd = .ok r →
      ∃ u, r = .yield u ∧ u.size = st.size ∧ ∀ k, ¬ W k → u[k]! = st[k]!)
    (h : StdDo.run (forIn [:n] init f) cd = .ok t) : t.size = init.size ∧ ∀ k, ¬ W k → t[k]! = init[k]! := by
  have L := forIn_inv0 (fun _ st => st.size = init.size ∧ ∀ k, ¬ W k → st[k]! = init[k]!)
    ⟨rfl, fun _ _ => rfl⟩ ?st h
  case st =>
    intro i st r hi ⟨g1, g2⟩ hr
    obtain ⟨u, rfl, u1, u2⟩ := step i st r hi hr
    exact ⟨_, rfl, by rw [u1, g1], fun k hk => by rw [u2 k hk, g2 k hk]⟩
  exact L

theorem slot (base i : Nat) (h : base + i < 2 ^ 200) : wadd base i = base + i := wadd_small h

theorem slot0' (base i : Nat) (h : base + i < 2 ^ 200) : wadd (wadd base 0) i = base + i := by
  rw [wadd_small (a := base) (b := 0) (by omega), Nat.add_zero, wadd_small h]

theorem load_size {t t' : Array Nat} {pos : Nat} {cd : Call} (e : StageB.load t pos cd = .ok t') :
    t'.size = 274 := by
  unfold StageB.load at e
  rw [withCall_run] at e
  obtain ⟨hsz, e0⟩ := run_guard_ok e
  have hsz : t.size = 274 := by simpa [StageB.P.size] using hsz
  obtain ⟨x, hx, e1⟩ := run_bind_ok e0
  have ef := run_pure_ok e1
  subst ef
  have L := forIn_inv0 (fun _ q => q.1.size = 274) hsz ?st hx
  case st =>
    intro i q r _ hq hr
    have hr := run_pure_ok hr; subst hr
    exact ⟨_, rfl, by simp only [Refine.Exec.size_set]; exact hq⟩
  simp only [Refine.Exec.size_set]; exact L

/-- **The trace of an accepting `verify`.** -/
theorem verify_trace {cd : Call} {r : List Nat} (e : verify cd = .ok r) :
    r = [1] ∧ Tarn.callValue cd = 0 ∧ wshr 224 (cd 0) = 2390100734 ∧ cd 4 = 32 ∧ cd 36 ≤ 65536 ∧
    wadd (wadd (cd 36) 68) (wand (wsub 32 (wand (cd 36) 31)) 31) = Tarn.dataSize cd ∧
    cd (wadd (cd 36) 68) = 0 ∧ cd 68 < 2 ∧
    ∃ c1 c2 c3 c4 c5 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 t1 tf t2 t3 : Array Nat,
    ∃ fine : Nat,
      StageB.publics StageB.C.zeros (cd 68) cd = .ok c1 ∧ StageB.admissible c1 cd = .ok fine ∧ fine = 1 ∧
      StageB.deep0 c1 cd = .ok c2 ∧ StageB.reduceRows c2 c2[99]! cd = .ok c3 ∧
      StageB.airStage c3 cd = .ok c4 ∧ StageB.claimStage c4 cd = .ok c5 ∧
      StageB.opening StageB.S.zeros c5 cd = .ok s1 ∧ s1[98]! = 1 ∧
      StageB.sumcheck s1 0 5 cd = .ok s2 ∧ StageB.round1 s2 cd = .ok s3 ∧ StageB.weights s3 0 cd = .ok s4 ∧
      StageB.sampleQueries s4 0 cd = .ok s5 ∧ StageB.leaves0 s5 s5[101]! cd = .ok s6 ∧
      StageB.ascend s6 0 s6[101]! cd = .ok s7 ∧ s7[98]! = 1 ∧ s7[196]! = cd StageB.proofAt ∧
      StageB.combine s7 cd = .ok s8 ∧ StageB.sumcheck s8 5 10 cd = .ok s9 ∧
      StageB.terminal s9 s9[101]! cd = .ok s10 ∧ StageB.sampleQueries s10 1 cd = .ok s11 ∧
      StageB.weights s11 5 cd = .ok s12 ∧ StageB.leaves1 s12 s12[101]! cd = .ok s13 ∧
      StageB.ascend s13 1 s13[101]! cd = .ok s14 ∧ s14[98]! = 1 ∧ s14[196]! = s14[103]! ∧
      s14[101]! = wadd (cd 36) 68 ∧
      StageB.load StageB.P.zeros s9[101]! cd = .ok t1 ∧ StageB.clean t1[0]! = 1 ∧
      tf.size = t1.size ∧ tf[99]! = s14[195]! ∧ (∀ j, j < 10 → tf[126 + j]! = s14[228 + j]! ∧ tf[136 + j]! = s14[244 + j]!) ∧
      (∀ q, 146 ≤ q → tf[q]! = t1[q]!) ∧
      StageB.finalStage tf cd = .ok t2 ∧ t2[96]! = 1 ∧ StageB.functionalStage t2 cd = .ok t3 ∧
      StageB.scale (StageB.sub s14[100]! t3[97]!) 1 = StageB.scale t3[0]! 1 := by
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
  -- the copies into the array handed to `finalStage`
  have ka := loop_keep (fun k => 112 ≤ k ∧ k < 126) (fun i st r hi hr => by
    have hr := run_pure_ok hr; subst hr
    refine ⟨_, rfl, by simp only [Refine.Exec.size_set], fun k hk => ?_⟩
    rw [show StageB.P.xs0 i = 112 + i from slot _ _ (by omega), get_set_ne _ _ _ _ (by omega)]) hta
  have Lb := forIn_inv0 (fun i st => st.size = ta.size ∧
      (∀ j, j < i → st[126 + j]! = s14[228 + j]! ∧ st[136 + j]! = s14[244 + j]!) ∧
      ∀ k, ¬ (126 ≤ k ∧ k < 146) → st[k]! = ta[k]!)
    ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩ ?sb htb
  case sb =>
    intro i st r hi ⟨b1, b2, b3⟩ hr
    have hr := run_pure_ok hr; subst hr
    refine ⟨_, rfl, ?_⟩
    have ta1 : ta.size = 274 := by rw [ka.1, t1s]
    rw [show StageB.P.xs1 i = 126 + i from slot _ _ (by omega), show StageB.P.val1 i = 136 + i from slot _ _ (by omega),
      read_eq, read_eq, show StageB.S.pts i = 228 + i from slot _ _ (by omega),
      show StageB.S.val i = 244 + i from slot _ _ (by omega)]
    refine ⟨by simp only [Refine.Exec.size_set]; exact b1, fun j hj => ?_, fun k hk => ?_⟩
    · by_cases e : j = i
      · subst e
        exact ⟨by rw [get_set_ne _ _ _ _ (by omega), get_set_eq _ _ _ (by omega)],
          get_set_eq _ _ _ (by simp only [Refine.Exec.size_set]; omega)⟩
      · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega),
          get_set_ne _ _ _ _ (by omega)]
        exact b2 j (by omega)
    · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega)]; exact b3 k hk
  have kc := loop_keep (fun k => 100 ≤ k ∧ k < 112) (fun i st r hi hr => by
    have hr := run_pure_ok hr; subst hr
    refine ⟨_, rfl, by simp only [Refine.Exec.size_set], fun k hk => ?_⟩
    rw [show StageB.P.z0 i = 104 + i from slot _ _ (by omega), show StageB.P.z1 i = 108 + i from slot _ _ (by omega),
      show StageB.P.y1v i = 100 + i from slot _ _ (by omega), get_set_ne _ _ _ _ (by omega),
      get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega)]) htc
  have kd := loop_keep (fun k => 3 ≤ k ∧ k < 14) (fun i st r hi hr => by
    have hr := run_pure_ok hr; subst hr
    refine ⟨_, rfl, by simp only [Refine.Exec.size_set], fun k hk => ?_⟩
    rw [show StageB.P.point i = 3 + i from slot _ _ (by omega), get_set_ne _ _ _ _ (by omega)]) htd
  have m127 : ∀ i, i < 18 → wand (4 * i) 127 = 4 * i := by decide
  have ke := loop_keep (fun k => 14 ≤ k ∧ k < 86) (fun i st r hi hr => by
    have hr := run_pure_ok hr; subst hr
    have k4 : wmul 4 i = 4 * i := by unfold wmul; exact Nat.mod_eq_of_lt (by omega)
    refine ⟨_, rfl, by simp only [Refine.Exec.size_set], fun k hk => ?_⟩
    rw [k4, m127 i hi, show StageB.P.pub 0 = 14 from rfl, show StageB.P.pub 1 = 15 from rfl,
      show StageB.P.pub 2 = 16 from rfl, show StageB.P.pub 3 = 17 from rfl, slot 14 _ (by omega),
      slot 15 _ (by omega), slot 16 _ (by omega), slot 17 _ (by omega), get_set_ne _ _ _ _ (by omega),
      get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega)]) hte
  have kf := loop_keep (fun k => 83 ≤ k ∧ k < 93) (fun i st r hi hr => by
    have hr := run_pure_ok hr; subst hr
    refine ⟨_, rfl, by simp only [Refine.Exec.size_set], fun k hk => ?_⟩
    rw [show StageB.P.coins i = 83 + i from slot _ _ (by omega), get_set_ne _ _ _ _ (by omega)]) htf
  obtain ⟨b1, b2, b3⟩ := Lb
  simp only [show StageB.P.count = 99 from rfl, show StageB.P.gamma = 98 from rfl,
    show StageB.P.slot = 93 from rfl, show StageB.P.mode = 1 from rfl, show StageB.P.delta = 2 from rfl] at kd
  have fr : ∀ k, ¬ (3 ≤ k ∧ k < 93) → tf[k]! = td[k]! := fun k hk => by
    rw [kf.2 k (by omega), ke.2 k (by omega)]
  have frs : ∀ k, k ≠ 99 → k ≠ 98 → k ≠ 93 → k ≠ 1 → k ≠ 2 → ¬ (3 ≤ k ∧ k < 14) → td[k]! = tc[k]! :=
    fun k a1 a2 a3 a4 a5 a6 => by
      rw [kd.2 k a6, get_set_ne _ _ _ _ (Ne.symm a5), get_set_ne _ _ _ _ (Ne.symm a4),
        get_set_ne _ _ _ _ (Ne.symm a3), get_set_ne _ _ _ _ (Ne.symm a2), get_set_ne _ _ _ _ (Ne.symm a1)]
  have hv := lift_ok hv
  injection hv with hv
  have hn := lift_ok hn
  injection hn with hn
  subst hv hn er
  refine ⟨by rw [show wand an 0 = 0 from Nat.and_zero an]; rfl, ?_, guard_eq g2, guard_eq g3, guard_le g4,
    guard_eq g5, guard_eq g6, guard_lt g7, c1, c2, c3, c4, c5, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12,
    s13, s14, t1, tf, t2, t3, fine,
    one_ok (f := fun st => StageB.publics st (cd 68)) hc1, lift_ok hfine, guard_eq g8,
    one_ok (f := fun st => StageB.deep0 st) hc2, one_ok (f := fun st => StageB.reduceRows st st[99]!) hc3,
    lift_ok hc4, lift_ok hc5, one_ok (f := fun st => StageB.opening st c5) hs1, guard_eq g9,
    one_ok (f := fun st => StageB.sumcheck st 0 5) hs2, one_ok (f := fun st => StageB.round1 st) hs3,
    one_ok (f := fun st => StageB.weights st 0) hs4, one_ok (f := fun st => StageB.sampleQueries st 0) hs5,
    one_ok (f := fun st => StageB.leaves0 st st[101]!) hs6, one_ok (f := fun st => StageB.ascend st 0 s6[101]!) hs7,
    guard_eq g10, guard_eq g11, one_ok (f := fun st => StageB.combine st) hs8,
    one_ok (f := fun st => StageB.sumcheck st 5 10) hs9, one_ok (f := fun st => StageB.terminal st s9[101]!) hs10,
    one_ok (f := fun st => StageB.sampleQueries st 1) hs11, one_ok (f := fun st => StageB.weights st 5) hs12,
    one_ok (f := fun st => StageB.leaves1 st st[101]!) hs13, one_ok (f := fun st => StageB.ascend st 1 s13[101]!) hs14,
    guard_eq g12, guard_eq g13, guard_eq g14, one_ok (f := fun st => StageB.load st s9[101]!) ht1, guard_eq g15,
    ?_, ?_, fun j hj => ?_, fun q hq => ?_, lift_ok ht2, guard_eq g16, lift_ok ht3, guard_eq g17⟩
  · have g1 := guard_eq g1
    exact congrArg Word256.val g1
  · rw [kf.1, ke.1, kd.1]; simp only [Refine.Exec.size_set]; rw [kc.1, b1, ka.1]
  · rw [fr _ (by omega), kd.2 _ (by omega), get_set_ne _ _ _ _ (by decide), get_set_ne _ _ _ _ (by decide),
      get_set_ne _ _ _ _ (by decide), get_set_ne _ _ _ _ (by decide),
      get_set_eq _ _ _ (by rw [kc.1, b1, ka.1, t1s]; decide)]
    rfl
  · obtain ⟨x1, x2⟩ := b2 j hj
    rw [fr _ (by omega), fr _ (by omega), frs _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      frs _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), kc.2 _ (by omega), kc.2 _ (by omega)]
    exact ⟨x1, x2⟩
  · rw [fr _ (by omega), frs _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), kc.2 _ (by omega),
      b3 _ (by omega), ka.2 _ (by omega)]

end Bridge
