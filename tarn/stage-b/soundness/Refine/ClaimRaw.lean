import Refine.Exec
import Remote

/-!
# The claim values, raw (Phase B7c, Mathlib-free)

The frames of `Claim.claimValues` keep the size of their array, and
`claimValues_spec` gives the claim as the openings appended, by
`openingSum`, to the pins appended, by `pinSum`, to the zerocheck, WHIR
chain and `v` terms.
-/

namespace Refine.Raw

open Tarn Tarn.Surface Refine.Exec

theorem factors_size {s s' : Array Nat} {mode lift : Nat} {cd : Call}
    (e : StageB.Claim.factors s mode lift cd = .ok s') : s'.size = s.size := by
  unfold StageB.Claim.factors at e
  obtain ⟨x, hx, e1⟩ := run_bind_ok e
  have ef := run_pure_ok e1
  subst ef
  have L := forIn_inv0 (fun _ (q : Array Nat × Nat) => q.1.size = s.size) rfl ?st hx
  · exact L
  intro i ⟨st, g⟩ r hi g1 hr
  have hr := run_pure_ok hr
  subst hr
  exact ⟨_, rfl, by simp only [Exec.size_set]; exact g1⟩

/-- A loop of one turn around a size-keeping frame keeps the size. -/
theorem one_size {g : Array Nat → Pure (Array Nat)} {s x : Array Nat} {cd : Call}
    (hg : ∀ a a', g a cd = .ok a' → a'.size = a.size)
    (h : StdDo.run (forIn [:1] s fun _ st => do
      let y ← (monadLift (g st) : StdDo.Action (Array Nat)); pure (ForInStep.yield y)) cd = .ok x) :
    x.size = s.size := by
  have L := forIn_inv0 (fun _ (q : Array Nat) => q.size = s.size) rfl ?st h
  · exact L
  intro i st r hi g1 hr
  obtain ⟨y, hy, hr⟩ := run_bind_ok hr
  have hr := run_pure_ok hr
  subst hr
  exact ⟨_, rfl, (hg st y hy).trans g1⟩

theorem eqTable_size {s s' : Array Nat} {dst lo bits : Nat} {cd : Call}
    (e : StageB.Claim.eqTable s dst lo bits cd = .ok s') : s'.size = s.size := by
  unfold StageB.Claim.eqTable at e
  obtain ⟨x, hx, e1⟩ := run_bind_ok e
  have ef := run_pure_ok e1
  subst ef
  have L := forIn_inv0 (fun _ (q : Array Nat × Nat) => q.1.size = s.size)
    (by simp only [Exec.size_set]) ?st hx
  · exact L
  intro i ⟨st, g⟩ r hi g1 hr
  obtain ⟨y, hy, hr⟩ := run_bind_ok hr
  have hr := run_pure_ok hr
  subst hr
  refine ⟨_, rfl, ?_⟩
  have L2 := forIn_inv0 (fun _ (q : Array Nat) => q.size = s.size) g1 ?st2 hy
  · exact L2
  intro j st2 r2 hj g2 hr2
  have hr2 := run_pure_ok hr2
  subst hr2
  exact ⟨_, rfl, by simp only [Exec.size_set]; exact g2⟩

theorem mask_size {s s' : Array Nat} {k : Nat} {cd : Call}
    (e : StageB.Claim.mask s k cd = .ok s') : s'.size = s.size := by
  unfold StageB.Claim.mask at e
  obtain ⟨x, hx, e1⟩ := run_bind_ok e
  obtain ⟨y, hy, e2⟩ := run_bind_ok e1
  obtain ⟨z, hz, e3⟩ := run_bind_ok e2
  obtain ⟨w, hw, e4⟩ := run_bind_ok e3
  obtain ⟨v, hv, e5⟩ := run_bind_ok e4
  have ef := run_pure_ok e5
  subst ef
  have h1 := one_size (fun a a' h => eqTable_size h) hx
  have h2 := one_size (fun a a' h => eqTable_size h) hy
  simp only [Exec.size_set]; rw [h2, h1]

theorem diffusions_size {s s' : Array Nat} {k : Nat} {cd : Call}
    (e : StageB.Claim.diffusions s k cd = .ok s') : s'.size = s.size := by
  unfold StageB.Claim.diffusions at e
  obtain ⟨x, hx, e1⟩ := run_bind_ok e
  obtain ⟨y, hy, e2⟩ := run_bind_ok e1
  obtain ⟨z, hz, e3⟩ := run_bind_ok e2
  have ef := run_pure_ok e3
  subst ef
  have L1 := forIn_inv (fun _ (q : Array Nat) => q.size = s.size) rfl ?s1 hx
  case s1 =>
    intro i st r hi g1 hr
    have hr := run_pure_ok hr
    subst hr
    exact ⟨_, rfl, by simp only [Exec.size_set]; exact g1⟩
  have L2 := forIn_inv0 (fun _ (q : Array Nat × Nat × Nat) => q.1.size = s.size) L1 ?s2 hy
  case s2 =>
    intro i ⟨st, a, b⟩ r hi g1 hr
    have hr := run_pure_ok hr
    subst hr
    exact ⟨_, rfl, by simp only [Exec.size_set]; exact g1⟩
  have L3 := forIn_inv0 (fun _ (q : Array Nat) => q.size = s.size) L2 ?s3 hz
  case s3 =>
    intro i st r hi g1 hr
    obtain ⟨kk, hk, hr⟩ := run_bind_ok hr
    have hr := run_pure_ok hr
    subst hr
    exact ⟨_, rfl, by simp only [Exec.size_set]; exact g1⟩
  exact L3

/-- A loop of any length around a size-keeping frame keeps the size. -/
theorem many_size {g : Array Nat → Pure (Array Nat)} {s x : Array Nat} {n : Nat} {cd : Call}
    (hg : ∀ a a', g a cd = .ok a' → a'.size = a.size)
    (h : StdDo.run (forIn [:n] s fun _ st => do
      let y ← (monadLift (g st) : StdDo.Action (Array Nat)); pure (ForInStep.yield y)) cd = .ok x) :
    x.size = s.size := by
  have L := forIn_inv0 (fun _ (q : Array Nat) => q.size = s.size) rfl ?st h
  · exact L
  intro i st r hi g1 hr
  obtain ⟨y, hy, hr⟩ := run_bind_ok hr
  have hr := run_pure_ok hr
  subst hr
  exact ⟨_, rfl, (hg st y hy).trans g1⟩

theorem weights_size {s s' : Array Nat} {mode lift : Nat} {cd : Call}
    (e : StageB.Claim.weights s mode lift cd = .ok s') : s'.size = s.size := by
  unfold StageB.Claim.weights at e
  obtain ⟨x1, h1, e1⟩ := run_bind_ok e
  obtain ⟨x2, h2, e2⟩ := run_bind_ok e1
  obtain ⟨x3, h3, e3⟩ := run_bind_ok e2
  obtain ⟨x4, h4, e4⟩ := run_bind_ok e3
  obtain ⟨x5, h5, e5⟩ := run_bind_ok e4
  obtain ⟨x6, h6, e6⟩ := run_bind_ok e5
  obtain ⟨x7, h7, e7⟩ := run_bind_ok e6
  obtain ⟨x8, h8, e8⟩ := run_bind_ok e7
  obtain ⟨x9, h9, e9⟩ := run_bind_ok e8
  obtain ⟨x10, h10, e10⟩ := run_bind_ok e9
  obtain ⟨x11, h11, e11⟩ := run_bind_ok e10
  have ef := run_pure_ok e11
  subst ef
  have a1 := one_size (fun a a' h => factors_size h) h1
  have a2 := one_size (fun a a' h => eqTable_size h) h2
  have a3 := one_size (fun a a' h => eqTable_size h) h3
  have a10 := many_size (fun a a' h => mask_size h) h10
  simp only [Exec.size_set]; rw [a10, a3, a2, a1]

theorem weightsAll_size {s s' : Array Nat} {mode : Nat} {cd : Call}
    (e : StageB.Claim.weightsAll s mode cd = .ok s') : s'.size = s.size := by
  unfold StageB.Claim.weightsAll at e
  obtain ⟨x1, h1, e1⟩ := run_bind_ok e
  obtain ⟨x2, h2, e2⟩ := run_bind_ok e1
  have a1 := one_size (fun a a' h => weights_size h) h1
  have a2 := many_size (fun a a' h => weights_size h) h2
  split at e2
  · have ef := run_pure_ok e2
    subst ef
    simp only [Exec.size_set]; rw [a2, a1]
  · have ef := run_pure_ok e2
    subst ef
    simp only [Exec.size_set]; rw [a2, a1]

theorem claimFields_size {s c s' : Array Nat} {cd : Call}
    (e : StageB.Claim.claimFields s c cd = .ok s') : s'.size = s.size := by
  unfold StageB.Claim.claimFields at e
  obtain ⟨x, hx, e1⟩ := run_bind_ok e
  have ef := run_pure_ok e1
  subst ef
  have L := forIn_inv0 (fun _ (q : Array Nat) => q.size = s.size) rfl ?st hx
  · exact L
  intro i st r hi g1 hr
  have hr := run_pure_ok hr
  subst hr
  exact ⟨_, rfl, by simp only [Exec.size_set]; exact g1⟩

/-- A loop of one turn around a frame runs the frame once. -/
theorem one_ok {g : Array Nat → Pure (Array Nat)} {s x : Array Nat} {cd : Call}
    (h : StdDo.run (forIn [:1] s fun _ st => do
      let y ← (monadLift (g st) : StdDo.Action (Array Nat)); pure (ForInStep.yield y)) cd = .ok x) :
    g s cd = .ok x := by
  have L := forIn_inv0 (fun i st => (i = 0 ∧ st = s) ∨ (i = 1 ∧ g s cd = .ok st)) (Or.inl ⟨rfl, rfl⟩) ?st h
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

/-- **`claimValues`**: the frames in turn, and the claim. -/
theorem claimValues_spec {s c r : Array Nat} {cd : Call} (hs : s.size = 402)
    (e : StageB.Claim.claimValues s c cd = .ok r) :
    ∃ s1 s2 s3 : Array Nat, ∃ mu ot wired known zv known1 sum : Nat,
      StageB.Claim.claimFields s c cd = .ok s1 ∧ s1.size = 402 ∧
      StageB.Claim.noise s1 c[101]! cd = .ok mu ∧ StageB.Claim.oodTerm s1 c[101]! cd = .ok ot ∧
      StageB.Claim.diffusions s1 c[101]! cd = .ok s2 ∧ StageB.Claim.weightsAll s2 c[101]! cd = .ok s3 ∧
      StageB.Claim.wiring s3 cd = .ok wired ∧ StageB.Claim.known8 s3 wired cd = .ok known ∧
      StageB.Claim.zeroValue s3 cd = .ok zv ∧
      StageB.Claim.pinSum c c[101]! c[103]! (StageB.Claim.scale (wadd (StageB.Claim.mul (wadd
          (StageB.Claim.mul s1[203]! c[103]!) (StageB.sub (StageB.Claim.mul s1[203]! (wadd s3[StageB.Claim.cLan]!
            (StageB.Claim.mul s3[183]! ot))) (StageB.Claim.mul mu known))) c[103]!) zv) 1) cd = .ok known1 ∧
      StageB.Claim.openingSum c c[103]! known1 cd = .ok sum ∧ r[100]! = sum := by
  unfold StageB.Claim.claimValues at e
  obtain ⟨x1, h1, e1⟩ := run_bind_ok e
  obtain ⟨mu, h2, e2⟩ := run_bind_ok e1
  obtain ⟨ot, h3, e3⟩ := run_bind_ok e2
  obtain ⟨x2, h4, e4⟩ := run_bind_ok e3
  obtain ⟨x3, h5, e5⟩ := run_bind_ok e4
  obtain ⟨wired, h6, e6⟩ := run_bind_ok e5
  obtain ⟨known, h7, e7⟩ := run_bind_ok e6
  obtain ⟨zv, h8, e8⟩ := run_bind_ok e7
  obtain ⟨known1, h9, e9⟩ := run_bind_ok e8
  obtain ⟨sum, h10, e10⟩ := run_bind_ok e9
  have ef := run_pure_ok e10
  subst ef
  simp only [read_eq, show StageB.C.mode = 101 from rfl, show StageB.C.delta = 103 from rfl] at h2 h3 h4 h5 h9 h10
  have g1 := one_ok (g := fun st => StageB.Claim.claimFields st c) h1
  have g4 := one_ok (g := fun st => StageB.Claim.diffusions st c[101]!) h4
  have g5 := one_ok (g := fun st => StageB.Claim.weightsAll st c[101]!) h5
  have z1 := (claimFields_size g1).trans hs
  have z2 := (diffusions_size g4).trans z1
  have z3 := (weightsAll_size g5).trans z2
  refine ⟨x1, x2, x3, mu, ot, wired, known, zv, known1, sum, g1, z1, h2, h3, g4, g5, h6, h7, h8, ?_, h10, ?_⟩
  · rw [show StageB.C.pub StageB.pV = 203 from rfl, show StageB.C.pub StageB.pGamma = 183 from rfl] at h9
    exact h9
  · exact get_set_eq _ _ _ (by rw [z3]; decide)

/-- **`claimStage`** runs `claimValues` on a zero array and stores its claim. -/
theorem claimStage_spec {c c' : Array Nat} {cd : Call} (e : StageB.claimStage c cd = .ok c') :
    ∃ r, StageB.Claim.claimValues (Array.replicate 402 0) c cd = .ok r ∧ c' = c.set! 100 r[100]! := by
  unfold StageB.claimStage at e
  cases h : StageB.Claim.claimValues (Array.replicate StageB.C.size 0) c cd with
  | error err => rw [h] at e; cases e
  | ok r =>
    rw [h] at e
    injection e with e
    exact ⟨r, h, e.symm⟩

/-- **`airStage`** runs `airCheck` on a zero array and stores its verdict. -/
theorem airStage_spec {c c' : Array Nat} {cd : Call} (e : StageB.airStage c cd = .ok c') :
    ∃ r, StageB.Air.airCheck (Array.replicate 402 0) c cd = .ok r ∧ c' = c.set! 98 r[98]! := by
  unfold StageB.airStage at e
  cases h : StageB.Air.airCheck (Array.replicate StageB.C.size 0) c cd with
  | error err => rw [h] at e; cases e
  | ok r =>
    rw [h] at e
    injection e with e
    exact ⟨r, h, e.symm⟩

end Refine.Raw
