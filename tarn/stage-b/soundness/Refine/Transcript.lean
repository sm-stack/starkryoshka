import Refine.Exec
import Refine.Lim
import Queries

/-!
# Transcript and domain primitives (Phase B7b)

What the verifier draws, for an arbitrary `Chain.hash`:

* `drawHash_ok`: a draw always succeeds with a word below `2^256`;
* `challenge_spec`: an accepted challenge is a canonical draw `h` (each limb
  of its wire form below `p`, `canon h = 1`) and its coin is `wide h`, a
  register with limbs below `p` whose element is `ofWire h`;
* `point_spec`: a domain point is the top 63 bits of one hash, below `p`.

Nothing here constrains the hash: the coins are whatever it returns.
-/

namespace Refine

open Tarn Tarn.Surface Refine.Exec StageB.Bounds

theorem drawHash_ok (state label round index retry : ℕ) (cd : Call) :
    ∃ d, StageB.drawHash state label round index retry cd = .ok d ∧ d < 2 ^ 256 := by
  unfold StageB.drawHash StdDo.run
  delta StdDo.Action
  simp only [bind, pure, Pure.runIf, seq_run, ret_run, keccakPacked_run, Except.bind]
  repeat' split
  all_goals exact ⟨_, rfl, keccakOf_lt _ _⟩

/-- **An accepted challenge is a canonical draw**, and its coin is `wide`
of it. -/
theorem challenge_spec {state label round h r : ℕ} {cd : Call}
    (e : StageB.challenge state label round cd = .ok (h, r)) :
    StageB.canon h = 1 ∧ r = StageB.wide h ∧
      ∃ retry, StageB.drawHash state label round 0 retry cd = .ok h := by
  unfold StageB.challenge StdDo.run at e
  delta StdDo.Action at e
  simp only [bind, pure, StdDo.run, Pure.runIf, seq_run, ret_run, throw, throwThe, forIn,
    forLoop_run, finish_run, bind_ok_step] at e
  obtain ⟨v, hv, e⟩ := bind_eq_ok.1 e
  let I : ℕ × ℕ → Prop := fun s =>
    s = (0, 0) ∨ (s.2 = StageB.canon s.1 ∧
      ∃ retry, StageB.drawHash state label round 0 retry cd = .ok s.1)
  have step : ∀ i s t, I s → ((StageB.drawHash state label round 0 i cd).bind fun x =>
      if (StageB.canon x == 1) = true then Except.ok (ForInStep.done (x, StageB.canon x))
      else Except.ok (ForInStep.yield (x, StageB.canon x))) = .ok t →
      (match t with | .done t => I t | .yield t => I t) := by
    intro i s t _ e
    obtain ⟨x, hx, e⟩ := bind_eq_ok.1 e
    split at e <;> (cases e; exact Or.inr ⟨rfl, i, hx⟩)
  have hI : I v := loopExc_inv' _ I (fun i s t hs e => step _ s (.yield t) hs e)
    (fun i s t hs e => step _ s (.done t) hs e) _ _ _ (Or.inl rfl) hv
  split at e
  · obtain ⟨_, he, _⟩ := bind_eq_ok.1 e
    delta StdDo.instMonadExceptOfListNatAction Core.fail at he
    cases he
  · rename_i hne
    simp only [Except.ok.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rcases hI with hI | ⟨h2, hd⟩
    · subst hI; simp at hne
    · refine ⟨?_, rfl, hd⟩
      rw [← h2]; simpa using hne

theorem drawHash_lt {state label round index retry h : ℕ} {cd : Call}
    (e : StageB.drawHash state label round index retry cd = .ok h) : h < 2 ^ 256 := by
  obtain ⟨d, hd, hlt⟩ := drawHash_ok state label round index retry cd
  rw [hd] at e; cases e; exact hlt

/-- **A coin is a canonical register**: limbs below `p`, element `ofWire h`. -/
theorem challenge_coin {state label round h r : ℕ} {cd : Call}
    (e : StageB.challenge state label round cd = .ok (h, r)) :
    Lim 0xffffffff00000001 r ∧ toF r = ofWire h ∧ h < 2 ^ 256 := by
  obtain ⟨hc, rfl, retry, hd⟩ := challenge_spec e
  have hlt := drawHash_lt hd
  obtain ⟨c0, c1, c2⟩ := (canon_eq_one h).1 hc
  obtain ⟨w0', w1', w2'⟩ := wide_limbs (x := h) hlt
  exact ⟨⟨w0' ▸ c0, w1' ▸ c1, w2' ▸ c2⟩, toF_wide hlt, hlt⟩

/-- The hash a domain point is cut from. -/
def pointHash (round index : ℕ) (cd : Call) : ℕ :=
  keccakOf cd [(0x737461726b72796f73686b612f626565702f646f6d61696e2f7631, 5, 27),
    (round, 31, 1), (index, 24, 8)]

/-- **A domain point** is the top 63 bits of `pointHash`. -/
theorem point_spec (round index : ℕ) (cd : Call) :
    StageB.point round index cd = .ok (pointHash round index cd / 2 ^ 193) ∧
      pointHash round index cd / 2 ^ 193 < 2 ^ 63 := by
  refine ⟨?_, ?_⟩
  · unfold StageB.point StdDo.run
    delta StdDo.Action
    simp only [bind, pure, seq_run, ret_run, keccakPacked_run, Except.bind]
    rw [wshr_eq _ _ (by decide)]; rfl
  · have := keccakOf_lt cd [(0x737461726b72796f73686b612f626565702f646f6d61696e2f7631, 5, 27),
      (round, 31, 1), (index, 24, 8)]
    unfold pointHash; omega

end Refine
