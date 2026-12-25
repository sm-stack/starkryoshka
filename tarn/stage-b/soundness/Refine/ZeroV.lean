import Refine.Claim0

/-! The zero value word is canonical: its last step is a product. -/

namespace Refine

open Tarn Tarn.Surface Refine.Exec StageB.Bounds

theorem zeroValue_lim {s : Array ℕ} {cd : Call} {zv : ℕ}
    (e : StageB.Claim.zeroValue s cd = .ok zv) : Lim 0xffffffff00000001 zv := by
  unfold StageB.Claim.zeroValue StdDo.run at e
  delta StdDo.Action at e
  simp only [bind, pure, StdDo.run, Pure.runIf, seq_run, ret_run, throw, throwThe, forIn,
    forLoop_run, finish_run, bind_ok_step, keccakPacked_run, loadWord_eq, read_eq,
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at e
  obtain ⟨a, hv, e⟩ := bind_eq_ok.1 e
  obtain ⟨b, hb, e⟩ := bind_eq_ok.1 e
  simp only [Except.bind, Except.ok.injEq] at e
  subst e
  have := loopExc_inv 12 _ (fun i (x : ℕ) => i = 0 ∨ Lim 0xffffffff00000001 x) ?_ 12 a le_rfl
    (Or.inl rfl) b hb
  · exact this.resolve_left (by decide)
  · intro i x _ _ r hr
    subst hr
    refine ⟨fun t ht => (by cases ht), fun t ht => ?_⟩
    simp only [Except.ok.injEq, ForInStep.yield.injEq] at ht
    subst ht
    exact Or.inr (lim_pack _ _ _)

end Refine
