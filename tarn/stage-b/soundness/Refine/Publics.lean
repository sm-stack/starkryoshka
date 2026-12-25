import Refine.Exec
import Refine.Lim
import Reduce

/-!
# The publics, bounded (Phase B7c)

`publics_lim`: every word `publics` leaves between the statement words and
the openings (`C.words` through `C.pub`) has limbs below `2^64`.
-/

namespace Refine

open Tarn Tarn.Surface Refine.Exec StageB.Bounds Finset

theorem lim_ofBase {x : ℕ} (hx : x < 0x10000000000000000) : Lim 0x10000000000000000 (StageB.ofBase x) := by
  have e : StageB.ofBase x = reg x 0 0 := by
    unfold StageB.ofBase; rw [wshl_eq _ _ (by decide)]; unfold reg; omega
  rw [e]; exact lim_reg hx (by norm_num) (by norm_num) (by norm_num)

/-- The words of the statement range are bounded. -/
def PubOK (s : Array ℕ) : Prop := ∀ k, 115 ≤ k → k < 204 → Lim 0x10000000000000000 s[k]!

theorem pubOK_set {s : Array ℕ} {i v : ℕ} (h : PubOK s) (hv : (115 ≤ i ∧ i < 204) → Lim 0x10000000000000000 v) :
    PubOK (s.set! i v) := by
  intro k k1 k2
  rw [get_set]
  split
  · rename_i hh; obtain ⟨rfl, -⟩ := hh; exact hv ⟨k1, k2⟩
  · exact h k k1 k2

theorem publics_lim {s s' : Array ℕ} {mode : ℕ} {cd : Call} (hm : mode < 2) (hs : PubOK s)
    (e : StageB.publics s mode cd = .ok s') : PubOK s' := by
  unfold StageB.publics at e
  rw [withCall_run] at e
  obtain ⟨hsz, e0⟩ := run_guard_ok e
  obtain ⟨x, hx, e1⟩ := run_bind_ok e0
  obtain ⟨y, hy, e2⟩ := run_bind_ok e1
  obtain ⟨t, ht, e3⟩ := run_bind_ok e2
  obtain ⟨z, hz, e4⟩ := run_bind_ok e3
  have l1 := forIn_inv0 (fun _ (q : Array ℕ × ℕ × ℕ) => PubOK q.1)
    (pubOK_set hs (fun h => by rw [show StageB.C.mode = 101 from rfl] at h; omega)) ?s1 hx
  case s1 =>
    intro i ⟨st, acc, pos⟩ r hi g hr
    simp only at g
    split at hr
    · have hr := run_pure_ok hr
      subst hr
      refine ⟨_, rfl, pubOK_set g fun _ => (lim_wide (Call.word_lt cd _)).1⟩
    · have hr := run_pure_ok hr
      subst hr
      exact ⟨_, rfl, g⟩
  have l1' : PubOK (x.1.set! (StageB.C.pub StageB.pV) (StdDo.uncheckedRead x.1 (StageB.C.pub StageB.pChain))) :=
    pubOK_set l1 fun _ => l1 193 (by decide) (by decide)
  have l2 := forIn_inv0 (fun _ (q : Array ℕ × ℕ) => PubOK q.1) l1' ?s2 hy
  case s2 =>
    intro i ⟨st, acc⟩ r hi g hr
    simp only at g
    have hr := run_pure_ok hr
    subst hr
    refine ⟨_, rfl, pubOK_set (pubOK_set g fun _ => lim_ofBase ?_) fun _ => lim_ofBase ?_⟩
    · unfold Tarn.wshr; simp only [show (192 : ℕ) < 256 from by decide, ite_true, loadWord_eq]
      have := Refine.Exec.word_lt cd (wadd x.2.2 (wmul 8 i)); omega
    · rw [wand_lane]; exact Nat.mod_lt _ (by decide)
  have cst : ∀ a b : ℕ, a < 0x10000000000000000 → b < 0x10000000000000000 →
      Lim 0x10000000000000000 (StageB.ofBase (Tarn.choose mode a b)) := fun a b ha hb => by
    unfold Tarn.choose; split
    · exact lim_ofBase hb
    · exact lim_ofBase ha
  have l3 := forIn_inv0 (fun _ (q : Array ℕ) => PubOK q) ?i3 ?s3 hz
  case i3 =>
    refine pubOK_set (pubOK_set (pubOK_set (pubOK_set (pubOK_set (pubOK_set (pubOK_set (pubOK_set
      (pubOK_set (pubOK_set l2 ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · intro h; rw [show StageB.C.ok = 98 from rfl] at h; omega
    · intro _; exact cst _ _ (by norm_num) (by norm_num)
    · intro _; exact cst _ _ (by norm_num) (by norm_num)
    · intro _; exact cst _ _ (by norm_num) (by norm_num)
    · intro _; exact cst _ _ (by norm_num) (by norm_num)
    · intro _; exact lim_ofBase (by norm_num)
    · intro _; exact lim_ofBase (by norm_num)
    · intro _; exact lim_ofBase (by unfold Tarn.wadd; omega)
    · intro _; exact lim_ofBase (by norm_num)
    · intro _; exact cst _ _ (by norm_num) (by norm_num)
  case s3 =>
    intro i st r hi g hr
    have hr := run_pure_ok hr
    subst hr
    refine ⟨_, rfl, pubOK_set g fun h => ?_⟩
    have : StageB.C.tab i = i := (wadd_small (by omega)).trans (Nat.zero_add i)
    rw [this] at h; omega
  split at e4
  · obtain ⟨h, -, e5⟩ := run_bind_ok e4
    have ef := run_pure_ok e5
    subst ef
    exact pubOK_set l3 fun h => by rw [show StageB.C.h = 99 from rfl] at h; omega
  · obtain ⟨h, -, e5⟩ := run_bind_ok e4
    have ef := run_pure_ok e5
    subst ef
    exact pubOK_set l3 fun h => by rw [show StageB.C.h = 99 from rfl] at h; omega

/-- The mode slot and the size. -/
def ModeOK (mode : ℕ) (s : Array ℕ) : Prop := s.size = 402 ∧ s[101]! = mode

theorem modeOK_set {mode : ℕ} {s : Array ℕ} {i v : ℕ} (h : ModeOK mode s) (hi : i ≠ 101) :
    ModeOK mode (s.set! i v) :=
  ⟨by rw [Exec.size_set]; exact h.1, by rw [get_set_ne _ _ _ _ hi]; exact h.2⟩

theorem publics_mode {s s' : Array ℕ} {mode : ℕ} {cd : Call}
    (e : StageB.publics s mode cd = .ok s') : ModeOK mode s' := by
  unfold StageB.publics at e
  rw [withCall_run] at e
  obtain ⟨hsz, e0⟩ := run_guard_ok e
  have hs : s.size = 402 := by simpa [StageB.C.size] using hsz
  obtain ⟨x, hx, e1⟩ := run_bind_ok e0
  obtain ⟨y, hy, e2⟩ := run_bind_ok e1
  obtain ⟨t, ht, e3⟩ := run_bind_ok e2
  obtain ⟨z, hz, e4⟩ := run_bind_ok e3
  have i0 : ModeOK mode (s.set! StageB.C.mode mode) :=
    ⟨by rw [Exec.size_set]; exact hs, get_set_eq _ _ _ (by rw [hs]; decide)⟩
  have l1 := forIn_inv0 (fun _ (q : Array ℕ × ℕ × ℕ) => ModeOK mode q.1) i0 ?s1 hx
  case s1 =>
    intro i ⟨st, acc, pos⟩ r hi g hr
    simp only at g
    split at hr
    · have hr := run_pure_ok hr
      subst hr
      refine ⟨_, rfl, modeOK_set g ?_⟩
      show wadd 135 i ≠ 101; rw [wadd_small (by omega)]; omega
    · have hr := run_pure_ok hr
      subst hr
      exact ⟨_, rfl, g⟩
  have l1' := modeOK_set (i := StageB.C.pub StageB.pV)
    (v := StdDo.uncheckedRead x.1 (StageB.C.pub StageB.pChain)) l1 (by decide)
  have l2 := forIn_inv0 (fun _ (q : Array ℕ × ℕ) => ModeOK mode q.1) l1' ?s2 hy
  case s2 =>
    intro i ⟨st, acc⟩ r hi g hr
    simp only at g
    have hr := run_pure_ok hr
    subst hr
    refine ⟨_, rfl, modeOK_set (modeOK_set g ?_) ?_⟩
    · show wadd 127 i ≠ 101; rw [wadd_small (by omega)]; omega
    · show wadd 115 i ≠ 101; rw [wadd_small (by omega)]; omega
  have l3 := forIn_inv0 (fun _ (q : Array ℕ) => ModeOK mode q) ?i3 ?s3 hz
  case i3 =>
    refine modeOK_set (modeOK_set (modeOK_set (modeOK_set (modeOK_set (modeOK_set (modeOK_set (modeOK_set
      (modeOK_set (modeOK_set l2 ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;> decide
  case s3 =>
    intro i st r hi g hr
    have hr := run_pure_ok hr
    subst hr
    refine ⟨_, rfl, modeOK_set g ?_⟩
    have : StageB.C.tab i = i := (wadd_small (by omega)).trans (Nat.zero_add i)
    rw [this]; omega
  split at e4
  · obtain ⟨h, -, e5⟩ := run_bind_ok e4
    have ef := run_pure_ok e5
    subst ef
    exact modeOK_set l3 (by decide)
  · obtain ⟨h, -, e5⟩ := run_bind_ok e4
    have ef := run_pure_ok e5
    subst ef
    exact modeOK_set l3 (by decide)

end Refine
