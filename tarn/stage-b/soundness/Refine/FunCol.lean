import Refine.Horner2
import Refine.Exec
import Refine.Lim
import Refine.Rep
import Refine.FunF
import Functional

/-!
# Column sums of the final polynomial (Phase B7c, Leg C)

`inner_spec`: `Functional.inner` is a Horner sum in `δ` of every other final
polynomial entry, going down from `cell`.
-/

namespace Refine.FunCol

open Tarn Tarn.Surface Refine.Exec StageB.Bounds Finset

theorem inner_spec {s : Array ℕ} {d cell count v : ℕ} {cd : Call} (hc : count < 32) (hcell : 2 * count ≤ cell + 2)
    (hcl : cell < 256) (hd : Lim 0xffffffff00000001 d) (ho : ∀ i < count, l0 s[96 + ((cell - 2 * i) % 128)]! < 2 ^ 80)
    (e : StageB.Functional.inner s d cell count cd = .ok v) :
    Lim 0xffffffff00000001 v ∧
      toF v = ∑ k ∈ range count, toF s[96 + ((cell - 2 * (count - 1 - k)) % 128)]! * toF d ^ k := by
  unfold StageB.Functional.inner StdDo.run at e
  delta StdDo.Action at e
  simp only [bind, pure, StdDo.run, Pure.runIf, seq_run, ret_run, throw, throwThe, forIn,
    forLoop_run, finish_run, bind_ok_step, keccakPacked_run, loadWord_eq, read_eq,
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at e
  obtain ⟨⟨a0, a1, a2⟩, hv, e⟩ := bind_eq_ok.1 e
  simp only [Except.ok.injEq] at e
  subst e
  have hn : wand count 31 = count := by
    rw [show (31 : ℕ) = 2 ^ 5 - 1 from rfl, wand_mask]; omega
  rw [hn] at hv
  have := loopExc_inv count _ (fun i (a : ℕ × ℕ × ℕ) => a.1 < 0xffffffff00000001 ∧
      a.2.1 < 0xffffffff00000001 ∧ a.2.2 < 0xffffffff00000001 ∧
      lift3 a.1 a.2.1 a.2.2 = ∑ k ∈ range i, toF s[96 + ((cell - 2 * (i - 1 - k)) % 128)]! * toF d ^ k) ?_ count
    _ le_rfl ⟨by decide, by decide, by decide, by simp [lift3]⟩ (a0, a1, a2) hv
  · obtain ⟨b0, b1, b2, hl⟩ := this
    simp only at b0 b1 b2 hl
    have ej : StageB.join a0 a1 a2 = reg a0 a1 a2 := by
      rw [show StageB.join a0 a1 a2 = Tarn.wor (Tarn.wor (Tarn.wshl 160 a0) (Tarn.wshl 80 a1)) a2 from rfl,
        or3 (by omega) (by omega) (by omega)]
    refine ⟨ej ▸ lim_reg b0 b1 b2 (by norm_num), ?_⟩
    rw [toF_join (by omega) (by omega) (by omega), hl]
  · intro i st hi hI r hr
    subst hr
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · cases ht
    simp only [Except.ok.injEq, ForInStep.yield.injEq] at ht
    subst ht
    have hidx : 0 + (count - min (count - i) count) * 1 = i := by omega
    have hix : wadd (StageB.T.poly 0) (wand (wsub cell (wmul 2 i)) 127) = 96 + (cell - 2 * i) % 128 := by
      rw [wmul_lit (by omega), show (127 : ℕ) = 2 ^ 7 - 1 from rfl, wand_mask,
        show wsub cell (2 * i) = cell - 2 * i by unfold Tarn.wsub; omega,
        show StageB.T.poly 0 = 96 from rfl, wadd_lit (by omega)]; rfl
    rw [hidx, hix]
    obtain ⟨b0, b1, b2, hl⟩ := hI
    have step := horner_add (a0 := st.1) (a1 := st.2.1) (a2 := st.2.2) (r := s[96 + (cell - 2 * i) % 128]!)
      (by omega) (by omega) (by omega) ⟨hd.1, hd.2.1, hd.2.2⟩ (ho i hi)
    simp only [] at step
    obtain ⟨c0, c1, c2, step⟩ := step
    dsimp only
    refine ⟨c0, c1, c2, ?_⟩
    rw [step, hl, sum_range_succ', sum_mul]
    have hs : ∑ k ∈ range i, toF s[96 + (cell - 2 * (i + 1 - 1 - (k + 1))) % 128]! * toF d ^ (k + 1) =
        ∑ k ∈ range i, toF s[96 + (cell - 2 * (i - 1 - k)) % 128]! * toF d ^ k * toF d :=
      sum_congr rfl fun k hk => by
        rw [show i + 1 - 1 - (k + 1) = i - 1 - k by omega, pow_succ]; ring
    rw [hs, show i + 1 - 1 - 0 = i by omega, pow_zero, mul_one]

theorem inner_run {s : Array ℕ} {d cell count v : ℕ} {cd : Call}
    (e : StdDo.run (StageB.Functional.inner s d cell count) cd = .ok v) :
    StageB.Functional.inner s d cell count cd = .ok v := by
  exact e

/-- **One run of columns**: the prefix sum at `last` from the one `count`
columns earlier. -/
theorem segment_spec {s s' : Array ℕ} {last count : ℕ} {cd : Call} (hs : s.size = 682)
    (h1 : 1 ≤ count) (hc : count < 32) (hcl : count ≤ last) (hl : last ≤ 64)
    (hd : Lim 0xffffffff00000001 s[2]!) (hw : Lim 0xffffffff00000001 s[224 + (last - count)]!)
    (ho : ∀ q < 128, l0 s[96 + q]! < 2 ^ 80)
    (e : StageB.Functional.segment s last count cd = .ok s') :
    s'.size = 682 ∧ (∀ j, j ≠ 517 + 2 * last → j ≠ 518 + 2 * last → s'[j]! = s[j]!) ∧
      ∀ h < 2, ∃ m, Lim 0xffffffff00000001 m ∧
        toF m = toF s[224 + (last - count)]! *
          ∑ k ∈ range count, toF s[96 + (h + 2 * (last - count + k))]! * toF s[2]! ^ k ∧
        s'[517 + 2 * last + h]! = wadd s[517 + 2 * (last - count) + h]! m := by
  unfold StageB.Functional.segment at e
  obtain ⟨y0, hy0, e1⟩ := run_bind_ok e
  obtain ⟨y1, hy1, e2⟩ := run_bind_ok e1
  have e2 := run_pure_ok e2
  subst e2
  have hD : StageB.T.delta = 2 := rfl
  have hW : wadd (StageB.T.dp 0) (wand (wsub last count) 63) = 224 + (last - count) := by
    rw [show wsub last count = last - count by unfold Tarn.wsub; omega,
      show (63 : ℕ) = 2 ^ 6 - 1 from rfl, wand_mask, show StageB.T.dp 0 = 224 from rfl,
      Nat.mod_eq_of_lt (by omega), wadd_lit (by omega)]
  have hA : wmul 2 (wsub last 1) = 2 * (last - 1) := by
    rw [show wsub last 1 = last - 1 by unfold Tarn.wsub; omega, wmul_lit (by omega)]
  have hA1 : wadd (2 * (last - 1)) 1 = 2 * (last - 1) + 1 := wadd_lit (by omega)
  have hT : wmod (wmul 2 (wand last 127)) 131 = 2 * last := by
    rw [show (127 : ℕ) = 2 ^ 7 - 1 from rfl, wand_mask, Nat.mod_eq_of_lt (by omega), wmul_lit (by omega)]
    unfold Tarn.wmod; rw [if_neg (by decide)]; omega
  have hS : wmod (wmul 2 (wsub last count)) 131 = 2 * (last - count) := by
    rw [show wsub last count = last - count by unfold Tarn.wsub; omega, wmul_lit (by omega)]
    unfold Tarn.wmod; rw [if_neg (by decide)]; omega
  have p0 : ∀ x, x ≤ 200 → wadd (StageB.T.sum 0) x = 517 + x := fun x hx => by
    rw [show StageB.T.sum 0 = 517 from rfl]; exact wadd_lit (by omega)
  have p1 : ∀ x, x ≤ 200 → wadd (StageB.T.sum 1) x = 518 + x := fun x hx => by
    rw [show StageB.T.sum 1 = 518 from rfl]; exact wadd_lit (by omega)
  simp only [read_eq, hD, hW, hA, hA1, hT, hS, p0 _ (show 2 * last ≤ 200 by omega),
    p0 _ (show 2 * (last - count) ≤ 200 by omega), p1 _ (show 2 * last ≤ 200 by omega),
    p1 _ (show 2 * (last - count) ≤ 200 by omega)] at hy0 hy1 ⊢
  have I : ∀ h < 2, ∀ v, StageB.Functional.inner s s[2]! (2 * (last - 1) + h) count cd = .ok v →
      Lim 0xffffffff00000001 v ∧
        toF v = ∑ k ∈ range count, toF s[96 + (h + 2 * (last - count + k))]! * toF s[2]! ^ k := by
    intro h hh v ev
    obtain ⟨l, t⟩ := inner_spec hc (by omega) (by omega) hd (fun i hi => ho _ (Nat.mod_lt _ (by decide))) ev
    refine ⟨l, t.trans (sum_congr rfl fun k hk => ?_)⟩
    have := mem_range.1 hk
    rw [show (2 * (last - 1) + h - 2 * (count - 1 - k)) % 128 = h + 2 * (last - count + k) by omega]
  obtain ⟨l0', t0⟩ := I 0 (by decide) y0 (inner_run hy0)
  obtain ⟨l1', t1⟩ := I 1 (by decide) y1 (inner_run hy1)
  have z0 : 517 + 2 * last < s.size := by omega
  have z1 : ∀ v, 518 + 2 * last < (s.set! (517 + 2 * last) v).size := fun v => by
    simp only [Exec.size_set]; omega
  refine ⟨by simp only [Exec.size_set, hs], fun j j0 j1 => ?_, fun h hh => ?_⟩
  · rw [get_set_ne _ _ _ _ (Ne.symm j1), get_set_ne _ _ _ _ (Ne.symm j0)]
  · have wd := hw.wide (by norm_num)
    rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl
    · have L := lim_times wd (l0'.wide (by norm_num))
      refine ⟨StageB.Functional.mul s[224 + (last - count)]! y0, L.1, ?_, ?_⟩
      · rw [show StageB.Functional.mul = StageB.times from rfl, L.2, t0]
      · rw [get_set_ne _ _ _ _ (by omega), Nat.add_zero, Nat.add_zero, get_set_eq _ _ _ z0]
    · have L := lim_times wd (l1'.wide (by norm_num))
      refine ⟨StageB.Functional.mul s[224 + (last - count)]! y1, L.1, ?_, ?_⟩
      · rw [show StageB.Functional.mul = StageB.times from rfl, L.2, t1]
      · rw [show 517 + 2 * last + 1 = 518 + 2 * last by omega, get_set_eq _ _ _ (z1 _),
          get_set_ne _ _ _ _ (by omega), show 517 + 2 * (last - count) + 1 = 518 + 2 * (last - count) by omega]

theorem once {σ : Type} {init t : σ} {g : σ → StdDo.Action σ} {cd : Call}
    (e : StdDo.run (forIn [:1] init (fun _ s => do let x ← g s; pure (ForInStep.yield x))) cd = .ok t) :
    StdDo.run (g init) cd = .ok t := by
  have := forIn_inv0 (n := 1) (fun i st => (i = 0 → st = init) ∧ (i = 1 → StdDo.run (g init) cd = .ok st))
    ⟨fun _ => rfl, fun h => absurd h (by decide)⟩ ?_ e
  · exact this.2 rfl
  intro i s r hi hI hr
  have hi0 : i = 0 := by omega
  subst hi0
  have hs := hI.1 rfl
  subst hs
  obtain ⟨a, ha, hp⟩ := run_bind_ok hr
  have hp := run_pure_ok hp
  exact ⟨a, hp.symm, fun h => absurd h (by decide), fun _ => ha⟩

/-- The column runs of `columnSums`: run `i` ends at `lastOf i` and spans `cntOf i` columns. -/
def lastOf (i : ℕ) : ℕ := wand (wshr (wmul 8 i) 1184786219301166124040) 127
def cntOf (i : ℕ) : ℕ := wand (wshr (wmul 8 i) 110968981859932046344) 31
/-- The end of the run before run `i`. -/
def prevOf (i : ℕ) : ℕ := if i = 0 then 0 else lastOf (i - 1)

theorem runs_ok : ∀ i < 9, 1 ≤ cntOf i ∧ cntOf i < 32 ∧ cntOf i ≤ lastOf i ∧ lastOf i ≤ 64 ∧
    lastOf i - cntOf i = prevOf i ∧ prevOf i < lastOf i := by decide

theorem prev_mono : ∀ i < 9, ∀ i' ≤ i, prevOf i' ≤ prevOf i := by decide

theorem lastOf_vals : lastOf 0 = 8 ∧ lastOf 1 = 12 ∧ lastOf 2 = 16 ∧ lastOf 3 = 32 ∧ lastOf 4 = 48 ∧
    lastOf 5 = 53 ∧ lastOf 6 = 54 ∧ lastOf 7 = 58 ∧ lastOf 8 = 64 := by decide

theorem segment_run {s s' : Array ℕ} {last count : ℕ} {cd : Call}
    (e : StdDo.run (StageB.Functional.segment s last count) cd = .ok s') :
    StageB.Functional.segment s last count cd = .ok s' := e

/-- The prefix sums of the final polynomial entries `T q = toF s[96 + q]`. -/
noncomputable def colT (s : Array ℕ) (q : ℕ) : F := toF s[96 + q]!

set_option maxRecDepth 10000 in
/-- **The column sums**: `δ` powers at `dp`, the prefix sums at the run ends
and the digit sums. -/
theorem columnSums_spec {s s' : Array ℕ} {k : ℕ} {cd : Call} (hs : s.size = 682)
    (hd : Lim 0xffffffff00000001 s[2]!) (ho : ∀ q < 128, Lim 0x10000000000000000 s[96 + q]!)
    (e : StageB.Functional.columnSums s k cd = .ok s') :
    s'.size = 682 ∧ (∀ j < 224, s'[j]! = s[j]!) ∧ (∀ j, 289 ≤ j → j < 517 → s'[j]! = s[j]!) ∧
      (∀ c < 65, Rep 0xffffffff00000001 s'[224 + c]! (toF s[2]! ^ c)) ∧
      (∀ i < 9, ∀ h < 2, Rep (1 + 9 * 0xffffffff00000001) s'[517 + 2 * lastOf i + h]!
        (FunF.colSum (toF s[2]!) (colT s) (lastOf i) h)) ∧
      (∀ n ≤ 32, Rep (1 + 32 * 0xffffffff00000001) s'[649 + n]! (FunF.digSum (colT s) n)) := by
  set δ := toF s[2]!
  unfold StageB.Functional.columnSums at e
  obtain ⟨⟨x1, w1⟩, h1, e⟩ := run_bind_ok e
  obtain ⟨x2, h2, e⟩ := run_bind_ok e
  obtain ⟨x3, h3, e⟩ := run_bind_ok e
  obtain ⟨⟨x4, v4⟩, h4, e⟩ := run_bind_ok e
  have e := run_pure_ok e
  subst e
  simp only [read_eq] at h1 h2 h3 h4
  have hn : wand (wsub s.size (wsub StageB.T.size 65)) 127 = 65 := by rw [hs]; decide
  have ht : wsub s.size (wsub StageB.T.size (StageB.T.dp 65)) = 289 := by rw [hs]; decide
  rw [hn, ht] at h1
  have hD : StageB.T.delta = 2 := rfl
  rw [hD] at h1
  -- powers of δ
  have L1 := forIn_inv0 (fun c (st : Array ℕ × ℕ) => st.1.size = 682 ∧
      (∀ j, (j < 224 ∨ 289 ≤ j) → st.1[j]! = s[j]!) ∧
      (∀ c' < c, Rep 0xffffffff00000001 st.1[224 + c']! (δ ^ c')) ∧ Rep 0xffffffff00000001 st.2 (δ ^ c))
    ⟨hs, fun _ _ => rfl, fun _ h => absurd h (by omega), ⟨(rep_one).1.mono (by norm_num), by
      rw [pow_zero]; exact rep_one.2⟩⟩ ?_ h1
  case refine_1 =>
    intro c st q hc ⟨g1, g2, g3, g4⟩ hq
    have hq := run_pure_ok hq
    subst hq
    have hix : wsub 289 (wsub 65 c) = 224 + c := by unfold Tarn.wsub; omega
    rw [hix]
    have z0 : 224 + c < st.1.size := by rw [g1]; omega
    refine ⟨_, rfl, by simp only [Exec.size_set, g1], fun j hj => ?_, fun c' hc' => ?_, ?_⟩
    · rw [get_set_ne _ _ _ _ (by omega)]; exact g2 j hj
    · by_cases hcc : c' < c
      · rw [get_set_ne _ _ _ _ (by omega)]; exact g3 c' hcc
      · rw [show c' = c by omega, get_set_eq _ _ _ z0]; exact g4
    · have L := lim_times (g4.wide (by norm_num)) (hd.wide (by norm_num))
      exact ⟨L.1, by rw [L.2, g4.2, pow_succ]⟩
  obtain ⟨y1, y2, y3, -⟩ := L1
  simp only at y1 y2 y3
  -- zero the first prefix sums
  have L2 := forIn_inv0 (fun h (x : Array ℕ) => x.size = 682 ∧ (∀ j, (j < 517 ∨ 519 ≤ j) → x[j]! = x1[j]!) ∧
      ∀ h' < h, x[517 + h']! = 0) ⟨y1, fun _ _ => rfl, fun _ h => absurd h (by omega)⟩ ?_ h2
  case refine_1 =>
    intro h x q hh ⟨g1, g2, g3⟩ hq
    have hq := run_pure_ok hq
    subst hq
    have hix : StageB.T.sum h = 517 + h := wadd_lit (by omega)
    rw [hix]
    have z0 : 517 + h < x.size := by rw [g1]; omega
    refine ⟨_, rfl, by simp only [Exec.size_set, g1], fun j hj => ?_, fun h' hh' => ?_⟩
    · rw [get_set_ne _ _ _ _ (by omega)]; exact g2 j hj
    · by_cases hc : h' < h
      · rw [get_set_ne _ _ _ _ (by omega)]; exact g3 h' hc
      · rw [show h' = h by omega, get_set_eq _ _ _ z0]
  obtain ⟨z1, z2, z3⟩ := L2
  -- the runs
  have L3 := forIn_inv0 (fun i (x : Array ℕ) => x.size = 682 ∧ (∀ j, (j < 517 ∨ 647 ≤ j) → x[j]! = x2[j]!) ∧
      ∀ i' ≤ i, i' < 10 → ∀ h < 2, Rep (1 + i' * 0xffffffff00000001) x[517 + 2 * prevOf i' + h]!
        (FunF.colSum δ (colT s) (prevOf i') h))
    ⟨z1, fun _ _ => rfl, fun i' hi' _ h hh => by
      rw [show i' = 0 by omega]
      have : prevOf 0 = 0 := rfl
      simp only [this, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
      rw [z3 h hh]
      exact ⟨rep_zero.1, by simp [FunF.colSum, rep_zero.2]⟩⟩ ?_ h3
  case refine_1 =>
    intro i x q hi ⟨g1, g2, g3⟩ hq
    obtain ⟨a, ha, hq⟩ := run_bind_ok hq
    have hq := run_pure_ok hq
    subst hq
    have ha := segment_run (once ha)
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := runs_ok i hi
    have xs : ∀ j, (j < 224 ∨ (289 ≤ j ∧ j < 517)) → x[j]! = s[j]! := fun j hj => by
      rw [g2 j (by omega), z2 j (by omega), y2 j (by omega)]
    obtain ⟨a1, a2, a3⟩ := segment_spec g1 r1 r2 r3 r4 (by rw [xs 2 (by omega)]; exact hd)
      (by rw [g2 _ (by omega), z2 _ (by omega)]; exact (y3 _ (by omega)).1)
      (fun q hq => by rw [xs _ (by omega)]; exact lt_trans (ho q hq).1 (by norm_num)) ha
    refine ⟨_, rfl, a1, fun j hj => ?_, fun i' hi' hi10 h hh => ?_⟩
    · rw [a2 j (by omega) (by omega)]; exact g2 j hj
    · by_cases hc : i' ≤ i
      · have := prev_mono i hi i' hc
        rw [a2 _ (by omega) (by omega)]; exact g3 i' hc hi10 h hh
      · have hi1 : i' = i + 1 := by omega
        subst hi1
        have hp : prevOf (i + 1) = lastOf i := by simp [prevOf]
        rw [hp]
        obtain ⟨m, lm, tm, em⟩ := a3 h hh
        rw [em]
        have old := g3 i le_rfl (by omega) h hh
        rw [← r5] at old
        have hw : toF x[224 + (lastOf i - cntOf i)]! = δ ^ (lastOf i - cntOf i) := by
          rw [g2 _ (by omega), z2 _ (by omega)]; exact (y3 _ (by omega)).2
        have := rep_wadd old ⟨lm, tm⟩ (by norm_num; omega)
        refine (this.mono (by omega)).congr ?_
        rw [hw, xs 2 (by omega)]
        unfold FunF.colSum
        conv_rhs => rw [show lastOf i = (lastOf i - cntOf i) + cntOf i by omega, sum_range_add]
        rw [mul_sum, add_right_inj]
        refine sum_congr rfl fun k hk => ?_
        have := mem_range.1 hk
        rw [xs _ (by omega), colT, pow_add]; ring
  obtain ⟨u1, u2, u3⟩ := L3
  -- the digit sums
  have hz : StageB.T.sum 132 = 649 := rfl
  rw [hz] at h4
  have L4 := forIn_inv0 (fun i (st : Array ℕ × ℕ) => st.1.size = 682 ∧
      (∀ j, j < 649 → st.1[j]! = x3[j]!) ∧
      (∀ i' ≤ i, Rep (1 + i' * 0xffffffff00000001) st.1[649 + i']! (FunF.digSum (colT s) i')) ∧
      Rep (1 + i * 0xffffffff00000001) st.2 (FunF.digSum (colT s) i))
    ⟨by simp only [Exec.size_set, u1], fun j hj => by rw [get_set_ne _ _ _ _ (by omega)],
      fun i' hi' => by
        rw [show i' = 0 by omega, Nat.add_zero, get_set_eq _ _ _ (by rw [u1]; omega)]
        exact ⟨rep_zero.1.mono (by norm_num), by simp [FunF.digSum, rep_zero.2]⟩,
      ⟨rep_zero.1.mono (by norm_num), by simp [FunF.digSum, rep_zero.2]⟩⟩ ?_ h4
  case refine_1 =>
    intro i st q hi ⟨g1, g2, g3, g4⟩ hq
    have hq := run_pure_ok hq
    subst hq
    have hm : wmul 2 i = 2 * i := wmul_lit (by omega)
    have hp : StageB.T.poly (wadd 31 (2 * i)) = 96 + (31 + 2 * i) := by
      rw [wadd_lit (show 31 + 2 * i < 2 ^ 256 by omega)]
      show wadd 96 (31 + 2 * i) = _
      exact wadd_lit (by omega)
    have hsum : StageB.T.sum (wadd 133 i) = 649 + (i + 1) := by
      rw [wadd_lit (show 133 + i < 2 ^ 256 by omega)]
      show wadd 517 (133 + i) = _
      rw [wadd_lit (by omega)]; omega
    have hsh : wshl (2 * i) 1 = 4 ^ i := by
      rw [wshl_eq _ _ (by omega), one_mul, Nat.mod_eq_of_lt (by
        calc 2 ^ (2 * i) < 2 ^ 256 := Nat.pow_lt_pow_right (by norm_num) (by omega)
          _ = _ := by norm_num), pow_mul]; norm_num
    rw [hm, hp, hsum, hsh]
    have xv : st.1[96 + (31 + 2 * i)]! = s[96 + (31 + 2 * i)]! := by
      rw [g2 _ (by omega), u2 _ (by omega), z2 _ (by omega), y2 _ (by omega)]
    rw [xv]
    have h4i : 4 ^ i < 0x100000000000000000000 :=
      calc 4 ^ i < 4 ^ 40 := Nat.pow_lt_pow_right (by norm_num) (by omega)
        _ ≤ _ := by norm_num
    have L := lim_times1 ((ho (31 + 2 * i) (by omega)).wide (by norm_num)) h4i
    have nv : Rep (1 + (i + 1) * 0xffffffff00000001)
        (wadd st.2 (StageB.times1 s[96 + (31 + 2 * i)]! (4 ^ i))) (FunF.digSum (colT s) (i + 1)) := by
      have := rep_wadd g4 ⟨L.1, L.2⟩ (by norm_num; omega)
      refine (this.mono (le_of_eq (by ring))).congr ?_
      unfold FunF.digSum
      rw [sum_range_succ, colT]
      simp [Algebra.algebraMap_self, mul_comm]
    have z0 : 649 + (i + 1) < st.1.size := by rw [g1]; omega
    refine ⟨_, rfl, by simp only [Exec.size_set, g1], fun j hj => ?_, fun i' hi' => ?_, nv⟩
    · rw [get_set_ne _ _ _ _ (by omega)]; exact g2 j hj
    · by_cases hc : i' ≤ i
      · rw [get_set_ne _ _ _ _ (by omega)]; exact g3 i' hc
      · rw [show i' = i + 1 by omega, get_set_eq _ _ _ z0]; exact nv
  obtain ⟨v1, v2, v3, -⟩ := L4
  refine ⟨v1, fun j hj => ?_, fun j j1 j2 => ?_, fun c hc => ?_, fun i hi h hh => ?_, fun n hn => ?_⟩
  · rw [v2 j (by omega), u2 j (by omega), z2 j (by omega), y2 j (by omega)]
  · rw [v2 j (by omega), u2 j (by omega), z2 j (by omega), y2 j (by omega)]
  · rw [v2 _ (by omega), u2 _ (by omega), z2 _ (by omega)]; exact y3 c hc
  · obtain ⟨-, -, -, r4, -, r6⟩ := runs_ok i hi
    have hp : prevOf (i + 1) = lastOf i := by simp [prevOf]
    have := u3 (i + 1) (by omega) (by omega) h hh
    rw [hp] at this
    rw [v2 _ (by omega)]
    exact this.mono (by omega)
  · exact (v3 n hn).mono (by omega)

end Refine.FunCol
