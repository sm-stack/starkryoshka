import Refine.Draw
import Refine.Perm
import Queries

/-!
# `sampleQueries`, raw (Phase B7b, Mathlib-free)

For an arbitrary `Chain.hash`: the proof-of-work flag, the `c` draws
`qdraw j` of the query hash chain `qh`, and the sorted distinct indices
`idx` with `place` mapping every draw to its index. Each of the five loops
is its own lemma, matched against the source by definitional unfolding
only, and the stage is taken apart one bind at a time (`run_bind_ok`).
-/

namespace Refine.Raw

open Tarn Tarn.Surface Refine.Exec

/-- The hash the proof of work is read from. -/
def powHash (s : Array Nat) (round : Nat) (cd : Call) : Nat :=
  keccakOf cd [(0x060000000300000020, 23, 9), (s[99]!, 0, 32), (4, 28, 4), (round, 28, 4),
    (8, 28, 4), (cd s[101]!, 0, 8)]

/-- The label "beep/query". -/
abbrev qLabel : Nat := 0xa626565702f7175657279

/-- The query hash after `j` draws. -/
def qh (h0 round : Nat) (cd : Call) : Nat → Nat
  | 0 => h0
  | j + 1 => dh (qh h0 round cd j) qLabel round j 0 cd

/-- Draw `j`: the top `22 - round` bits of its hash. -/
def qdraw (h0 round : Nat) (cd : Call) (j : Nat) : Nat := wshr (wadd 234 round) (qh h0 round cd (j + 1))

/-- The sort key of draw `j`. -/
def qkey (h0 round : Nat) (cd : Call) (j : Nat) : Nat := wor (wshl 5 (qdraw h0 round cd j)) j

theorem qh_lt (h0 round : Nat) (cd : Call) (j : Nat) : qh h0 round cd (j + 1) < 2 ^ 256 :=
  (drawHash_eq _ _ _ _ _ _).2

theorem qdraw_lt {h0 round : Nat} {cd : Call} (hr : round ≤ 1) (j : Nat) :
    qdraw h0 round cd j < 2 ^ (22 - round) := by
  have := qh_lt h0 round cd j
  unfold qdraw wshr wadd
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hr with h | h <;> subst h <;>
    simp only [Nat.reduceAdd, Nat.reduceMod, Nat.reduceSub, Nat.reducePow, Nat.reduceLT, ite_true] <;> omega

theorem qkey_eq {h0 round : Nat} {cd : Call} (hr : round ≤ 1) {j : Nat} (hj : j < 32) :
    qkey h0 round cd j = qdraw h0 round cd j * 32 + j := by
  have hd := qdraw_lt (h0 := h0) (cd := cd) hr j
  have hd' : qdraw h0 round cd j < 2 ^ 22 :=
    Nat.lt_of_lt_of_le hd (Nat.pow_le_pow_right (by decide) (by omega))
  unfold qkey wshl
  rw [if_t (by decide), Nat.mod_eq_of_lt (by omega)]
  exact lor_split (k := 5) hj

/-- The keys are a valid input of the sort. -/
theorem qkeys {h0 round : Nat} {cd : Call} (hr : round ≤ 1) :
    Keys (choose round 10 14) (qkey h0 round cd) := by
  have hc : choose round 10 14 ≤ 14 := by unfold choose; split <;> omega
  refine ⟨by omega, fun j hj => ?_, fun i j hi hj e => ?_⟩
  · rw [qkey_eq hr (by omega)]
    have := qdraw_lt (h0 := h0) (cd := cd) hr j
    have : qdraw h0 round cd j < 2 ^ 22 :=
      Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  · rw [qkey_eq hr (by omega), qkey_eq hr (by omega)] at e
    omega

theorem wmod16 {j : Nat} (h : j < 16) : wmod j 16 = j := by
  unfold wmod; rw [if_f (by decide)]; exact Nat.mod_eq_of_lt h

theorem wand15 (x : Nat) : wand x 15 = x % 16 := Nat.and_two_pow_sub_one_eq_mod x 4

/-! ### The five loops -/

theorem loop_unused {x0 x1 : Array Nat} {cd : Call} (hsz : x0.size = 370)
    (hx : StdDo.run (forIn [10:16] x0 fun (j : Nat) (__s : Array Nat) =>
      have s := __s
      have s := s.set! (StageB.S.draw j) StageB.unused
      (pure (ForInStep.yield s) : StdDo.Action _)) cd = .ok x1) :
    x1.size = 370 ∧ (∀ j, 10 ≤ j → j < 16 → x1[147 + j]! = 0x1fffffff) ∧
      ∀ k, (k < 157 ∨ 163 ≤ k) → x1[k]! = x0[k]! := by
  refine forIn_inv (fun i st => st.size = 370 ∧ (∀ j, 10 ≤ j → j < 10 + i → st[147 + j]! = 0x1fffffff) ∧
      ∀ k, (k < 157 ∨ 163 ≤ k) → st[k]! = x0[k]!)
    ⟨hsz, fun j h1 h2 => absurd h2 (by omega), fun _ _ => rfl⟩ ?_ hx
  intro i st r hi ⟨h1, h2, h3⟩ hr
  have hr := run_pure_ok hr
  subst hr
  have hw : StageB.S.draw (10 + i) = 157 + i := (wadd_small (a := 147) (b := 10 + i) (by omega)).trans (by omega)
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · rw [hw, Exec.size_set]; exact h1
  · intro j hj1 hj2
    rw [hw]
    by_cases hj : j = 10 + i
    · subst hj; rw [show 147 + (10 + i) = 157 + i by omega, get_set_eq _ _ _ (by omega)]
    · rw [get_set_ne _ _ _ _ (by omega)]; exact h2 j hj1 (by omega)
  · intro k hk
    rw [hw, get_set_ne _ _ _ _ (by omega)]; exact h3 k hk

theorem loop_draws {x1 : Array Nat} {h0 round n : Nat} {cd : Call} {out : Array Nat × Nat}
    (hsz : x1.size = 370) (hn : n ≤ 16)
    (hx : StdDo.run (forIn [:n] (x1, h0) fun (j : Nat) (__s : Array Nat × Nat) =>
      have s := __s.fst
      have h := __s.snd
      (do
        let __x ← StageB.drawHash h 12553920542013321212424825 round j 0
        have h : Nat := __x
        have s : Array Nat :=
          s.set! (Tarn.wadd (StageB.S.draw 0) (Tarn.wmod j 16))
            (Tarn.wor (Tarn.wshl 5 (Tarn.wshr (Tarn.wadd 234 round) h)) j)
        pure (ForInStep.yield (s, h)) : StdDo.Action _)) cd = .ok out) :
    out.1.size = 370 ∧ out.2 = qh h0 round cd n ∧ (∀ j, j < n → out.1[147 + j]! = qkey h0 round cd j) ∧
      ∀ k, (k < 147 ∨ 147 + n ≤ k) → out.1[k]! = x1[k]! := by
  refine forIn_inv0 (fun i st => st.1.size = 370 ∧ st.2 = qh h0 round cd i ∧
      (∀ j, j < i → st.1[147 + j]! = qkey h0 round cd j) ∧
      ∀ k, (k < 147 ∨ 147 + i ≤ k) → st.1[k]! = x1[k]!)
    ⟨hsz, rfl, fun j h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩ ?_ hx
  intro i ⟨st, h⟩ r hi ⟨h1, h2, h3, h4⟩ hr
  obtain ⟨d, hd, hr⟩ := run_bind_ok hr
  have hd := run_drawHash_ok hd
  have hr := run_pure_ok hr
  subst hr hd
  simp only at h1 h2 h3 h4
  subst h2
  have hw : Tarn.wadd (StageB.S.draw 0) (Tarn.wmod i 16) = 147 + i := by
    rw [wmod16 (by omega)]; exact wadd_small (by show 147 + 0 + i < _; omega)
  refine ⟨_, rfl, ?_, rfl, ?_, ?_⟩
  · simp only; rw [hw, Exec.size_set]; exact h1
  · intro j hj
    simp only; rw [hw]
    by_cases e : j = i
    · subst e; rw [get_set_eq _ _ _ (by omega)]; rfl
    · rw [get_set_ne _ _ _ _ (by omega)]; exact h3 j (by omega)
  · intro k hk
    simp only; rw [hw, get_set_ne _ _ _ _ (by omega)]; exact h4 k (by omega)

/-- Lanes packed one at a time, the first on top. -/
def pkn (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => pkn f i * 0x40000000 + f i

theorem pkn_lt {f : Nat → Nat} : ∀ i, (∀ j, j < i → f j < 2 ^ 30) → pkn f i < 2 ^ (30 * i)
  | 0, _ => by simp only [pkn]; decide
  | i + 1, hf => by
    have ih := pkn_lt i (fun j hj => hf j (by omega))
    have hfi := hf i (by omega)
    have e : 2 ^ (30 * (i + 1)) = 2 ^ (30 * i) * 0x40000000 := by rw [Nat.mul_succ, Nat.pow_add]
    rw [e]; simp only [pkn]
    generalize 2 ^ (30 * i) = P at *
    have : (pkn f i + 1) * 0x40000000 ≤ P * 0x40000000 := Nat.mul_le_mul_right _ ih
    omega

theorem pk8_pkn (f : Nat → Nat) : pk8 f = pkn f 8 := by simp only [pk8, pkn]; omega

theorem loop_pack {s : Array Nat} {cd : Call} {out : Nat × Nat} (hs : ∀ j, j < 16 → s[147 + j]! < 2 ^ 30)
    (hx : StdDo.run (forIn [:8] ((0 : Nat), (0 : Nat)) fun (i : Nat) (__s : Nat × Nat) =>
      have w0 := __s.fst
      have w1 := __s.snd
      have w0 := Tarn.wor (Tarn.wshl 30 w0) (Tarn.Surface.StdDo.uncheckedRead s (StageB.S.draw i))
      have w1 := Tarn.wor (Tarn.wshl 30 w1) (Tarn.Surface.StdDo.uncheckedRead s (StageB.S.draw (Tarn.wadd 8 i)))
      (pure (ForInStep.yield (w0, w1)) : StdDo.Action _)) cd = .ok out) :
    out.1 = pk8 (fun j => s[147 + j]!) ∧ out.2 = pk8 (fun j => s[147 + (8 + j)]!) := by
  rw [pk8_pkn, pk8_pkn]
  refine forIn_inv0 (fun i st => st.1 = pkn (fun j => s[147 + j]!) i ∧
      st.2 = pkn (fun j => s[147 + (8 + j)]!) i) ⟨rfl, rfl⟩ ?_ hx
  intro i ⟨w0, w1⟩ r hi ⟨h1, h2⟩ hr
  have hr := run_pure_ok hr
  subst hr
  simp only at h1 h2
  subst h1 h2
  refine ⟨_, rfl, ?_, ?_⟩
  · have hb := pkn_lt (f := fun j => s[147 + j]!) i (fun j hj => hs j (by omega))
    have hp : 2 ^ (30 * i) ≤ 2 ^ 210 := Nat.pow_le_pow_right (by decide) (by omega)
    have ha := hs i (by omega)
    show wor (wshl 30 _) (StdDo.uncheckedRead s (wadd 147 i)) = _
    rw [wadd_small (by omega), read_eq]
    unfold wshl; rw [if_t (by decide), Nat.mod_eq_of_lt (by omega)]
    exact lor_split ha
  · have hb := pkn_lt (f := fun j => s[147 + (8 + j)]!) i (fun j hj => hs (8 + j) (by omega))
    have hp : 2 ^ (30 * i) ≤ 2 ^ 210 := Nat.pow_le_pow_right (by decide) (by omega)
    have ha := hs (8 + i) (by omega)
    show wor (wshl 30 _) (StdDo.uncheckedRead s (wadd 147 (wadd 8 i))) = _
    rw [wadd_small (a := 8) (by omega), wadd_small (by omega), read_eq]
    unfold wshl; rw [if_t (by decide), Nat.mod_eq_of_lt (by omega)]
    exact lor_split ha

theorem loop_sort {x2 x4 : Array Nat} {c w0 w1 : Nat} {K : Nat → Nat} {cd : Call} (hk : Keys c K)
    (hsz : x2.size = 370) (hsl : ∀ j, j < 16 → x2[147 + j]! = slots c K j)
    (hw0 : w0 = pk8 (slots c K)) (hw1 : w1 = pk8 (fun j => slots c K (8 + j)))
    (hx : StdDo.run (forIn [:c] x2 fun (j : Nat) (__s : Array Nat) =>
      have s := __s
      have key := Tarn.Surface.StdDo.uncheckedRead s (Tarn.wadd (StageB.S.draw 0) (Tarn.wmod j 16))
      have k := Tarn.wadd (Tarn.wmul key StageB.lanes) StageB.highs
      have hits := Tarn.wadd (Tarn.wand (Tarn.wsub k w0) StageB.highs) (Tarn.wand (Tarn.wsub k w1) StageB.highs)
      have rank := Tarn.wshr 210 (Tarn.wmul (Tarn.wshr 29 hits) StageB.lanes)
      have s := s.set! (Tarn.wadd (StageB.S.sorted 0) (Tarn.wand (Tarn.wsub rank 1) 15)) key
      (pure (ForInStep.yield s) : StdDo.Action _)) cd = .ok x4) :
    x4.size = 370 ∧ (∀ j, j < c → x4[163 + (rk c K j - 1)]! = K j) ∧
      ∀ k, (k < 163 ∨ 179 ≤ k) → x4[k]! = x2[k]! := by
  subst hw0 hw1
  have hc := hk.le16
  refine forIn_inv0 (fun i st => st.size = 370 ∧ (∀ j, j < i → st[163 + (rk c K j - 1)]! = K j) ∧
      ∀ k, (k < 163 ∨ 179 ≤ k) → st[k]! = x2[k]!)
    ⟨hsz, fun j h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩ ?_ hx
  intro i st r hi ⟨h1, h2, h3⟩ hr
  have hr := run_pure_ok hr
  subst hr
  have hkey : StdDo.uncheckedRead st (Tarn.wadd (StageB.S.draw 0) (Tarn.wmod i 16)) = K i := by
    rw [wmod16 (by omega), read_eq, show Tarn.wadd (StageB.S.draw 0) i = 147 + i from
      wadd_small (by show 147 + 0 + i < _; omega), h3 _ (by omega), hsl i (by omega)]
    unfold slots; rw [if_t hi]
  have hpos := hk.rk_pos hi
  have hle := hk.rk_le hi
  have hw : Tarn.wadd (StageB.S.sorted 0) (cntLe (slots c K) (K i) 16 - 1) = 163 + (rk c K i - 1) :=
    wadd_small (by show 163 + 0 + _ < _; unfold rk at hle; omega)
  refine ⟨_, rfl, ?_, ?_, ?_⟩ <;> rw [hkey, rank_eq (by have := hk.small i hi; omega)
    hk.slots_lt hpos, hw]
  · rw [Exec.size_set]; exact h1
  · intro j hj
    by_cases e : j = i
    · subst e; rw [get_set_eq _ _ _ (by omega)]
    · have hne : rk c K j ≠ rk c K i := fun h => e (hk.rk_inj (by omega) hi h)
      have := hk.rk_pos (j := j) (by omega)
      rw [get_set_ne _ _ _ _ (by omega)]; exact h2 j (by omega)
  · intro k hk'
    rw [get_set_ne _ _ _ _ (by omega)]; exact h3 k hk'

/-- What the dedup loop keeps after `m` sorted keys. -/
def DedupInv (x4 : Array Nat) (c : Nat) (K D : Nat → Nat) (m : Nat) (st : Array Nat × Nat × Nat) : Prop :=
  st.1.size = 370 ∧ (∀ k, (k < 179 ∨ (195 ≤ k ∧ k < 212) ∨ 228 ≤ k) → st.1[k]! = x4[k]!) ∧
    (m = 0 → st.2.1 = 0 ∧ st.2.2 = 16777216) ∧
    (0 < m → 1 ≤ st.2.1 ∧ st.2.2 = x4[163 + (m - 1)]! / 32 ∧ st.1[212 + (st.2.1 - 1)]! = st.2.2) ∧
    st.2.1 ≤ m ∧
    (∀ u v, u < v → v < st.2.1 → st.1[212 + u]! < st.1[212 + v]!) ∧
    (∀ u, u < st.2.1 → ∃ j, j < c ∧ st.1[212 + u]! = D j) ∧
    (∀ r, r < m → ∀ j, j < c → x4[163 + r]! = K j →
      st.1[179 + j]! < st.2.1 ∧ st.1[212 + st.1[179 + j]!]! = D j)

theorem dedup_step {x4 : Array Nat} {c : Nat} {K D : Nat → Nat} (hc : c ≤ 16)
    (hK : ∀ j, j < c → K j = D j * 32 + j) (hD : ∀ j, j < c → D j < 2 ^ 22)
    (hsrt : ∀ r, r < c → ∃ j, j < c ∧ x4[163 + r]! = K j)
    (hinc : ∀ r r', r < r' → r' < c → x4[163 + r]! < x4[163 + r']!)
    {i : Nat} (hi : i < c) {st : Array Nat} {n prev : Nat}
    (hI : DedupInv x4 c K D i (st, n, prev)) :
    DedupInv x4 c K D (i + 1)
      (((st.set! (Tarn.wadd (StageB.S.idx 0)
          (Tarn.wand (Tarn.wsub (Tarn.wsub (Tarn.wadd n 1)
            (Tarn.weq (Tarn.wshr 5 (StdDo.uncheckedRead st (StageB.S.sorted i))) prev)) 1) 15))
          (Tarn.wshr 5 (StdDo.uncheckedRead st (StageB.S.sorted i)))).set!
        (Tarn.wadd (StageB.S.place 0) (Tarn.wand (StdDo.uncheckedRead st (StageB.S.sorted i)) 15))
        (Tarn.wsub (Tarn.wsub (Tarn.wadd n 1)
          (Tarn.weq (Tarn.wshr 5 (StdDo.uncheckedRead st (StageB.S.sorted i))) prev)) 1)),
       Tarn.wsub (Tarn.wadd n 1) (Tarn.weq (Tarn.wshr 5 (StdDo.uncheckedRead st (StageB.S.sorted i))) prev),
       Tarn.wshr 5 (StdDo.uncheckedRead st (StageB.S.sorted i))) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hI
  simp only at h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨j0, hj0, hk0⟩ := hsrt i hi
  have hkey : StdDo.uncheckedRead st (StageB.S.sorted i) = K j0 := by
    rw [read_eq, show StageB.S.sorted i = 163 + i from wadd_small (by omega), h2 _ (by omega), hk0]
  have hKj0 := hK j0 hj0
  have hDj0 := hD j0 hj0
  have hidx : Tarn.wshr 5 (K j0) = D j0 := by
    unfold Tarn.wshr; rw [if_t (by decide)]; omega
  have hpl : Tarn.wand (K j0) 15 = j0 := by rw [wand15]; omega
  -- prev is at most the new index, and equal exactly when b = 1
  have hprev : (i = 0 ∧ prev = 16777216) ∨ (0 < i ∧ prev ≤ D j0 ∧ 1 ≤ n ∧ st[212 + (n - 1)]! = prev) := by
    rcases Nat.eq_zero_or_pos i with e | e
    · exact Or.inl ⟨e, (h3 e).2⟩
    · obtain ⟨a1, a2, a3⟩ := h4 e
      have := hinc (i - 1) i (by omega) hi
      rw [show 163 + i = 163 + i from rfl, hk0] at this
      refine Or.inr ⟨e, ?_, a1, a3⟩
      rw [a2]; omega
  rw [hkey, hidx, hpl]
  generalize hb : Tarn.weq (D j0) prev = b
  have hb01 : (b = 1 ∧ D j0 = prev) ∨ (b = 0 ∧ D j0 ≠ prev) := by
    rw [← hb]; unfold Tarn.weq; split
    · exact Or.inl ⟨rfl, by assumption⟩
    · exact Or.inr ⟨rfl, by assumption⟩
  have hb1 : b = 1 → 1 ≤ n ∧ st[212 + (n - 1)]! = D j0 := by
    intro e
    rcases hb01 with ⟨_, hp⟩ | ⟨hb0, _⟩
    · rcases hprev with ⟨_, hp'⟩ | ⟨_, _, a1, a3⟩
      · omega
      · exact ⟨a1, a3.trans hp.symm⟩
    · omega
  have hnb : b ≤ n := by
    rcases hb01 with ⟨e, _⟩ | ⟨e, _⟩
    · have := (hb1 e).1; omega
    · omega
  have hn' : Tarn.wsub (Tarn.wadd n 1) b = n + 1 - b := by
    unfold Tarn.wsub Tarn.wadd; rcases hb01 with ⟨e, _⟩ | ⟨e, _⟩ <;> subst e <;> omega
  have hn1 : Tarn.wsub (n + 1 - b) 1 = n - b := by unfold Tarn.wsub; omega
  have hpos : Tarn.wadd (StageB.S.idx 0) (Tarn.wand (n - b) 15) = 212 + (n - b) := by
    rw [wand15, Nat.mod_eq_of_lt (by omega)]; exact wadd_small (by show 212 + 0 + _ < _; omega)
  have hplace : Tarn.wadd (StageB.S.place 0) j0 = 179 + j0 := wadd_small (by show 179 + 0 + _ < _; omega)
  rw [hn', hn1, hpos, hplace]
  have hget : ∀ k, ((st.set! (212 + (n - b)) (D j0)).set! (179 + j0) (n - b))[k]! =
      if k = 179 + j0 then n - b else if k = 212 + (n - b) then D j0 else st[k]! := by
    intro k
    by_cases e1 : k = 179 + j0
    · subst e1; rw [if_t rfl, get_set_eq _ _ _ (by rw [Exec.size_set]; omega)]
    · rw [if_f e1, get_set_ne _ _ _ _ (Ne.symm e1)]
      by_cases e2 : k = 212 + (n - b)
      · subst e2; rw [if_t rfl, get_set_eq _ _ _ (by omega)]
      · rw [if_f e2, get_set_ne _ _ _ _ (Ne.symm e2)]
  have hgetI : ∀ x, x < 16 → ((st.set! (212 + (n - b)) (D j0)).set! (179 + j0) (n - b))[212 + x]! =
      if x = n - b then D j0 else st[212 + x]! := by
    intro x hx
    rw [hget, if_f (by omega)]
    by_cases e : x = n - b
    · rw [if_t (by omega), if_t e]
    · rw [if_f (by omega), if_f e]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only []
  · rw [Exec.size_set, Exec.size_set]; exact h1
  · intro k hk
    rw [hget, if_f (by omega), if_f (by omega)]; exact h2 k hk
  · intro e; omega
  · intro _
    refine ⟨by omega, ?_, ?_⟩
    · rw [Nat.add_sub_cancel, hk0]; omega
    · rw [show n + 1 - b - 1 = n - b by omega, hgetI _ (by omega), if_t rfl]
  · omega
  · intro u v huv hv
    rw [hgetI _ (by omega), hgetI _ (by omega)]
    rcases hb01 with ⟨e, hp⟩ | ⟨e, hp⟩
    · subst e
      obtain ⟨hn1', hsn⟩ := hb1 rfl
      have fix : ∀ x, x < n → (if x = n - 1 then D j0 else st[212 + x]!) = st[212 + x]! := by
        intro x _; by_cases ex : x = n - 1
        · rw [if_t ex, ex, hsn]
        · rw [if_f ex]
      rw [fix u (by omega), fix v (by omega)]; exact h6 u v huv (by omega)
    · subst e
      by_cases ev : v = n
      · rw [if_f (by omega), if_t (by omega)]
        rcases hprev with ⟨e0, _⟩ | ⟨_, a2, a1, a3⟩
        · subst e0; omega
        · have : st[212 + u]! ≤ st[212 + (n - 1)]! := by
            by_cases eu : u = n - 1
            · rw [eu]; exact Nat.le_refl _
            · exact Nat.le_of_lt (h6 u (n - 1) (by omega) (by omega))
          omega
      · rw [if_f (by omega), if_f (by omega)]; exact h6 u v huv (by omega)
  · intro u hu
    rw [hgetI _ (by omega)]
    by_cases eu : u = n - b
    · rw [if_t eu]; exact ⟨j0, hj0, rfl⟩
    · rw [if_f eu]; exact h7 u (by rcases hb01 with ⟨e, _⟩ | ⟨e, _⟩ <;> omega)
  · intro r hr j hj hx
    by_cases er : r = i
    · subst er
      have hjj : j = j0 := by
        have := hK j hj; rw [hk0] at hx; omega
      subst hjj
      rw [hget, if_t rfl, hgetI _ (by omega), if_t rfl]
      exact ⟨by omega, rfl⟩
    · have hjne : j ≠ j0 := by
        intro e; subst e
        have := hinc r i (by omega) hi
        rw [hx, hk0] at this; exact Nat.lt_irrefl _ this
      obtain ⟨a1, a2⟩ := h8 r (by omega) j hj hx
      rw [hget, if_f (by omega), if_f (by omega), hgetI _ (by omega)]
      refine ⟨by omega, ?_⟩
      by_cases ep : st[179 + j]! = n - b
      · rw [if_t ep]
        rcases hb01 with ⟨e, _⟩ | ⟨e, _⟩
        · subst e; obtain ⟨_, hsn⟩ := hb1 rfl
          rw [← a2, ep, hsn]
        · omega
      · rw [if_f ep]; exact a2

theorem loop_dedup {x4 : Array Nat} {c : Nat} {K D : Nat → Nat} {cd : Call} {out : Array Nat × Nat × Nat}
    (hsz : x4.size = 370) (hc : c ≤ 16)
    (hK : ∀ j, j < c → K j = D j * 32 + j) (hD : ∀ j, j < c → D j < 2 ^ 22)
    (hsrt : ∀ r, r < c → ∃ j, j < c ∧ x4[163 + r]! = K j)
    (hinc : ∀ r r', r < r' → r' < c → x4[163 + r]! < x4[163 + r']!)
    (hx : StdDo.run (forIn [:c] (x4, (0 : Nat), (16777216 : Nat))
      fun (j : Nat) (__s : Array Nat × Nat × Nat) =>
      have s := __s.fst
      have __s := __s.snd
      have n := __s.fst
      have prev := __s.snd
      have key := Tarn.Surface.StdDo.uncheckedRead s (StageB.S.sorted j)
      have index := Tarn.wshr 5 key
      have n := Tarn.wsub (Tarn.wadd n 1) (Tarn.weq index prev)
      have prev := index
      have s := s.set! (Tarn.wadd (StageB.S.idx 0) (Tarn.wand (Tarn.wsub n 1) 15)) index
      have s := s.set! (Tarn.wadd (StageB.S.place 0) (Tarn.wand key 15)) (Tarn.wsub n 1)
      (pure (ForInStep.yield (s, n, prev)) : StdDo.Action _)) cd = .ok out) :
    DedupInv x4 c K D c out := by
  refine forIn_inv0 (DedupInv x4 c K D)
    ⟨hsz, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩, fun h => absurd h (Nat.lt_irrefl _), Nat.le_refl _,
      fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ hx
  intro i ⟨st, n, prev⟩ r hi hI hr
  have hr := run_pure_ok hr
  subst hr
  exact ⟨_, rfl, dedup_step hc hK hD hsrt hinc hi hI⟩

theorem choose15 {round : Nat} : wand (choose round 10 14) 15 = choose round 10 14 := by
  rw [wand15]; unfold choose; split <;> rfl

theorem choose_ge {round : Nat} : 10 ≤ choose round 10 14 ∧ choose round 10 14 ≤ 14 := by
  unfold choose; split <;> omega

/-- **`sampleQueries`, for an arbitrary `Chain.hash`.** With `c` draws:
the flag gains the proof of work, the hash moves on `c` draws, the draw keys
are stored, and `idx` holds `n` strictly increasing draws with `place`
giving each draw its slot. Every slot outside the stage's scratch is kept. -/
theorem sampleQueries_spec {s s' : Array Nat} {round : Nat} {cd : Call} (hr : round ≤ 1)
    (e : StageB.sampleQueries s round cd = .ok s') :
    s.size = 370 ∧ s'.size = 370 ∧
      s'[98]! = wand s[98]! (wiszero (wshr 235 (powHash s round cd))) ∧
      s'[99]! = qh (powHash s round cd) round cd (choose round 10 14) ∧
      s'[101]! = wadd s[101]! 8 ∧
      (∀ j, j < choose round 10 14 → s'[147 + j]! = qkey (powHash s round cd) round cd j) ∧
      1 ≤ s'[195]! ∧ s'[195]! ≤ choose round 10 14 ∧
      (∀ j, j < choose round 10 14 → s'[179 + j]! < s'[195]! ∧
        s'[212 + s'[179 + j]!]! = qdraw (powHash s round cd) round cd j) ∧
      (∀ u v, u < v → v < s'[195]! → s'[212 + u]! < s'[212 + v]!) ∧
      (∀ u, u < s'[195]! → ∃ j, j < choose round 10 14 ∧ s'[212 + u]! = qdraw (powHash s round cd) round cd j) ∧
      (∀ k, (k < 98 ∨ k = 100 ∨ (102 ≤ k ∧ k < 147) ∨ (196 ≤ k ∧ k < 212) ∨ 228 ≤ k) →
        s'[k]! = s[k]!) := by
  unfold StageB.sampleQueries at e
  rw [withCall_run] at e
  obtain ⟨hsz, e0⟩ := run_guard_ok e
  have hsz : s.size = 370 := by simpa [StageB.S.size] using hsz
  obtain ⟨h0, hh0, e1⟩ := run_bind_ok e0
  have hh0 : h0 = powHash s round cd := run_keccak_ok hh0
  obtain ⟨x1, hx1, e2⟩ := run_bind_ok e1
  obtain ⟨x2, hx2, e3⟩ := run_bind_ok e2
  obtain ⟨x3, hx3, e4⟩ := run_bind_ok e3
  obtain ⟨x4, hx4, e5⟩ := run_bind_ok e4
  obtain ⟨x5, hx5, e6⟩ := run_bind_ok e5
  have ef := run_pure_ok e6
  clear e e0 e1 e2 e3 e4 e5 e6
  subst hh0 ef
  simp only [show StageB.S.h = 99 from rfl, show StageB.S.count = 195 from rfl,
    show StageB.S.cursor = 101 from rfl, show StageB.S.ok = 98 from rfl] at hx1 ⊢
  rw [choose15] at hx2 hx4 hx5
  obtain ⟨c10, c14⟩ := choose_ge (round := round)
  generalize hc : choose round 10 14 = c at *
  have hk : Keys c (qkey (powHash s round cd) round cd) := hc ▸ qkeys hr
  -- loop 1
  have L1 := loop_unused (Exec.size_set _ _ _ |>.trans hsz) hx1
  obtain ⟨a1, a2, a3⟩ := L1
  -- loop 2
  obtain ⟨b1, b2, b3, b4⟩ := loop_draws a1 (by omega) hx2
  have hsl : ∀ j, j < 16 → x2.1[147 + j]! = slots c (qkey (powHash s round cd) round cd) j := by
    intro j hj
    unfold slots
    by_cases h : j < c
    · rw [if_t h]; exact b3 j h
    · rw [if_f h, b4 _ (by omega)]; exact a2 j (by omega) hj
  -- loop 3
  obtain ⟨p1, p2⟩ := loop_pack (fun j hj => by rw [hsl j hj]; have := hk.slots_lt j hj; omega) hx3
  have hw0 : x3.1 = pk8 (slots c (qkey (powHash s round cd) round cd)) :=
    p1.trans (pk8_congr fun j hj => hsl j (by omega))
  have hw1 : x3.2 = pk8 (fun j => slots c (qkey (powHash s round cd) round cd) (8 + j)) :=
    p2.trans (pk8_congr fun j hj => hsl (8 + j) (by omega))
  -- loop 4
  obtain ⟨d1, d2, d3⟩ := loop_sort hk b1 hsl hw0 hw1 hx4
  have hsrt : ∀ r, r < c → ∃ j, j < c ∧ x4[163 + r]! = qkey (powHash s round cd) round cd j := by
    intro r hr'
    obtain ⟨j, hj, e⟩ := hk.rk_onto hr'
    exact ⟨j, hj, by rw [← d2 j hj, e, Nat.add_sub_cancel]⟩
  have hinc : ∀ r r', r < r' → r' < c → x4[163 + r]! < x4[163 + r']! := by
    intro r r' h1 h2
    obtain ⟨j, hj, e⟩ := hk.rk_onto (r := r) (by omega)
    obtain ⟨j', hj', e'⟩ := hk.rk_onto h2
    rw [← Nat.add_sub_cancel (n := r) (m := 1), ← Nat.add_sub_cancel (n := r') (m := 1), ← e, ← e',
      d2 j hj, d2 j' hj']
    exact hk.lt_of_rk hj hj' (by omega)
  -- loop 5
  have hK : ∀ j, j < c → qkey (powHash s round cd) round cd j = qdraw (powHash s round cd) round cd j * 32 + j :=
    fun j hj => qkey_eq hr (by omega)
  have hD : ∀ j, j < c → qdraw (powHash s round cd) round cd j < 2 ^ 22 := fun j _ =>
    Nat.lt_of_lt_of_le (qdraw_lt hr j) (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨f1, f2, _, f4, f5, f6, f7, f8⟩ := loop_dedup d1 (by omega) hK hD hsrt hinc hx5
  have f4 := f4 (by omega)
  -- the final writes
  have fr : ∀ k, k ≠ 99 → k ≠ 195 → k ≠ 101 →
      (((x5.1.set! 99 x2.2).set! 195 x5.2.1).set! 101
        (wadd (StdDo.uncheckedRead s 101) 8))[k]! = x5.1[k]! := by
    intro k k1 k2 k3
    rw [get_set_ne _ _ _ _ (Ne.symm k3), get_set_ne _ _ _ _ (Ne.symm k2), get_set_ne _ _ _ _ (Ne.symm k1)]
  have hfin : ∀ k, (k < 98 ∨ k = 100 ∨ (102 ≤ k ∧ k < 147) ∨ (196 ≤ k ∧ k < 212) ∨ 228 ≤ k) →
      x5.1[k]! = s[k]! := by
    intro k hk'
    rw [f2 k (by omega), d3 k (by omega), b4 k (by omega), a3 k (by omega), get_set_ne _ _ _ _ (by
      show 98 ≠ k; omega)]
  have h195 : (((x5.1.set! 99 x2.2).set! 195 x5.2.1).set! 101
      (wadd (StdDo.uncheckedRead s 101) 8))[195]! = x5.2.1 := by
    rw [get_set_ne _ _ _ _ (by decide), get_set_eq _ _ _ (by rw [Exec.size_set]; omega)]
  refine ⟨hsz, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try rw [h195]
  · rw [Exec.size_set, Exec.size_set, Exec.size_set]; exact f1
  · rw [fr 98 (by decide) (by decide) (by decide), f2 98 (by omega), d3 98 (by omega), b4 98 (by omega),
      a3 98 (by omega), get_set_eq _ _ _ (by rw [hsz]; decide)]; rfl
  · rw [get_set_ne _ _ _ _ (by decide), get_set_ne _ _ _ _ (by decide), get_set_eq _ _ _ (by omega)]
    exact b2
  · rw [get_set_eq _ _ _ (by rw [Exec.size_set, Exec.size_set]; omega)]; rfl
  · intro j hj
    rw [fr _ (by omega) (by omega) (by omega), f2 _ (by omega), d3 _ (by omega)]; exact b3 j hj
  · exact f4.1
  · exact f5
  · intro j hj
    have hj' := f8 (rk c (qkey (powHash s round cd) round cd) j - 1)
      (by have := hk.rk_le hj; have := hk.rk_pos hj; omega) j hj (d2 j hj)
    rw [fr (179 + j) (by omega) (by omega) (by omega),
      fr (212 + x5.1[179 + j]!) (by omega) (by omega) (by omega)]
    exact hj'
  · intro u v huv hv
    rw [fr _ (by omega) (by omega) (by omega), fr _ (by omega) (by omega) (by omega)]
    exact f6 u v huv hv
  · intro u hu
    rw [fr _ (by omega) (by omega) (by omega)]
    exact f7 u hu
  · intro k hk'
    rw [fr _ (by omega) (by omega) (by omega)]; exact hfin k hk'

end Refine.Raw
