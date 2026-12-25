import Refine.Open
import Reduce

/-!
# The Stage B PIOP reduction, raw (Phase B7c, Mathlib-free)

`reduceRows_spec`: the batching coin `α`, the eleven `eq` coins `ρ_j`, the
eleven zerocheck rounds (each absorbs its message, draws `r_j` and runs
`octic` on the claim), the 89 openings and the claim coin `δ`.
-/

namespace Refine.Raw

open Tarn Tarn.Surface Refine.Exec

abbrev labAlpha : Nat := 0x5616c706861
abbrev labRho : Nat := 0x372686f
abbrev labCoin : Nat := 0x4636f696e
abbrev labDelta : Nat := 0x564656c7461

/-- The byte offset of zerocheck round `j`. -/
def zpos (cd : Call) (j : Nat) : Nat := StageB.zeroAt (cd 68) + 192 * j

/-- The frame of zerocheck round `j`. -/
def roundParts (cd : Call) (h j : Nat) : List (Nat × Nat × Nat) :=
  [(StageB.absorb, 23, 9), (h, 0, 32), (0x00000005726f756e6400000004, 19, 13), (j, 28, 4), (192, 28, 4),
    (cd (zpos cd j), 0, 32), (cd (zpos cd j + 32), 0, 32), (cd (zpos cd j + 64), 0, 32),
    (cd (zpos cd j + 96), 0, 32), (cd (zpos cd j + 128), 0, 32), (cd (zpos cd j + 160), 0, 32)]

theorem zeroAt_lt (cd : Call) : StageB.zeroAt (cd 68) < 2 ^ 20 := by
  unfold StageB.zeroAt StageB.deepAt StageB.fieldsOf StageB.pubAt
  unfold Tarn.choose; split <;> simp [Tarn.wadd, Tarn.wmul, StageB.proofAt]

/-- The states of the eleven `eq` coin challenges. -/
def rchain (h0 : Nat) (cd : Call) : Nat → Nat
  | 0 => h0
  | j + 1 => (cv (rchain h0 cd j) labRho j cd).1

/-- The `eq` coin `ρ_j`. -/
def rhoW (h0 : Nat) (cd : Call) (j : Nat) : Nat := (cv (rchain h0 cd j) labRho j cd).2

/-- The states of the eleven round challenges. -/
def zchain (h1 : Nat) (cd : Call) : Nat → Nat
  | 0 => h1
  | j + 1 => (cv (keccakOf cd (roundParts cd (zchain h1 cd j) j)) labCoin j cd).1

/-- The round coin `r_j`. -/
def zrW (h1 : Nat) (cd : Call) (j : Nat) : Nat :=
  (cv (keccakOf cd (roundParts cd (zchain h1 cd j) j)) labCoin j cd).2

/-- The value of an `octic` round. -/
def ov (cd : Call) (pos claim r rho : Nat) : Nat × Nat :=
  match StageB.octic pos claim r rho cd with
  | .ok p => p
  | .error _ => (0, 0)

theorem ov_of {pos claim r rho : Nat} {p : Nat × Nat} {cd : Call}
    (e : StageB.octic pos claim r rho cd = .ok p) : ov cd pos claim r rho = p := by
  unfold ov; rw [e]

/-- The zerocheck claims. -/
def zclaim (h0 : Nat) (cd : Call) : Nat → Nat
  | 0 => 0
  | j + 1 => (ov cd (zpos cd j) (zclaim h0 cd j) (zrW (rchain h0 cd 11) cd j) (rhoW h0 cd j)).1

theorem run_octic_ok {pos claim r rho : Nat} {p : Nat × Nat} {cd : Call}
    (e : StdDo.run (monadLift (StageB.octic pos claim r rho) : StdDo.Action (Nat × Nat)) cd = .ok p) :
    StageB.octic pos claim r rho cd = .ok p := e

/-- **`reduceRows`, for an arbitrary `Chain.hash`.** -/
theorem reduceRows_spec {s s' : Array Nat} {state : Nat} {cd : Call}
    (e : StageB.reduceRows s state cd = .ok s') :
    s.size = 402 ∧ s'.size = 402 ∧ ∃ h0,
      StageB.challenge state labAlpha 0 cd = .ok (h0, s'[102]!) ∧
      (∀ j, j < 11 → StageB.challenge (rchain h0 cd j) labRho j cd = .ok (rchain h0 cd (j + 1), rhoW h0 cd j)) ∧
      (∀ j, j < 11 → StageB.challenge (keccakOf cd (roundParts cd (zchain (rchain h0 cd 11) cd j) j)) labCoin j cd =
          .ok (zchain (rchain h0 cd 11) cd (j + 1), s'[104 + j]!) ∧
        zrW (rchain h0 cd 11) cd j = s'[104 + j]! ∧
        ∃ seen, StageB.octic (zpos cd j) (zclaim h0 cd j) s'[104 + j]! (rhoW h0 cd j) cd =
          .ok (zclaim h0 cd (j + 1), seen)) ∧
      s'[100]! = zclaim h0 cd 11 ∧
      (∀ i, i < 89 → s'[204 + i]! = StageB.wide (cd (zpos cd 11 + 24 * i))) ∧
      (∃ t, StageB.challenge t labDelta 0 cd = .ok (s'[99]!, s'[103]!)) ∧
      (∃ acc, s'[98]! = wand s[98]! (StageB.clean acc)) ∧
      ∀ k, (k = 101 ∨ (115 ≤ k ∧ k < 204) ∨ 293 ≤ k) → s'[k]! = s[k]! := by
  unfold StageB.reduceRows at e
  rw [withCall_run] at e
  obtain ⟨hsz, e0⟩ := run_guard_ok e
  have hsz : s.size = 402 := by simpa [StageB.C.size] using hsz
  obtain ⟨⟨h0, al⟩, ha, e1⟩ := run_bind_ok e0
  have ha := run_challenge_ok ha
  obtain ⟨x, hx, e2⟩ := run_bind_ok e1
  obtain ⟨y, hy, e3⟩ := run_bind_ok e2
  obtain ⟨z, hz, e4⟩ := run_bind_ok e3
  obtain ⟨t, ht, e5⟩ := run_bind_ok e4
  obtain ⟨w, hw, e6⟩ := run_bind_ok e5
  obtain ⟨⟨h2, dl⟩, hd, e7⟩ := run_bind_ok e6
  have hd := run_challenge_ok hd
  have ef := run_pure_ok e7
  clear e e0 e1 e2 e3 e4 e5 e6 e7
  subst ef
  -- the eq coins
  have L1 := forIn_inv0 (fun i q => q.1.size = 402 ∧ q.2 = rchain h0 cd i ∧
      (∀ j, j < i → q.1[104 + j]! = rhoW h0 cd j ∧
        StageB.challenge (rchain h0 cd j) labRho j cd = .ok (rchain h0 cd (j + 1), rhoW h0 cd j)) ∧
      q.1[102]! = al ∧ ∀ k, (k < 104 ∨ 104 + i ≤ k) → k ≠ 102 → q.1[k]! = s[k]!)
    ⟨by rw [Exec.size_set]; exact hsz, rfl, fun _ h => absurd h (Nat.not_lt_zero _),
      get_set_eq _ _ _ (by rw [hsz]; decide), fun k _ hk => get_set_ne _ _ _ _ (Ne.symm hk)⟩ ?s1 hx
  case s1 =>
    intro j ⟨st, h⟩ r hj ⟨g1, g2, g3, g4, g5⟩ hr
    simp only at g1 g2 g3 g4 g5
    obtain ⟨pr, hp, hr⟩ := run_bind_ok hr
    have hp := run_challenge_ok hp
    obtain ⟨h1, rr⟩ := pr
    have hr := run_pure_ok hr
    subst hr g2
    refine ⟨_, rfl, ?_⟩
    have q : StageB.C.point j = 104 + j := wadd_small (by omega)
    dsimp only
    rw [q]
    have c1 : rchain h0 cd (j + 1) = h1 := by simp only [rchain]; rw [cv_of hp]
    have c2 : rhoW h0 cd j = rr := by unfold rhoW; rw [cv_of hp]
    refine ⟨by rw [Exec.size_set]; exact g1, c1.symm, ?_, by rw [get_set_ne _ _ _ _ (by omega)]; exact g4, ?_⟩
    · intro j' hj'
      by_cases ej : j' = j
      · subst ej
        rw [get_set_eq _ _ _ (by omega), c1, c2]; exact ⟨rfl, hp⟩
      · rw [get_set_ne _ _ _ _ (by omega)]; exact g3 j' (by omega)
    · intro k hk hk2
      rw [get_set_ne _ _ _ _ (by omega)]; exact g5 k (by omega) hk2
  obtain ⟨a1, a2, a3, a4, a5⟩ := L1
  have zp : ∀ i, i ≤ 11 → zpos cd i < 2 ^ 21 := fun i hi => by
    have := zeroAt_lt cd; unfold zpos; omega
  have L2 := forIn_inv0 (fun i (q : Array Nat × Nat × Nat × Nat × Nat) => q.1.size = 402 ∧
      q.2.1 = zchain (rchain h0 cd 11) cd i ∧ q.2.2.1 = zclaim h0 cd i ∧ q.2.2.2.2 = zpos cd i ∧
      (∀ j, j < i → q.1[104 + j]! = zrW (rchain h0 cd 11) cd j ∧
        StageB.challenge (keccakOf cd (roundParts cd (zchain (rchain h0 cd 11) cd j) j)) labCoin j cd =
          .ok (zchain (rchain h0 cd 11) cd (j + 1), zrW (rchain h0 cd 11) cd j) ∧
        ∃ seen, StageB.octic (zpos cd j) (zclaim h0 cd j) (zrW (rchain h0 cd 11) cd j) (rhoW h0 cd j) cd =
          .ok (zclaim h0 cd (j + 1), seen)) ∧
      (∀ j, i ≤ j → j < 11 → q.1[104 + j]! = rhoW h0 cd j) ∧
      q.1[102]! = al ∧ ∀ k, (k < 104 ∨ 115 ≤ k) → k ≠ 102 → q.1[k]! = s[k]!)
    ⟨a1, by rw [a2]; rfl, rfl, by simp [zpos, loadWord_eq], fun _ h => absurd h (Nat.not_lt_zero _),
      fun j _ hj => (a3 j hj).1, a4, fun k hk hk2 => a5 k (by omega) hk2⟩ ?s2 hy
  case s2 =>
    intro i ⟨st, h, claim, acc, pos⟩ r hi ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ hr
    simp only at g1 g2 g3 g4 g5 g6 g7 g8
    obtain ⟨tt, htt, hr⟩ := run_bind_ok hr
    have htt := run_keccak_ok htt
    obtain ⟨pr, hp, hr⟩ := run_bind_ok hr
    have hp := run_challenge_ok hp
    obtain ⟨h1, rr⟩ := pr
    obtain ⟨po, hpo, hr⟩ := run_bind_ok hr
    have hpo := run_octic_ok hpo
    obtain ⟨value, seen⟩ := po
    have hr := run_pure_ok hr
    subst hr g2 g3 g4 htt
    refine ⟨_, rfl, ?_⟩
    have q : StageB.C.point i = 104 + i := wadd_small (by omega)
    have zi := zp i (by omega)
    have w : ∀ m, m ≤ 192 → wadd (zpos cd i) m = zpos cd i + m := fun m hm => wadd_small (by omega)
    simp only [loadWord_eq, w 32 (by omega), w 64 (by omega), w 96 (by omega), w 128 (by omega),
      w 160 (by omega), read_eq, q] at hp hpo
    rw [g6 i (Nat.le_refl _) hi] at hpo
    have hk : keccakOf cd [(StageB.absorb, 23, 9), (zchain (rchain h0 cd 11) cd i, 0, 32),
        (25722792685637375885316, 19, 13), (i, 28, 4), (192, 28, 4), (cd (zpos cd i), 0, 32),
        (cd (zpos cd i + 32), 0, 32), (cd (zpos cd i + 64), 0, 32), (cd (zpos cd i + 96), 0, 32),
        (cd (zpos cd i + 128), 0, 32), (cd (zpos cd i + 160), 0, 32)] =
        keccakOf cd (roundParts cd (zchain (rchain h0 cd 11) cd i) i) := rfl
    rw [hk] at hp
    have c1 : zchain (rchain h0 cd 11) cd (i + 1) = h1 := by simp only [zchain]; rw [cv_of hp]
    have c2 : zrW (rchain h0 cd 11) cd i = rr := by unfold zrW; rw [cv_of hp]
    have c3 : zclaim h0 cd (i + 1) = value := by simp only [zclaim]; rw [c2, ov_of hpo]
    dsimp only
    rw [q]
    refine ⟨by rw [Exec.size_set]; exact g1, c1.symm, c3.symm, by rw [w 192 (by omega)]; unfold zpos; omega, ?_, ?_,
      by rw [get_set_ne _ _ _ _ (by omega)]; exact g7, ?_⟩
    · intro j hj
      by_cases ej : j = i
      · subst ej
        rw [get_set_eq _ _ _ (by omega), c1, c2, c3]; exact ⟨rfl, hp, seen, hpo⟩
      · rw [get_set_ne _ _ _ _ (by omega)]; exact g5 j (by omega)
    · intro j hj hj2
      rw [get_set_ne _ _ _ _ (by omega)]; exact g6 j (by omega) hj2
    · intro k hk hk2
      rw [get_set_ne _ _ _ _ (by omega)]; exact g8 k hk hk2
  obtain ⟨st, h, claim, acc, pos⟩ := y
  obtain ⟨b1, b2, b3, b4, b5, -, b7, b8⟩ := L2
  simp only at b1 b2 b3 b4 b5 b7 b8
  subst b2 b3 b4
  -- the absorb frame
  have L3 := forIn_inv0 (fun i (q : Array Nat) => q.size = 402 ∧ ∀ k, 69 ≤ k → q[k]! = st[k]!)
    ⟨by simp only [Exec.size_set]; exact b1, fun k hk => by
      rw [get_set_ne _ _ _ _ (show StageB.C.tab 2 ≠ k from by show 2 ≠ k; omega),
        get_set_ne _ _ _ _ (show StageB.C.tab 1 ≠ k from by show 1 ≠ k; omega),
        get_set_ne _ _ _ _ (show StageB.C.tab 0 ≠ k from by show 0 ≠ k; omega)]⟩ ?s3 hz
  case s3 =>
    intro i q r hi ⟨g1, g2⟩ hr
    have hr := run_pure_ok hr
    subst hr
    refine ⟨_, rfl, by rw [Exec.size_set]; exact g1, fun k hk => ?_⟩
    have q3 : StageB.C.tab (wadd 3 i) = 3 + i := by
      rw [show wadd 3 i = 3 + i from wadd_small (by omega)]; exact (wadd_small (by omega)).trans (by omega)
    rw [q3, get_set_ne _ _ _ _ (by omega)]; exact g2 k hk
  obtain ⟨c1, c2⟩ := L3
  -- the openings
  have L4 := forIn_inv0 (fun i (q : Array Nat × Nat) => q.1.size = 402 ∧
      (∀ j, j < i → q.1[204 + j]! = StageB.wide (cd (zpos cd 11 + 24 * j))) ∧
      ∀ k, (k < 204 ∨ 204 + i ≤ k) → q.1[k]! = z[k]!) ⟨c1, fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ _ => rfl⟩ ?s4 hw
  case s4 =>
    intro i ⟨q, ac⟩ r hi ⟨g1, g2, g3⟩ hr
    simp only at g1 g2 g3
    have hr := run_pure_ok hr
    subst hr
    refine ⟨_, rfl, ?_⟩
    have zi := zp 11 (by omega)
    have q4 : StageB.C.opens i = 204 + i := wadd_small (by omega)
    have w4 : wadd (zpos cd 11) (wmul 24 i) = zpos cd 11 + 24 * i := by
      unfold wmul; rw [Nat.mod_eq_of_lt (by omega)]; exact wadd_small (by omega)
    dsimp only
    rw [q4]
    refine ⟨by rw [Exec.size_set]; exact g1, fun j hj => ?_, fun k hk => ?_⟩
    · by_cases ej : j = i
      · subst ej; rw [get_set_eq _ _ _ (by omega), loadWord_eq, w4]
      · rw [get_set_ne _ _ _ _ (by omega)]; exact g2 j (by omega)
    · rw [get_set_ne _ _ _ _ (by omega)]; exact g3 k (by omega)
  obtain ⟨wq, acc'⟩ := w
  obtain ⟨d1, d2, d3⟩ := L4
  simp only at d1 d2 d3
  simp only [show StageB.C.delta = 103 from rfl, show StageB.C.ok = 98 from rfl, show StageB.C.h = 99 from rfl,
    show StageB.C.claim = 100 from rfl, read_eq]
  have fr : ∀ k v0 v1 v2 v3, k ≠ 98 → k ≠ 99 → k ≠ 100 → k ≠ 103 →
      ((((wq.set! 103 v0).set! 98 v1).set! 99 v2).set! 100 v3)[k]! = wq[k]! := fun k v0 v1 v2 v3 k1 k2 k3 k4 => by
    rw [get_set_ne _ _ _ _ (Ne.symm k3), get_set_ne _ _ _ _ (Ne.symm k2), get_set_ne _ _ _ _ (Ne.symm k1),
      get_set_ne _ _ _ _ (Ne.symm k4)]
  have back : ∀ k, (k < 204 ∨ 293 ≤ k) → 69 ≤ k → wq[k]! = st[k]! := fun k hk hk2 => by
    rw [d3 k (by omega)]; exact c2 k hk2
  refine ⟨hsz, by simp only [Exec.size_set]; exact d1, h0, ?_, fun j hj => (a3 j hj).2, fun j hj => ?_, ?_, ?_,
    ⟨t, ?_⟩, ⟨acc', ?_⟩, ?_⟩
  · rw [fr _ _ _ _ _ (by decide) (by decide) (by decide) (by decide), back _ (by omega) (by omega), b7]; exact ha
  · rw [fr _ _ _ _ _ (by omega) (by omega) (by omega) (by omega), back _ (by omega) (by omega),
      (b5 j hj).1]
    exact ⟨(b5 j hj).2.1, rfl, (b5 j hj).2.2⟩
  · rw [get_set_eq _ _ _ (by simp only [Exec.size_set]; omega)]
  · intro i hi
    rw [fr _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)]; exact d2 i hi
  · have e99 : ∀ v0 v1 v3, ((((wq.set! 103 v0).set! 98 v1).set! 99 h2).set! 100 v3)[99]! = h2 :=
      fun v0 v1 v3 => by
        rw [get_set_ne _ _ _ _ (by decide), get_set_eq _ _ _ (by simp only [Exec.size_set]; omega)]
    have e103 : ∀ v1 v2 v3, ((((wq.set! 103 dl).set! 98 v1).set! 99 v2).set! 100 v3)[103]! = dl :=
      fun v1 v2 v3 => by
        rw [get_set_ne _ _ _ _ (by decide), get_set_ne _ _ _ _ (by decide), get_set_ne _ _ _ _ (by decide),
          get_set_eq _ _ _ (by omega)]
    rw [e99, e103]; exact hd
  · rw [get_set_ne _ _ _ _ (by decide), get_set_ne _ _ _ _ (by decide), get_set_eq _ _ _ (by simp only [Exec.size_set]; omega),
      get_set_ne _ _ _ _ (by decide), back _ (by omega) (by omega), b8 _ (by omega) (by decide)]
  · intro k hk
    rw [fr _ _ _ _ _ (by omega) (by omega) (by omega) (by omega), back _ (by omega) (by omega),
      b8 _ (by omega) (by omega)]

end Refine.Raw
