import Bridge.Trace
import Refine.Merkle
import Refine.Sample
import Refine.Leaves
import Refine.Weights

/-!
# The Merkle half of an accepting call

For either round, the distinct sampled indices `idx 0 … idx (n-1)` are
strictly increasing draws `qdraw` below `2^(22-round)`, every draw of the
round is one of them, and with the flag still set after `ascend`, each of
their leaf nodes climbs, through `upS` (the `keccak` level step with the
domain-separated header), to the single node `ascend` leaves, which `verify`
checks against the stored root: `cd proofAt` for round zero, the round-one
root slot for round one. With at least two distinct indices the climb has
exactly `22 - round` levels. With one index the first phase stops at
`logTwo 0x1000000 = 24` levels, and the formula `alone + ((22-round-alone) & 31)`
is then not `22 - round` (`ascend` still returns one node, which is checked
against the root, but its height is not the tree height): that case is left
as stated, `H` unconstrained.
-/

namespace Bridge

open Tarn Refine.Raw

/-- **Paths of one round.** `q` is the state after `sampleQueries`, `s` the
state handed to `ascend`. -/
theorem paths {q s s' : Array Nat} {round start h0 : Nat} {cd : Call} (hr : round ≤ 1)
    (hc1 : 1 ≤ q[195]!) (hc2 : q[195]! ≤ 14)
    (hinc : ∀ u v, u < v → v < q[195]! → q[212 + u]! < q[212 + v]!)
    (hdraw : ∀ u, u < q[195]! → ∃ j, j < 14 ∧ q[212 + u]! = qdraw h0 round cd j)
    (hkeep : ∀ k, (k = 195 ∨ (212 ≤ k ∧ k < 228)) → s[k]! = q[k]!)
    (hnode : ∀ j, j < q[195]! → s[196 + j]! < 2 ^ 256)
    (e : StageB.ascend s round start cd = .ok s') (hok : s'[98]! = 1) :
    (∃ H, (2 ≤ q[195]! → H = 22 - round) ∧
      ∀ u, u < q[195]! → ∃ sib, (upS cd q[212 + u]! s[196 + u]! (ascTop round) sib H).2.1 = s'[196]!) ∧
      ∀ k, k ≠ 98 → k ≠ 101 → (k < 196 ∨ 228 ≤ k) → s'[k]! = s[k]! := by
  have k195 := hkeep 195 (Or.inl rfl)
  have kidx : ∀ j, j < 16 → s[212 + j]! = q[212 + j]! := fun j hj => hkeep _ (Or.inr ⟨by omega, by omega⟩)
  obtain ⟨-, -, alone, nF, -, hH, h98, hpath, hfr⟩ := ascend_spec hr (by omega) (by omega)
    (fun j hj => by rw [kidx j (by omega), kidx (j + 1) (by omega)]; exact hinc j (j + 1) (by omega) (by omega))
    (fun j hj => by
      rw [kidx j (by omega)]
      obtain ⟨i, -, hi⟩ := hdraw j (by omega)
      rw [hi]; exact qdraw_lt hr i)
    (fun j hj => hnode j (by omega)) e
  rw [k195] at hH hpath
  have hF : nF = 1 := by
    rw [hok] at h98
    exact weq_odd (wand_one h98.symm).2
  refine ⟨⟨_, hH, fun u hu => ?_⟩, hfr⟩
  obtain ⟨sib, h⟩ := hpath hF u hu
  rw [kidx u (by omega)] at h
  exact ⟨sib, h⟩

/-- The draw coverage of `sampleQueries`, in the form `paths` takes. -/
theorem draws {s q : Array Nat} {round : Nat} {cd : Call} (hr : round ≤ 1)
    (e : StageB.sampleQueries s round cd = .ok q) :
    1 ≤ q[195]! ∧ q[195]! ≤ 14 ∧
      (∀ u v, u < v → v < q[195]! → q[212 + u]! < q[212 + v]!) ∧
      (∀ u, u < q[195]! → ∃ j, j < 14 ∧ q[212 + u]! = qdraw (powHash s round cd) round cd j) ∧
      (∀ j, j < choose round 10 14 → ∃ u, u < q[195]! ∧ q[212 + u]! = qdraw (powHash s round cd) round cd j) := by
  obtain ⟨-, -, -, -, -, -, c1, c2, hpl, hinc, hdr, -⟩ := sampleQueries_spec hr e
  have hc := (choose_ge (round := round)).2
  refine ⟨c1, by omega, hinc, fun u hu => ?_, fun j hj => ⟨_, (hpl j hj).1, (hpl j hj).2⟩⟩
  obtain ⟨j, hj, h⟩ := hdr u hu
  exact ⟨j, by omega, h⟩

/-- `wand n 15 = n` for a count of at most fourteen. -/
theorem wand15_small {n : Nat} (h : n ≤ 14) : wand n 15 = n := by
  rw [wand15]; omega

/-- **The Merkle facts of a call, both rounds.** Every query draw of
round zero (fourteen) and round one (ten), cut from the proof-of-work hash
`powHash`, is one of the strictly increasing distinct indices, and the
leaf hash of distinct index `u` (`leafHash0`/`leafHash1`: the
domain-separated `keccak` of the index and of the 256 or 768 calldata bytes
at `lpos cursor step u`) climbs to the stored root: the word at `proofAt`
for round zero, the root slot (`103`) of the state `terminal` leaves for
round one. -/
def MerkleFacts (cd : Call) : Prop :=
    ∃ s4 s5 s6 s7 s10 s11 s13 s14 : Array Nat,
      StageB.sampleQueries s4 0 cd = .ok s5 ∧ StageB.leaves0 s5 s5[101]! cd = .ok s6 ∧
      StageB.ascend s6 0 s6[101]! cd = .ok s7 ∧
      StageB.sampleQueries s10 1 cd = .ok s11 ∧ StageB.ascend s13 1 s13[101]! cd = .ok s14 ∧
      (1 ≤ s5[195]! ∧ s5[195]! ≤ 14 ∧
        (∀ u v, u < v → v < s5[195]! → s5[212 + u]! < s5[212 + v]!) ∧
        (∀ j, j < 14 → ∃ u, u < s5[195]! ∧ s5[212 + u]! = qdraw (powHash s4 0 cd) 0 cd j) ∧
        ∃ H, (2 ≤ s5[195]! → H = 22) ∧ ∀ u, u < s5[195]! →
          ∃ sib, (upS cd s5[212 + u]! (leafHash0 cd s5[212 + u]! (lpos s5[101]! 256 u)) (ascTop 0) sib H).2.1 =
            cd StageB.proofAt) ∧
      (1 ≤ s11[195]! ∧ s11[195]! ≤ 14 ∧
        (∀ u v, u < v → v < s11[195]! → s11[212 + u]! < s11[212 + v]!) ∧
        (∀ j, j < 10 → ∃ u, u < s11[195]! ∧ s11[212 + u]! = qdraw (powHash s10 1 cd) 1 cd j) ∧
        ∃ H, (2 ≤ s11[195]! → H = 21) ∧ ∀ u, u < s11[195]! →
          ∃ sib, (upS cd s11[212 + u]! (leafHash1 cd s11[212 + u]! (lpos s11[101]! 768 u)) (ascTop 1) sib H).2.1 =
            s10[103]!)

/-- An accepting `verify` has the Merkle facts. -/
theorem verify_merkle {cd : Call} {r : List Nat} (e : verify cd = .ok r) : MerkleFacts cd := by
  obtain ⟨-, -, -, -, -, -, -, -, c1, c2, c3, c4, c5, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14,
    t1, tf, t2, t3, fine, -, -, -, -, -, -, -, -, -, -, -, -, h5, h6, h7, h7ok, h7root, -, -, -, h11, h12, h13,
    h14, h14ok, h14root, -⟩ := verify_trace e
  refine ⟨s4, s5, s6, s7, s10, s11, s13, s14, h5, h6, h7, h11, h14, ?_, ?_⟩
  · obtain ⟨c1, c2, hinc, hdr, hcov⟩ := draws (by decide) h5
    obtain ⟨-, -, hn2, -, hk⟩ := leaves0_shape h6
    rw [wand15_small c2] at hn2
    have hn : ∀ j, j < s5[195]! → s6[196 + j]! < 2 ^ 256 := fun j hj => (hn2 j hj).1
    have hkeep : ∀ k, (k = 195 ∨ (212 ≤ k ∧ k < 228)) → s6[k]! = s5[k]! := fun k hk' => hk k (by omega)
    obtain ⟨⟨H, hH, hp⟩, -⟩ := paths (by decide) c1 c2 hinc hdr hkeep hn h7 h7ok
    refine ⟨c1, c2, hinc, fun j hj => hcov j (by unfold choose; simpa using hj), H, hH, fun u hu => ?_⟩
    rw [← h7root, ← (hn2 u hu).2]; exact hp u hu
  · obtain ⟨c1, c2, hinc, hdr, hcov⟩ := draws (by decide) h11
    obtain ⟨-, -, -, -, -, hw⟩ := weights_spec h12
    obtain ⟨-, -, hn2, -, hk⟩ := leaves1_shape h13
    have w195 : s12[195]! = s11[195]! := hw 195 (by decide)
    rw [w195, wand15_small c2] at hn2
    have hn : ∀ j, j < s11[195]! → s13[196 + j]! < 2 ^ 256 := fun j hj => (hn2 j hj).1
    have hkeep : ∀ k, (k = 195 ∨ (212 ≤ k ∧ k < 228)) → s13[k]! = s11[k]! := fun k hk' => by
      rw [hk k (by omega)]; exact hw k (by omega)
    obtain ⟨⟨H, hH, hp⟩, f14⟩ := paths (by decide) c1 c2 hinc hdr hkeep hn h14 h14ok
    refine ⟨c1, c2, hinc, fun j hj => hcov j (by unfold choose; simpa using hj), H, hH, fun u hu => ?_⟩
    have r1 : s14[103]! = s10[103]! := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hfr⟩ := sampleQueries_spec (by decide) h11
      rw [f14 103 (by decide) (by decide) (Or.inl (by decide)), hk 103 (by omega), hw 103 (by omega),
        hfr 103 (by omega)]
    have i12 : s12[212 + u]! = s11[212 + u]! := hw _ (by omega)
    have p12 : s12[101]! = s11[101]! := hw _ (by omega)
    rw [← r1, ← h14root, ← i12, ← p12, ← (hn2 u hu).2.1, i12]; exact hp u hu

end Bridge
