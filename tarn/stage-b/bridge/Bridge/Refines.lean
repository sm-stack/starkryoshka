import Bridge.Merkle
import Bridge.Bytecode

/-!
# What a returning call of the shipped bytecode establishes

`verify_refines_raw` gathers, for an accepting `verify`, the facts proved
end to end at the word level, for an arbitrary `Chain.hash`:

* the Merkle half of both rounds (`verify_merkle`): every query draw is a
  distinct index whose leaf node climbs to the stored root, with the tree
  height `22 - round` as soon as two indices are distinct;
* the final check: the final polynomial (the 128 coefficients `load`
  reads, packed as `finalStage` packs them) evaluated, by `evW`, at the
  domain point of each distinct round-one index equals that index's folded
  round-one leaf, as `leaves1` stored it.

`bytecode_refines` is the same statement for a call on which the deployed
`Verified.code` returns.
-/

namespace Bridge

open Tarn Refine.Raw

/-- **The final check of a call**: the round-one point of each distinct
index, run through `evW` on the packed final polynomial, gives the folded
round-one leaf. -/
def FinalFacts (cd : Call) : Prop :=
    ∃ s9 s10 s11 s13 t1 pack : Array Nat,
      StageB.terminal s9 s9[101]! cd = .ok s10 ∧ StageB.sampleQueries s10 1 cd = .ok s11 ∧
      StageB.load StageB.P.zeros s9[101]! cd = .ok t1 ∧
      pack.size = 314 ∧
      (∀ q, q < 128 → pack[2 * q]! = pk0 t1[146 + q]! ∧ pack[2 * q + 1]! = pk1 t1[146 + q]!) ∧
      ∀ j, j < s11[195]! →
        evW pack (wshr 193 (ptHash 1 s11[212 + j]! cd)) cd = StageB.times1 s13[244 + j]! 1

/-- An accepting `verify` has the final check. -/
theorem verify_final {cd : Call} {r : List Nat} (e : verify cd = .ok r) : FinalFacts cd := by
  obtain ⟨-, -, -, -, -, -, -, -, c1, c2, c3, c4, c5, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14,
    t1, tf, t2, t3, fine, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h10, h11, h12, h13,
    h14, h14ok, -, -, h15, -, htf, t99, tvals, tpoly, hfin, hok, -⟩ := verify_trace e
  obtain ⟨c1, c2, hinc, hdr, -⟩ := draws (by decide) h11
  obtain ⟨-, -, -, -, -, -, -, cc, -⟩ := sampleQueries_spec (by decide) h11
  have cc' : s11[195]! ≤ 10 := cc
  obtain ⟨-, -, -, -, -, hw⟩ := weights_spec h12
  obtain ⟨-, -, hn2, -, hk⟩ := leaves1_shape h13
  have w195 : s12[195]! = s11[195]! := hw 195 (by decide)
  rw [w195, wand15_small c2] at hn2
  have kidx : ∀ k, (k = 195 ∨ (212 ≤ k ∧ k < 228)) → s13[k]! = s11[k]! := fun k hk' => by
    rw [hk k (by omega)]; exact hw k (by omega)
  have hn : ∀ j, j < s11[195]! → s13[196 + j]! < 2 ^ 256 := fun j hj => (hn2 j hj).1
  obtain ⟨-, f14⟩ := paths (by decide) c1 c2 hinc hdr kidx hn h14 h14ok
  have hsz : tf.size = 274 := by rw [htf]; exact load_size h15
  obtain ⟨pack, p1, p2, p3⟩ := finalStage_leaves hsz hfin hok
  have c14 : s14[195]! = s11[195]! := by
    rw [f14 195 (by decide) (by decide) (Or.inl (by decide))]; exact kidx _ (Or.inl rfl)
  refine ⟨s9, s10, s11, s13, t1, pack, h10, h11, h15, p1, fun q hq => ?_, fun j hj => ?_⟩
  · have := p2 q hq
    rwa [tpoly (146 + q) (by omega)] at this
  · have hj10 : j < 10 := by omega
    have := p3 j hj10 (by rw [t99, c14]; exact hj)
    rw [(tvals j hj10).1, (tvals j hj10).2, f14 _ (by omega) (by omega) (Or.inr (by omega)),
      f14 _ (by omega) (by omega) (Or.inr (by omega)), (hn2 j hj).2.2, hw (212 + j) (by omega)] at this
    exact this

/-- **Word-level refinement of an accepting `verify`.** -/
theorem verify_refines_raw {cd : Call} {r : List Nat} (e : verify cd = .ok r) :
    r = [1] ∧ MerkleFacts cd ∧ FinalFacts cd :=
  ⟨(verify_trace e).1, verify_merkle e, verify_final e⟩

/-- **The shipped bytecode, end to end at the word level.** A call on which
the deployed core `Verified.code` returns `res`, with the three satellites
at their pinned addresses, returns `[1]`, is an accepting `verify`, and has
the Merkle facts of both rounds and the final check, for an arbitrary
`Chain.hash`. -/
theorem bytecode_refines (cd : Call)
    (pin0 : cd.chain.codeAt 0xc066689da58202b4bf35169cab3fe4b2aee0de04 = ArtifactSat0.code)
    (pin1 : cd.chain.codeAt 0xad5d4bc02b2b8412c0be1f2d17ca068859520de9 = ArtifactSat1.code)
    (pin2 : cd.chain.codeAt 0x6f855398ae3671e422308177892bb14cf77445f3 = ArtifactSat2.code)
    {res : List Nat} (h : Returns cd Verified.code res) :
    res = [1] ∧ verify cd = .ok [1] ∧ MerkleFacts cd ∧ FinalFacts cd := by
  obtain ⟨e, hr⟩ := bytecode_verify cd pin0 pin1 pin2 h
  subst hr
  exact ⟨rfl, e, verify_merkle e, verify_final e⟩

end Bridge
