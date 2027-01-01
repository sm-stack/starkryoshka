import Rvm.ProductionChecks2
import Rvm.ProductionChecks4

/-! The programs of `Aggregate::KEY` and `Aggregate4::KEY` verify their children.

`Compiled/Aggregate2` and `Compiled/Aggregate4` have every chunk of these programs, and
`Compiled/Aggregate2Cert` and `Compiled/Aggregate4Cert` a certificate for the verifier of each
child. The kernel checks that the programs are canonical,
that they contain the commitments of `Compiled/Production`, and all six certificates. So the
memory of an accepted trace satisfies the rows of all verifiers as soon as the program hash
absorbs these chunks, and no hypothesis about a row is left.

What is left is `Trace.AbsorbsFull`. `Trace.Accepted.program_digest` says that the program digest
of the key is the sponge hash of the chunks that the trace absorbs. That these are the chunks of
the exported program then follows from the collision resistance of the sponge, which is no
theorem. Rust compares the digest of the exported program with the one of the key. -/
namespace Rvm

open Reflect Verifier WhirSchedule
open Compiled.Production Compiled.Verifier

/-! ## One child -/

/-- A certificate that passes, with its first message at the transcript of child `k`, gives the
rows of this child. -/
theorem child_verifier_of_certificate {p : FullProgram} {m : Layout} {words : Nat → Fp}
    {a : Assignment} {restarts : List Nat} {k : Nat} {c : Certificate} (h : p.Realizes m words a)
    (place : c.input = childCell m restarts k ∧
      c.output = m.tapeOut + 4 * (childStart restarts k + 1))
    (ok : verifyCertificate p m Child.layout [] Child.schedule .digits Child.description c = true) :
    ∃ (π : VerifierProof) (run : Run), ChildVerifier m restarts a k (c.cells p m) π run := by
  have known : ∀ i < 4, value (Child.description.getD i 0) = Ef.ofBase (childDescription.lane i) :=
    fun i hi => by
      rw [childDescription, Digest.lane_ofLanes _ hi]
      rfl
  obtain ⟨π, run, rows, checks⟩ := verifyCertificate_sound h child_key_fits.1 rfl known ok
  exact ⟨π, run, place.1, place.2, rows, checks⟩

/-- The same for a list of certificates, one for each child. -/
private theorem children_of_certificates {p : FullProgram} {m : Layout} {words : Nat → Fp}
    {a : Assignment} {restarts : List Nat} (h : p.Realizes m words a) {cs : List Certificate}
    (place : ∀ k (hk : k < cs.length), cs[k].input = childCell m restarts k ∧
      cs[k].output = m.tapeOut + 4 * (childStart restarts k + 1))
    (ok : ∀ k (hk : k < cs.length),
      verifyCertificate p m Child.layout [] Child.schedule .digits Child.description cs[k] = true) :
    ∃ (c : Nat → VerifierCells) (π : Nat → VerifierProof) (run : Nat → Run),
      ∀ k < cs.length, ChildVerifier m restarts a k (c k) (π k) (run k) := by
  have each (k : Nat) : ∃ x : VerifierCells × VerifierProof × Run, k < cs.length →
      ChildVerifier m restarts a k x.1 x.2.1 x.2.2 := by
    by_cases hk : k < cs.length
    · obtain ⟨π, run, child⟩ := child_verifier_of_certificate h (place k hk) (ok k hk)
      exact ⟨(_, π, run), fun _ => child⟩
    · exact ⟨(verifierCells p m 0 0 0 ⟨fun _ => 0, fun _ _ => 0, fun _ _ _ => 0⟩, default, default),
        fun lt => absurd lt hk⟩
  exact ⟨fun k => (Classical.choose (each k)).1, fun k => (Classical.choose (each k)).2.1,
    fun k => (Classical.choose (each k)).2.2, fun k hk => Classical.choose_spec (each k) hk⟩

/-! ## Accepted traces -/

section
variable {T : Trace} {words : Nat → Fp}

/-- An accepted trace of the machine of `Aggregate::KEY` whose program hash absorbs the chunks of
the exported program: both children have a proof that passes all checks of the native verifier,
and the public words are the commitment to their statements. -/
theorem accepted_aggregate2_verifies_children
    (h : T.Accepted Compiled.Two.machine.layout Compiled.Two.machine.restarts
      (fun i => Fp.ofNat (Compiled.Two.program.getD i 0)) words)
    (absorbs : T.AbsorbsFull Compiled.Two.machine.layout Compiled.Aggregate2.program) :
    ∃ (π : Nat → VerifierProof) (run : Nat → Run),
      VerifiesChildren (T.memory Compiled.Two.machine.layout) words Two.ports π run := by
  have ⟨canonical, _, covers⟩ := aggregate2_program_canonical
  have ⟨count, place, pass⟩ := aggregate2_certificates_pass
  obtain ⟨_, π, run, children⟩ :=
    children_of_certificates (Trace.full_program_sound h absorbs canonical) place pass
  exact ⟨π, run, children_verified.1 h (accepted_commits2 h (absorbs.slice h.valid covers))
    fun k hk => children k (count ▸ hk)⟩

/-- The same for `Aggregate4::KEY` and four children. -/
theorem accepted_aggregate4_verifies_children
    (h : T.Accepted Compiled.Four.machine.layout Compiled.Four.machine.restarts
      (fun i => Fp.ofNat (Compiled.Four.program.getD i 0)) words)
    (absorbs : T.AbsorbsFull Compiled.Four.machine.layout Compiled.Aggregate4.program) :
    ∃ (π : Nat → VerifierProof) (run : Nat → Run),
      VerifiesChildren (T.memory Compiled.Four.machine.layout) words Four.ports π run := by
  have ⟨canonical, _, covers⟩ := aggregate4_program_canonical
  have ⟨count, place, pass⟩ := aggregate4_certificates_pass
  obtain ⟨_, π, run, children⟩ :=
    children_of_certificates (Trace.full_program_sound h absorbs canonical) place pass
  exact ⟨π, run, children_verified.2 h (accepted_commits4 h (absorbs.slice h.valid covers))
    fun k hk => children k (count ▸ hk)⟩

end

end Rvm
