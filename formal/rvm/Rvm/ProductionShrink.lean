import Rvm.ProductionChecksShrink2
import Rvm.ProductionChecksShrink4

/-! The programs of `Aggregate::SHRINK_PROGRAM` and `Aggregate4::SHRINK_PROGRAM` verify a proof
of an aggregate.

`Compiled/Shrink2` and `Compiled/Shrink4` have every chunk of these programs, with the padding to
`Layout::SHRINK_N20`, and `Compiled/Shrink2Cert` and `Compiled/Shrink4Cert` a certificate for the
verifier and the wrapper of each. The kernel checks that the programs are canonical and that both
certificates pass. So the memory of an accepted
trace satisfies the rows of the recursive verifier, `ShrinkWrapper` and `ShrinkChecks` as soon as
the program hash absorbs these chunks. None of them is a hypothesis.

What is left is `Trace.AbsorbsFull`, as in `Rvm.ProductionChildren`. The inner statement is an
input of these programs: they fix the machine and the description of the key, and the outer key
has the digest of the inner program. -/
namespace Rvm

open Reflect Verifier WhirSchedule
open Compiled.Verifier

/-- The verifier of a proof of either aggregate has 202 transcript blocks. Layout and schedule
fix this number, and the padding of the program adds the others. -/
theorem aggregate_verifier_blocks :
    (∀ (description : Digest) (program words : Nat → Ef) (π : VerifierProof) (run : Run),
      Tape.blocksAfter 0 4 (RecursiveVerifier.steps Compiled.Two.machine.layout Bridge.schedule
        description program words π run) = 202) ∧
    ∀ (description : Digest) (program words : Nat → Ef) (π : VerifierProof) (run : Run),
      Tape.blocksAfter 0 4 (RecursiveVerifier.steps Compiled.Four.machine.layout Bridge.schedule
        description program words π run) = 202 :=
  ⟨fun _ _ _ _ _ => (script_blocks (strict' := true) (head' := fun _ => 0) (π' := default)
      (run' := default) (x' := 0) (y' := 0) _ _).trans (by decide +kernel),
    fun _ _ _ _ _ => (script_blocks (strict' := true) (head' := fun _ => 0) (π' := default)
      (run' := default) (x' := 0) (y' := 0) _ _).trans (by decide +kernel)⟩

/-- A certificate that passes, with its first message at the start of the tape, gives all that
`shrink_wrapper_sound` needs. -/
private theorem verifies_proof {T : Trace} {p : FullProgram} {m l : Layout} {restarts : List Nat}
    {s : WhirSchedule} {description : Digest} {lanes : List Nat} {key outer : Nat → Fp}
    {c : ShrinkCertificate} (h : T.Accepted m [] key outer) (absorbs : T.AbsorbsFull m p)
    (canonical : p.Canonical m) (fits : Fits l restarts s) (size : lanes.length = 4)
    (known : description = .ofLanes fun i => Fp.ofNat (lanes.getD i 0))
    (room : ∀ (description : Digest) (program words : Nat → Ef) (π : VerifierProof) (run : Run),
      Tape.blocksAfter 0 4 (RecursiveVerifier.steps l s description program words π run) <
        m.transcript)
    (place : c.verifier.input = m.tapeIn ∧ c.verifier.output = m.tapeOut + 4)
    (ok : verifyShrink p m l restarts s lanes c = true) :
    ∃ (program : Digest) (words : Nat → Fp) (π : VerifierProof) (run : Run),
      VerifiesProof l restarts s description (T.memory m) m.tapeIn outer program words π run := by
  obtain ⟨π, run, rows, wrapper, checks⟩ := verifyShrink_sound
    (Trace.full_program_sound h absorbs canonical) fits (description := description) size
    (fun i hi => by rw [known, Digest.lane_ofLanes _ hi]; rfl) ok
  have inner := h.recursive_verifier (start := 0) rows place.1 place.2 (.inl rfl)
    (fun _ _ _ => List.not_mem_nil) (by rw [Nat.zero_add]; exact room ..)
  obtain ⟨program, words, cells, same, accepts, unique⟩ := shrink_wrapper_sound inner wrapper checks
  refine ⟨program, words, π, run, ?_, same, accepts, unique⟩
  have input : (c.verifier.cells p m).input = m.tapeIn := place.1
  simp only [VerifierCells.program, VerifierCells.words, input] at cells
  exact cells

section
variable {T : Trace} {outer : Nat → Fp}

/-- An accepted trace of `Layout::SHRINK_N20` whose program hash absorbs the chunks of
`Aggregate::SHRINK_PROGRAM`: there is an inner statement with these public words as its outer
statement, and a proof of it that passes all checks of the native verifier for the machine, the
restarts, the schedule and the description of `Aggregate::KEY`. -/
theorem accepted_shrink2_verifies_aggregate
    (h : T.Accepted Child.layout [] (fun i => Fp.ofNat (Compiled.Two.shrinkProgram.getD i 0)) outer)
    (absorbs : T.AbsorbsFull Child.layout Compiled.Shrink2.program) :
    ∃ (program : Digest) (words : Nat → Fp) (π : VerifierProof) (run : Run),
      VerifiesProof Compiled.Two.machine.layout Compiled.Two.machine.restarts Bridge.schedule
        aggregate2Description (T.memory Child.layout) Child.layout.tapeIn outer program words π run :=
  verifies_proof h absorbs shrink2_program_canonical.1 aggregate_keys_fit.1 rfl rfl
    (fun _ _ _ _ _ => by rw [aggregate_verifier_blocks.1]; decide +kernel)
    shrink2_certificate_passes.1 shrink2_certificate_passes.2

/-- The same for `Aggregate4::SHRINK_PROGRAM` and `Aggregate4::KEY`. -/
theorem accepted_shrink4_verifies_aggregate
    (h : T.Accepted Child.layout [] (fun i => Fp.ofNat (Compiled.Four.shrinkProgram.getD i 0)) outer)
    (absorbs : T.AbsorbsFull Child.layout Compiled.Shrink4.program) :
    ∃ (program : Digest) (words : Nat → Fp) (π : VerifierProof) (run : Run),
      VerifiesProof Compiled.Four.machine.layout Compiled.Four.machine.restarts Bridge.schedule
        aggregate4Description (T.memory Child.layout) Child.layout.tapeIn outer program words π run :=
  verifies_proof h absorbs shrink4_program_canonical.1 aggregate_keys_fit.2 rfl rfl
    (fun _ _ _ _ _ => by rw [aggregate_verifier_blocks.2]; decide +kernel)
    shrink4_certificate_passes.1 shrink4_certificate_passes.2

end

end Rvm
