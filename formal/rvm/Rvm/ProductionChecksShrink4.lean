import Rvm.Compiled.Machines
import Rvm.Compiled.Shrink4
import Rvm.Compiled.Shrink4Cert
import Rvm.ProgramTrace
import Rvm.Reflect.Wrapper

/-! What the kernel checks about the program of `Aggregate4::SHRINK_PROGRAM`, which verifies a proof
for `Aggregate4::KEY`. `Rvm.ProductionShrink` uses it. The verifier and the wrapper have their own
declarations, which bounds the memory of the kernel. -/
namespace Rvm

open Reflect
open Compiled.Shrink4 Compiled.Verifier

/-- The exported program is canonical for `Layout::SHRINK_N20`, with its padding, and its digest
field is the pinned program digest. -/
theorem shrink4_program_canonical :
    program.Canonical Child.layout ∧ program.program = Compiled.Four.shrinkProgram :=
  ⟨FullProgram.canonical_check_sound (by decide +kernel), by decide +kernel⟩

private theorem verifier : verifyCertificate program Child.layout Compiled.Four.machine.layout
    Compiled.Four.machine.restarts Bridge.schedule .powers Four.description
    certificate.verifier = true := by decide +kernel
private theorem wrapper : (checkWrapper program Child.layout certificate.verifier.input
    certificate.compress).run certificate.wrapper (fun _ => true) = true := by decide +kernel

/-- The certificate passes for the exact machine, schedule and description of `Aggregate4::KEY`,
and the verifier reads its transcript from block zero on. -/
theorem shrink4_certificate_passes :
    (certificate.verifier.input = Child.layout.tapeIn ∧
      certificate.verifier.output = Child.layout.tapeOut + 4) ∧
    verifyShrink program Child.layout Compiled.Four.machine.layout Compiled.Four.machine.restarts
      Bridge.schedule Four.description certificate = true :=
  ⟨by decide +kernel, Bool.and_eq_true _ _ ▸ ⟨verifier, wrapper⟩⟩

end Rvm
