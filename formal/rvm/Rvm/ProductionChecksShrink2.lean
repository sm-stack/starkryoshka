import Rvm.Compiled.Machines
import Rvm.Compiled.Shrink2
import Rvm.Compiled.Shrink2Cert
import Rvm.ProgramTrace
import Rvm.Reflect.Wrapper

/-! What the kernel checks about the program of `Aggregate::SHRINK_PROGRAM`, which verifies a proof
for `Aggregate::KEY`. `Rvm.ProductionShrink` uses it. The verifier and the wrapper have their own
declarations, which bounds the memory of the kernel. -/
namespace Rvm

open Reflect
open Compiled.Shrink2 Compiled.Verifier

/-- The exported program is canonical for `Layout::SHRINK_N20`, with its padding, and its digest
field is the pinned program digest. -/
theorem shrink2_program_canonical :
    program.Canonical Child.layout ∧ program.program = Compiled.Two.shrinkProgram :=
  ⟨FullProgram.canonical_check_sound (by decide +kernel), by decide +kernel⟩

private theorem verifier : verifyCertificate program Child.layout Compiled.Two.machine.layout
    Compiled.Two.machine.restarts Bridge.schedule .powers Two.description
    certificate.verifier = true := by decide +kernel
private theorem wrapper : (checkWrapper program Child.layout certificate.verifier.input
    certificate.compress).run certificate.wrapper (fun _ => true) = true := by decide +kernel

/-- The certificate passes for the exact machine, schedule and description of `Aggregate::KEY`,
and the verifier reads its transcript from block zero on. -/
theorem shrink2_certificate_passes :
    (certificate.verifier.input = Child.layout.tapeIn ∧
      certificate.verifier.output = Child.layout.tapeOut + 4) ∧
    verifyShrink program Child.layout Compiled.Two.machine.layout Compiled.Two.machine.restarts
      Bridge.schedule Two.description certificate = true :=
  ⟨by decide +kernel, Bool.and_eq_true _ _ ▸ ⟨verifier, wrapper⟩⟩

end Rvm
