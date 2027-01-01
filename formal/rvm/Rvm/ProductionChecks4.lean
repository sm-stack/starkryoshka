import Rvm.Children
import Rvm.Compiled.Aggregate4
import Rvm.Compiled.Aggregate4Cert
import Rvm.ProgramTrace
import Rvm.Reflect.Certificate

/-! What the kernel checks about the program of `Aggregate4::KEY`. `Rvm.ProductionChildren` uses it.
Each certificate has its own declaration, which bounds the memory of the kernel. -/
namespace Rvm

open Reflect
open Compiled.Aggregate4 Compiled.Verifier

/-- The exported program is canonical for the layout of the key, its digest field is the program
digest of the key, and it has the exported chunks of the commitment at their positions. -/
theorem aggregate4_program_canonical :
    program.Canonical Compiled.Four.machine.layout ∧
      program.program = Compiled.Four.program ∧
      program.Covers Compiled.Four.machine.layout Compiled.Production.Four.slice :=
  ⟨FullProgram.canonical_check_sound (by decide +kernel), by decide +kernel,
    FullProgram.covers_check_sound (by decide +kernel)⟩

private theorem child₀ : verifyCertificate program Compiled.Four.machine.layout Child.layout []
    Child.schedule .digits Child.description Child0.certificate = true := by decide +kernel
private theorem child₁ : verifyCertificate program Compiled.Four.machine.layout Child.layout []
    Child.schedule .digits Child.description Child1.certificate = true := by decide +kernel
private theorem child₂ : verifyCertificate program Compiled.Four.machine.layout Child.layout []
    Child.schedule .digits Child.description Child2.certificate = true := by decide +kernel
private theorem child₃ : verifyCertificate program Compiled.Four.machine.layout Child.layout []
    Child.schedule .digits Child.description Child3.certificate = true := by decide +kernel

/-- There is one certificate for each child. All of them pass, and the first message of each
verifier is at the start of the transcript of its child. -/
theorem aggregate4_certificates_pass :
    certificates.length = Compiled.Production.Four.ports.length ∧
    (∀ k (h : k < certificates.length),
      certificates[k].input =
        childCell Compiled.Four.machine.layout Compiled.Four.machine.restarts k ∧
      certificates[k].output = Compiled.Four.machine.layout.tapeOut +
        4 * (childStart Compiled.Four.machine.restarts k + 1)) ∧
    ∀ k (h : k < certificates.length), verifyCertificate program Compiled.Four.machine.layout
      Child.layout [] Child.schedule .digits Child.description certificates[k] = true :=
  ⟨by decide +kernel, by decide +kernel, fun k h => match k, h with
    | 0, _ => child₀
    | 1, _ => child₁
    | 2, _ => child₂
    | 3, _ => child₃⟩

end Rvm
