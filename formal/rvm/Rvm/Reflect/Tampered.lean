import Rvm.Compiled.Aggregate2
import Rvm.Compiled.Machines
import Rvm.Compiled.Verifier
import Rvm.Reflect.Certificate

/-! Certificates and programs that the check refuses.

`verifyCertificate_sound` holds for any certificate, so a check that is too weak is no danger to
it. These examples show that the check depends on what it reads: each one changes one thing in the
certificate of child 0 of `Aggregate::KEY` or in the program, and the kernel finds that the
check fails. `Rvm.ProductionChecks2` has the same check without the change. -/
namespace Rvm.Reflect

open Compiled.Aggregate2 Compiled.Verifier

/-- The check of a certificate for a child of `Aggregate::KEY`. -/
def verifyChild (p : FullProgram) (c : Certificate) : Bool :=
  verifyCertificate p Compiled.Two.machine.layout Child.layout Child.schedule Child.description c

/-- The table with another entry at position `i`. -/
def Table.replace {α : Type} (x : α) : Table α → Nat → Table α
  | .page xs, i => .page (xs.set i x)
  | .node left low high, i =>
    bif Nat.blt i left then .node left (low.replace x i) high
    else .node left low (high.replace x (i - left))

private abbrev good : Certificate := Child0.certificate

/-- Chunk `i` is replaced by one with zeros. -/
private def without (i : Nat) : FullProgram :=
  { program with chunks := program.chunks.replace (0, 0, 0, 0) i }

/-- The check refuses a reference to another row, one reference too many or too few, a wrong
claim, a wrong output of the equality rows, the certificate of another child at this place, and a
selector that is another cell. -/
theorem tampered_certificates_refused :
    (∀ c ∈ [
      { good with evidence.description := good.evidence.description.reverse },
      { good with evidence.tape := .gate 0 :: good.evidence.tape },
      { good with evidence.coins := good.evidence.coins.drop 1 },
      { good with claim := good.claim + 1 },
      { good with sums := good.weights },
      { Child1.certificate with input := good.input, output := good.output },
      { good with selectors := good.selectors.set 23 0 }],
      verifyChild program c = false) := by
  decide +kernel

/-- The check refuses the right certificate if one chunk of the program is missing: the first
fold, digit row, equality row, row of dots, of seventh powers or of gates, or the first
constants. This verifier uses all of them. -/
theorem tampered_programs_refused :
    ∀ i ∈ [0, 306, 596, 862, 1874, 1949, 2968], verifyChild (without i) good = false := by
  decide +kernel

end Rvm.Reflect
