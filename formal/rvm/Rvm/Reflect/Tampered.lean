import Rvm.Compiled.Aggregate2
import Rvm.Compiled.Aggregate2Cert
import Rvm.Compiled.Machines
import Rvm.Compiled.Shrink2
import Rvm.Compiled.Shrink2Cert
import Rvm.Compiled.Shrink4Cert
import Rvm.Compiled.Verifier
import Rvm.Reflect.Wrapper

/-! Certificates and programs that the checks refuse.

`verifyCertificate_sound` and `verifyShrink_sound` hold for any certificate, so a check that is
too weak is no danger to them. These examples show that the checks depend on what they read: each
one changes one thing in a certificate or in a program, and the kernel finds that the check fails.
`Rvm.ProductionChecks2` and `Rvm.ProductionChecksShrink2` have the same checks without the change.

The certificates are that of child 0 of `Aggregate::KEY` and that of `Aggregate::SHRINK_PROGRAM`.
Where only one part of a check can fail, the kernel evaluates this part alone. -/
noncomputable section

namespace Rvm.Reflect

open Compiled.Verifier

/-- The table with another chunk at position `i`. -/
def Table.replace (x : Packed) : Table → Nat → Table
  | .page size bits, i => .page size (bits - Table.pack [Table.entry bits i] * 2 ^ (256 * i) +
      Table.pack [x] * 2 ^ (256 * i))
  | .node left low high, i =>
    bif Nat.blt i left then .node left (low.replace x i) high
    else .node left low (high.replace x (i - left))

/-- The program with chunk `i` replaced by one with zeros. -/
def zeroed (p : FullProgram) (i : Nat) : FullProgram :=
  { p with chunks := p.chunks.replace (0, 0, 0, 0) i }

/-- The program with entry `e` of chunk `i` increased by one. An entry is the address of one
wire, and entry `e` is in word `e / 4`. So this wire goes to the next cell, and all others stay. -/
def rewired (p : FullProgram) (i e : Nat) : FullProgram :=
  let w := p.chunkAt i
  let add := fun k => bif Nat.beq (e / 4) k then w.word k + 2 ^ (16 * (e % 4)) else w.word k
  { p with chunks := p.chunks.replace (add 0, add 1, add 2, add 3) i }

/-! ## A child of an aggregate -/

section
open Compiled.Aggregate2

/-- The check of a certificate for a child of `Aggregate::KEY`. -/
def verifyChild (p : FullProgram) (c : Certificate) : Bool :=
  verifyCertificate p Compiled.Two.machine.layout Child.layout [] Child.schedule .digits
    Child.description c

private abbrev good : Certificate := Child0.certificate

/-! The four parts of this check. If one of them fails, so does the whole check. -/

private def tape (p : FullProgram) (c : Certificate) : Bool := verifyTape p
  Compiled.Two.machine.layout Child.layout Child.schedule Child.description c
private def claims (p : FullProgram) (c : Certificate) : Bool :=
  verifyClaims p Compiled.Two.machine.layout Child.layout Child.schedule c
private def queries (p : FullProgram) (c : Certificate) : Bool :=
  verifyQueries p Compiled.Two.machine.layout Child.schedule .digits c
private def openedRow (p : FullProgram) (c : Certificate) : Bool :=
  verifyRow p Compiled.Two.machine.layout Child.layout [] c

private theorem refused_child {p : FullProgram} {c : Certificate}
    (h : tape p c = false ∨ claims p c = false ∨ queries p c = false ∨ openedRow p c = false) :
    verifyChild p c = false := by
  show (tape p c && claims p c && queries p c && openedRow p c) = false
  rcases h with h | h | h | h <;> rw [h]
  · rfl
  · rw [Bool.and_false, Bool.false_and, Bool.false_and]
  · rw [Bool.and_false, Bool.false_and]
  · rw [Bool.and_false]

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
  have h₁ : ∀ c ∈ [
      { good with evidence.description := good.evidence.description.reverse },
      { good with evidence.tape := .gate 0 :: good.evidence.tape },
      { good with evidence.coins := good.evidence.coins.drop 1 }], tape program c = false := by
    decide +kernel
  have h₂ : ∀ c ∈ [{ good with claim := good.claim + 1 }, { good with sums := good.weights }],
      claims program c = false := by decide +kernel
  have h₃ : ∀ c ∈ [{ Child1.certificate with input := good.input, output := good.output }],
      tape program c = false := by decide +kernel
  have h₄ : ∀ c ∈ [{ good with selectors := good.selectors.set 23 0 }],
      openedRow program c = false := by decide +kernel
  show ∀ c ∈ [_, _, _] ++ ([_, _] ++ ([_] ++ [_])), _
  simp only [List.forall_mem_append]
  exact ⟨fun c m => refused_child (.inl (h₁ c m)), fun c m => refused_child (.inr (.inl (h₂ c m))),
    fun c m => refused_child (.inl (h₃ c m)),
    fun c m => refused_child (.inr (.inr (.inr (h₄ c m))))⟩

/-- The check refuses other evidence for the constraint of the opened row: another row for its
first step, its first two steps in the other order, and no row for its last step. -/
theorem tampered_row_evidence_refused :
    ∀ row ∈ [.gate 0 :: good.evidence.row.drop 1,
      (good.evidence.row.take 2).reverse ++ good.evidence.row.drop 2, good.evidence.row.dropLast],
      verifyChild program { good with evidence.row := row } = false := by
  have part : ∀ row ∈ [.gate 0 :: good.evidence.row.drop 1,
      (good.evidence.row.take 2).reverse ++ good.evidence.row.drop 2, good.evidence.row.dropLast],
      openedRow program { good with evidence.row := row } = false := by decide +kernel
  exact fun row mem => refused_child (.inr (.inr (.inr (part row mem))))

/-- The check refuses the right certificate if one chunk of the program is zeroed: the first
row of gates or constants, the first equality row, the first fold, digit row or row of dots, or
the first row of seventh powers. This verifier uses all of them. -/
theorem tampered_programs_refused :
    ∀ i ∈ [1949, 2968] ++ ([596] ++ ([0, 306, 862] ++ [1874])),
      verifyChild (zeroed program i) good = false := by
  have h₁ : ∀ i ∈ [1949, 2968], tape (zeroed program i) good = false := by decide +kernel
  have h₂ : ∀ i ∈ [596], claims (zeroed program i) good = false := by decide +kernel
  have h₃ : ∀ i ∈ [0, 306, 862], queries (zeroed program i) good = false := by decide +kernel
  have h₄ : ∀ i ∈ [1874], openedRow (zeroed program i) good = false := by decide +kernel
  simp only [List.forall_mem_append]
  exact ⟨fun i m => refused_child (.inl (h₁ i m)), fun i m => refused_child (.inr (.inl (h₂ i m))),
    fun i m => refused_child (.inr (.inr (.inl (h₃ i m)))),
    fun i m => refused_child (.inr (.inr (.inr (h₄ i m))))⟩

/-- The check refuses the right certificate if a single wire of these chunks has the next
address: the first factor of the first gate, the running product of the first equality row, the
coins of the first fold, the input of the first digit row, a factor of the first dot and the base
of the first seventh power. -/
theorem tampered_wires_refused :
    ∀ q ∈ [(1949, 4)] ++ ([(596, 2)] ++ ([(1, 0), (306, 0), (862, 4)] ++ [(1874, 4)])),
      verifyChild (rewired program q.1 q.2) good = false := by
  have h₁ : ∀ q ∈ [(1949, 4)], tape (rewired program q.1 q.2) good = false := by decide +kernel
  have h₂ : ∀ q ∈ [(596, 2)], claims (rewired program q.1 q.2) good = false := by decide +kernel
  have h₃ : ∀ q ∈ [(1, 0), (306, 0), (862, 4)], queries (rewired program q.1 q.2) good = false := by
    decide +kernel
  have h₄ : ∀ q ∈ [(1874, 4)], openedRow (rewired program q.1 q.2) good = false := by
    decide +kernel
  simp only [List.forall_mem_append]
  exact ⟨fun q m => refused_child (.inl (h₁ q m)), fun q m => refused_child (.inr (.inl (h₂ q m))),
    fun q m => refused_child (.inr (.inr (.inl (h₃ q m)))),
    fun q m => refused_child (.inr (.inr (.inr (h₄ q m))))⟩

end

/-! ## The shrink program of an aggregate -/

section
open Compiled.Shrink2

/-- The check of a certificate for `Aggregate::SHRINK_PROGRAM`, if the machine of the inner proof
had these restarts. Its restarts are `[201]`. -/
def verifyShrinkOf (restarts : List Nat) (p : FullProgram) (c : ShrinkCertificate) : Bool :=
  verifyShrink p Child.layout Compiled.Two.machine.layout restarts Bridge.schedule
    Two.description c

/-- The rows of the wrapper alone. -/
private def wrapperOf (p : FullProgram) (c : ShrinkCertificate) : Bool :=
  (checkWrapper p Child.layout c.verifier.input c.compress).run c.wrapper (fun _ => true)

private theorem refused_wrapper {restarts : List Nat} {p : FullProgram} {c : ShrinkCertificate}
    (h : wrapperOf p c = false) : verifyShrinkOf restarts p c = false := by
  unfold wrapperOf at h
  rw [verifyShrinkOf, verifyShrink, h, Bool.and_false]

/-- The certificates with a change in the wrapper: another row for the first squaring, no
squarings for the first cell, those of the first cell once more in place of those of the second,
no comparison for the last public word, and a compression that is the last query or the padding. -/
private def wrappers : List ShrinkCertificate :=
  let w := certificate.wrapper
  [{ certificate with wrapper := .gate 0 :: w.drop 1 },
    { certificate with wrapper := w.drop 65 },
    { certificate with wrapper := w.take 65 ++ (w.take 65 ++ w.drop 130) },
    { certificate with wrapper := w.dropLast },
    { certificate with compress := certificate.compress - 1 },
    { certificate with compress := certificate.compress + 1 }]

/-- The check refuses a changed wrapper, also one that leaves out a chain of 64 squarings, by
which a cell is in the base field. -/
theorem tampered_wrappers_refused : ∀ c ∈ wrappers, verifyShrinkOf [201] program c = false := by
  have part : ∀ c ∈ wrappers, wrapperOf program c = false := by decide +kernel
  exact fun c mem => refused_wrapper (part c mem)

/-- The check refuses a changed verifier: no row for the last base check of a transcript cell,
another row for the last step of the constraint, and the verifier of a proof for
`Aggregate4::KEY`. -/
theorem tampered_shrink_certificates_refused :
    verifyShrinkOf [201] program { certificate with verifier.evidence.regular :=
      certificate.verifier.evidence.regular.dropLast } = false ∧
    verifyShrinkOf [201] program { certificate with verifier.evidence.row :=
      certificate.verifier.evidence.row.dropLast ++ [.gate 0] } = false ∧
    verifyShrinkOf [201] program Compiled.Shrink4.certificate = false := by
  have regular : verifyQueries program Child.layout Bridge.schedule .powers
      { certificate.verifier with evidence.regular :=
        certificate.verifier.evidence.regular.dropLast } = false := by decide +kernel
  have row : verifyRow program Child.layout Compiled.Two.machine.layout [201]
      { certificate.verifier with evidence.row :=
        certificate.verifier.evidence.row.dropLast ++ [.gate 0] } = false := by decide +kernel
  refine ⟨?_, ?_, by decide +kernel⟩
  · rw [verifyShrinkOf, verifyShrink, verifyCertificate, regular, Bool.and_false, Bool.false_and,
      Bool.false_and]
  · rw [verifyShrinkOf, verifyShrink, verifyCertificate, row, Bool.and_false, Bool.false_and]

/-- The right certificate is not one for a machine without the restart, with another one or with
one more. The selectors or `hash_end` then need other rows. -/
theorem other_restarts_refused :
    ∀ restarts ∈ [[], [200], [202], [201, 402]],
      verifyShrinkOf restarts program certificate = false := by
  have part : ∀ restarts ∈ [[], [200], [202], [201, 402]],
      verifyRow program Child.layout Compiled.Two.machine.layout restarts certificate.verifier =
        false := by decide +kernel
  intro restarts mem
  rw [verifyShrinkOf, verifyShrink, verifyCertificate, part restarts mem, Bool.and_false,
    Bool.false_and]

/-- The right certificate does not pass with digit rows in place of the squarings. -/
theorem other_base_check_refused :
    verifyCertificate program Child.layout Compiled.Two.machine.layout [201] Bridge.schedule
      .digits Two.description certificate.verifier = false := by
  have part : verifyQueries program Child.layout Bridge.schedule .digits certificate.verifier =
    false := by decide +kernel
  rw [verifyCertificate, part, Bool.and_false, Bool.false_and]

/-- The check refuses the right certificate if one chunk of the wrapper is zeroed: each row of
the compression, the row with the packed key, one with four squarings, the last row of gates, and
the generator. -/
theorem tampered_shrink_programs_refused :
    ∀ i ∈ [308, 309, 1312, 2511, 2639, 2706], verifyShrinkOf [201] (zeroed program i) certificate =
      false := by
  have part : ∀ i ∈ [308, 309, 1312, 2511, 2639, 2706],
      wrapperOf (zeroed program i) certificate = false := by decide +kernel
  exact fun i mem => refused_wrapper (part i mem)

/-- The check refuses the right certificate if a single wire of the wrapper has the next address:
any of the sixteen wires of four squarings, any of those of the last four comparisons with public
words, any wire of the sum with the packed key, and the leaf, the coins, the index, the
generator, the digest or the last permutation of the compression. -/
theorem tampered_shrink_wires_refused :
    (∀ i ∈ [2511, 2639], ∀ e < 16, verifyShrinkOf [201] (rewired program i e) certificate = false) ∧
    (∀ e < 8, verifyShrinkOf [201] (rewired program 1312 (4 + e)) certificate = false) ∧
    ∀ q ∈ [(308, 0), (309, 0), (309, 2), (309, 3), (309, 4), (309, 8)],
      verifyShrinkOf [201] (rewired program q.1 q.2) certificate = false := by
  have gates : ∀ i ∈ [2511, 2639], ∀ e < 16, wrapperOf (rewired program i e) certificate = false := by
    decide +kernel
  have sum : ∀ e < 8, wrapperOf (rewired program 1312 (4 + e)) certificate = false := by
    decide +kernel
  have fold : ∀ q ∈ [(308, 0), (309, 0), (309, 2), (309, 3), (309, 4), (309, 8)],
      wrapperOf (rewired program q.1 q.2) certificate = false := by decide +kernel
  exact ⟨fun i mem e lt => refused_wrapper (gates i mem e lt), fun e lt => refused_wrapper (sum e lt),
    fun q mem => refused_wrapper (fold q mem)⟩

end

end Rvm.Reflect
