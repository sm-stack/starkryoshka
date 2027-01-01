import Rvm.Reflect.Air
import Rvm.Reflect.Checks
import Rvm.Reflect.Equality
import Rvm.Reflect.Selectors
import Rvm.Reflect.Tape

/-! The certificate of one recursive verifier in a compiled program.

A `Certificate` says where the verifier keeps its cells and which row of the program each
step of `verify` and `whir` in `core/rvm/src/recursion.rs` uses. An exporter writes it, and
nobody has to trust it: `verifyCertificate` repeats the steps on the chunks of the program and
fails if a row does not have the wires that the step needs. `verifyCertificate_sound` turns a
certificate that passes into `RecursiveVerifier.Rows` and `RecursiveVerifier.CheckRows` for every
assignment of the program.

The check has eleven parts with their own evidence. A part may use cells that another part
computes, such as the claim after the last fold. The certificate has these cells, and every
part compares its result with them. So the kernel can evaluate the parts one by one. -/
noncomputable section

namespace Rvm.Reflect

open Replay
open Lean.Grind (Semiring)
open WhirSchedule (FOLD_LOG)

namespace Certificate

/-- The cells of the proof. -/
def proof (c : Certificate) : ProofCells where
  mainRoot := (c.commits.1, c.commits.1 + 1)
  mainFirst := c.commits.1 + 2
  auxRoot := (c.commits.2, c.commits.2 + 1)
  auxFirst := c.commits.2 + 2
  zerocheck i j := nth 0 c.zerocheck i + j
  main i := c.opened.1 + i
  aux i := c.opened.2 + i
  fold i j := nth 0 c.fold i + j
  root i := (nth 0 c.root (i - 1), nth 0 c.root (i - 1) + 1)
  answer i := nth 0 c.answer i
  closing i := c.closing + i
  nonce i := nth 0 c.nonce i

/-- The cells of the challenges, and of the folds of the queries. -/
def run (c : Certificate) : RunCells where
  beta := c.bus.1
  gamma := c.bus.2.1
  alpha := c.bus.2.2
  rho i := nth 0 c.rho i
  point i := nth 0 c.point i
  eta := c.batch.1
  batch := c.batch.2.1
  scale := c.batch.2.2
  coin i := nth 0 c.coin i
  ood i := nth 0 c.ood i
  work i := nth 0 c.work i
  query := at₂ c.query
  value := at₂ c.value
  mix i := nth 0 c.mix i

/-- The positions of the folds and of the equality rows. -/
def rows (c : Certificate) : RowCells where
  table := at₂ c.folds 0
  round := at₂ c.folds
  equality i t k := at₂ c.equality i t + k

/-- The cells of the verifier, with the rows that the program has at these positions. -/
def cells (c : Certificate) (p : FullProgram) (l : Layout) : VerifierCells :=
  verifierCells p l c.input c.output c.coins c.rows

end Certificate

/-! ## The check -/

/-- Two lists of numerals are the same. -/
def sameList : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x y && sameList xs ys
  | _, _ => false

def sameLists : List (List Nat) → List (List Nat) → Bool
  | [], [] => true
  | x :: xs, y :: ys => sameList x y && sameLists xs ys
  | _, _ => false

section
variable (p : FullProgram) (l : Layout) (inner : Layout) (restarts : List Nat) (s : WhirSchedule)
  (check : BaseCheck) (description : List Nat) (c : Certificate)

/-- The batched openings: the squarings of `eta`, the value of `main` and that of `aux`. -/
def checkOpenings (π : ProofCells) (eta : Nat) : Replay (List Nat × Nat × Nat) := do
  let squares ← checkSquares p l 6 eta
  let main ← checkHorner p l eta (cells π.main Verifier.MAIN_OPENINGS)
  let aux ← checkAux p l π.aux eta squares
  pure (squares, main, aux)

/-- The constraint of the opened row is the claim of the zerocheck. -/
def checkRow (sel : Nat → Nat) (π : ProofCells) (run : RunCells) (program public' : Nat → Nat)
    (claim : Nat) : Replay Unit := do
  let value ← checkAIR p l inner restarts sel π run program public'
  checkEq p l value claim

/-- The transcript: the description, the tape and the folding coins. -/
def verifyTape : Bool :=
  (checkDescription p l description c.input).run c.evidence.description (fun _ => true) &&
  (checkTape p l c.input c.output (cellScript inner.rowLog s (c.input + ·) c.proof c.run
    c.values.2 c.values.1) 0 4).run c.evidence.tape (fun _ => true) &&
  (checkCoins p l c.coins c.run.coin s.logDegree).run c.evidence.coins (fun _ => true)

/-- The zerocheck, the openings and the claims up to the last equation. -/
def verifyClaims : Bool :=
  (checkZero p l c.run.rho c.run.point c.proof.zerocheck inner.rowLog).run c.evidence.zerocheck
    (Nat.beq · c.claim) &&
  (checkOpenings p l c.proof c.run.eta).run c.evidence.openings (fun r =>
    sameList r.1 c.squares && Nat.beq r.2.1 c.values.1 && Nat.beq r.2.2 c.values.2) &&
  (checkClaims p l s c.proof c.run c.values.2 c.values.1).run c.evidence.claims (fun r =>
    Nat.beq r.1 c.last && sameLists r.2 c.weights) &&
  (checkEquality p l s c.run c.coins c.rows c.weights).run [] (sameLists · c.sums) &&
  (checkTerminal p l inner.rowLog s c.proof c.run (c.coins + ·) c.squares c.sums c.last).run
    c.evidence.terminal (fun _ => true)

/-- The checks of single cells, and the queries. -/
def verifyQueries : Bool :=
  (checkRegular p l check s c.proof c.run).run c.evidence.regular (fun _ => true) &&
  (checkQueries p l s c.proof c.run c.coins c.rows).run c.evidence.queries (fun _ => true)

/-- The selectors and the constraint of the opened row. -/
def verifyRow : Bool :=
  (checkMarked p l inner restarts c.run.point).run c.evidence.selectors (sameList · c.selectors) &&
  (checkRow p l inner restarts (nth 0 c.selectors) c.proof c.run (c.input + 4 + ·)
    (c.input + 8 + ·) c.claim).run c.evidence.row (fun _ => true)

/-- The whole check. `inner` and `restarts` describe the machine whose proof the verifier checks,
`s` is the schedule of this proof and `description` the one of its key. `check` says how the
verifier constrains a cell to the base field. -/
def verifyCertificate : Bool :=
  verifyTape p l inner s description c && verifyClaims p l inner s c &&
    verifyQueries p l s check c && verifyRow p l inner restarts c

end

/-! ## Soundness -/

private theorem same_list : ∀ {xs ys : List Nat}, sameList xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    rw [sameList, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, same_list h.2]
  | [], _ :: _, h | _ :: _, [], h => nomatch h

private theorem same_lists : ∀ {xs ys : List (List Nat)}, sameLists xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    rw [sameLists, Bool.and_eq_true] at h
    rw [same_list h.1, same_lists h.2]
  | [], _ :: _, h | _ :: _, [], h => nomatch h

section
variable {p : FullProgram} {l : Layout} {words : Nat → Fp} {a : Assignment} {inner : Layout}
  {restarts : List Nat} {s : WhirSchedule} {check : BaseCheck} {description : Digest}
  {lanes : List Nat} {c : Certificate}

private theorem checkOpenings_sound (h : p.Realizes l words a) (π : ProofCells) (run : RunCells)
    (o : Openings) : (checkOpenings p l π run.eta).Ensures fun r =>
      r.1.length = 7 ∧ (∀ i ≤ 6, at' a r.1 i = pow2 (run.run a).eta i) ∧
      a r.2.1 = RecursiveVerifier.horner (run.run a).eta Verifier.MAIN_OPENINGS (π.proof a o).main ∧
      a r.2.2 = RecursiveVerifier.auxValue (π.proof a o).aux (run.run a).eta :=
  ((checkSquares_sound h 6 run.eta).and (checkSquares_length 6 run.eta)).bind fun _ ⟨powers, size⟩ =>
    (checkHorner_sound h run.eta π.main _).bind fun _ main =>
      (checkAux_sound h π.aux run.eta powers).bind fun _ aux => .pure ⟨size, powers, main, aux⟩

private theorem checkRow_sound (h : p.Realizes l words a) {sel : Nat → Nat} (π : ProofCells)
    (run : RunCells) (o : Openings) (program public' : Nat → Nat) (claim : Nat)
    (selectors : ∀ i < 24, a (sel i) = markedAtPoint inner restarts (run.run a).point i) :
    (checkRow p l inner restarts sel π run program public' claim).Ensures fun _ => ∃ inverse : Nat → Ef,
      (∀ i < 9, (Bus.publicTerm (fun i => a (public' i)) i).den (run.run a).beta (run.run a).gamma *
        inverse i = 1) ∧
      Verifier.rowValue inner restarts (fun i => a (program i)) (π.proof a o) (run.run a)
        (sumTo inverse 9) = a claim :=
  (checkAIR_sound h inner restarts π run o program public' selectors).bind fun _ ⟨inverse, one, value⟩ =>
    (checkEq_sound h _ _).mono fun _ e => ⟨inverse, one, by
      unfold Denotes at value
      rw [← value, e]⟩

/-- An assignment that satisfies the program satisfies all rows of this verifier. The values of
the proof and of the run are those of the cells in the certificate, and the opened leaves are
those of the Merkle chains. -/
theorem verifyCertificate_sound (h : p.Realizes l words a) (fits : Verifier.Fits inner restarts s)
    (size : lanes.length = 4) (known : ∀ i < 4, value (lanes.getD i 0) = Ef.ofBase (description.lane i))
    (ok : verifyCertificate p l inner restarts s check lanes c = true) :
    ∃ (π : VerifierProof) (run : Run),
      RecursiveVerifier.Rows inner restarts s description a (c.cells p l)
        (fun i => a (c.input + 4 + i)) (fun i => a (c.input + 8 + i)) π run ∧
      RecursiveVerifier.CheckRows check s π run := by
  simp only [verifyCertificate, verifyTape, verifyClaims, verifyQueries, verifyRow,
    Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨ok₁, ok₂⟩, ok₃⟩, ⟨⟨⟨ok₄, ok₅⟩, ok₆⟩, ok₇⟩, ok₈⟩, ok₉, ok₁₀⟩, ok₁₁, ok₁₂⟩ := ok
  have folds : FOLD_LOG * s.rounds ≤ s.logDegree := fits.schedule.2.2.2.2.2.1
  -- The coins come first, and the queries choose the opened leaves.
  obtain ⟨_, _, coins⟩ := run_sound ok₃ (checkCoins_sound h _ _ _)
  have copies : ∀ b < s.logDegree, a (c.coins + b) = (c.run.run a).coin b := fun b hb =>
    (coins b (by omega)).trans (ite_eq_left hb)
  obtain ⟨_, _, work, values, o, tables, rounds⟩ :=
    run_sound ok₁₀ (checkQueries_sound h s c.proof c.run c.input c.output c.rows folds copies)
  obtain ⟨_, _, head⟩ := run_sound ok₁ (checkDescription_sound h _ _)
  obtain ⟨_, _, tape⟩ := run_sound ok₂ (checkTape_sound h _ _ _ _ _)
  obtain ⟨_, same, zero⟩ := run_sound ok₄ (checkZero_sound h _ _ _ _)
  obtain rfl := Nat.eq_of_beq_eq_true same
  obtain ⟨⟨squares, main, aux⟩, same, seven, powers, main', aux'⟩ :=
    run_sound ok₅ (checkOpenings_sound h c.proof c.run o)
  simp only [Bool.and_eq_true] at same
  obtain ⟨⟨same₁, same₂⟩, same₃⟩ := same
  obtain rfl := same_list same₁
  obtain rfl := Nat.eq_of_beq_eq_true same₂
  obtain rfl := Nat.eq_of_beq_eq_true same₃
  obtain ⟨⟨last, weights⟩, same, last', start⟩ :=
    run_sound ok₆ (checkClaims_sound h s c.proof c.run o _ _)
  rw [Bool.and_eq_true] at same
  obtain rfl := Nat.eq_of_beq_eq_true same.1
  obtain rfl := same_lists same.2
  obtain ⟨sums, same, shape, equality⟩ :=
    run_sound ok₇ (checkEquality_sound h s c.run c.input c.output c.coins c.rows _ values start)
  obtain rfl := same_lists same
  obtain ⟨_, _, terminal⟩ := run_sound ok₈ (checkTerminal_sound h inner s c.proof c.run o
    (c.coins + ·) (Nat.le_of_eq fits.size.symm) (Nat.add_sub_cancel' folds) copies seven powers shape
    last')
  obtain ⟨_, _, regular⟩ := run_sound ok₉ (checkRegular_sound h check s c.proof c.run o)
  obtain ⟨_, same, _, selectors⟩ := run_sound ok₁₁ (checkMarked_sound h inner restarts _)
  obtain rfl := same_list same
  obtain ⟨_, _, row⟩ := run_sound ok₁₂ (checkRow_sound h c.proof c.run o _ _ _ selectors)
  refine ⟨c.proof.proof a o, c.run.run a, ⟨fits, ?_, coins, ?_, work, fun j hj => tables j hj
    fits.schedule.1, rounds, fun i hi t ht => (equality i hi t ht).1, ?_⟩, regular⟩
  · exact (steps_hold (o := o) size known (fun i hi => (head i hi).trans (congrArg value (nth_eq 0 _ _))) aux' main' tape).1
  · obtain ⟨inverse, one, equation⟩ := row
    exact ⟨inverse, one, equation.trans zero⟩
  · rw [aux', main'] at terminal
    refine Eq.trans ?_ terminal
    refine congrArg (_ * ·) ?_
    unfold RecursiveVerifier.total
    refine congrArg (_ + ·) (sumTo_congr fun i hi => sumTo_congr fun t ht => ?_)
    exact (equality i hi t ht).2.symm

end

end Rvm.Reflect
