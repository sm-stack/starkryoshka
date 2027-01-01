import Rvm.Children
import Rvm.Reflect.Certificate

/-! The certificate of a shrink program.

`shrink` in `core/rvm/src/recursion.rs` has one recursive verifier, and after it the rows that
wrap the statement of the verifier into the outer one. `checkWrapper` repeats these last rows for
a proof with a policy `AGG_*`: the eight cells of the inner program and key are in the base
field, one fold compresses them, its digest is the outer key, and the other public words pass
through.

`checkWrapper_sound` gives `ShrinkWrapper` and the part of `ShrinkChecks` about the eight cells,
for every assignment of the program. `verifyShrink_sound` adds the verifier. So the two
hypotheses of `shrink_wrapper_sound` about rows follow from `FullProgram.Realizes`. -/
noncomputable section

namespace Rvm.Reflect

open Replay
open Lean.Grind (Semiring)

section
variable (p : FullProgram) (l : Layout)

/-- The cells `cells, …` are at the positions from `first` on, each by a gate. -/
def checkEqs : List Nat → Nat → Replay Unit
  | [], _ => pure ()
  | c :: cs, first => do
    checkEq p l c first
    force (first + 1) (checkEqs cs)

/-- The four cells of the inner program and those of the inner key, in the first message of the
verifier. -/
def leafCells (input : Nat) : List Nat := cells (fun i => input + 4 + i) 4 ++
  cells (fun i => input + 9 + i) 4

/-- `Circuit::compress`: the extension fold at position `k` compresses these eight cells. The
result has its two digest cells. The coins are zero, the tree has no levels, and the two
permutations absorb the cells. -/
def checkCompress (inputs : List Nat) (k : Nat) : Replay Nat :=
  match extFoldAt p l k with
  | some f => do
    let generator ← checkConst p l (generatorOf 4)
    require (Nat.blt k l.extFolds && Nat.beq f.index 0 && Nat.beq f.generator generator &&
      Nat.beq f.permutations 2)
    checkEqs p l [0, 0, 0, 0] f.coins
    checkEqs p l inputs f.leaf
    pure f.digest
  | none => fail

/-- The public words that the outer statement takes from the inner one: the identifier and the
hash of the public values. -/
def checkPassed (input : Nat) : List Nat → Replay Unit
  | [] => pure ()
  | i :: is => do
    checkEq p l (input + 8 + i) (4 + i)
    checkPassed input is

/-- The rows of `shrink` after its verifier, for a proof with a policy `AGG_*`. The verifier has
its first message at `input`, and the fold of the compression is at position `k`. Public word `i`
is cell `4 + i`, and cells 2 and 3 have `u` and `u²`. -/
def checkWrapper (input k : Nat) : Replay Unit := do
  checkBases p l .powers (leafCells input)
  let digest ← checkCompress p l (leafCells input) k
  let first ← checkDot p l [(2, 6), (3, 7)] 5
  checkEq p l first digest
  checkEq p l 8 (digest + 1)
  checkPassed p l input [0, 5, 6, 7, 8]

/-- The fold of the compression. -/
def ShrinkCertificate.fold (c : ShrinkCertificate) : FoldRow :=
  (extFoldAt p l c.compress).getD ⟨0, 0, 0, 0, 0, 0, 0⟩

/-- The check of a shrink program: its verifier, for a proof of the machine `inner` with its
restarts, and the wrapper. -/
def verifyShrink (inner : Layout) (restarts : List Nat) (s : WhirSchedule)
    (description : List Nat) (c : ShrinkCertificate) : Bool :=
  verifyCertificate p l inner restarts s .powers description c.verifier &&
    (checkWrapper p l c.verifier.input c.compress).run c.wrapper (fun _ => true)

end

/-! ## Soundness -/

section
variable {p : FullProgram} {l : Layout} {words : Nat → Fp} {a : Assignment}

private theorem beq_iff {m n : Nat} : Nat.beq m n = true ↔ m = n :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl m⟩

theorem checkEqs_sound (h : p.Realizes l words a) : ∀ cs first,
    (checkEqs p l cs first).Ensures fun _ => ∀ i < cs.length, a (first + i) = at' a cs i
  | [], _ => .pure fun _ hi => absurd hi (Nat.not_lt_zero _)
  | c :: cs, first => by
    simp only [checkEqs, force_eq]
    refine (checkEq_sound h c first).bind fun _ e => (checkEqs_sound h cs (first + 1)).mono
      fun _ all i hi => ?_
    cases i with
    | zero => exact e.symm
    | succ i =>
      have := all i (Nat.lt_of_succ_lt_succ hi)
      rw [Nat.add_assoc, Nat.add_comm 1 i] at this
      exact this

/-- The compression has the fold `f`, with these cells in the first half of its leaf. -/
private theorem checkCompress_sound (h : p.Realizes l words a) (inputs : List Nat) (k : Nat) :
    (checkCompress p l inputs k).Ensures fun digest => ∃ f, extFoldAt p l k = some f ∧
      digest = f.digest ∧
      (f.Compresses a ∧ f.Holds quaternaryLeaf8 Chips.compressionFolding a) ∧
      ∀ i < inputs.length, a (f.leaf + i) = at' a inputs i := by
  unfold checkCompress
  split
  · next f e =>
    refine (checkConst_sound h _).bind fun generator g => ?_
    refine (ensures_require _).bind fun _ ok => ?_
    refine (checkEqs_sound h _ f.coins).bind fun _ zero => ?_
    refine (checkEqs_sound h inputs f.leaf).bind fun _ leaf => .pure ⟨f, e, rfl, ⟨?_, ?_⟩, leaf⟩
    · have none := realizes_zero h
      simp only [Bool.and_eq_true, beq_iff] at ok
      obtain ⟨⟨⟨_, index⟩, same⟩, two⟩ := ok
      refine ⟨two, by rw [index, none], ?_, fun i hi => ?_⟩
      · rw [same]
        exact g.trans ((value_generator 4).trans (by decide +kernel))
      · refine (zero i hi).trans ?_
        match i, hi with
        | 0, _ | 1, _ | 2, _ | 3, _ => exact none
    · simp only [Bool.and_eq_true] at ok
      obtain ⟨_, _, opens⟩ := ext_fold_at_opens h (Nat.le_of_ble_eq_true ok.1.1.1) e
      exact opens.holds
  · exact ensures_fail

private theorem checkPassed_sound (h : p.Realizes l words a) (input : Nat) : ∀ is,
    (checkPassed p l input is).Ensures fun _ => ∀ i ∈ is, a (input + 8 + i) = a (4 + i)
  | [] => .pure fun _ m => absurd m List.not_mem_nil
  | i :: is => (checkEq_sound h _ _).bind fun _ e => (checkPassed_sound h input is).mono
    fun _ all j m => by
      rcases List.mem_cons.1 m with rfl | m
      · exact e
      · exact all j m

private theorem packed (x y z : Fp) :
    Ef.U * Ef.ofBase y + (Ef.U2 * Ef.ofBase z + 0) + Ef.ofBase x = ⟨x, y, z⟩ := by
  rw [Semiring.add_zero]
  ext <;> simp only [Ef.ofBase, Ef.U, Ef.U2, Ef.add_def, Ef.mul_def] <;> grobner

/-- The cell of each leaf input. -/
private theorem leaf_cell (a : Assignment) (input : Nat) : ∀ i < 8, at' a (leafCells input) i =
    if i < 4 then a (input + 4 + i) else a (input + 8 + (i - 3))
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

/-- The rows of the wrapper are those of `ShrinkWrapper`, and the squarings are those of
`ShrinkChecks.leaf`. -/
theorem checkWrapper_sound (h : p.Realizes l words a) (c : VerifierCells) (k : Nat) :
    (checkWrapper p l c.input k).Ensures fun _ => ∃ f, extFoldAt p l k = some f ∧
      ShrinkWrapper a c f words ∧ ∀ i < 8, BaseCheck.powers.Holds (a (f.leaf + i)) := by
  have public' (i : Nat) (hi : i < 9) : a (4 + i) = Ef.ofBase (words i) := h.publicCells i hi
  have ⟨u, u2⟩ := realizes_u h
  refine (checkBases_sound h .powers _).bind fun _ base => ?_
  refine (checkCompress_sound h _ k).bind fun digest ⟨f, e, same, fold, leaf⟩ => ?_
  refine (checkDot_sound h _ _).bind fun first e₁ => ?_
  refine (checkEq_sound h _ _).bind fun _ e₂ => (checkEq_sound h _ _).bind fun _ e₃ => ?_
  refine (checkPassed_sound h _ _).mono fun _ passed => ?_
  subst same
  refine ⟨f, e, ⟨fold, fun i hi => (leaf i hi).trans (leaf_cell a c.input i hi), ⟨?_, ?_⟩,
    fun i hi => ?_⟩, fun i hi => ?_⟩
  · unfold Denotes at e₁
    rw [← e₂, e₁, pairSum, pairSum, pairSum, u, u2]
    show Ef.U * a (4 + 2) + (Ef.U2 * a (4 + 3) + 0) + a (4 + 1) = _
    rw [public' 2 (by decide), public' 3 (by decide), public' 1 (by decide), packed]
  · rw [← e₃]
    exact public' 4 (by decide)
  · have small : ∀ i ∈ [0, 5, 6, 7, 8], i < 9 := by decide
    exact (passed i hi).trans (public' i (small i hi))
  · rw [leaf i hi]
    refine base _ ?_
    match i, hi with
    | 0, _ => exact .head _
    | 1, _ => exact .tail _ (.head _)
    | 2, _ => exact .tail _ (.tail _ (.head _))
    | 3, _ => exact .tail _ (.tail _ (.tail _ (.head _)))
    | 4, _ => exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
    | 5, _ => exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    | 6, _ => exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    | 7, _ => exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))

/-- An assignment that satisfies a shrink program satisfies the rows of its verifier, for the
inner statement in the first message, and those of the wrapper. -/
theorem verifyShrink_sound (h : p.Realizes l words a) {inner : Layout} {restarts : List Nat}
    {s : WhirSchedule} (fits : Verifier.Fits inner restarts s) {description : Digest}
    {lanes : List Nat} (size : lanes.length = 4)
    (known : ∀ i < 4, value (lanes.getD i 0) = Ef.ofBase (description.lane i))
    {c : ShrinkCertificate} (ok : verifyShrink p l inner restarts s lanes c = true) :
    ∃ (π : VerifierProof) (run : Run), let cells := c.verifier.cells p l
      RecursiveVerifier.Rows inner restarts s description a cells (cells.program a)
        (cells.words a) π run ∧
      ShrinkWrapper a cells (c.fold p l) words ∧ ShrinkChecks s a (c.fold p l) π run := by
  rw [verifyShrink, Bool.and_eq_true] at ok
  obtain ⟨π, run, rows, checks⟩ := verifyCertificate_sound h fits size known ok.1
  obtain ⟨_, _, f, e, wrapper, leaf⟩ :=
    run_sound ok.2 (checkWrapper_sound h (c.verifier.cells p l) c.compress)
  have same : c.fold p l = f := by
    rw [ShrinkCertificate.fold, e]
    rfl
  rw [same]
  exact ⟨π, run, rows, wrapper, checks, leaf⟩

end

end Rvm.Reflect
