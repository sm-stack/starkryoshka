import Rvm.Reflect.Combinators

/-! Replaying the transcript of a compiled verifier.

`Circuit::absorb` puts a message on the input tape, and its cells have fixed positions. It
fills the last block with zeros, each with a gate. `Circuit::draw` takes the next cell of the
output tape, and after four of them it absorbs a block of zeros. `checkTape` walks over the
steps with the number of blocks and of challenges, and compares every address. A message
that comes from other cells has a gate for each copy. The result is `Tape.Holds`
(`checkTape_sound`), for the whole script of the verifier with `cell_script_matches`. -/
noncomputable section

namespace Rvm.Reflect

open Replay
open Lean.Grind (Semiring)
open WhirSchedule (FOLD_LOG)

/-! ## Steps with cells -/

/-- A step of a transcript with the cells of its values. -/
inductive CellStep where
  | absorb (message : List Nat)
  | session (message : List Nat)
  | draw (cell : Nat)

/-- The step has the values of these cells. A draw can have any filter. -/
def CellStep.Is (a : Assignment) : CellStep → Step → Prop
  | .absorb cs, .absorb n m | .session cs, .session n m => cs.length = n ∧ ∀ i < n, at' a cs i = m i
  | .draw c, .draw _ x => a c = x
  | _, _ => False

/-- The steps agree one by one. -/
inductive Matches (a : Assignment) : List CellStep → List Step → Prop where
  | nil : Matches a [] []
  | cons {c : CellStep} {s : Step} {cs : List CellStep} {ss : List Step} (first : c.Is a s)
      (rest : Matches a cs ss) : Matches a (c :: cs) (s :: ss)

namespace Matches
variable {a : Assignment}

theorem append {cs ds : List CellStep} {ss ts : List Step} (h : Matches a cs ss)
    (h' : Matches a ds ts) : Matches a (cs ++ ds) (ss ++ ts) := by
  induction h with
  | nil => exact h'
  | cons first _ ih => exact .cons first ih

theorem flatMap {f : Nat → List CellStep} {g : Nat → List Step} (h : ∀ i, Matches a (f i) (g i)) :
    ∀ xs : List Nat, Matches a (xs.flatMap f) (xs.flatMap g)
  | [] => .nil
  | x :: xs => by
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (h x).append (flatMap h xs)

theorem map {f : Nat → CellStep} {g : Nat → Step} (h : ∀ i, (f i).Is a (g i)) :
    ∀ xs : List Nat, Matches a (xs.map f) (xs.map g)
  | [] => .nil
  | x :: xs => .cons (h x) (map h xs)

end Matches

/-! ## The script of the verifier -/

/-- `foldSteps` with cells. -/
def cellFolds (π : ProofCells) (run : RunCells) (start n : Nat) : List CellStep :=
  (List.range n).flatMap fun k =>
    [.absorb (cells (π.fold (start + k)) 2), .draw (run.coin (start + k))]

/-- `roundSteps` with cells. -/
def cellRound (s : WhirSchedule) (π : ProofCells) (run : RunCells) (i : Nat) : List CellStep :=
  cellFolds π run (FOLD_LOG * i) FOLD_LOG ++
  (if i + 1 < s.rounds then
    [.absorb [(π.root (i + 1)).1, (π.root (i + 1)).2], .draw (run.ood i), .absorb [π.answer i]]
  else [.absorb (cells π.closing (2 ^ s.closing))]) ++
  [.absorb [π.nonce i], .draw (run.work i)] ++
  (List.range (s.queryCount i)).map (fun j => .draw (run.query i j)) ++
  [.absorb (cells (run.value i) (s.queryCount i)), .draw (run.mix i)]

/-- `script` with cells, for an inner machine with `2^rowLog` rows. -/
def cellScript (rowLog : Nat) (s : WhirSchedule) (head : Nat → Nat) (π : ProofCells) (run : RunCells)
    (auxValue mainValue : Nat) : List CellStep :=
  [.absorb (cells head 17),
    .absorb [π.mainRoot.1, π.mainRoot.2, π.mainFirst], .draw run.beta, .draw run.gamma,
    .absorb [π.auxRoot.1, π.auxRoot.2, π.auxFirst], .draw run.alpha] ++
  (List.range rowLog).map (fun i => .draw (run.rho i)) ++
  (List.range rowLog).flatMap
    (fun j => [.absorb (cells (π.zerocheck j) Verifier.DEGREE), .draw (run.point j)]) ++
  [.absorb (cells π.main Verifier.MAIN_OPENINGS), .absorb (cells π.aux Verifier.AUX_OPENINGS),
    .draw run.eta, .session [auxValue], .absorb [mainValue], .draw run.batch, .draw run.scale] ++
  (List.range s.rounds).flatMap (cellRound s π run) ++
  cellFolds π run (FOLD_LOG * s.rounds) s.closing

section
variable {a : Assignment}

private theorem absorb_cells (f : Nat → Nat) (n : Nat) {m : Nat → Ef} (e : ∀ i < n, a (f i) = m i) :
    (CellStep.absorb (cells f n)).Is a (.absorb n m) :=
  ⟨cells_length f n, fun i hi => (at_cells f hi).trans (e i hi)⟩

private theorem absorb_root (root : Nat × Nat) (first : Nat) :
    (CellStep.absorb [root.1, root.2, first]).Is a
      (.absorb 3 (Verifier.commitCells (a root.1, a root.2) (a first))) :=
  ⟨rfl, fun i hi => match i, hi with
    | 0, _ | 1, _ | 2, _ => rfl⟩

private theorem cell_folds (π : ProofCells) (run : RunCells) (o : Openings) (start n : Nat) :
    Matches a (cellFolds π run start n)
      (Verifier.foldSteps (π.proof a o) (run.run a) start n) :=
  Matches.flatMap (fun _ => by exact .cons (absorb_cells _ 2 fun _ _ => rfl) (.cons rfl .nil)) _

private theorem cell_round (strict : Bool) (s : WhirSchedule) (π : ProofCells) (run : RunCells)
    (o : Openings) (i : Nat) : Matches a (cellRound s π run i)
      (Verifier.roundSteps strict s (π.proof a o) (run.run a) i) := by
  refine (((((cell_folds π run o _ _).append ?_).append ?_).append ?_).append ?_)
  · split
    · refine .cons ⟨rfl, fun i hi => ?_⟩ (.cons rfl (.cons ⟨rfl, fun i hi => ?_⟩ .nil))
      · match i, hi with
        | 0, _ | 1, _ => rfl
      · rw [Nat.lt_one_iff.1 hi]
        rfl
    · exact .cons (absorb_cells _ _ fun _ _ => rfl) .nil
  · refine .cons ⟨rfl, fun i hi => ?_⟩ (.cons rfl .nil)
    rw [Nat.lt_one_iff.1 hi]
    rfl
  · exact Matches.map (fun _ => by exact rfl) _
  · exact .cons (absorb_cells _ _ fun _ _ => rfl) (.cons rfl .nil)

/-- The script with cells has the values of the script of the verifier. -/
theorem cell_script_matches (strict : Bool) (inner : Layout) (s : WhirSchedule) (head : Nat → Nat)
    (π : ProofCells) (run : RunCells) (o : Openings) (auxValue mainValue : Nat) :
    Matches a (cellScript inner.rowLog s head π run auxValue mainValue)
      (Verifier.script strict inner s (fun i => a (head i)) (π.proof a o) (run.run a) (a auxValue)
        (a mainValue)) := by
  have one (c : Nat) : ∀ i < 1, at' a [c] i = a c := fun i hi => by
    rw [Nat.lt_one_iff.1 hi]
    rfl
  refine (((((Matches.append ?_ (Matches.map (fun _ => by exact rfl) _)).append
    (Matches.flatMap (fun j => ?_) _)).append ?_).append
      (Matches.flatMap (fun i => cell_round strict s π run o i) _)).append (cell_folds π run o _ _))
  · exact .cons (absorb_cells _ _ fun _ _ => rfl) (.cons (absorb_root _ _) (.cons rfl (.cons rfl
      (.cons (absorb_root _ _) (.cons rfl .nil)))))
  · exact .cons (absorb_cells _ _ fun _ _ => rfl) (.cons rfl .nil)
  · exact .cons (absorb_cells _ _ fun _ _ => rfl) (.cons (absorb_cells _ _ fun _ _ => rfl)
      (.cons rfl (.cons ⟨rfl, one _⟩ (.cons ⟨rfl, one _⟩ (.cons rfl (.cons rfl .nil))))))

end

/-! ## The check -/

section
variable (p : FullProgram) (l : Layout)

/-- The cells `first, …, first + n - 1` are zero, each by a gate. -/
def checkZeros : Nat → Nat → Replay Unit
  | 0, _ => pure ()
  | n + 1, first => do
    checkEq p l 0 first
    force (first + 1) (checkZeros n)

/-- The cells are at the positions from `first` on, or are copied there, each by a gate. -/
def checkCopies : List Nat → Nat → Replay Unit
  | [], _ => pure ()
  | c :: cs, first => do
    bif Nat.beq c first then pure () else checkEq p l c first
    force (first + 1) (checkCopies cs)

/-- The cells of a message on the tape from `first` on, with its padding. The compiler emits
the gates of the padding first. -/
def checkMessage (message : List Nat) (first : Nat) : Replay Unit :=
  force message.length fun n => do
    force (first + n) (checkZeros p l (4 * ((n + 3) / 4) - n))
    checkCopies p l message first

/-- The steps lie on the tapes that start at `input` and `output`, after `b` blocks and with
`k` challenges drawn from the last one. The result is the number of blocks after them. -/
def checkTape (input output : Nat) : List CellStep → Nat → Nat → Replay Nat
  | [], b, _ => pure b
  | .absorb message :: rest, b, _ | .session message :: rest, b, _ => do
    force (input + 4 * b) (checkMessage p l message)
    force (b + (message.length + 3) / 4) fun b => checkTape input output rest b 0
  | .draw cell :: rest, b, k =>
    bif Nat.blt k 4 then do
      require (Nat.beq cell (output + (4 * (b - 1) + k)))
      force (k + 1) (checkTape input output rest b)
    else do
      force (input + 4 * b) (checkZeros p l 4)
      require (Nat.beq cell (output + 4 * b))
      force (b + 1) fun b => checkTape input output rest b 1

/-- The copies of `n` folding coins from `coins` on, and seven zeros after them. The compiler
emits the zeros first. -/
def checkCoins (coins : Nat) (coin : Nat → Nat) (n : Nat) : Replay Unit := do
  force (coins + n) (checkZeros p l 7)
  let rec copy : Nat → Nat → Replay Unit
    | 0, _ => pure ()
    | n + 1, i => do
      checkEq p l (coin i) (coins + i)
      force (i + 1) (copy n)
  copy n 0

/-- The cells from `first` on have these constants, each by a gate. -/
def checkDescription : List Nat → Nat → Replay Unit
  | [], _ => pure ()
  | v :: vs, first => do
    let c ← checkConst p l v
    checkEq p l c first
    force (first + 1) (checkDescription vs)

end

section
variable {p : FullProgram} {l : Layout} {words : Nat → Fp} {a : Assignment}

theorem checkZeros_sound (h : p.Realizes l words a) : ∀ n first,
    (checkZeros p l n first).Ensures fun _ => ∀ i < n, a (first + i) = 0
  | 0, _ => .pure fun _ hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, first => by
    simp only [checkZeros, force_eq]
    refine (checkEq_sound h _ _).bind fun _ e => (checkZeros_sound h n (first + 1)).mono
      fun _ all i hi => ?_
    cases i with
    | zero => exact e.symm.trans (realizes_zero h)
    | succ i =>
      have := all i (Nat.lt_of_succ_lt_succ hi)
      rwa [Nat.add_assoc, Nat.add_comm 1 i] at this

theorem checkCopies_sound (h : p.Realizes l words a) : ∀ cs first,
    (checkCopies p l cs first).Ensures fun _ => ∀ i < cs.length, a (first + i) = at' a cs i
  | [], _ => .pure fun _ hi => absurd hi (Nat.not_lt_zero _)
  | c :: cs, first => by
    simp only [checkCopies, force_eq]
    have copy : (bif Nat.beq c first then pure () else checkEq p l c first).Ensures
        fun _ => a c = a first := by
      cases same : Nat.beq c first
      · exact checkEq_sound h _ _
      · exact .pure (by rw [Nat.eq_of_beq_eq_true same])
    refine copy.bind fun _ e => (checkCopies_sound h cs (first + 1)).mono fun _ all i hi => ?_
    cases i with
    | zero => exact e.symm
    | succ i =>
      have := all i (Nat.lt_of_succ_lt_succ hi)
      rw [Nat.add_assoc, Nat.add_comm 1 i] at this
      exact this

theorem checkMessage_sound (h : p.Realizes l words a) (message : List Nat) (first : Nat) :
    (checkMessage p l message first).Ensures fun _ => ∀ i < 4 * ((message.length + 3) / 4),
      a (first + i) = if i < message.length then at' a message i else 0 := by
  simp only [checkMessage, force_eq]
  refine (checkZeros_sound h _ _).bind fun _ zeros => (checkCopies_sound h _ _).mono
    fun _ copies i hi => ?_
  by_cases lt : i < message.length
  · rw [ite_eq_left lt]
    exact copies i lt
  · rw [ite_eq_right lt]
    have := zeros (i - message.length) (by omega)
    rwa [show first + message.length + (i - message.length) = first + i by omega] at this

/-- The steps are on the tape as `Tape.Holds` says, and take as many blocks as it says. -/
theorem checkTape_sound (h : p.Realizes l words a) (input output : Nat) : ∀ cs b k,
    (checkTape p l input output cs b k).Ensures fun n => ∀ steps, Matches a cs steps →
      Tape.Holds ⟨fun i => a (input + i), fun i => a (output + i)⟩ b k steps ∧
        n = Tape.blocksAfter b k steps
  | [], b, k => .pure fun steps m => by
    cases m
    exact ⟨trivial, rfl⟩
  | .absorb message :: rest, b, k => by
    simp only [checkTape, force_eq]
    refine (checkMessage_sound h _ _).bind fun _ cells => (checkTape_sound h input output rest _ 0).mono
      fun n all steps m => ?_
    cases m with
    | cons first more =>
      rename_i s ss
      match s, first with
      | .absorb n m, ⟨size, values⟩ =>
        subst size
        have ⟨holds, blocks⟩ := all _ more
        refine ⟨⟨fun i hi => ?_, holds⟩, blocks⟩
        show a (input + (4 * b + i)) = _
        rw [← Nat.add_assoc, cells i hi]
        split
        · next lt => exact values i lt
        · rfl
  | .session message :: rest, b, k => by
    simp only [checkTape, force_eq]
    refine (checkMessage_sound h _ _).bind fun _ cells => (checkTape_sound h input output rest _ 0).mono
      fun n all steps m => ?_
    cases m with
    | cons first more =>
      rename_i s ss
      match s, first with
      | .session n m, ⟨size, values⟩ =>
        subst size
        have ⟨holds, blocks⟩ := all _ more
        refine ⟨⟨fun i hi => ?_, holds⟩, blocks⟩
        show a (input + (4 * b + i)) = _
        rw [← Nat.add_assoc, cells i hi]
        split
        · next lt => exact values i lt
        · rfl
  | .draw cell :: rest, b, k => by
    simp only [checkTape, force_eq]
    by_cases lt : k < 4
    · rw [show Nat.blt k 4 = true from Nat.ble_eq_true_of_le lt, Bool.cond_true]
      refine (ensures_require _).bind fun _ place => (checkTape_sound h input output rest b (k + 1)).mono
        fun n all steps m => ?_
      cases m with
      | cons first more =>
        rename_i s ss
        match s, first with
        | .draw ok x, first =>
          have ⟨holds, blocks⟩ := all _ more
          refine ⟨?_, ?_⟩
          · rw [Tape.Holds, ite_eq_left lt]
            exact ⟨(congrArg a (Nat.eq_of_beq_eq_true place)).symm.trans first, holds⟩
          · rw [Tape.blocksAfter, ite_eq_left lt, blocks]
    · rw [show Nat.blt k 4 = false from
        Bool.eq_false_iff.2 fun e => lt (Nat.le_of_ble_eq_true e), Bool.cond_false]
      refine (checkZeros_sound h 4 _).bind fun _ zeros => (ensures_require _).bind fun _ place =>
        (checkTape_sound h input output rest (b + 1) 1).mono fun n all steps m => ?_
      cases m with
      | cons first more =>
        rename_i s ss
        match s, first with
        | .draw ok x, first =>
          have ⟨holds, blocks⟩ := all _ more
          refine ⟨?_, ?_⟩
          · rw [Tape.Holds, ite_eq_right lt]
            refine ⟨fun i hi => ?_,
              (congrArg a (Nat.eq_of_beq_eq_true place)).symm.trans first, holds⟩
            show a (input + (4 * b + i)) = 0
            rw [← Nat.add_assoc]
            exact zeros i hi
          · rw [Tape.blocksAfter, ite_eq_right lt, blocks]

theorem checkCoins_sound (h : p.Realizes l words a) (coins : Nat) (coin : Nat → Nat) (n : Nat) :
    (checkCoins p l coins coin n).Ensures fun _ => ∀ i < n + 7,
      a (coins + i) = if i < n then a (coin i) else 0 := by
  have copy : ∀ n i, (checkCoins.copy p l coins coin n i).Ensures fun _ =>
      ∀ j < n, a (coins + (i + j)) = a (coin (i + j)) := by
    intro n
    induction n with
    | zero => exact fun _ => .pure fun _ hj => absurd hj (Nat.not_lt_zero _)
    | succ n ih =>
      intro i
      simp only [checkCoins.copy, force_eq]
      refine (checkEq_sound h _ _).bind fun _ e => (ih (i + 1)).mono fun _ all j hj => ?_
      cases j with
      | zero => exact e.symm
      | succ j =>
        have := all j (Nat.lt_of_succ_lt_succ hj)
        rwa [show i + 1 + j = i + (j + 1) by omega] at this
  simp only [checkCoins, force_eq]
  refine (checkZeros_sound h _ _).bind fun _ zeros => (copy n 0).mono fun _ copies i hi => ?_
  by_cases lt : i < n
  · have := copies i lt
    rw [ite_eq_left lt]
    rwa [Nat.zero_add] at this
  · have := zeros (i - n) (by omega)
    rw [ite_eq_right lt]
    rwa [show coins + n + (i - n) = coins + i by omega] at this

theorem checkDescription_sound (h : p.Realizes l words a) : ∀ vs first,
    (checkDescription p l vs first).Ensures fun _ =>
      ∀ i < vs.length, a (first + i) = value (nth 0 vs i)
  | [], _ => .pure fun _ hi => absurd hi (Nat.not_lt_zero _)
  | v :: vs, first => by
    simp only [checkDescription, force_eq]
    refine (checkConst_sound h v).bind fun c e => (checkEq_sound h _ _).bind fun _ f =>
      (checkDescription_sound h vs (first + 1)).mono fun _ all i hi => ?_
    unfold Denotes at e
    cases i with
    | zero => exact f.symm.trans e
    | succ i =>
      have := all i (Nat.lt_of_succ_lt_succ hi)
      rw [Nat.add_assoc, Nat.add_comm 1 i] at this
      exact this

/-- The transcript of a whole recursive verifier. The program digest and the public words of
the statement are the cells after the description. -/
theorem steps_hold {inner : Layout} {s : WhirSchedule} {description : Digest} {lanes : List Nat}
    {input output : Nat} {π : ProofCells} {run : RunCells} {o : Openings} {auxValue mainValue : Nat}
    (size : lanes.length = 4) (known : ∀ i < 4, value (lanes.getD i 0) = Ef.ofBase (description.lane i))
    (head : ∀ i < lanes.length, a (input + i) = value (lanes.getD i 0))
    (aux : a auxValue = RecursiveVerifier.auxValue (π.proof a o).aux (run.run a).eta)
    (main : a mainValue =
      RecursiveVerifier.horner (run.run a).eta Verifier.MAIN_OPENINGS (π.proof a o).main)
    {n : Nat} (tape : ∀ steps,
      Matches a (cellScript inner.rowLog s (input + ·) π run auxValue mainValue) steps →
        Tape.Holds ⟨fun i => a (input + i), fun i => a (output + i)⟩ 0 4 steps ∧
          n = Tape.blocksAfter 0 4 steps) :
    let steps := RecursiveVerifier.steps inner s description (fun i => a (input + 4 + i))
      (fun i => a (input + 8 + i)) (π.proof a o) (run.run a)
    Tape.Holds ⟨fun i => a (input + i), fun i => a (output + i)⟩ 0 4 steps ∧
      n = Tape.blocksAfter 0 4 steps := by
  have cells : (fun i => a (input + i)) = Verifier.headCells description
      (fun i => a (input + 4 + i)) fun i => a (input + 8 + i) := by
    funext i
    unfold Verifier.headCells
    split
    · next lt => rw [head i (size ▸ lt), known i lt]
    · split
      · exact congrArg a (by omega)
      · exact congrArg a (by omega)
  have := tape _ (cell_script_matches false inner s (input + ·) π run o auxValue mainValue)
  rw [aux, main] at this
  dsimp only [RecursiveVerifier.steps]
  rw [← cells]
  exact this

end

end Rvm.Reflect
