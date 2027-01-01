import Rvm.Compiled.Verifier
import Rvm.Verifier

/-! The verifiers inside of an aggregate and inside of a shrink proof.

An accepted trace of an aggregate has one transcript for each child, from one restart to
the next. `Accepted.recursive_verifier` gives the rows of a child verifier the sponge of
its transcript, and `recursive_verifier_sound` then gives the checks of the native
verifier. The statement of a child is part of its first message, and these cells are the
ports of its leaf in the commitment (`child_ports_are_transcript_cells`). So the
`k`-th leaf of the batch is the statement that the `k`-th verifier checks
(`children_verified`).

Here it is a hypothesis that the memory satisfies the rows of these verifiers
(`ChildVerifier`). `Rvm.ProductionChildren` proves it for the programs of both keys.

`shrink_wrapper_sound` is about the program that proves one verification again, for a proof
with a policy `AGG_*`. Its outer key is the digest of the inner program and the inner key. That
the memory satisfies the rows of such a program is a hypothesis here too. `Rvm.ProductionShrink`
proves it for the shrink programs of both keys and gives `VerifiesProof`. The programs for other
proofs have fewer rows, and `legacy_shrink_wrapper_sound` is about them. -/
namespace Rvm

open Verifier WhirSchedule

/-! ## Statements -/

namespace Statement

/-- The program digest. -/
def digest (s : Statement) : Digest :=
  .ofLanes fun i => if h : i < 4 then s.program ⟨i, h⟩ else 0

/-- `public_words`: the identifier, the four lanes of the key and those of the hash. -/
def words (s : Statement) (i : Nat) : Fp :=
  if i = 0 then s.zkvm
  else if h : i - 1 < 4 then s.vkey ⟨i - 1, h⟩
  else if h : i - 5 < 4 then s.hash ⟨i - 5, h⟩
  else 0

end Statement

/-- The eight cells of `registry::step`: a program digest and the lanes of a key. -/
def stepCells (program : Digest) (vkey : Nat → Fp) (i : Fin 8) : Ef :=
  Ef.ofBase (if i.val < 4 then program.lane i else vkey (i - 4))

/-- `registry::step`: the leaf digest of these cells. -/
def registryStep (program : Digest) (vkey : Nat → Fp) : Digest :=
  quaternaryLeaf8 (stepCells program vkey)

/-- The public words of `recursion::outer_statement`. The key becomes one more step of the
chain of programs. The identifier and the hash of the public values stay. -/
def outerStatement (program : Digest) (words : Nat → Fp) (i : Nat) : Fp :=
  if 1 ≤ i ∧ i < 5 then (registryStep program fun k => words (1 + k)).lane (i - 1) else words i

/-- The leaf of a child in a batch has the identifier, the key and the hash of its outer
statement. -/
theorem outer_statement_is_leaf (s : Statement) :
    let outer := outerStatement s.digest s.words
    let leaf := s.leaf quaternaryLeaf8
    outer 0 = leaf.zkvm ∧ (∀ i < 4, outer (1 + i) = leaf.key.lane i) ∧
      ∀ i : Fin 4, outer (5 + i) = leaf.hash i := by
  have cells : stepCells s.digest (fun k => s.words (1 + k)) = s.step :=
    funext fun i => congrArg Ef.ofBase (by
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl)
  refine ⟨rfl, fun i hi => ?_, fun i => ?_⟩
  · rw [outerStatement, ite_eq_left (by omega), Nat.add_sub_cancel_left, registryStep, cells,
      Statement.leaf]
  · match i with
    | 0 | 1 | 2 | 3 => rfl

private theorem port_cells {C : Compression} {a : Assignment} {p : LeafPorts}
    (h : LeafSpec C a p) (sizes : p.program.length = 4 ∧ p.words.length = 9) :
    (∀ i < 4, a (p.program.getD i 0) = Ef.ofBase ((p.statement a).digest.lane i)) ∧
      ∀ i < 9, a (p.words.getD i 0) = Ef.ofBase ((p.statement a).words i) := by
  have base {xs : List Nat} (sub : ∀ x ∈ xs, x ∈ p.program ++ p.words) {i : Nat} (hi : i < xs.length) :
      a (xs.getD i 0) = Ef.ofBase (a (xs.getD i 0)).c0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact Ef.isBase_iff.1 (h.base _ (sub _ (List.getElem_mem hi)))
  constructor
  · intro i hi
    rw [base (fun _ => List.mem_append_left _) (sizes.1 ▸ hi), Statement.digest,
      Digest.lane_ofLanes _ hi, dite_eq_left_of_eq_true (eq_true hi)]
    rfl
  · intro i hi
    rw [base (fun _ => List.mem_append_right _) (sizes.2 ▸ hi)]
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl

/-! ## One verifier inside of a trace -/

namespace VerifierCells

/-- `verify` in `recursion.rs` returns cells of its first message as its statement: the
program digest after the description, and then the public words. -/
def program (c : VerifierCells) (a : Assignment) (i : Nat) : Ef := a (c.input + 4 + i)
def words (c : VerifierCells) (a : Assignment) (i : Nat) : Ef := a (c.input + 8 + i)

end VerifierCells

private theorem rowValue_congr {l : Layout} {restarts : List Nat} {p q : Nat → Ef}
    {π : VerifierProof} {run : Run} {x : Ef} (same : ∀ i < 4, p i = q i) :
    rowValue l restarts p π run x = rowValue l restarts q π run x := by
  have digest : batch run.alpha 4 (fun i => openedMain π (36 + i) - p i) =
      batch run.alpha 4 fun i => openedMain π (36 + i) - q i :=
    batch_congr fun i hi => by rw [same i hi]
  rw [rowValue, rowValue, Bus.rowConstraint, Bus.rowConstraint, Chips.evaluate, Chips.evaluate, digest]

/-- A verifier reads only four cells of the program digest and nine public words. -/
private theorem rows_congr {l : Layout} {restarts : List Nat} {s : WhirSchedule}
    {description : Digest} {a : Assignment} {c : VerifierCells}
    {program words program' words' : Nat → Ef} {π : VerifierProof} {run : Run}
    (h : RecursiveVerifier.Rows l restarts s description a c program words π run)
    (same : ∀ i < 4, program i = program' i) (same' : ∀ i < 9, words i = words' i) :
    RecursiveVerifier.Rows l restarts s description a c program' words' π run := by
  refine ⟨h.fits, ?_, h.coins, ?_, h.work, h.tables, h.rounds, h.equality, h.terminal⟩
  · have ⟨head, rest⟩ := h.tape
    refine ⟨fun i hi => (head i hi).trans ?_, rest⟩
    by_cases low : i < 17
    · rw [ite_eq_left low, ite_eq_left low, headCells, headCells]
      split
      · rfl
      · split
        · exact same _ (by omega)
        · exact same' _ (by omega)
    · rw [ite_eq_right low, ite_eq_right low]
  · obtain ⟨inverse, one, equation⟩ := h.zerocheck
    refine ⟨inverse, fun i hi => ?_, rowValue_congr same ▸ equation⟩
    have := one i hi
    rwa [Bus.publicTerm, same' i hi] at this

/-- In an accepted trace, the rows of a verifier whose transcript starts at block `start` and
ends before the next restart have the challenges of the sponge. `inner` are the restarts of
the machine whose proof it verifies, and `restarts` those of the trace. -/
theorem Trace.Accepted.recursive_verifier {T : Trace} {m l : Layout} {restarts inner : List Nat}
    {key public_ : Nat → Fp} {s : WhirSchedule} {description : Digest} {c : VerifierCells}
    {program words : Nat → Ef} {π : VerifierProof} {run : Run} {start : Nat}
    (h : T.Accepted m restarts key public_)
    (rows : RecursiveVerifier.Rows l inner s description (T.memory m) c program words π run)
    (input : c.input = m.tapeIn + 4 * start) (output : c.output = m.tapeOut + 4 * (start + 1))
    (first : start = 0 ∨ start ∈ restarts)
    (free : ∀ b, 0 < b → b < Tape.blocksAfter 0 4
      (RecursiveVerifier.steps l s description program words π run) → start + b ∉ restarts)
    (room : start + Tape.blocksAfter 0 4
      (RecursiveVerifier.steps l s description program words π run) < m.transcript) :
    RecursiveVerifier.Satisfies l inner s description (T.memory m) c program words π run := by
  refine ⟨rows, fun b hb j hj => ?_⟩
  have out := (h.transcript_tape (b := start + b) (by omega)).2 (by omega) j hj
  have segment := transcriptInput_segment (fun c => T.memory m (m.tapeIn + c)) first (k := b)
    fun x low high => by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt low
      exact free (d + 1) (Nat.succ_pos d) (by omega)
  rw [segment] at out
  show T.memory m (c.output + (4 * b + j)) = challenge (Poseidon2.permute (transcriptInput
    (fun i => T.memory m (c.input + i)) [] b)) j
  rw [output, input, show m.tapeOut + 4 * (start + 1) + (4 * b + j) =
    m.tapeOut + 4 * (start + b + 1) + j by omega, out]
  simp only [Nat.add_assoc]

/-! ## The children of an aggregate -/

section
open Compiled.Production Compiled.Verifier

/-- `Child::key` without its program. -/
def childDescription : Digest := .ofLanes fun i => Fp.ofNat (Child.description.getD i 0)

/-- `Key::description` of `Aggregate::KEY` and of `Aggregate4::KEY`. It is the digest of the
machine with its restarts and of the policy. -/
def aggregate2Description : Digest := .ofLanes fun i => Fp.ofNat (Two.description.getD i 0)
def aggregate4Description : Digest := .ofLanes fun i => Fp.ofNat (Four.description.getD i 0)

/-- First transcript block of child `k`. The first one starts at block zero, and the others
at the restarts. -/
def childStart (restarts : List Nat) (k : Nat) : Nat := (0 :: restarts).getD k 0

/-- First cell of the first message of child `k`. -/
def childCell (m : Layout) (restarts : List Nat) (k : Nat) : Nat :=
  m.tapeIn + 4 * childStart restarts k

/-- What the rows of child `k` enforce: the assignment satisfies the rows of `verify` in
`recursion.rs` for the key of the children, at the transcript of this child, with the mode
`Checks::Digits`. The statement of the verifier is in its own first message. -/
structure ChildVerifier (m : Layout) (restarts : List Nat) (a : Assignment) (k : Nat)
    (c : VerifierCells) (π : VerifierProof) (run : Run) : Prop where
  input : c.input = childCell m restarts k
  /-- Output block `b + 1` follows input block `b`. -/
  output : c.output = m.tapeOut + 4 * (childStart restarts k + 1)
  rows : RecursiveVerifier.Rows Child.layout [] Child.schedule childDescription a c (c.program a)
    (c.words a) π run
  checks : RecursiveVerifier.CheckRows .digits Child.schedule π run

/-- What an aggregate enforces with the verifiers of its children. -/
structure VerifiesChildren (a : Assignment) (words : Nat → Fp) (ports : List LeafPorts)
    (π : Nat → VerifierProof) (run : Nat → Run) : Prop where
  /-- The identifier of each child is eligible, and its proof passes all checks of the native
  verifier for its statement. This is acceptance with expanded paths and without skips. The
  docstring of `Verifier.Accepts` has the two conditions under which the native Rust verifier
  accepts such a proof. -/
  children : ∀ k (h : k < ports.length), let s := ports[k].statement a
    s.Admitted ∧
    Checks true Child.layout [] Child.schedule childDescription s.digest s.words (π k) (run k) ∧
    Accepts Child.layout [] Child.schedule childDescription s.digest s.words (π k)
  /-- The nine public words are `(4, AGGREGATE_VKEY_V1, aggregate_public_hash)` of exactly
  these statements. -/
  words : ∃ d, aggregatePublicHash quaternaryLeaf8
      (ports.map fun p => (p.statement a).leaf quaternaryLeaf8) = some d ∧
    ∀ i < 9, words i = statementWords d i

/-- The key of the children is valid, and its verifier has as many transcript blocks as the
aggregates have between two restarts. A child has one transcript, so it has no restarts. -/
theorem child_key_fits : Fits Child.layout [] Child.schedule ∧
    (∀ (description : Digest) (program words : Nat → Ef) (π : VerifierProof) (run : Run),
      Tape.blocksAfter 0 4 (RecursiveVerifier.steps Child.layout Child.schedule description program
        words π run) = 201) ∧
    Compiled.Two.machine.restarts = [201] ∧ Compiled.Four.machine.restarts = [201, 402, 603] :=
  ⟨⟨by decide +kernel, ⟨.cons nofun .nil, nofun⟩, by decide +kernel, by decide +kernel⟩,
    fun _ _ _ _ _ =>
    (script_blocks (strict' := true) (head' := fun _ => 0) (π' := default) (run' := default)
      (x' := 0) (y' := 0) _ _).trans (by decide +kernel), rfl, rfl⟩

/-- The keys of both aggregates fit the schedule of `Policy::AGG_BRIDGE_N22`. So
`recursive_verifier_sound` and `shrink_wrapper_sound` apply to the programs that verify a
proof of an aggregate, with the restarts of its machine. -/
theorem aggregate_keys_fit :
    Fits Compiled.Two.machine.layout Compiled.Two.machine.restarts Bridge.schedule ∧
    Fits Compiled.Four.machine.layout Compiled.Four.machine.restarts Bridge.schedule :=
  ⟨⟨by decide +kernel, ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel,
      by decide +kernel⟩,
    ⟨by decide +kernel, ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel,
      by decide +kernel⟩⟩

/-- The rounds of the schedule of the children. -/
theorem child_schedule_rounds :
    Child.schedule.rounds = 3 ∧ (List.range 3).map Child.schedule.domain = [28, 26, 24] ∧
    (List.range 3).map Child.schedule.levels = [12, 11, 10] ∧
    (List.range 3).map Child.schedule.queryCount = [30, 24, 21] ∧
    (List.range 3).map Child.schedule.work = [24, 24, 20] ∧
    (List.range 3).map Child.schedule.claims = [31, 25, 21] ∧ Child.schedule.closing = 8 := by
  decide +kernel

/-- The exponents `(degree, domain)` of the filter for every point out of the domain, in a
child and in a proof of an aggregate. They are in order, as `Checks::outside` needs. -/
theorem ood_exponents :
    let exponents := fun s : WhirSchedule => (List.range (s.rounds - 1)).map fun i =>
      (s.logDegree - FOLD_LOG * (i + 1), s.domain (i + 1))
    exponents Child.schedule = [(16, 26), (12, 24)] ∧
    exponents Bridge.schedule = [(18, 24), (14, 22), (10, 20)] ∧
    ∀ s ∈ [Child.schedule, Bridge.schedule], ∀ i, i + 1 < s.rounds →
      s.logDegree - FOLD_LOG * (i + 1) ≤ s.domain (i + 1) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  have bounded : ∀ s ∈ [Child.schedule, Bridge.schedule], ∀ i < s.rounds, i + 1 < s.rounds →
      s.logDegree - FOLD_LOG * (i + 1) ≤ s.domain (i + 1) := by decide +kernel
  exact fun s mem i hi => bounded s mem i (Nat.lt_of_succ_lt hi) hi

/-- How the transcripts of the children lie on the tape of an aggregate. -/
private def Wired (m : Layout) (restarts : List Nat) (ports : List LeafPorts) : Prop :=
  ∀ k (h : k < ports.length),
    (childStart restarts k = 0 ∨ childStart restarts k ∈ restarts) ∧
    (∀ b < 200, childStart restarts k + (b + 1) ∉ restarts) ∧
    childStart restarts k + 201 < m.transcript ∧
    (ports[k].program.length = 4 ∧ ports[k].words.length = 9) ∧
    (∀ i < 4, ports[k].program.getD i 0 = childCell m restarts k + 4 + i) ∧
    ∀ i < 9, ports[k].words.getD i 0 = childCell m restarts k + 8 + i

private instance (m : Layout) (restarts : List Nat) (ports : List LeafPorts) :
    Decidable (Wired m restarts ports) := by
  unfold Wired
  infer_instance

private theorem wired2 : Wired Compiled.Two.machine.layout Compiled.Two.machine.restarts Two.ports := by
  decide +kernel

private theorem wired4 :
    Wired Compiled.Four.machine.layout Compiled.Four.machine.restarts Four.ports := by
  decide +kernel

/-- The ports of each leaf, which the commitment reads, are the cells of the first message of
one verifier: its program digest and its public words. -/
theorem child_ports_are_transcript_cells :
    (∀ k (h : k < Two.ports.length),
      let first := childCell Compiled.Two.machine.layout Compiled.Two.machine.restarts k
      (∀ i < 4, Two.ports[k].program.getD i 0 = first + 4 + i) ∧
        ∀ i < 9, Two.ports[k].words.getD i 0 = first + 8 + i) ∧
    ∀ k (h : k < Four.ports.length),
      let first := childCell Compiled.Four.machine.layout Compiled.Four.machine.restarts k
      (∀ i < 4, Four.ports[k].program.getD i 0 = first + 4 + i) ∧
        ∀ i < 9, Four.ports[k].words.getD i 0 = first + 8 + i :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem verifies {T : Trace} {m : Layout} {restarts : List Nat} {key words : Nat → Fp}
    {ports : List LeafPorts} {c : Nat → VerifierCells} {π : Nat → VerifierProof} {run : Nat → Run}
    (h : T.Accepted m restarts key words) (wired : Wired m restarts ports)
    (commit : CommitSpec quaternaryLeaf8 (T.memory m) words ports)
    (children : ∀ k < ports.length, ChildVerifier m restarts (T.memory m) k (c k) (π k) (run k)) :
    VerifiesChildren (T.memory m) words ports π run := by
  refine ⟨fun k hk => ?_, commit.words⟩
  have ⟨first, free, room, sizes, program, public_⟩ := wired k hk
  have ⟨input, output, rows, checks⟩ := children k hk
  have leaf := commit.leaves _ (List.getElem_mem hk)
  have ⟨cells, cells'⟩ := port_cells leaf sizes
  have blocks := child_key_fits.2.1
  refine ⟨leaf.admitted, recursive_verifier_sound (h.recursive_verifier (rows_congr rows
    (fun i hi => ?_) fun i hi => ?_) input output first (fun b pos hb => ?_)
    (by rw [blocks]; exact room)) checks⟩
  · rw [← cells i hi, program i hi, VerifierCells.program, input]
  · rw [← cells' i hi, public_ i hi, VerifierCells.words, input]
  · rw [blocks] at hb
    have := free (b - 1) (by omega)
    rwa [Nat.sub_add_cancel pos] at this

/-- The transcripts of `Aggregate::KEY` and of `Aggregate4::KEY` are `Wired`, and their first
messages have the ports of the leaves. So an accepted trace whose memory satisfies the rows of
all child verifiers, and has the commitment to the ports, is an aggregate of proofs that the
native verifier accepts. `Rvm.ProductionChildren` proves `children` for both programs. -/
theorem children_verified {T : Trace} {words : Nat → Fp} {c : Nat → VerifierCells}
    {π : Nat → VerifierProof} {run : Nat → Run} :
    (∀ {key : Nat → Fp}, T.Accepted Compiled.Two.machine.layout Compiled.Two.machine.restarts key
        words → CommitSpec quaternaryLeaf8 (T.memory Compiled.Two.machine.layout) words Two.ports →
      (∀ k < Two.ports.length, ChildVerifier Compiled.Two.machine.layout
        Compiled.Two.machine.restarts (T.memory Compiled.Two.machine.layout) k (c k) (π k) (run k)) →
      VerifiesChildren (T.memory Compiled.Two.machine.layout) words Two.ports π run) ∧
    ∀ {key : Nat → Fp}, T.Accepted Compiled.Four.machine.layout Compiled.Four.machine.restarts key
        words → CommitSpec quaternaryLeaf8 (T.memory Compiled.Four.machine.layout) words Four.ports →
      (∀ k < Four.ports.length, ChildVerifier Compiled.Four.machine.layout
        Compiled.Four.machine.restarts (T.memory Compiled.Four.machine.layout) k (c k) (π k)
        (run k)) →
      VerifiesChildren (T.memory Compiled.Four.machine.layout) words Four.ports π run :=
  ⟨fun h => verifies h wired2, fun h => verifies h wired4⟩

end

/-! ## The shrink wrapper -/

/-- The rows of `shrink` in `recursion.rs` after its verifier, in every program. `f` is the fold
of the compression, and `outer` are the public words. -/
structure ShrinkWrapper (a : Assignment) (c : VerifierCells) (f : FoldRow) (outer : Nat → Fp) :
    Prop where
  fold : f.Compresses a ∧ f.Holds quaternaryLeaf8 Chips.compressionFolding a
  /-- The four cells of the inner program and those of the inner key. -/
  leaf : ∀ i < 8, a (f.leaf + i) = if i < 4 then c.program a i else c.words a (i - 3)
  key : a f.digest = ⟨outer 1, outer 2, outer 3⟩ ∧ a (f.digest + 1) = Ef.ofBase (outer 4)
  /-- The identifier and the hash of the public values. -/
  same : ∀ i ∈ [0, 5, 6, 7, 8], c.words a i = Ef.ofBase (outer i)

/-- The rows of `shrink` and its verifier only for a proof with a policy `AGG_*`, the mode
`Checks::Powers`. They also constrain the eight cells of the compression to base elements. -/
structure ShrinkChecks (s : WhirSchedule) (a : Assignment) (f : FoldRow) (π : VerifierProof)
    (run : Run) : Prop where
  verifier : RecursiveVerifier.CheckRows .powers s π run
  leaf : ∀ i < 8, BaseCheck.powers.Holds (a (f.leaf + i))

/-- What a shrink program enforces for a proof of the machine `l` with these restarts, when its
first message starts at cell `input` and `outer` are its public words. The inner statement is
the program digest and the nine public words `words`. -/
structure VerifiesProof (l : Layout) (restarts : List Nat) (s : WhirSchedule)
    (description : Digest) (a : Assignment) (input : Nat) (outer : Nat → Fp) (program : Digest)
    (words : Nat → Fp) (π : VerifierProof) (run : Run) : Prop where
  /-- The cells of the first message have this statement, so they are in the base field. -/
  cells : (∀ i < 4, a (input + 4 + i) = Ef.ofBase (program.lane i)) ∧
    ∀ i < 9, a (input + 8 + i) = Ef.ofBase (words i)
  /-- The public words are the outer statement of it. -/
  statement : ∀ i < 9, outer i = outerStatement program words i
  /-- The proof passes all checks of the native verifier for it. -/
  accepts : Checks true l restarts s description program words π run ∧
    Accepts l restarts s description program words π
  /-- Any other inner statement with the same outer one gives a collision of the leaf hash. -/
  unique : ∀ (program' : Digest) (words' : Nat → Fp),
    (∀ i < 9, outer i = outerStatement program' words' i) →
    (program' = program ∧ ∀ i < 9, words' i = words i) ∨
    IsCollision quaternaryLeaf8
      (stepCells program fun k => words (1 + k), stepCells program' fun k => words' (1 + k))

/-! The next lemmas are for any compression `C`. The function is a variable, so that no proof
can unfold the permutation. -/

/-- The outer key is the digest of the eight cells. -/
private theorem wrapped_key {C : Compression} {F : Folding} {a : Assignment} {f : FoldRow}
    {outer : Nat → Fp} {y : Fin 8 → Ef} (fold : f.Compresses a ∧ f.Holds C F a)
    (key : a f.digest = ⟨outer 1, outer 2, outer 3⟩ ∧ a (f.digest + 1) = Ef.ofBase (outer 4))
    (cells : (fun i : Fin 8 => a (f.leaf + i)) = y) : ∀ i < 4, outer (1 + i) = (C y).lane i := by
  subst cells
  have ⟨⟨first, last⟩, _⟩ := fold.2 fold.1
  rw [key.1] at first
  rw [key.2] at last
  generalize C (fun i => a (f.leaf + i)) = d at first last ⊢
  intro i hi
  match i, hi with
  | 0, _ => exact congrArg Ef.c0 first
  | 1, _ => exact congrArg Ef.c1 first
  | 2, _ => exact congrArg Ef.c2 first
  | 3, _ => exact last

/-- Two inputs with the same digest are equal, or they are a collision. -/
private theorem equal_or_collide {C : Compression} {x y : Fin 8 → Ef}
    (same : ∀ i < 4, (C x).lane i = (C y).lane i) : x = y ∨ IsCollision C (x, y) := by
  by_cases equal : x = y
  · exact .inl equal
  · exact .inr ⟨equal, Digest.ext_lane same⟩

private theorem stepCells_eq {p q : Digest} {k m : Nat → Fp} (h : stepCells p k = stepCells q m) :
    p = q ∧ ∀ i < 4, k i = m i := by
  have cell (i : Nat) (hi : i < 8) : (if i < 4 then p.lane i else k (i - 4)) =
      if i < 4 then q.lane i else m (i - 4) := Ef.ofBase_inj.1 (congrFun h ⟨i, hi⟩)
  refine ⟨Digest.ext_lane fun i hi => ?_, fun i hi => ?_⟩
  · have := cell i (by omega)
    rwa [ite_eq_left hi, ite_eq_left hi] at this
  · have := cell (i + 4) (by omega)
    rwa [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel] at this

/-- The statement cells of a wrapper whose eight cells are those of a statement. -/
private theorem wrapped_words {a : Assignment} {c : VerifierCells} {f : FoldRow}
    {outer : Nat → Fp} (wrapper : ShrinkWrapper a c f outer) {program : Digest} {words : Nat → Fp}
    (passed : ∀ i < 9, ¬(1 ≤ i ∧ i < 5) → outer i = words i)
    (equal : (fun i : Fin 8 => a (f.leaf + i)) = stepCells program fun k => words (1 + k)) :
    (∀ i < 4, c.program a i = Ef.ofBase (program.lane i)) ∧
      ∀ i < 9, c.words a i = Ef.ofBase (words i) := by
  have cell (i : Nat) (hi : i < 8) : (if i < 4 then c.program a i else c.words a (i - 3)) =
      Ef.ofBase (if i < 4 then program.lane i else words (1 + (i - 4))) :=
    (wrapper.leaf i hi).symm.trans (congrFun equal ⟨i, hi⟩)
  constructor
  · intro i hi
    have := cell i (by omega)
    rwa [ite_eq_left hi, ite_eq_left hi] at this
  · intro i hi
    by_cases middle : 1 ≤ i ∧ i < 5
    · have := cell (i + 3) (by omega)
      rwa [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel,
        show 1 + (i + 3 - 4) = i by omega] at this
    · have mem : i ∈ [0, 5, 6, 7, 8] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      rw [wrapper.same i mem, passed i hi middle]

/-- A verifier of the statement in its cells is one of any statement with the same cells. -/
private theorem satisfies_congr {l : Layout} {restarts : List Nat} {s : WhirSchedule}
    {description : Digest} {a : Assignment} {c : VerifierCells}
    {program words program' words' : Nat → Ef} {π : VerifierProof} {run : Run}
    (h : RecursiveVerifier.Satisfies l restarts s description a c program words π run)
    (same : ∀ i < 4, program i = program' i) (same' : ∀ i < 9, words i = words' i) :
    RecursiveVerifier.Satisfies l restarts s description a c program' words' π run := by
  refine ⟨rows_congr h.rows same same', ?_⟩
  rw [RecursiveVerifier.steps, script_blocks (strict' := false) (π' := π) (run' := run)
    (head' := headCells description program words)
    (x' := RecursiveVerifier.auxValue π.aux run.eta)
    (y' := RecursiveVerifier.horner run.eta MAIN_OPENINGS π.main)]
  exact h.sponge

section
variable {l : Layout} {restarts : List Nat} {s : WhirSchedule} {description : Digest}
  {a : Assignment} {c : VerifierCells} {f : FoldRow} {π : VerifierProof} {run : Run}
  {outer : Nat → Fp}

/-- **Legacy programs only**: `shrink` for a proof without a policy `AGG_*`, such as the fixed
core. That the assignment satisfies these rows is a hypothesis here. It is not derived from an
accepted trace of a shrink program. The identifier and the hash of the outer statement are
those of the inner one. For every inner statement `(program, words)` with this outer
statement, either the proof passes `Checks false` for it, or the eight cells of the wrapper and
those of the statement are a collision of the leaf hash. Such a program does not constrain the
inner program and key to base elements, so this does not say that such a statement exists. -/
theorem legacy_shrink_wrapper_sound
    (inner : RecursiveVerifier.Satisfies l restarts s description a c (c.program a) (c.words a)
      π run)
    (wrapper : ShrinkWrapper a c f outer) :
    (∀ i ∈ [0, 5, 6, 7, 8], c.words a i = Ef.ofBase (outer i)) ∧
    ∀ (program : Digest) (words : Nat → Fp), (∀ i < 9, outer i = outerStatement program words i) →
      (Checks false l restarts s description program words π run ∧
        (Regular s π run → Accepts l restarts s description program words π)) ∨
      IsCollision quaternaryLeaf8
        (fun i => a (f.leaf + i), stepCells program fun k => words (1 + k)) := by
  refine ⟨wrapper.same, fun program words same => ?_⟩
  refine (equal_or_collide fun i hi => ?_).imp_left fun equal => ?_
  · rw [← wrapped_key wrapper.fold wrapper.key rfl i hi, same _ (by omega), outerStatement,
      ite_eq_left (by omega), Nat.add_sub_cancel_left, registryStep]
  · have ⟨program', words'⟩ := wrapped_words wrapper (fun i hi middle => by
      rw [same i hi, outerStatement, ite_eq_right middle]) equal
    exact legacy_recursive_verifier_sound (satisfies_congr inner program' words')

/-- `shrink` for a proof with a policy `AGG_*`, for a machine with any restarts: the generic
one, which has none, and those of `Aggregate::KEY` and `Aggregate4::KEY` (`aggregate_keys_fit`).
The cells of the inner statement are a program digest and nine words of the base field. The
outer statement is that of `outer_statement` for them, and the proof passes all checks of the
native verifier for them.

Another inner statement can have the same outer one. Its eight cells and those of this one are
then a collision of the leaf hash. That nobody finds such a collision is assumed.

That the assignment satisfies these rows is a hypothesis here, because this is about any machine.
`Rvm.ProductionShrink` derives it from an accepted trace for the shrink programs of both keys. -/
theorem shrink_wrapper_sound
    (inner : RecursiveVerifier.Satisfies l restarts s description a c (c.program a) (c.words a)
      π run)
    (wrapper : ShrinkWrapper a c f outer) (checks : ShrinkChecks s a f π run) :
    ∃ (program : Digest) (words : Nat → Fp),
      ((∀ i < 4, c.program a i = Ef.ofBase (program.lane i)) ∧
        ∀ i < 9, c.words a i = Ef.ofBase (words i)) ∧
      (∀ i < 9, outer i = outerStatement program words i) ∧
      (Checks true l restarts s description program words π run ∧
        Accepts l restarts s description program words π) ∧
      ∀ (program' : Digest) (words' : Nat → Fp),
        (∀ i < 9, outer i = outerStatement program' words' i) →
        (program' = program ∧ ∀ i < 9, words' i = words i) ∨
        IsCollision quaternaryLeaf8
          (stepCells program fun k => words (1 + k), stepCells program' fun k => words' (1 + k)) := by
  let program : Digest := .ofLanes fun i => (c.program a i).c0
  let words := fun i => (c.words a i).c0
  have base (i : Nat) (hi : i < 8) :
      (if i < 4 then c.program a i else c.words a (i - 3)).isBase := by
    rw [← wrapper.leaf i hi]
    exact BaseCheck.powers.holds_iff.1 (checks.leaf i hi)
  have digest : ∀ i < 4, c.program a i = Ef.ofBase (program.lane i) := fun i hi => by
    have := base i (by omega)
    rw [ite_eq_left hi] at this
    exact (Ef.isBase_iff.1 this).trans (congrArg Ef.ofBase
      (Digest.lane_ofLanes (fun i => (c.program a i).c0) hi).symm)
  have passed : ∀ i < 9, ¬(1 ≤ i ∧ i < 5) → c.words a i = Ef.ofBase (outer i) :=
    fun i hi middle => wrapper.same i (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega)
  have public_ : ∀ i < 9, c.words a i = Ef.ofBase (words i) := fun i hi => by
    refine Ef.isBase_iff.1 ?_
    by_cases middle : 1 ≤ i ∧ i < 5
    · have := base (i + 3) (by omega)
      rwa [ite_eq_right (by omega), Nat.add_sub_cancel] at this
    · rw [passed i hi middle]
      exact Ef.ofBase_isBase _
  have cells : (fun i : Fin 8 => a (f.leaf + i)) = stepCells program fun k => words (1 + k) :=
    funext fun i => by
      have top := i.isLt
      show a (f.leaf + i.val) =
        Ef.ofBase (if i.val < 4 then program.lane i.val else words (1 + (i.val - 4)))
      rw [wrapper.leaf i.val top]
      by_cases low : i.val < 4
      · rw [ite_eq_left low, ite_eq_left low, digest i low]
      · rw [ite_eq_right low, ite_eq_right low, public_ _ (by omega),
          show i.val - 3 = 1 + (i.val - 4) by omega]
  have key := wrapped_key wrapper.fold wrapper.key cells
  have rest : ∀ i < 9, ¬(1 ≤ i ∧ i < 5) → outer i = words i := fun i hi middle =>
    (congrArg Ef.c0 (passed i hi middle)).symm
  refine ⟨program, words, ⟨digest, public_⟩, fun i hi => ?_,
    recursive_verifier_sound (satisfies_congr inner digest public_) checks.verifier,
    fun program' words' same => ?_⟩
  · unfold outerStatement
    split
    · rename_i middle
      rw [registryStep, ← key (i - 1) (by omega), show 1 + (i - 1) = i by omega]
    · rename_i middle
      exact rest i hi middle
  · refine (equal_or_collide fun i hi => ?_).imp_left fun equal => ?_
    · rw [← key i hi, same _ (by omega), outerStatement, ite_eq_left (by omega),
        Nat.add_sub_cancel_left, registryStep]
    · have ⟨digests, keys⟩ := stepCells_eq equal
      refine ⟨digests.symm, fun i hi => ?_⟩
      by_cases middle : 1 ≤ i ∧ i < 5
      · have : words (1 + (i - 1)) = words' (1 + (i - 1)) := keys (i - 1) (by omega)
        rw [show 1 + (i - 1) = i by omega] at this
        exact this.symm
      · rw [← rest i hi middle, same i hi, outerStatement, ite_eq_right middle]

end

end Rvm
