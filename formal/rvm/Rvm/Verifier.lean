import Rvm.Frobenius
import Rvm.Schedule
import Rvm.Transcript

/-! The verifier of a machine proof, native and recursive.

`Verifier.Accepts` restates `verify` of `core/rvm/src/proof.rs` with the direct opening of
`core/whir`: a transcript, a zerocheck, one functional for all openings, and the rounds of
WHIR with their work, queries, Merkle paths and folds. `RecursiveVerifier.Satisfies` restates
`verify` and `whir` of `core/rvm/src/recursion.rs` as rows of the outer machine, each with
the meaning that `Rvm.Trace` proves for it.

The two compute the same values with different formulas (the `_matches_native` theorems).
`recursive_verifier_sound` says that the rows imply all native checks for the same statement.
It is about the programs with the rows of `RecursiveVerifier.CheckRows`: those that verify a
proof of an aggregate, of its children or of a bridge to them. In Rust these are all proofs
with a policy `AGG_*`.

The programs for other proofs do not have these rows, and the key of the fixed core is one of
them. `legacy_recursive_verifier_sound` is what holds there. Two checks are missing, which
`Verifier.Regular` states. Such a program takes the first point out of the domain, where the
native verifier draws again until `outside` holds. And it does not constrain all cells to base
elements that the native one decodes as such. `Checks false` is the rest.

`Verifier.Accepts` is a model with expanded paths: every query has its own leaf and its own
whole path. Rust removes duplicate indices (`Queries::sample`) and hashes one shared tree
(`quaternary::Tree::authenticate`), in which each node has one digest. The model also evaluates
the constraint without skips, and Rust leaves out blocks with a zero guard (`Native::absent`).
The native Rust verifier accepts a proof with `Accepts` if no two of its openings yield a
collision of the Merkle leaf or node hash, and if the selectors at its point have `SkipExact`.
`Verifier.Checks.openings_consistent` is the part of this about the openings: without such a
collision all of them agree wherever their paths meet. `Rvm.AirSkip` has the part about the skips.

The machine is a layout with any list of restarts. The generic machine has none, and those of
the aggregates have one and three.

The rows also refuse some proofs that the native verifier accepts. A digit row takes no lane
`-1` as work, and a first point out of the domain that the native verifier would draw again
has no witness. So the theorems about whole verifiers are implications. That a program has
these rows is not a subject of this module. -/
namespace Rvm

open Lean.Grind (Semiring)
open Poseidon2 (State permute)

/-! ## The sponge and its tape -/

/-- `StageATranscript`: the lanes after the last permutation, and how many of the four
challenges in its rate are drawn. -/
structure Sponge where
  state : State
  drawn : Nat

namespace Sponge

/-- `StageATranscript::new`. No challenge can be drawn before the first permutation. -/
def new (capacity : Nat → Ef) : Sponge :=
  ⟨fun i => if i.val < 12 then 0 else capacity (i - 12), 4⟩

/-- One permutation. Four cells overwrite the rate. -/
def block (t : Sponge) (cells : Nat → Ef) : Sponge :=
  ⟨permute fun i => if i.val < 12 then Ef.ofBase ((cells (i / 3)).limb (i % 3)) else t.state i, 0⟩

/-- `b` blocks of cells. -/
def blocks (t : Sponge) (m : Nat → Ef) : Nat → Sponge
  | 0 => t
  | b + 1 => (t.blocks m b).block fun i => m (4 * b + i)

/-- `absorb_fields`: a message of `n` cells starts a new block and ends with zeros. The
protocol has no empty message. -/
def absorb (t : Sponge) (n : Nat) (m : Nat → Ef) : Sponge :=
  t.blocks (fun i => if i < n then m i else 0) ((n + 3) / 4)

/-- `StageATranscript::draw`. After four challenges it absorbs a block of zeros. -/
def draw (t : Sponge) : Ef × Sponge :=
  let t := if t.drawn < 4 then t else t.block fun _ => 0
  (challenge t.state t.drawn, ⟨t.state, t.drawn + 1⟩)

/-- The sponge after `n` more draws. -/
def skip (t : Sponge) : Nat → Sponge
  | 0 => t
  | n + 1 => (t.skip n).draw.2

/-- `Poseidon2::session` of `StageATranscript::state`: a new sponge that starts from the
capacity of this one. -/
def session (t : Sponge) : Sponge := new fun i => Poseidon2.get t.state (12 + i)

end Sponge

/-- One step of a transcript. -/
inductive Step where
  /-- A message of `n` cells. -/
  | absorb (n : Nat) (m : Nat → Ef)
  /-- A message of `n` cells that starts a new session. -/
  | session (n : Nat) (m : Nat → Ef)
  /-- The next challenge that satisfies `ok`, which is `x`. -/
  | draw (ok : Ef → Prop) (x : Ef)

/-- The sponge absorbs these messages and gives these challenges.
`challenge_field_with_filter` draws again as long as a challenge is not `ok`. Rust gives up
after `2^32` draws, which this definition does not model. -/
def Sponge.Runs : Sponge → List Step → Prop
  | _, [] => True
  | t, .absorb n m :: rest => (t.absorb n m).Runs rest
  | t, .session n m :: rest => (t.session.absorb n m).Runs rest
  | t, .draw ok x :: rest => ∃ n, (∀ i < n, ¬ok (t.skip i).draw.1) ∧ ok (t.skip n).draw.1 ∧
      (t.skip n).draw.1 = x ∧ (t.skip (n + 1)).Runs rest

/-- The cells of the two tapes from the first block of a transcript on. Block `b` of the
output has the challenges after block `b` of the input. -/
structure Tape where
  input : Nat → Ef
  output : Nat → Ef

namespace Tape

/-- `Circuit::absorb` and `Circuit::draw` of `core/rvm/src/circuit.rs`, with `b` blocks on the
tape and `k` challenges drawn from the last one. A message fills whole blocks, and the
circuit constrains the padding to be zero. A draw takes the next challenge, whatever it is,
and appends a block of zeros after four of them. The circuit has no sessions. -/
def Holds (T : Tape) : Nat → Nat → List Step → Prop
  | _, _, [] => True
  | b, _, .absorb n m :: rest | b, _, .session n m :: rest =>
    (∀ i < 4 * ((n + 3) / 4), T.input (4 * b + i) = if i < n then m i else 0) ∧
      T.Holds (b + (n + 3) / 4) 0 rest
  | b, k, .draw _ x :: rest =>
    if k < 4 then T.output (4 * (b - 1) + k) = x ∧ T.Holds b (k + 1) rest
    else (∀ i < 4, T.input (4 * b + i) = 0) ∧ T.output (4 * b) = x ∧ T.Holds (b + 1) 1 rest

/-- The blocks on the tape after these steps. -/
def blocksAfter : Nat → Nat → List Step → Nat
  | b, _, [] => b
  | b, _, .absorb n _ :: rest | b, _, .session n _ :: rest => blocksAfter (b + (n + 3) / 4) 0 rest
  | b, k, .draw _ _ :: rest => if k < 4 then blocksAfter b (k + 1) rest else blocksAfter (b + 1) 1 rest

/-- The first `n` output blocks are those of the overwrite sponge over the input, from the
capacity of an empty transcript. -/
def Filled (T : Tape) (n : Nat) : Prop := ∀ b < n, ∀ j < 4,
  T.output (4 * b + j) = challenge (permute (transcriptInput T.input [] b)) j

end Tape

/-- The filter of a draw accepts its challenge. -/
def Step.Allowed : Step → Prop
  | .draw ok x => ok x
  | _ => True

/-- Messages have at least one cell. -/
def Step.Nonempty : Step → Prop
  | .absorb n _ | .session n _ => 0 < n
  | _ => True

private theorem transcriptInput_low (input : Nat → Ef) (b : Nat) {i : Fin 16} (h : i.val < 12) :
    transcriptInput input [] b i = Ef.ofBase ((input (4 * b + i / 3)).limb (i % 3)) := by
  cases b with
  | zero =>
    unfold transcriptInput
    rw [ite_eq_left h, Nat.mul_zero, Nat.zero_add]
  | succ b =>
    unfold transcriptInput
    rw [ite_eq_left h]

private theorem transcriptInput_high (input : Nat → Ef) (b : Nat) {i : Fin 16} (h : ¬i.val < 12) :
    transcriptInput input [] (b + 1) i = permute (transcriptInput input [] b) i := by
  conv => lhs; unfold transcriptInput
  rw [ite_eq_right h, ite_eq_right fun c => List.not_mem_nil (List.contains_iff_mem.1 c)]

/-- The capacity of the sponge is that of the permutation that absorbs block `b`. -/
private def Ready (input : Nat → Ef) (b : Nat) (t : Sponge) : Prop :=
  ∀ i : Fin 16, ¬i.val < 12 → t.state i = transcriptInput input [] b i

private theorem Ready.block {input : Nat → Ef} {b : Nat} {t : Sponge} (h : Ready input b t)
    {cells : Nat → Ef} (same : ∀ i < 4, input (4 * b + i) = cells i) :
    (t.block cells).state = permute (transcriptInput input [] b) ∧
      Ready input (b + 1) (t.block cells) := by
  have state : (t.block cells).state = permute (transcriptInput input [] b) := by
    refine congrArg permute (funext fun i => ?_)
    by_cases low : i.val < 12
    · rw [ite_eq_left low, transcriptInput_low _ _ low, same _ (by omega)]
    · rw [ite_eq_right low, h i low]
  exact ⟨state, fun i hi => by rw [state, transcriptInput_high _ _ hi]⟩

private theorem Ready.blocks {input : Nat → Ef} {b : Nat} {t : Sponge} (h : Ready input b t)
    {m : Nat → Ef} : ∀ {n : Nat}, (∀ i < 4 * n, input (4 * b + i) = m i) →
      Ready input (b + n) (t.blocks m n) ∧
        (0 < n → (t.blocks m n).drawn = 0 ∧
          (t.blocks m n).state = permute (transcriptInput input [] (b + n - 1)))
  | 0, _ => ⟨h, fun pos => absurd pos (Nat.lt_irrefl 0)⟩
  | n + 1, same => by
    have next := (h.blocks (n := n) fun i hi => same i (by omega)).1.block
      (cells := fun i => m (4 * n + i)) fun i hi => by
        rw [← same _ (by omega)]
        exact congrArg input (by omega)
    exact ⟨next.2, fun _ => ⟨rfl, next.1⟩⟩

private theorem Ready.session {input : Nat → Ef} {b : Nat} {t : Sponge} (h : Ready input b t) :
    Ready input b t.session := fun i hi => by
  refine (ite_eq_right hi).trans (Eq.trans ?_ (h i hi))
  show Poseidon2.get t.state (12 + (i.val - 12)) = _
  rw [show 12 + (i.val - 12) = i.val by omega, Poseidon2.get_val]

/-- The state of the sponge that has absorbed `b` blocks, with `k` challenges drawn. -/
private structure At (T : Tape) (b k : Nat) (t : Sponge) : Prop where
  ready : Ready T.input b t
  drawn : t.drawn = k
  low : k < 4 → 0 < b ∧ t.state = permute (transcriptInput T.input [] (b - 1))

private theorem blocksAfter_le : ∀ (steps : List Step) (b k : Nat), b ≤ Tape.blocksAfter b k steps
  | [], _, _ => Nat.le_refl _
  | .absorb _ _ :: rest, _, _ | .session _ _ :: rest, _, _ =>
    Nat.le_trans (Nat.le_add_right _ _) (blocksAfter_le rest _ _)
  | .draw _ _ :: rest, b, k => by
    unfold Tape.blocksAfter
    split
    · exact blocksAfter_le rest _ _
    · exact Nat.le_trans (Nat.le_succ _) (blocksAfter_le rest _ _)

private theorem Ready.absorb {T : Tape} {b n : Nat} {t : Sponge} (h : Ready T.input b t)
    {m : Nat → Ef} (pos : 0 < n)
    (same : ∀ i < 4 * ((n + 3) / 4), T.input (4 * b + i) = if i < n then m i else 0) :
    At T (b + (n + 3) / 4) 0 (t.absorb n m) :=
  have ⟨ready, state⟩ := h.blocks same
  have ⟨drawn, state⟩ := state (by omega)
  ⟨ready, drawn, fun _ => ⟨by omega, state⟩⟩

private theorem Sponge.draw_low {t : Sponge} (h : t.drawn < 4) :
    t.draw = (challenge t.state t.drawn, ⟨t.state, t.drawn + 1⟩) := by
  unfold Sponge.draw
  rw [ite_eq_left h]

private theorem Sponge.draw_high {t : Sponge} (h : ¬t.drawn < 4) :
    t.draw = (challenge (t.block fun _ => 0).state 0, ⟨(t.block fun _ => 0).state, 1⟩) := by
  unfold Sponge.draw
  rw [ite_eq_right h]
  rfl

private theorem holds_runs {T : Tape} {n : Nat} (filled : T.Filled n) :
    ∀ {steps : List Step} {b k : Nat} {t : Sponge}, At T b k t → T.Holds b k steps →
      Tape.blocksAfter b k steps ≤ n → (∀ x ∈ steps, x.Allowed ∧ x.Nonempty) → t.Runs steps
  | [], _, _, _, _, _, _, _ => trivial
  | .absorb _ _ :: rest, _, _, _, now, holds, le, ok =>
    holds_runs (steps := rest) filled (now.ready.absorb (ok _ (.head _)).2 holds.1) holds.2 le
      fun x hx => ok x (.tail _ hx)
  | .session _ _ :: rest, _, _, _, now, holds, le, ok =>
    holds_runs (steps := rest) filled (now.ready.session.absorb (ok _ (.head _)).2 holds.1)
      holds.2 le fun x hx => ok x (.tail _ hx)
  | .draw good x :: rest, b, k, t, now, holds, le, ok => by
    unfold Tape.Holds at holds
    unfold Tape.blocksAfter at le
    have good : good x := (ok _ (.head _)).1
    have ok : ∀ x ∈ rest, x.Allowed ∧ x.Nonempty := fun x hx => ok x (.tail _ hx)
    -- The first challenge is accepted, so no draw is repeated.
    suffices t.draw.1 = x ∧ t.draw.2.Runs rest from
      ⟨0, fun _ h => absurd h (Nat.not_lt_zero _), this.1.symm ▸ good, this⟩
    by_cases more : k < 4
    · rw [ite_eq_left more] at holds le
      have ⟨pos, state⟩ := now.low more
      have := blocksAfter_le rest b (k + 1)
      rw [Sponge.draw_low (now.drawn ▸ more), now.drawn, state,
        ← filled (b - 1) (by omega) k more]
      exact ⟨holds.1, holds_runs filled ⟨fun i hi => state ▸ now.ready i hi, rfl,
        fun _ => ⟨pos, rfl⟩⟩ holds.2 le ok⟩
    · rw [ite_eq_right more] at holds le
      have := blocksAfter_le rest (b + 1) 1
      have ⟨state, ready⟩ := now.ready.block (cells := fun _ => 0) holds.1
      rw [Sponge.draw_high (now.drawn ▸ more), state, ← filled b (by omega) 0 (by decide)]
      exact ⟨holds.2.1, holds_runs filled ⟨fun i hi => state ▸ ready i hi, rfl,
        fun _ => ⟨Nat.succ_pos b, by rw [Nat.succ_sub_one]⟩⟩ holds.2.2 le ok⟩

/-- A tape that holds a transcript gives a run of the sponge with the same messages and
challenges, if the filters accept the challenges. So no draw is repeated. -/
theorem tape_runs_sponge {T : Tape} {steps : List Step} (holds : T.Holds 0 4 steps)
    (filled : T.Filled (Tape.blocksAfter 0 4 steps))
    (ok : ∀ x ∈ steps, x.Allowed ∧ x.Nonempty) : (Sponge.new emptyCapacity).Runs steps := by
  refine holds_runs filled ⟨fun i hi => ?_, rfl, fun h => absurd h (Nat.lt_irrefl 4)⟩ holds
    (Nat.le_refl _) ok
  unfold transcriptInput
  exact (ite_eq_right hi).trans (ite_eq_right hi).symm

/-! ## Arithmetic of the native verifier

These are the formulas of `core/rvm/src/proof.rs` and `core/whir/src`. The Rust function
`horner` is `batch`. -/

/-- `prod_(i < n) f i`. -/
def prodTo (f : Nat → Ef) : Nat → Ef
  | 0 => 1
  | n + 1 => prodTo f n * f n

namespace Verifier

/-- `MAIN_OPENINGS`: the columns of `main` in a row and the leading ones in the next row. -/
def MAIN_OPENINGS : Nat := 84
/-- `AUX_OPENINGS`: the running sum, twelve pairs, and the running sum in the next row. -/
def AUX_OPENINGS : Nat := 42
/-- `DEGREE`, the coefficients of a zerocheck message. -/
def DEGREE : Nat := 8
/-- `COL_LOG`: a table has 64 columns. -/
def COL_LOG : Nat := 6

/-- The claim before zerocheck round `n`. A message has the coefficients from one on of the
round polynomial. -/
def zerocheck (rho point : Nat → Ef) (m : Nat → Nat → Ef) : Nat → Ef
  | 0 => 0
  | j + 1 => zerocheck rho point m j - rho j * sumTo (m j) DEGREE +
      point j * batch (point j) DEGREE (m j)

/-- `aux_value` of `3 + 36 + 3 = 42` openings: the three columns of the running sum, three for
each of the twelve pairs, and the running sum in the next row. The columns between the running
sum and the pairs are zero, so the pairs start at the power 20. -/
def auxValue (aux : Nat → Ef) (eta : Ef) : Ef :=
  batch eta 3 aux + eta ^ 20 * batch eta 36 (fun i => aux (3 + i)) +
    eta ^ 64 * batch eta 3 fun i => aux (39 + i)

/-- The state of the loop in `kernels`. -/
structure Kernels where
  equal : Ef
  /-- The extension of `y + 1 = x`, without wrap-around. -/
  shifted : Ef
  carry : Ef

/-- `kernels`, after `n` coordinates. -/
def kernels (point coins : Nat → Ef) : Nat → Kernels
  | 0 => ⟨1, 0, 1⟩
  | b + 1 =>
    let k := kernels point coins b
    let y := point b
    let x := coins b
    let same := (1 - y) * (1 - x) + y * x
    ⟨k.equal * same, k.shifted * same + k.carry * (1 - y) * x, k.carry * (y * (1 - x))⟩

/-- `functional`: the coins are those of the rows and then those of the columns. The weights
of the columns, `rowAtPoint`, are products of `c` and `1 - c`. -/
def functional (rowLog : Nat) (point : Nat → Ef) (eta : Ef) (coins : Nat → Ef) : Ef :=
  let columns := fun i => rowAtPoint (fun b => coins (rowLog + b)) i COL_LOG
  let k := kernels point coins rowLog
  k.equal * batch eta 64 columns + k.shifted * eta ^ 64 * batch eta 20 columns

/-- `sumcheck`: a message has `h 0` and `h 2`, and `h 1` follows from the claim. The result is
`h r`. -/
def sumcheck (claim : Ef) (m : Nat → Ef) (r : Ef) : Ef :=
  let h₁ := claim - m 0
  m 0 + r * (h₁ - m 0) + r * (r - 1) * (m 0 + m 1 - (h₁ + h₁)) * Ef.ofBase Digits.HALF

/-- One step of the loop in `Coset::read_fold`, which folds the values `j` and `j + half`. -/
def foldStep (v : Nat → Ef) (half stride : Nat) (r inverse : Ef) (j : Nat) : Ef :=
  (1 - r) * (v j + v (j + half)) +
    r * inverse * Chips.twiddle (j * stride) * (v j - v (j + half))

/-- `Coset::read_fold` of sixteen values, with the inverse of the point. -/
def readFold (v : Nat → Ef) (inverse : Ef) (coins : Nat → Ef) : Ef :=
  let v := foldStep v 8 1 (coins 0) inverse
  let v := foldStep v 4 2 (coins 1) (inverse ^ 2)
  let v := foldStep v 2 4 (coins 2) (inverse ^ 4)
  let v := foldStep v 1 8 (coins 3) (inverse ^ 8)
  v 0 * Chips.SIXTEENTH

end Verifier

/-! ## Arithmetic of the recursive verifier

These are the formulas of `core/rvm/src/recursion.rs`. A gate or a dot determines its output
cell, so its cells are not named here, and `fma`, `dot`, `linear` and `sum` are written as
their values. -/

namespace RecursiveVerifier

/-- `horner`, from the last coefficient down. -/
def horner (x : Ef) : Nat → (Nat → Ef) → Ef
  | 0, _ => 0
  | 1, c => c 0
  | n + 2, c => horner x (n + 1) (fun i => c (i + 1)) * x + c 0

/-- The claim before zerocheck round `n`. -/
def zerocheck (rho point : Nat → Ef) (m : Nat → Nat → Ef) : Nat → Ef
  | 0 => 0
  | j + 1 => (0 - rho j) * sumTo (m j) Verifier.DEGREE +
      point j * horner (point j) Verifier.DEGREE (m j) + zerocheck rho point m j

/-- `aux_value`. -/
def auxValue (aux : Nat → Ef) (eta : Ef) : Ef :=
  pow2 eta 2 * pow2 eta 4 * horner eta 36 (fun i => aux (3 + i)) +
    pow2 eta 6 * horner eta 3 (fun i => aux (39 + i)) + horner eta 3 aux

/-- `eq_table`: entry `i` after `n` coordinates. -/
def eqTable (point : Nat → Ef) : Nat → Nat → Ef
  | 0, _ => 1
  | n + 1, i =>
    if i < 2 ^ n then eqTable point n i - eqTable point n i * point n
    else eqTable point n (i - 2 ^ n) * point n

/-- `multilinear`: two tables of about half of the coordinates each. -/
def multilinear (n : Nat) (table point : Nat → Ef) : Ef :=
  let low := n / 2
  sumTo (fun i => eqTable (fun b => point (low + b)) (n - low) i *
    sumTo (fun j => eqTable point low j * table (i * 2 ^ low + j)) (2 ^ low)) (2 ^ (n - low))

/-- The kernels in `functional`, after `n` coordinates. -/
def kernels (point coins : Nat → Ef) : Nat → Verifier.Kernels
  | 0 => ⟨1, 0, 1⟩
  | b + 1 =>
    let k := kernels point coins b
    let both := point b * coins b
    let onlyY := point b - both
    let onlyX := coins b - both
    let same := -1 * point b + -1 * onlyX + 1 * both + 1
    ⟨k.equal * same, k.shifted * same + k.carry * onlyX, k.carry * onlyY⟩

/-- `functional`, with a product for the sum over all columns and another for the leading
twenty. -/
def functional (rowLog : Nat) (point eta coins : Nat → Ef) : Ef :=
  let k := kernels point coins rowLog
  let cols := fun b => coins (rowLog + b)
  let less := fun b => 1 - cols b
  let factor := fun b => cols b * eta b + less b
  let four := factor 0 * factor 1
  let sixteen := four * factor 2 * factor 3
  let all := sixteen * factor 4 * factor 5
  let first := less 4 * sixteen
  let second := less 2 * less 3 * four
  let leading := (second * (cols 4 * eta 4) + first) * less 5 * eta 6
  k.equal * all + k.shifted * leading

/-- The closure `fold` in `whir`. -/
def sumcheck (claim : Ef) (m : Nat → Ef) (r : Ef) : Ef :=
  let half := fun x : Nat => Ef.ofBase (Fp.ofNat x * Digits.HALF)
  let second := half 3 * m 0 + half 1 * m 1 + -1 * claim
  let slope := 2 * claim + -half 7 * m 0 + -half 1 * m 1
  r * (r * second + slope) + m 0

/-- `power` in `whir`: `gamma^(j + 1)`. -/
def power (gamma : Ef) : Nat → Ef
  | 0 => gamma
  | j + 1 => power gamma j * gamma

end RecursiveVerifier

/-! ## Both compute the same values -/

section
open RecursiveVerifier

theorem horner_matches_native (x : Ef) : ∀ (n : Nat) (c : Nat → Ef),
    RecursiveVerifier.horner x n c = batch x n c
  | 0, _ => rfl
  | 1, c => by
    show c 0 = c 0 + x * 0
    grobner
  | n + 2, c => by
    rw [RecursiveVerifier.horner, horner_matches_native x (n + 1)]
    show _ = c 0 + x * batch x (n + 1) fun i => c (i + 1)
    grobner

/-- The recursive `aux_value`: `eta^4 eta^16` is the place of the first pair, and `eta^64` that
of the next row. -/
theorem aux_value_matches_native (aux : Nat → Ef) (eta : Ef) :
    auxValue aux eta = Verifier.auxValue aux eta := by
  simp only [auxValue, Verifier.auxValue, horner_matches_native, pow2_eq, ← Semiring.pow_add]
  show eta ^ 20 * _ + eta ^ 64 * _ + _ = _
  grobner

/-- The recursive zerocheck. -/
theorem zerocheck_matches_native (rho point : Nat → Ef) (m : Nat → Nat → Ef) :
    ∀ n, zerocheck rho point m n = Verifier.zerocheck rho point m n
  | 0 => rfl
  | n + 1 => by
    rw [zerocheck, Verifier.zerocheck, zerocheck_matches_native rho point m n,
      horner_matches_native]
    grobner

private theorem rowAtPoint_step (r : Nat → Ef) (row : Nat) :
    ∀ n, rowAtPoint r row (n + 1) = rowAtPoint r row n * factor r row n
  | 0 => by
    show factor r row 0 = 1 * factor r row 0
    grobner
  | _ + 1 => rfl

private theorem rowAtPoint_low (r : Nat → Ef) {n row k : Nat} (hk : k ≤ n) :
    rowAtPoint r (row + 2 ^ n) k = rowAtPoint r row k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rowAtPoint_step, rowAtPoint_step, ih (by omega), factor, factor]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt (show k < n by omega)
    rw [show row + 2 ^ (k + d + 1) = row + 2 ^ k * (2 * 2 ^ d) by
      rw [Nat.pow_succ, Nat.pow_add]; ac_rfl, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
      Nat.add_mul_mod_self_left]

private theorem eqTable_eq (point : Nat → Ef) : ∀ (n : Nat) {i : Nat}, i < 2 ^ n →
    eqTable point n i = rowAtPoint point i n
  | 0, _, _ => rfl
  | n + 1, i, hi => by
    rw [eqTable, rowAtPoint_step, factor]
    rw [Nat.pow_succ] at hi
    split
    · rename_i low
      rw [eqTable_eq point n low, Nat.div_eq_of_lt low, ite_eq_right (by decide)]
      grobner
    · rename_i high
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt high)
      rw [Nat.add_sub_cancel_left, Nat.add_comm, eqTable_eq point n (by omega),
        rowAtPoint_low _ (Nat.le_refl n), Nat.add_div_right _ (Nat.two_pow_pos n),
        Nat.div_eq_of_lt (by omega), ite_eq_left (by decide)]

private theorem mle_split (point table : Nat → Ef) (a : Nat) : ∀ b,
    mle point (a + b) table = mle (fun k => point (a + k)) b fun i =>
      mle point a fun j => table (i * 2 ^ a + j)
  | 0 => by
    show mle point a table = mle point a _
    simp only [Nat.zero_mul, Nat.zero_add]
  | b + 1 => by
    rw [← Nat.add_assoc, mle, mle, mle_split point table a b,
      mle_split point (fun x => table (x + 2 ^ (a + b))) a b]
    simp only [show ∀ i j, i * 2 ^ a + j + 2 ^ (a + b) = (i + 2 ^ b) * 2 ^ a + j from fun i j => by
      rw [Nat.add_mul, Nat.pow_add, Nat.mul_comm (2 ^ a)]; omega]

/-- `multilinear` is the multilinear extension of the table. -/
theorem multilinear_matches_native (n : Nat) (table point : Nat → Ef) :
    multilinear n table point = mle point n table := by
  conv => rhs; rw [show n = n / 2 + (n - n / 2) by omega]
  rw [mle_split, mle_eq_sum, multilinear]
  refine sumTo_congr fun i hi => ?_
  rw [eqTable_eq _ _ hi, mle_eq_sum]
  exact congrArg _ (sumTo_congr fun j hj => by rw [eqTable_eq _ _ hj])

private theorem kernels_eq (point coins : Nat → Ef) :
    ∀ n, kernels point coins n = Verifier.kernels point coins n
  | 0 => rfl
  | n + 1 => by
    rw [kernels, Verifier.kernels, kernels_eq point coins n]
    congr 1 <;> grobner

/-- The weights of `2^n` columns, batched. -/
private theorem columns_eq (cols : Nat → Ef) (eta : Ef) : ∀ n,
    batch eta (2 ^ n) (fun i => rowAtPoint cols i n) =
      prodTo (fun b => cols b * eta ^ 2 ^ b + (1 - cols b)) n
  | 0 => by
    show 1 + eta * 0 = 1
    grobner
  | n + 1 => by
    rw [Nat.pow_succ, Nat.mul_two, batch_append, prodTo, ← columns_eq cols eta n]
    have low : batch eta (2 ^ n) (fun i => rowAtPoint cols i (n + 1)) =
        (1 - cols n) * batch eta (2 ^ n) fun i => rowAtPoint cols i n := by
      rw [← batch_mul]
      refine batch_congr fun i hi => ?_
      rw [rowAtPoint_step, factor, Nat.div_eq_of_lt hi, ite_eq_right (by decide)]
      grobner
    have high : batch eta (2 ^ n) (fun i => rowAtPoint cols (2 ^ n + i) (n + 1)) =
        cols n * batch eta (2 ^ n) fun i => rowAtPoint cols i n := by
      rw [← batch_mul]
      refine batch_congr fun i hi => ?_
      rw [rowAtPoint_step, Nat.add_comm, rowAtPoint_low _ (Nat.le_refl n), factor,
        Nat.add_div_right _ (Nat.two_pow_pos n), Nat.div_eq_of_lt hi, ite_eq_left (by decide)]
      grobner
    rw [low, high]
    grobner

/-- `eq_table`, `multilinear` and `functional` of the recursive verifier, with `eta` given by
its squares, compute what the native verifier computes. -/
theorem eq_table_and_functional_matches_native :
    (∀ (point : Nat → Ef) (n i : Nat), i < 2 ^ n → eqTable point n i = rowAtPoint point i n) ∧
    (∀ (n : Nat) (table point : Nat → Ef), multilinear n table point = mle point n table) ∧
    ∀ (rowLog : Nat) (point : Nat → Ef) (eta : Ef) (coins : Nat → Ef),
      functional rowLog point (pow2 eta) coins =
        Verifier.functional rowLog point eta coins := by
  refine ⟨fun point n _ => eqTable_eq point n, multilinear_matches_native,
    fun rowLog point eta coins => ?_⟩
  rw [functional, Verifier.functional, kernels_eq]
  dsimp only
  generalize Verifier.kernels point coins rowLog = k
  generalize e : (fun b => coins (rowLog + b)) = cols
  have at_ (b : Nat) : coins (rowLog + b) = cols b := congrFun e b
  simp only [at_, pow2_eq]
  have all := columns_eq cols eta 6
  have sixteen := columns_eq cols eta 4
  have four := columns_eq cols eta 2
  have low : batch eta 16 (fun i => rowAtPoint cols i 6) =
      (1 - cols 4) * (1 - cols 5) * batch eta 16 fun i => rowAtPoint cols i 4 := by
    rw [← batch_mul]
    refine batch_congr fun i hi => ?_
    rw [rowAtPoint_step, rowAtPoint_step, factor, factor, Nat.div_eq_of_lt (show i < 2 ^ 4 from hi),
      Nat.div_eq_of_lt (show i < 2 ^ 5 by omega), ite_eq_right (by decide), ite_eq_right (by decide)]
    grobner
  have high : batch eta 4 (fun i => rowAtPoint cols (16 + i) 6) =
      (1 - cols 2) * (1 - cols 3) * cols 4 * (1 - cols 5) *
        batch eta 4 fun i => rowAtPoint cols i 2 := by
    rw [← batch_mul]
    refine batch_congr fun i hi => ?_
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      show factor cols _ 0 * factor cols _ 1 * factor cols _ 2 * factor cols _ 3 *
        factor cols _ 4 * factor cols _ 5 = _ * (factor cols _ 0 * factor cols _ 1)
      simp only [factor, Nat.reduceAdd, Nat.reducePow, Nat.reduceDiv, Nat.reduceMod,
        Nat.reduceEqDiff, ite_true, ite_false]
      grobner
  have twenty := batch_append eta 4 16 fun i => rowAtPoint cols i 6
  rw [low, high] at twenty
  replace twenty : batch eta 20 (fun i => rowAtPoint cols i 6) = _ := twenty
  simp only [prodTo, Nat.reducePow, Semiring.pow_one] at all sixteen four
  rw [show Verifier.COL_LOG = 6 from rfl, all, twenty, sixteen, four]
  simp only [Nat.reducePow, Semiring.pow_one]
  generalize eta ^ 2 = e₁, eta ^ 4 = e₂, eta ^ 8 = e₃, eta ^ 16 = e₄, eta ^ 32 = e₅, eta ^ 64 = e₆
  generalize cols 0 * eta + (1 - cols 0) = f₀, cols 1 * e₁ + (1 - cols 1) = f₁,
    cols 2 * e₂ + (1 - cols 2) = f₂, cols 3 * e₃ + (1 - cols 3) = f₃
  grobner

private theorem half_double : Ef.ofBase Digits.HALF * 2 = 1 := by decide

theorem sumcheck_matches_native (claim : Ef) (m : Nat → Ef) (r : Ef) :
    sumcheck claim m r = Verifier.sumcheck claim m r := by
  have h := half_double
  simp only [sumcheck, Verifier.sumcheck, Ef.ofBase_mul]
  rw [show Ef.ofBase (Fp.ofNat 3) = 3 from rfl, show Ef.ofBase (Fp.ofNat 1) = 1 from rfl,
    show Ef.ofBase (Fp.ofNat 7) = 7 from rfl]
  generalize Ef.ofBase Digits.HALF = half at *
  grobner

private theorem fold4_eq (v : Nat → Ef) (x₀ x₁ r₀ r₁ t₀ t₁ t₂ : Ef) :
    Chips.fold4 v x₀ x₁ r₀ r₁ t₀ t₁ t₂ =
      (1 - r₁) * ((1 - r₀) * (v 0 + v 2) + r₀ * x₀ * t₀ * (v 0 - v 2) +
        ((1 - r₀) * (v 1 + v 3) + r₀ * x₀ * t₁ * (v 1 - v 3))) +
      r₁ * x₁ * t₂ * ((1 - r₀) * (v 0 + v 2) + r₀ * x₀ * t₀ * (v 0 - v 2) -
        ((1 - r₀) * (v 1 + v 3) + r₀ * x₀ * t₁ * (v 1 - v 3))) := by
  unfold Chips.fold4
  grobner

/-- The fold chip computes `Coset::read_fold`. -/
theorem read_fold_matches_chip (v : Nat → Ef) (point : Ef) (coins : Nat → Ef) :
    Chips.cosetFold v point coins = Verifier.readFold v point.inv coins := by
  have one : Chips.twiddle 0 = 1 := Semiring.pow_zero _
  simp only [Chips.cosetFold, Chips.foldLast, Chips.foldFirst, fold4_eq, Verifier.readFold,
    Verifier.foldStep, Nat.reduceMul, Nat.reduceAdd, Nat.reducePow, Nat.zero_add, one,
    Semiring.pow_one, Nat.mul_one, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.one_mul]

private theorem power_eq (gamma : Ef) : ∀ j, power gamma j = gamma ^ (j + 1)
  | 0 => (Semiring.pow_one gamma).symm
  | j + 1 => by rw [power, power_eq gamma j, ← Semiring.pow_succ]

end

/-! ## The native verifier -/

/-- `Fp::two_adic_root_of_unity`: a generator of the subgroup of order `2^log`. -/
def subgroup (log : Nat) : Fp := 7 ^ ((P - 1) / 2 ^ log)

/-- An opened leaf of a tree and its path to the root. -/
structure Opening (α : Type) where
  leaf : Nat → α
  path : List Level
deriving Inhabited

/-- A proof of `core/rvm/src/proof.rs`, decoded. A sequence is a function, and only the
entries that the schedule asks for matter. A digest takes two cells of the transcript, its
first three lanes and its last lane, and `root` has both. Rust decodes the last lane, the
first values of the tables and the nonces as base elements (`VerifierProof.Canonical`).

Rust sends each opened leaf and each sibling once. Here every query has its own leaf and
its own whole path. -/
structure VerifierProof where
  mainRoot : Ef × Ef
  /-- The value in the first row and column of `main`. -/
  mainFirst : Ef
  auxRoot : Ef × Ef
  auxFirst : Ef
  /-- The message of each zerocheck round. -/
  zerocheck : Nat → Nat → Ef
  main : Nat → Ef
  aux : Nat → Ef
  /-- `h 0` and `h 2` for each variable that is folded. -/
  fold : Nat → Nat → Ef
  /-- The root that round `i > 0` opens. Round `i - 1` sends it. -/
  root : Nat → Ef × Ef
  /-- The value at the point out of the domain that round `i` draws. -/
  answer : Nat → Ef
  /-- The table of the polynomial that the last round sends. -/
  closing : Nat → Ef
  nonce : Nat → Ef
  /-- The leaves of query `j` in round zero. -/
  auxOpening : Nat → Opening Fp
  mainOpening : Nat → Opening Fp
  /-- The leaf of query `j` in round `i > 0`. -/
  opening : Nat → Nat → Opening Ef
deriving Inhabited

/-- The challenges of a run of the verifier, and the values that it folds from the opened
leaves and absorbs. -/
structure Run where
  beta : Ef
  gamma : Ef
  alpha : Ef
  rho : Nat → Ef
  /-- The random row, one coordinate for each zerocheck round. -/
  point : Nat → Ef
  eta : Ef
  /-- `alpha` of WHIR, which batches `aux` and `main`. -/
  batch : Ef
  /-- `beta` of WHIR, the weight of the opening functional. -/
  scale : Ef
  /-- One coin for each variable that is folded. -/
  coin : Nat → Ef
  /-- The point out of the domain of round `i`. -/
  ood : Nat → Ef
  work : Nat → Ef
  /-- The challenge that gives the index of query `j` in round `i`. -/
  query : Nat → Nat → Ef
  /-- The fold of the leaf of this query. -/
  value : Nat → Nat → Ef
  /-- `gamma` of WHIR, which batches the claims of round `i`. -/
  mix : Nat → Ef
deriving Inhabited

namespace Verifier
open WhirSchedule (FOLD_LOG)

/-- The two cells of a digest. -/
def digestCells (d : Ef × Ef) (i : Nat) : Ef := if i = 0 then d.1 else d.2

/-- The message of `commit`. -/
def commitCells (root : Ef × Ef) (first : Ef) (i : Nat) : Ef :=
  if i < 2 then digestCells root i else first

/-- The message of `start`: the description, the program digest and the public words. -/
def headCells (description : Digest) (program words : Nat → Ef) (i : Nat) : Ef :=
  if i < 4 then Ef.ofBase (description.lane i) else if i < 8 then program (i - 4) else words (i - 8)

/-- The points that `ood` accepts. The transcript of the recursive verifier has no such filter.
`RecursiveVerifier.Outside` has the rows that refuse other points. -/
def outside (strict : Bool) (degree domain : Nat) (x : Ef) : Prop :=
  strict = true → x ^ 2 ^ degree ≠ 1 ∧ x ^ 2 ^ domain ≠ 7 ^ 2 ^ domain

/-- A challenge without a filter. -/
def anyDraw (x : Ef) : Step := .draw (fun _ => True) x

/-- `folds`: the messages of `n` variables from `start`. -/
def foldSteps (π : VerifierProof) (run : Run) (start n : Nat) : List Step :=
  (List.range n).flatMap fun k =>
    [.absorb 2 (π.fold (start + k)), anyDraw (run.coin (start + k))]

/-- One round of `replay`. The index of a query is in the first lane of its challenge, and a
lane `-1` is drawn again. -/
def roundSteps (strict : Bool) (s : WhirSchedule) (π : VerifierProof) (run : Run) (i : Nat) :
    List Step :=
  foldSteps π run (FOLD_LOG * i) FOLD_LOG ++
  (if i + 1 < s.rounds then
    [.absorb 2 (digestCells (π.root (i + 1))),
      .draw (outside strict (s.logDegree - FOLD_LOG * (i + 1)) (s.domain (i + 1))) (run.ood i),
      .absorb 1 fun _ => π.answer i]
  else [.absorb (2 ^ s.closing) π.closing]) ++
  [.absorb 1 fun _ => π.nonce i, anyDraw (run.work i)] ++
  (List.range (s.queryCount i)).map (fun j => .draw (fun x => x.c0 ≠ -1) (run.query i j)) ++
  [.absorb (s.queryCount i) (run.value i), anyDraw (run.mix i)]

/-- All messages and challenges in their order. It is the same in `verify` of `proof.rs` with
`replay` of `core/whir/src/verifier.rs`, and in `verify` and `whir` of `recursion.rs`. They
differ in the filter of the points out of the domain (`strict`), and each has its own
formula for the two values `auxValue` and `mainValue`. WHIR starts a new session from the
capacity. -/
def script (strict : Bool) (l : Layout) (s : WhirSchedule) (head : Nat → Ef) (π : VerifierProof)
    (run : Run) (auxValue mainValue : Ef) : List Step :=
  [.absorb 17 head,
    .absorb 3 (commitCells π.mainRoot π.mainFirst), anyDraw run.beta, anyDraw run.gamma,
    .absorb 3 (commitCells π.auxRoot π.auxFirst), anyDraw run.alpha] ++
  (List.range l.rowLog).map (fun i => anyDraw (run.rho i)) ++
  (List.range l.rowLog).flatMap
    (fun j => [.absorb DEGREE (π.zerocheck j), anyDraw (run.point j)]) ++
  [.absorb MAIN_OPENINGS π.main, .absorb AUX_OPENINGS π.aux, anyDraw run.eta,
    .session 1 fun _ => auxValue, .absorb 1 fun _ => mainValue,
    anyDraw run.batch, anyDraw run.scale] ++
  (List.range s.rounds).flatMap (roundSteps strict s π run) ++
  foldSteps π run (FOLD_LOG * s.rounds) s.closing

/-- `opened_row`: the 64 columns of the row. -/
def openedMain (π : VerifierProof) (i : Nat) : Ef := if i < 64 then π.main i else 0
/-- `opened_row`: the leading twenty columns of the next row. -/
def openedNext (π : VerifierProof) (i : Nat) : Ef := if i < 20 then π.main (64 + i) else 0

/-- The lookup equations at `opened_row`. The first three openings of `aux` are the running
sum, then come the twelve pairs, and the last three are the running sum in the next row. -/
def openedLookups (l : Layout) (restarts : List Nat) (π : VerifierProof) (run : Run)
    (publicSum : Ef) : Nat → Ef :=
  let s := markedAtPoint l restarts run.point
  let term := Bus.term l s (openedMain π) (openedNext π)
  Bus.lookup (fun k => (term k).num) (fun k => (term k).den run.beta run.gamma)
    (fun k => triple π.aux (3 + 3 * k)) (triple π.aux 0) (triple π.aux 39) publicSum
    (s Sel.FIRST) (s Sel.LAST)

/-- `evaluate` at `opened_row`: the constraint of a row whose columns are the openings. -/
def rowValue (l : Layout) (restarts : List Nat) (program : Nat → Ef) (π : VerifierProof)
    (run : Run) (publicSum : Ef) : Ef :=
  let s := markedAtPoint l restarts run.point
  Bus.rowConstraint s (openedMain π) (openedNext π) program (hashEnd l restarts s)
    (openedLookups l restarts π run publicSum) run.alpha

/-- The index of query `j` in round `i`: the low bits of the first lane. -/
def queryIndex (s : WhirSchedule) (run : Run) (i j : Nat) : Nat :=
  (run.query i j).c0.val % 2 ^ s.height i

/-- The first point of the coset of a query, `Coset::pair`. -/
def queryPoint (s : WhirSchedule) (run : Run) (i j : Nat) : Ef :=
  Ef.ofBase (7 * subgroup (s.domain i) ^ queryIndex s run i j)

/-- Entry `t` of a round: the point out of the domain comes first, and the last round has
none. -/
def entry (s : WhirSchedule) (i : Nat) (first : Nat → Ef) (rest : Nat → Nat → Ef) (t : Nat) : Ef :=
  if i + 1 < s.rounds then if t = 0 then first i else rest i (t - 1) else rest i t

/-- The point of claim `t` of round `i`. The fold of a leaf is a value at `x^16`. -/
def claimPoint (s : WhirSchedule) (run : Run) (i t : Nat) : Ef :=
  entry s i run.ood (fun i j => queryPoint s run i j ^ 16) t

/-- The claim after `n` folds from the variable `start`. -/
def folded (π : VerifierProof) (run : Run) (start : Nat) (claim : Ef) : Nat → Ef
  | 0 => claim
  | k + 1 => sumcheck (folded π run start claim k) (π.fold (start + k)) (run.coin (start + k))

/-- The claim before round `i`. `initialize` starts with the opened values and the first
values of the tables. `mix` adds the new claims of a round, batched. -/
def claimBefore (s : WhirSchedule) (π : VerifierProof) (run : Run) (auxValue mainValue : Ef) :
    Nat → Ef
  | 0 => (auxValue + run.batch * mainValue) * run.scale + π.auxFirst + run.batch * π.mainFirst
  | i + 1 =>
    folded π run (FOLD_LOG * i) (claimBefore s π run auxValue mainValue i) FOLD_LOG +
      sumTo (fun t => run.mix i ^ (t + 1) * entry s i π.answer run.value t) (s.claims i)

/-- The claim after all folds. -/
def lastClaim (s : WhirSchedule) (π : VerifierProof) (run : Run) (auxValue mainValue : Ef) : Ef :=
  folded π run (FOLD_LOG * s.rounds) (claimBefore s π run auxValue mainValue s.rounds) s.closing

/-- `terminal`: the inner product of the last polynomial, folded to one value, with the
functional and with the equality weights of all claims. -/
def terminal (l : Layout) (s : WhirSchedule) (π : VerifierProof) (run : Run) : Ef :=
  let n := s.logDegree
  let v := mle (fun b => run.coin (FOLD_LOG * s.rounds + b)) s.closing π.closing
  v * prodTo (fun b => 1 - run.coin b) n +
    run.scale * (functional l.rowLog run.point run.eta run.coin * v) +
    sumTo (fun i => sumTo (fun t => run.mix i ^ (t + 1) *
      equalityProduct (fun b => run.coin (FOLD_LOG * (i + 1) + b)) (claimPoint s run i t)
        (n - FOLD_LOG * (i + 1)) * v) (s.claims i)) s.rounds

/-- The path leads from the leaf to the root, at this position. Rust checks all paths of a
round at once, from every distinct node once. -/
def Authentic {α : Type} (o : Opening α) (leaf : Digest) (root : Ef × Ef) (levels index : Nat) :
    Prop :=
  o.path.length = levels ∧ pathIndex o.path = index ∧ merkleRoot leaf o.path = (root.1, root.2.c0)

end Verifier

/-- The cells that Rust decodes as base elements are base elements. -/
structure VerifierProof.Canonical (π : VerifierProof) (s : WhirSchedule) : Prop where
  mainRoot : π.mainRoot.2.isBase
  mainFirst : π.mainFirst.isBase
  auxRoot : π.auxRoot.2.isBase
  auxFirst : π.auxFirst.isBase
  root : ∀ i < s.rounds, 0 < i → (π.root i).2.isBase
  nonce : ∀ i < s.rounds, (π.nonce i).isBase

/-- The layout, the restarts and the schedule fit together, which `Key::description` checks. Its
`is_valid` also refuses a restart outside of the transcript or out of order. -/
structure Verifier.Fits (l : Layout) (restarts : List Nat) (s : WhirSchedule) : Prop where
  layout : l.Valid
  restarts : RestartsValid l restarts
  schedule : s.WellFormed
  size : s.logDegree = l.rowLog + Verifier.COL_LOG

open Verifier WhirSchedule in
/-- The checks of `verify` in `core/rvm/src/proof.rs` on a decoded proof and the values of its
run. With `strict` they are those of Rust. Without it, two of them are missing: the filter of
the points out of the domain, and that some cells are base elements. -/
structure Verifier.Checks (strict : Bool) (l : Layout) (restarts : List Nat) (s : WhirSchedule)
    (description program : Digest) (words : Nat → Fp) (π : VerifierProof) (run : Run) : Prop where
  fits : Fits l restarts s
  /-- The run has the challenges of the transcript. -/
  transcript : (Sponge.new emptyCapacity).Runs
    (script strict l s (headCells description (fun i => Ef.ofBase (program.lane i))
      fun i => Ef.ofBase (words i)) π run (auxValue π.aux run.eta)
      (batch run.eta MAIN_OPENINGS π.main))
  canonical : strict = true → π.Canonical s
  /-- `Relation::new` refuses a public word at a pole of the bus. -/
  poles : ∀ i < 9, (Bus.publicTerm (fun i => Ef.ofBase (words i)) i).den run.beta run.gamma ≠ 0
  zerocheck : rowValue l restarts (fun i => Ef.ofBase (program.lane i)) π run
      (Bus.publicSum run.beta run.gamma fun i => Ef.ofBase (words i)) =
    Verifier.zerocheck run.rho run.point π.zerocheck l.rowLog
  /-- `verify_grinding`. -/
  work : ∀ i < s.rounds, (run.work i).c0.val % 2 ^ s.work i = 0
  /-- Each query of round zero opens a leaf of both tables, and folds their combination. -/
  tables : ∀ j < s.queryCount 0,
    Authentic (π.auxOpening j) (quaternaryLeaf16 fun k => (π.auxOpening j).leaf k) π.auxRoot
      (s.levels 0) (queryIndex s run 0 j) ∧
    Authentic (π.mainOpening j) (quaternaryLeaf16 fun k => (π.mainOpening j).leaf k) π.mainRoot
      (s.levels 0) (queryIndex s run 0 j) ∧
    run.value 0 j = readFold (fun k => Ef.ofBase ((π.auxOpening j).leaf k) +
      run.batch * Ef.ofBase ((π.mainOpening j).leaf k)) (queryPoint s run 0 j).inv run.coin
  /-- Each query of a later round opens and folds a leaf of sixteen extension elements. -/
  rounds : ∀ i < s.rounds, 0 < i → ∀ j < s.queryCount i,
    Authentic (π.opening i j) (quaternaryLeaf (π.opening i j).leaf 4) (π.root i)
      (s.levels i) (queryIndex s run i j) ∧
    run.value i j = readFold (π.opening i j).leaf (queryPoint s run i j).inv
      fun k => run.coin (FOLD_LOG * i + k)
  terminal : Verifier.terminal l s π run =
    lastClaim s π run (auxValue π.aux run.eta) (batch run.eta MAIN_OPENINGS π.main)

/-! ### Openings of one tree -/

namespace Verifier

/-- The four children whose hash is node `v` of a path, from the leaf up. -/
def pathNode : Digest → List Level → Nat → Fin 4 → Digest
  | leaf, [], _ => fun _ => leaf
  | leaf, v :: _, 0 => fun i => if i = v.child then leaf else v.digests i
  | leaf, v :: path, n + 1 => pathNode (v.parent leaf) path n

/-- Two openings can be parts of one tree. They have the same leaf if their index is the same,
and the same four children in each node that is on both paths. -/
def Consistent {α : Type} (o o' : Opening α) (leaf leaf' : Digest) (levels index index' : Nat) :
    Prop :=
  (index = index' → ∀ k < 16, o.leaf k = o'.leaf k) ∧
  ∀ v < levels, index / 4 ^ (v + 1) = index' / 4 ^ (v + 1) →
    pathNode leaf o.path v = pathNode leaf' o'.path v

/-- The two leaves are a collision of the leaf hash, or the nodes at one level of both paths are
one of the node hash. This names the two inputs. That some collision exists says nothing,
because both functions have shorter outputs than inputs. -/
def Collide {α : Type} (hash : (Fin 16 → α) → Digest) (o o' : Opening α) (levels : Nat) : Prop :=
  IsCollision hash (fun k => o.leaf k, fun k => o'.leaf k) ∨
  ∃ v < levels, IsCollision quaternaryNode
    (pathNode (hash fun k => o.leaf k) o.path v, pathNode (hash fun k => o'.leaf k) o'.path v)

/-- `quaternary::leaf` of sixteen extension elements, as a function of these only. -/
def extensionLeaf (cells : Fin 16 → Ef) : Digest :=
  quaternaryLeaf (fun k => cells (Fin.ofNat 16 k)) 4

theorem extension_leaf_eq (cells : Nat → Ef) :
    quaternaryLeaf cells 4 = extensionLeaf fun k => cells k :=
  quaternaryLeaf_congr (by decide) fun k hk => by
    show cells k = cells (Fin.ofNat 16 k).val
    rw [show (Fin.ofNat 16 k).val = k from Nat.mod_eq_of_lt hk]

private theorem children_eq {hash : (Fin 4 → Digest) → Digest} {x y : Fin 4 → Digest}
    (e : hash x = hash y) : x = y ∨ IsCollision hash (x, y) := by
  by_cases same : x = y
  · exact .inl same
  · exact .inr ⟨same, e⟩

private theorem same_leaf : ∀ {p q : List Level} {d e : Digest}, p.length = q.length →
    pathIndex p = pathIndex q → merkleRoot d p = merkleRoot e q →
    d = e ∨ ∃ v < p.length, IsCollision quaternaryNode (pathNode d p v, pathNode e q v)
  | [], [], _, _, _, _, root => .inl root
  | v :: p, w :: q, d, e, length, index, root => by
    simp only [pathIndex] at index
    have child : v.child = w.child := Fin.ext (by omega)
    rcases same_leaf (Nat.succ.inj length) (by omega) root with parents | ⟨n, lt, hit⟩
    · rcases children_eq (x := pathNode d (v :: p) 0) (y := pathNode e (w :: q) 0) parents with
        same | hit
      · have := congrFun same v.child
        simp only [pathNode, child, ite_true] at this
        exact .inl this
      · exact .inr ⟨0, Nat.succ_pos _, hit⟩
    · exact .inr ⟨n + 1, Nat.succ_lt_succ lt, hit⟩

private theorem same_node : ∀ {p q : List Level} {d e : Digest} (v : Nat), p.length = q.length →
    v < p.length → pathIndex p / 4 ^ (v + 1) = pathIndex q / 4 ^ (v + 1) →
    merkleRoot d p = merkleRoot e q → pathNode d p v = pathNode e q v ∨
      ∃ n < p.length, IsCollision quaternaryNode (pathNode d p n, pathNode e q n)
  | v :: p, w :: q, d, e, 0, length, _, index, root => by
    simp only [pathIndex] at index
    rcases same_leaf (Nat.succ.inj length) (by omega) root with parents | ⟨n, lt, hit⟩
    · exact (children_eq (x := pathNode d (v :: p) 0) (y := pathNode e (w :: q) 0)
        parents).imp_right fun hit => ⟨0, Nat.succ_pos _, hit⟩
    · exact .inr ⟨n + 1, Nat.succ_lt_succ lt, hit⟩
  | v :: p, w :: q, _, _, n + 1, length, lt, index, root => by
    have up (u : Level) (path : List Level) :
        pathIndex (u :: path) / 4 ^ (n + 1 + 1) = pathIndex path / 4 ^ (n + 1) := by
      rw [Nat.pow_succ 4 (n + 1), Nat.mul_comm, ← Nat.div_div_eq_div_mul, pathIndex]
      exact congrArg (· / 4 ^ (n + 1)) (by omega)
    rw [up, up] at index
    exact (same_node n (Nat.succ.inj length) (Nat.lt_of_succ_lt_succ lt) index root).imp_right
      fun ⟨k, lt, hit⟩ => ⟨k + 1, Nat.succ_lt_succ lt, hit⟩

/-- Two openings of one root agree wherever their paths meet, or they give a collision of the
leaf hash or of the node hash. -/
theorem openings_consistent_or_collide {α : Type} {hash : (Fin 16 → α) → Digest}
    {o o' : Opening α} {root : Ef × Ef} {levels index index' : Nat}
    (h : Authentic o (hash fun k => o.leaf k) root levels index)
    (h' : Authentic o' (hash fun k => o'.leaf k) root levels index') :
    Consistent o o' (hash fun k => o.leaf k) (hash fun k => o'.leaf k) levels index index' ∨
      Collide hash o o' levels := by
  by_cases collide : Collide hash o o' levels
  · exact .inr collide
  obtain ⟨length, rfl, root⟩ := h
  obtain ⟨length', rfl, root'⟩ := h'
  have lengths := length.trans length'.symm
  have roots := root.trans root'.symm
  have none {n : Nat} (lt : n < o.path.length) : ¬IsCollision quaternaryNode _ := fun hit =>
    collide (.inr ⟨n, length ▸ lt, hit⟩)
  refine .inl ⟨fun index k hk => ?_, fun v hv index => ?_⟩
  · rcases same_leaf lengths index roots with leaf | ⟨_, lt, hit⟩
    · by_cases cells : (fun k : Fin 16 => o.leaf k) = fun k : Fin 16 => o'.leaf k
      · exact congrFun cells ⟨k, hk⟩
      · exact absurd (.inl ⟨cells, leaf⟩) collide
    · exact absurd hit (none lt)
  · rcases same_node v lengths (length ▸ hv) index roots with node | ⟨_, lt, hit⟩
    · exact node
    · exact absurd hit (none lt)

end Verifier

open Verifier in
/-- The openings of a proof that passes the checks. In each of its trees any two of them agree
wherever their paths meet, or they give a collision. -/
theorem Verifier.Checks.openings_consistent {strict : Bool} {l : Layout} {restarts : List Nat}
    {s : WhirSchedule} {description program : Digest} {words : Nat → Fp} {π : VerifierProof}
    {run : Run} (h : Checks strict l restarts s description program words π run) :
    (∀ j < s.queryCount 0, ∀ j' < s.queryCount 0, ∀ opening ∈ [π.auxOpening, π.mainOpening],
      Consistent (opening j) (opening j') (quaternaryLeaf16 fun k => (opening j).leaf k)
        (quaternaryLeaf16 fun k => (opening j').leaf k) (s.levels 0) (queryIndex s run 0 j)
        (queryIndex s run 0 j') ∨ Collide quaternaryLeaf16 (opening j) (opening j') (s.levels 0)) ∧
    ∀ i < s.rounds, 0 < i → ∀ j < s.queryCount i, ∀ j' < s.queryCount i,
      Consistent (π.opening i j) (π.opening i j') (extensionLeaf fun k => (π.opening i j).leaf k)
        (extensionLeaf fun k => (π.opening i j').leaf k) (s.levels i) (queryIndex s run i j)
        (queryIndex s run i j') ∨
      Collide extensionLeaf (π.opening i j) (π.opening i j') (s.levels i) := by
  refine ⟨fun j hj j' hj' opening mem => ?_, fun i hi pos j hj j' hj' => ?_⟩
  · have ⟨aux, main, _⟩ := h.tables j hj
    have ⟨aux', main', _⟩ := h.tables j' hj'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact openings_consistent_or_collide aux aux'
    · exact openings_consistent_or_collide main main'
  · have first := (h.rounds i hi pos j hj).1
    have second := (h.rounds i hi pos j' hj').1
    rw [extension_leaf_eq] at first second
    exact openings_consistent_or_collide first second

open Verifier WhirSchedule in
/-- What `Checks false` lacks. The points out of the domain are neither in the folded-polynomial
subgroup nor in the shifted evaluation coset, and the cells that Rust decodes as base
elements are such. `RecursiveVerifier.CheckRows` enforces both, and a legacy recursive
verifier neither. An honest prover meets both, up to the small probability that a point is
refused. -/
structure Verifier.Regular (s : WhirSchedule) (π : VerifierProof) (run : Run) : Prop where
  canonical : π.Canonical s
  ood : ∀ i, i + 1 < s.rounds →
    outside true (s.logDegree - FOLD_LOG * (i + 1)) (s.domain (i + 1)) (run.ood i)

/-- The checks of `verify` in `core/rvm/src/proof.rs` hold for this statement and some run of
the transcript. This is acceptance in the model with expanded paths, one for each query, and with
the constraint without skips. The native Rust verifier accepts such a proof if no two of its
openings yield a collision of the Merkle leaf or node hash (`Verifier.Checks.openings_consistent`),
and if the selectors at its point have `SkipExact` (`Rvm.AirSkip`).

The definition is more general than Rust. It takes any `WellFormed` schedule, any
`description` and any nine field elements as public words. Rust has a fixed list of schedules,
derives the description from the `Key` and takes a typed `ZkVmId`. -/
def Verifier.Accepts (l : Layout) (restarts : List Nat) (s : WhirSchedule)
    (description program : Digest) (words : Nat → Fp) (π : VerifierProof) : Prop :=
  ∃ run, Checks true l restarts s description program words π run

/-! ## The recursive verifier -/

/-- The cells of one verifier in the memory of the outer machine, and its fold and equality
rows. -/
structure VerifierCells where
  /-- First cell of its first block on the input tape. -/
  input : Nat
  /-- First challenge after this block. -/
  output : Nat
  /-- The reserved cells for the folding coins, with seven zeros after them. -/
  coins : Nat
  /-- The row of query `j` in round zero. -/
  tables : Nat → BaseFoldRow
  /-- The row of query `j` in round `i > 0`. -/
  rounds : Nat → Nat → FoldRow
  /-- The rows for claim `t` of round `i`. -/
  equality : Nat → Nat → Nat → EqualityRow

/-- The part of both tapes from the first block of the verifier on. -/
def VerifierCells.tape (c : VerifierCells) (a : Assignment) : Tape :=
  ⟨fun i => a (c.input + i), fun i => a (c.output + i)⟩

namespace RecursiveVerifier
open Verifier WhirSchedule

/-- The claim after `n` folds. -/
def folded (π : VerifierProof) (run : Run) (start : Nat) (claim : Ef) : Nat → Ef
  | 0 => claim
  | k + 1 => sumcheck (folded π run start claim k) (π.fold (start + k)) (run.coin (start + k))

/-- The claim before round `i`. -/
def claimBefore (s : WhirSchedule) (π : VerifierProof) (run : Run) (auxValue mainValue : Ef) :
    Nat → Ef
  | 0 => run.scale * (run.batch * mainValue + auxValue) + (run.batch * π.mainFirst + π.auxFirst)
  | i + 1 =>
    sumTo (fun t => power (run.mix i) t * entry s i π.answer run.value t) (s.claims i) +
      folded π run (FOLD_LOG * i) (claimBefore s π run auxValue mainValue i) FOLD_LOG

/-- The claim after all folds. -/
def lastClaim (s : WhirSchedule) (π : VerifierProof) (run : Run) (auxValue mainValue : Ef) : Ef :=
  folded π run (FOLD_LOG * s.rounds) (claimBefore s π run auxValue mainValue s.rounds) s.closing

/-- A fold row takes its index from the digits of the query, and the generator of the domain. -/
structure QueryCells (s : WhirSchedule) (a : Assignment) (run : Run)
    (coins value index generator i j : Nat) : Prop where
  index : Digits.Check (run.query i j) (a index) (s.levels i)
  generator : a generator = Ef.ofBase (subgroup (s.domain i))
  coins : ∀ k < 4, a (coins + k) = run.coin (FOLD_LOG * i + k)
  value : a value = run.value i j

/-- `Circuit::equality`: `steps` factors, eight in each row. The next row takes the weight
and the point of the last one, and the coins follow each other. -/
structure EqualityChain (a : Assignment) (rows : Nat → EqualityRow) (coins steps : Nat)
    (point weight : Ef) : Prop where
  holds : ∀ k < (steps + 7) / 8, (rows k).Holds a
  coins : ∀ k < (steps + 7) / 8, ∀ b < 8, a ((rows k).coins + b) = a (coins + 8 * k + b)
  weight : ∀ k < (steps + 7) / 8,
    a (rows k).weight = if k = 0 then weight else a (rows (k - 1)).out
  point : ∀ k < (steps + 7) / 8,
    a (rows k).point = if k = 0 then point else a ((rows (k - 1)).out + 1)

/-- The output of such rows, which is the weight if there are none. -/
def chainValue (a : Assignment) (rows : Nat → EqualityRow) (steps : Nat) (weight : Ef) : Ef :=
  if (steps + 7) / 8 = 0 then weight else a (rows ((steps + 7) / 8 - 1)).out

/-- The left side of the last equation in `whir`, before the product with the value of the
last polynomial. `sums` has the outputs of the equality rows. -/
def total (l : Layout) (s : WhirSchedule) (run : Run) (sums : Nat → Nat → Ef) : Ef :=
  run.scale * functional l.rowLog run.point (pow2 run.eta) run.coin +
    prodTo (fun b => 1 - run.coin b) s.logDegree +
    sumTo (fun i => sumTo (sums i) (s.claims i)) s.rounds

/-- The transcript of the recursive verifier. -/
def steps (l : Layout) (s : WhirSchedule) (description : Digest) (program words : Nat → Ef)
    (π : VerifierProof) (run : Run) : List Step :=
  script false l s (headCells description program words) π run (auxValue π.aux run.eta)
    (RecursiveVerifier.horner run.eta MAIN_OPENINGS π.main)

/-- The rows of `verify` and `whir` in `core/rvm/src/recursion.rs` that every program has, for
the values `π` and `run` of its cells. `CheckRows` has the others. `program` and `words` are
the cells of the statement, which the caller constrains. This does not say that the challenges
are those of a sponge. -/
structure Rows (l : Layout) (restarts : List Nat) (s : WhirSchedule) (description : Digest)
    (a : Assignment) (c : VerifierCells) (program words : Nat → Ef) (π : VerifierProof)
    (run : Run) : Prop where
  fits : Fits l restarts s
  tape : (c.tape a).Holds 0 4 (steps l s description program words π run)
  coins : ∀ i < s.logDegree + 7, a (c.coins + i) = if i < s.logDegree then run.coin i else 0
  /-- `Circuit::inverse` multiplies each denominator with a witness to one. The constraint of the
  opened row is `rowValue`, the same function as in `Checks`. In Rust, too, both verifiers call
  the same generic `selectors_at_point` and `evaluate`, one on values and one on cells. So the
  two agree here by definition and not by a theorem. -/
  zerocheck : ∃ inverse : Nat → Ef,
    (∀ i < 9, (Bus.publicTerm words i).den run.beta run.gamma * inverse i = 1) ∧
    rowValue l restarts program π run (sumTo inverse 9) =
      RecursiveVerifier.zerocheck run.rho run.point π.zerocheck l.rowLog
  work : ∀ i < s.rounds, Digits.Work (run.work i) (s.work i / 2)
  tables : ∀ j < s.queryCount 0, let f := c.tables j
    QueryCells s a run f.coins f.value f.index f.generator 0 j ∧ a f.batch = run.batch ∧
    ((a f.digest₀, a (f.digest₀ + 1)) = π.auxRoot ∧
      (a f.digest₁, a (f.digest₁ + 1)) = π.mainRoot) ∧
    f.Opens a (π.auxOpening j).path (π.mainOpening j).path ∧
    ∀ k < 16, (π.auxOpening j).leaf k = baseLeaf a f.leaf₀ k ∧
      (π.mainOpening j).leaf k = baseLeaf a f.leaf₁ k
  /-- The chain of a later round has four permutations for its leaf and one for each level. -/
  rounds : ∀ i < s.rounds, 0 < i → ∀ j < s.queryCount i, let f := c.rounds i j
    QueryCells s a run f.coins f.value f.index f.generator i j ∧
    (a f.digest, a (f.digest + 1)) = π.root i ∧ f.permutations = 4 + s.levels i ∧
    (∃ blocks, f.Opens a blocks (π.opening i j).path) ∧
    ∀ k < 16, (π.opening i j).leaf k = a (f.leaf + k)
  /-- The point of a claim is the cell after its value. -/
  equality : ∀ i < s.rounds, ∀ t < s.claims i,
    EqualityChain a (c.equality i t) (c.coins + FOLD_LOG * (i + 1))
      (s.logDegree - FOLD_LOG * (i + 1))
      (entry s i run.ood (fun i j => a ((if i = 0 then (c.tables j).value
        else (c.rounds i j).value) + 1)) t) (power (run.mix i) t)
  terminal :
    multilinear s.closing π.closing (fun b => run.coin (FOLD_LOG * s.rounds + b)) *
      total l s run (fun i t => chainValue a (c.equality i t)
        (s.logDegree - FOLD_LOG * (i + 1)) (power (run.mix i) t)) =
    lastClaim s π run (auxValue π.aux run.eta) (RecursiveVerifier.horner run.eta MAIN_OPENINGS π.main)

/-- The recursive verifier in a machine whose transcript is a sponge. -/
structure Satisfies (l : Layout) (restarts : List Nat) (s : WhirSchedule) (description : Digest)
    (a : Assignment) (c : VerifierCells) (program words : Nat → Ef) (π : VerifierProof)
    (run : Run) : Prop where
  rows : Rows l restarts s description a c program words π run
  sponge : (c.tape a).Filled (Tape.blocksAfter 0 4 (steps l s description program words π run))

/-- `Checks::outside`: squarings of a point up to the exponent `2^degree` and from there to
`2^domain`, and witnesses for the inverses of two differences. Rust subtracts the two
logarithms, so a program exists only if they are in order. -/
structure Outside (degree domain : Nat) (x : Ef) : Prop where
  order : degree ≤ domain
  subgroup : ∃ inverse, (pow2 x degree - 1) * inverse = 1
  coset : ∃ inverse, (pow2 (pow2 x degree) (domain - degree) - Ef.ofBase (7 ^ 2 ^ domain)) *
    inverse = 1

/-- The rows that `verify` and `whir` have only for a proof with a policy `AGG_*`, in Rust the
mode `Checks::Digits` or `Checks::Powers`. They constrain every cell that Rust decodes as a base
element, apart from the statement, and every point out of the domain. -/
structure CheckRows (check : BaseCheck) (s : WhirSchedule) (π : VerifierProof) (run : Run) :
    Prop where
  mainRoot : check.Holds π.mainRoot.2
  mainFirst : check.Holds π.mainFirst
  auxRoot : check.Holds π.auxRoot.2
  auxFirst : check.Holds π.auxFirst
  root : ∀ i < s.rounds, 0 < i → check.Holds (π.root i).2
  nonce : ∀ i < s.rounds, check.Holds (π.nonce i)
  ood : ∀ i, i + 1 < s.rounds →
    Outside (s.logDegree - FOLD_LOG * (i + 1)) (s.domain (i + 1)) (run.ood i)

end RecursiveVerifier

/-! ## The recursive verifier implies the native one -/

section
open Verifier WhirSchedule

private theorem subgroup_levels {s : WhirSchedule} (wf : s.WellFormed) {i : Nat} (hi : i < s.rounds) :
    subgroup (s.domain i) ^ 4 ^ s.levels i = ROOT16 ∧ 4 ^ s.levels i = 2 ^ s.height i ∧
      8 ≤ s.levels i ∧ s.levels i ≤ 14 := by
  obtain ⟨even, low, high⟩ := wf.2.2.2.2.2.2.1 i hi
  have domain : s.domain i = 4 + 2 * s.levels i := by
    unfold levels height FOLD_LOG at *
    omega
  have height : s.height i = 2 * s.levels i := by
    unfold levels at *
    omega
  have top : s.levels i ≤ 14 := by omega
  refine ⟨?_, by rw [height, Nat.pow_mul], low, top⟩
  have exponent : ∀ m ≤ 14, (P - 1) / 2 ^ (4 + 2 * m) * 4 ^ m = (P - 1) / 16 := by decide
  have root : (7 : Fp) ^ ((P - 1) / 16) = ROOT16 := by
    rw [← Fp.powFast_eq 64 _ _ (by decide)]
    decide +kernel
  rw [subgroup, ← pow_mul, domain, exponent _ top, root]

private theorem equalityProduct_append (c : Nat → Ef) (x : Ef) (m : Nat) : ∀ n,
    equalityProduct c x (m + n) =
      equalityProduct c x m * equalityProduct (fun i => c (m + i)) (x ^ 2 ^ m) n
  | 0 => (Semiring.mul_one _).symm
  | n + 1 => by
    rw [← Nat.add_assoc, equalityProduct, equalityProduct, equalityProduct_append c x m n,
      ← pow_mul, ← Nat.pow_add, Semiring.mul_assoc]

private theorem equalityProduct_zero {c : Nat → Ef} (x : Ef) : ∀ {n : Nat}, (∀ i < n, c i = 0) →
    equalityProduct c x n = 1
  | 0, _ => rfl
  | n + 1, zero => by
    rw [equalityProduct, equalityProduct_zero x fun i hi => zero i (by omega), zero n (by omega)]
    grobner

private theorem equalityProduct_congr {c d : Nat → Ef} (x : Ef) : ∀ {n : Nat}, (∀ i < n, c i = d i) →
    equalityProduct c x n = equalityProduct d x n
  | 0, _ => rfl
  | n + 1, same => by
    rw [equalityProduct, equalityProduct, equalityProduct_congr x fun i hi => same i (by omega),
      same n (by omega)]

/-- The rows of a chain compute the product over all their coins. -/
private theorem chain_rows {a : Assignment} {rows : Nat → EqualityRow} {coins steps : Nat}
    {point weight : Ef} (h : RecursiveVerifier.EqualityChain a rows coins steps point weight) :
    ∀ k < (steps + 7) / 8, a (rows k).out =
        weight * equalityProduct (fun b => a (coins + b)) point (8 * (k + 1)) ∧
      a ((rows k).out + 1) = point ^ 2 ^ (8 * (k + 1)) := by
  intro k
  induction k with
  | zero =>
    intro hk
    have ⟨out, next⟩ := h.holds 0 hk
    rw [h.weight 0 hk, h.point 0 hk, ite_eq_left rfl, ite_eq_left rfl] at out
    rw [h.point 0 hk, ite_eq_left rfl] at next
    exact ⟨out.trans (congrArg _ (equalityProduct_congr _ fun b hb => h.coins 0 hk b hb)), next⟩
  | succ k ih =>
    intro hk
    have ⟨weight', point'⟩ := ih (by omega)
    have ⟨out, next⟩ := h.holds (k + 1) hk
    rw [h.weight _ hk, h.point _ hk, ite_eq_right (Nat.succ_ne_zero k),
      ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel, weight', point'] at out
    rw [h.point _ hk, ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel, point', ← pow_mul,
      show 256 = 2 ^ 8 from rfl, ← Nat.pow_add] at next
    rw [Nat.mul_succ 8 (k + 1)]
    refine ⟨?_, by rw [next]⟩
    rw [out, equalityProduct_append _ _ (8 * (k + 1)) 8,
      Semiring.mul_assoc]
    exact congrArg _ (congrArg _ (equalityProduct_congr _ fun b hb => by
      rw [h.coins _ hk b hb, Nat.add_assoc]))

/-- A chain whose spare coins are zero multiplies its weight with the factors of its steps. -/
theorem equality_chain_sound {a : Assignment} {rows : Nat → EqualityRow} {coins steps : Nat}
    {point weight : Ef} (h : RecursiveVerifier.EqualityChain a rows coins steps point weight)
    (spare : ∀ b < 7, a (coins + steps + b) = 0) :
    RecursiveVerifier.chainValue a rows steps weight =
      weight * equalityProduct (fun b => a (coins + b)) point steps := by
  unfold RecursiveVerifier.chainValue
  split
  · rename_i none
    obtain rfl : steps = 0 := by omega
    exact (Semiring.mul_one _).symm
  · rename_i some
    have tail : ∀ i < 8 * ((steps + 7) / 8) - steps, a (coins + (steps + i)) = 0 := fun i hi =>
      (congrArg a (Nat.add_assoc ..)).symm.trans (spare i (by omega))
    rw [(chain_rows h _ (by omega)).1,
      show 8 * ((steps + 7) / 8 - 1 + 1) = steps + (8 * ((steps + 7) / 8) - steps) by omega,
      equalityProduct_append, equalityProduct_zero (c := fun i => a (coins + (steps + i))) _ tail,
      Semiring.mul_one]

private theorem folded_eq (π : VerifierProof) (run : Run) (start : Nat) (claim : Ef) :
    ∀ n, RecursiveVerifier.folded π run start claim n = Verifier.folded π run start claim n
  | 0 => rfl
  | n + 1 => by
    rw [RecursiveVerifier.folded, Verifier.folded, folded_eq π run start claim n,
      sumcheck_matches_native]

private theorem claimBefore_eq (s : WhirSchedule) (π : VerifierProof) (run : Run) (x y : Ef) :
    ∀ i, RecursiveVerifier.claimBefore s π run x y i = Verifier.claimBefore s π run x y i
  | 0 => by
    rw [RecursiveVerifier.claimBefore, Verifier.claimBefore]
    grobner
  | i + 1 => by
    rw [RecursiveVerifier.claimBefore, Verifier.claimBefore, claimBefore_eq s π run x y i, folded_eq,
      Semiring.add_comm]
    simp only [power_eq]

private theorem lastClaim_eq (s : WhirSchedule) (π : VerifierProof) (run : Run) (x y : Ef) :
    RecursiveVerifier.lastClaim s π run x y = Verifier.lastClaim s π run x y := by
  rw [RecursiveVerifier.lastClaim, Verifier.lastClaim, claimBefore_eq, folded_eq]

/-- The claims before each round of WHIR and after all folds, and the last equation for any
outputs `sums` that are the weighted equality products of the claims. -/
theorem whir_claims_match_native (l : Layout) (s : WhirSchedule) (π : VerifierProof) (run : Run) :
    (∀ x y i, RecursiveVerifier.claimBefore s π run x y i = Verifier.claimBefore s π run x y i) ∧
    (∀ x y, RecursiveVerifier.lastClaim s π run x y = Verifier.lastClaim s π run x y) ∧
    (∀ sums : Nat → Nat → Ef, (∀ i < s.rounds, ∀ t < s.claims i, sums i t =
        RecursiveVerifier.power (run.mix i) t *
          equalityProduct (fun b => run.coin (FOLD_LOG * (i + 1) + b)) (claimPoint s run i t)
            (s.logDegree - FOLD_LOG * (i + 1))) →
      RecursiveVerifier.multilinear s.closing π.closing
        (fun b => run.coin (FOLD_LOG * s.rounds + b)) * RecursiveVerifier.total l s run sums =
      Verifier.terminal l s π run) := by
  refine ⟨claimBefore_eq s π run, lastClaim_eq s π run, fun sums same => ?_⟩
  have ⟨_, value, projection⟩ := eq_table_and_functional_matches_native
  rw [value, RecursiveVerifier.total, projection, Verifier.terminal]
  generalize mle (fun b => run.coin (FOLD_LOG * s.rounds + b)) s.closing π.closing = v
  have inner : sumTo (fun i => sumTo (fun t => run.mix i ^ (t + 1) *
      equalityProduct (fun b => run.coin (FOLD_LOG * (i + 1) + b)) (claimPoint s run i t)
        (s.logDegree - FOLD_LOG * (i + 1)) * v) (s.claims i)) s.rounds =
      v * sumTo (fun i => sumTo (sums i) (s.claims i)) s.rounds := by
    rw [← sumTo_mul]
    refine sumTo_congr fun i hi => ?_
    rw [← sumTo_mul]
    refine sumTo_congr fun t ht => ?_
    rw [same i hi t ht, power_eq, Lean.Grind.CommSemiring.mul_comm v]
  rw [inner]
  grobner

private theorem minus_one_val : (-1 : Fp).val = P - 1 := by decide

private theorem query_cells {s : WhirSchedule} {a : Assignment} {run : Run}
    {coins value index generator i j : Nat} (wf : s.WellFormed) (hi : i < s.rounds)
    (h : RecursiveVerifier.QueryCells s a run coins value index generator i j) :
    (run.query i j).c0 ≠ -1 ∧ (a index).c0.val = queryIndex s run i j ∧
      (a generator).c0 = subgroup (s.domain i) := by
  obtain ⟨-, power, low, top⟩ := subgroup_levels wf hi
  have ⟨lt, out⟩ := (Digits.check_iff low top).1 h.index
  refine ⟨fun e => ?_, ?_, congrArg Ef.c0 h.generator⟩
  · rw [e, minus_one_val] at lt
    exact Nat.lt_irrefl _ lt
  · rw [out, queryIndex, ← power]
    refine Ef.c0_natCast (Nat.lt_of_le_of_lt (Nat.mod_le _ _) ?_)
    exact Fp.val_lt _

private theorem authentic {α : Type} {s : WhirSchedule} {a : Assignment} {run : Run}
    {coins value index generator digest i j : Nat} {root : Ef × Ef} {leaf : Digest}
    {o : Opening α} (wf : s.WellFormed) (hi : i < s.rounds)
    (cells : RecursiveVerifier.QueryCells s a run coins value index generator i j)
    (same : (a digest, a (digest + 1)) = root)
    (h : Authenticates a digest index generator leaf o.path) :
    Authentic o leaf root (s.levels i) (queryIndex s run i j) := by
  have ⟨_, position, order⟩ := query_cells wf hi cells
  have ⟨levels, _⟩ := subgroup_levels wf hi
  have generator := h.generator
  rw [order] at generator
  refine ⟨((generator_levels levels).2 _ generator), h.index.symm.trans position, ?_⟩
  rw [← h.root, ← same]

private theorem folds {s : WhirSchedule} {a : Assignment} {run : Run}
    {coins value index generator i j position : Nat} {v w : Nat → Ef} (wf : s.WellFormed)
    (hi : i < s.rounds) (cells : RecursiveVerifier.QueryCells s a run coins value index generator i j)
    (same : position = queryIndex s run i j) (leaf : ∀ k < 16, v k = w k)
    (h : Folds a coins value generator position v) :
    run.value i j = readFold w (queryPoint s run i j).inv (fun k => run.coin (FOLD_LOG * i + k)) ∧
      a (value + 1) = queryPoint s run i j ^ 16 := by
  have ⟨_, _, order⟩ := query_cells wf hi cells
  have point : Ef.ofBase (7 * (a generator).c0 ^ position) = queryPoint s run i j := by
    rw [order, same, queryPoint]
  refine ⟨?_, by rw [h.point, point]⟩
  rw [← read_fold_matches_chip, ← cells.value, h.folded]
  exact Chips.cosetFold_congr leaf point cells.coins

private theorem readFold_congr (v : Nat → Ef) (x : Ef) {c d : Nat → Ef} (same : ∀ k < 4, c k = d k) :
    readFold v x c = readFold v x d := by
  simp only [readFold, same 0 (by decide), same 1 (by decide), same 2 (by decide),
    same 3 (by decide)]

variable {l : Layout} {restarts : List Nat} {s : WhirSchedule} {description : Digest}
  {a : Assignment} {c : VerifierCells}
  {program words : Nat → Ef} {π : VerifierProof} {run : Run}

private theorem table_query
    (h : RecursiveVerifier.Rows l restarts s description a c program words π run)
    {j : Nat} (hj : j < s.queryCount 0) :
    Authentic (π.auxOpening j) (quaternaryLeaf16 fun k => (π.auxOpening j).leaf k) π.auxRoot
      (s.levels 0) (queryIndex s run 0 j) ∧
    Authentic (π.mainOpening j) (quaternaryLeaf16 fun k => (π.mainOpening j).leaf k) π.mainRoot
      (s.levels 0) (queryIndex s run 0 j) ∧
    run.value 0 j = readFold (fun k => Ef.ofBase ((π.auxOpening j).leaf k) +
      run.batch * Ef.ofBase ((π.mainOpening j).leaf k)) (queryPoint s run 0 j).inv run.coin ∧
    a ((c.tables j).value + 1) = queryPoint s run 0 j ^ 16 ∧ (run.query 0 j).c0 ≠ -1 := by
  have wf := h.fits.schedule
  have pos : 0 < s.rounds := wf.1
  have ⟨cells, coin, ⟨auxRoot, mainRoot⟩, opens, leaf⟩ := h.tables j hj
  have auxLeaf : (quaternaryLeaf16 fun k => (π.auxOpening j).leaf k) =
      quaternaryLeaf16 fun k => baseLeaf a (c.tables j).leaf₀ k :=
    congrArg _ (funext fun k => (leaf k k.isLt).1)
  have mainLeaf : (quaternaryLeaf16 fun k => (π.mainOpening j).leaf k) =
      quaternaryLeaf16 fun k => baseLeaf a (c.tables j).leaf₁ k :=
    congrArg _ (funext fun k => (leaf k k.isLt).2)
  rw [auxLeaf, mainLeaf]
  have first := authentic wf pos cells auxRoot opens.chain₀
  have value := folds (w := fun k => Ef.ofBase ((π.auxOpening j).leaf k) +
    run.batch * Ef.ofBase ((π.mainOpening j).leaf k)) wf pos cells first.2.1
    (fun k hk => by rw [(leaf k hk).1, (leaf k hk).2, coin]) opens.fold
  refine ⟨first, authentic wf pos cells mainRoot ?_, value.1.trans (readFold_congr _ _ fun k _ => by
    rw [Nat.mul_zero, Nat.zero_add]), value.2, (query_cells wf pos cells).1⟩
  exact opens.chain₁

private theorem round_query
    (h : RecursiveVerifier.Rows l restarts s description a c program words π run)
    {i j : Nat} (hi : i < s.rounds) (after : 0 < i) (hj : j < s.queryCount i) :
    Authentic (π.opening i j) (quaternaryLeaf (π.opening i j).leaf 4) (π.root i)
      (s.levels i) (queryIndex s run i j) ∧
    run.value i j = readFold (π.opening i j).leaf (queryPoint s run i j).inv
      (fun k => run.coin (FOLD_LOG * i + k)) ∧
    a ((c.rounds i j).value + 1) = queryPoint s run i j ^ 16 ∧ (run.query i j).c0 ≠ -1 := by
  have wf := h.fits.schedule
  have ⟨cells, root, permutations, ⟨blocks, opens⟩, leaf⟩ := h.rounds i hi after j hj
  have path := authentic wf hi cells root opens.chain
  obtain rfl : blocks = 4 := by
    have := opens.length.2
    have := path.1
    omega
  rw [quaternaryLeaf_congr (d := fun k => a ((c.rounds i j).leaf + k)) (by decide) leaf]
  have value := folds wf hi cells path.2.1 (fun k hk => (leaf k hk).symm) opens.fold
  exact ⟨path, value.1, value.2, (query_cells wf hi cells).1⟩

/-- The point that an equality chain starts from is that of its claim. -/
private theorem claim_cell
    (h : RecursiveVerifier.Rows l restarts s description a c program words π run)
    {i t : Nat} (hi : i < s.rounds) (ht : t < s.claims i) :
    entry s i run.ood (fun i j => a ((if i = 0 then (c.tables j).value
      else (c.rounds i j).value) + 1)) t = claimPoint s run i t := by
  have cell (j : Nat) (hj : j < s.queryCount i) : a ((if i = 0 then (c.tables j).value
      else (c.rounds i j).value) + 1) = queryPoint s run i j ^ 16 := by
    rcases Nat.eq_zero_or_pos i with rfl | after
    · rw [ite_eq_left rfl]
      exact (table_query h hj).2.2.2.1
    · rw [ite_eq_right (by omega)]
      exact (round_query h hi after hj).2.2.1
  unfold claims at ht
  unfold claimPoint entry
  split
  · rename_i more
    rw [ite_eq_left more] at ht
    split
    · rfl
    · exact cell _ (by omega)
  · rename_i last
    rw [ite_eq_right last] at ht
    exact cell _ ht

private theorem last_equation
    (h : RecursiveVerifier.Rows l restarts s description a c program words π run) :
    Verifier.terminal l s π run =
      Verifier.lastClaim s π run (Verifier.auxValue π.aux run.eta)
        (batch run.eta MAIN_OPENINGS π.main) := by
  have ⟨_, last, equation⟩ := whir_claims_match_native l s π run
  have e := h.terminal
  rw [last, aux_value_matches_native, horner_matches_native] at e
  refine (equation _ fun i hi t ht => ?_).symm.trans e
  have fold := h.fits.schedule.2.2.2.2.2.1
  have le : FOLD_LOG * (i + 1) ≤ s.logDegree := Nat.le_trans (Nat.mul_le_mul_left _ hi) fold
  have chain := h.equality i hi t ht
  rw [claim_cell h hi ht] at chain
  refine (equality_chain_sound chain fun b hb => ?_).trans ?_
  · rw [Nat.add_assoc c.coins, Nat.add_sub_cancel' le, Nat.add_assoc, h.coins _ (by omega),
      ite_eq_right (by omega)]
  · refine congrArg _ (equalityProduct_congr _ fun b hb => ?_)
    rw [Nat.add_assoc, h.coins _ (by omega), ite_eq_left (by omega)]

private theorem work_bits
    (h : RecursiveVerifier.Rows l restarts s description a c program words π run)
    {i : Nat} (hi : i < s.rounds) : (run.work i).c0.val % 2 ^ s.work i = 0 := by
  have ⟨_, even, low, high⟩ := h.fits.schedule.2.2.2.2.2.2.2 i hi
  have := ((Digits.work_iff (by unfold Digits.MIN; omega)
    (by unfold Digits.MIN Digits.FLAGS; omega)).1 (h.work i hi)).2
  rw [show 4 = 2 ^ 2 from rfl, ← Nat.pow_mul, show 2 * (s.work i / 2) = s.work i by omega] at this
  exact Nat.mod_eq_zero_of_dvd this

/-- WHIR in the recursive verifier: from its rows follow the checks of the native verifier.
The digit rows give the work and the index of each query. The fold rows authenticate the
leaves at this index and fold them. A row of a later round has four permutations for its
leaf, because the generator fixes the number of its levels. The equality rows give the
weights of the claims, and the last equation is the one of `terminal`. -/
theorem whir_matches_native
    (h : RecursiveVerifier.Rows l restarts s description a c program words π run) :
    (∀ i < s.rounds, (run.work i).c0.val % 2 ^ s.work i = 0) ∧
    (∀ i < s.rounds, ∀ j < s.queryCount i, (run.query i j).c0 ≠ -1) ∧
    (∀ j < s.queryCount 0,
      Authentic (π.auxOpening j) (quaternaryLeaf16 fun k => (π.auxOpening j).leaf k) π.auxRoot
        (s.levels 0) (queryIndex s run 0 j) ∧
      Authentic (π.mainOpening j) (quaternaryLeaf16 fun k => (π.mainOpening j).leaf k) π.mainRoot
        (s.levels 0) (queryIndex s run 0 j) ∧
      run.value 0 j = readFold (fun k => Ef.ofBase ((π.auxOpening j).leaf k) +
        run.batch * Ef.ofBase ((π.mainOpening j).leaf k)) (queryPoint s run 0 j).inv run.coin) ∧
    (∀ i < s.rounds, 0 < i → ∀ j < s.queryCount i,
      Authentic (π.opening i j) (quaternaryLeaf (π.opening i j).leaf 4) (π.root i)
        (s.levels i) (queryIndex s run i j) ∧
      run.value i j = readFold (π.opening i j).leaf (queryPoint s run i j).inv
        fun k => run.coin (FOLD_LOG * i + k)) ∧
    Verifier.terminal l s π run =
      Verifier.lastClaim s π run (Verifier.auxValue π.aux run.eta)
        (batch run.eta MAIN_OPENINGS π.main) :=
  ⟨fun _ hi => work_bits h hi, fun i hi j hj => by
      rcases Nat.eq_zero_or_pos i with rfl | after
      · exact (table_query h hj).2.2.2.2
      · exact (round_query h hi after hj).2.2.2,
    fun _ hj => have ⟨aux, main, value, _⟩ := table_query h hj; ⟨aux, main, value⟩,
    fun _ hi after _ hj => have ⟨path, value, _⟩ := round_query h hi after hj; ⟨path, value⟩,
    last_equation h⟩

end

/-! ### The transcript and the statement -/

section
open Verifier WhirSchedule

/-- The same steps, where a draw of the second list may have a stricter filter, which its
challenge satisfies. -/
private inductive Sharper : List Step → List Step → Prop where
  | nil : Sharper [] []
  | keep (x : Step) {a b : List Step} : Sharper a b → Sharper (x :: a) (x :: b)
  | draw {ok strict : Ef → Prop} {x : Ef} {a b : List Step} : strict x → (∀ y, strict y → ok y) →
      Sharper a b → Sharper (.draw ok x :: a) (.draw strict x :: b)

private theorem Sharper.refl : ∀ a, Sharper a a
  | [] => .nil
  | x :: a => .keep x (refl a)

private theorem Sharper.append {a b c d : List Step} (h : Sharper a b) (k : Sharper c d) :
    Sharper (a ++ c) (b ++ d) := by
  induction h with
  | nil => exact k
  | keep x _ ih => exact .keep x ih
  | draw good le _ ih => exact .draw good le ih

private theorem Sharper.flatMap {f g : Nat → List Step} : ∀ {xs : List Nat},
    (∀ i ∈ xs, Sharper (f i) (g i)) → Sharper (xs.flatMap f) (xs.flatMap g)
  | [], _ => .nil
  | _ :: _, h => .append (h _ (.head _)) (flatMap fun i hi => h i (.tail _ hi))

private theorem Sharper.runs {a b : List Step} (h : Sharper a b) :
    ∀ {t : Sponge}, t.Runs a → t.Runs b := by
  induction h with
  | nil => exact id
  | keep x _ ih => cases x with
    | absorb | session => exact ih
    | draw => exact fun ⟨n, before, good, value, rest⟩ => ⟨n, before, good, value, ih rest⟩
  | draw good le _ ih => exact fun ⟨n, before, _, value, rest⟩ =>
      ⟨n, fun i hi bad => before i hi (le _ bad), value ▸ good, value, ih rest⟩

private theorem script_sharper {l : Layout} {s : WhirSchedule} {head : Nat → Ef} {π : VerifierProof}
    {run : Run} {x y : Ef} (ood : ∀ i, i + 1 < s.rounds →
      outside true (s.logDegree - FOLD_LOG * (i + 1)) (s.domain (i + 1)) (run.ood i)) :
    Sharper (script false l s head π run x y) (script true l s head π run x y) := by
  refine .append (.append (.refl _) (.flatMap fun i _ => ?_)) (.refl _)
  refine .append (.append (.append (.append (.refl _) ?_) (.refl _)) (.refl _)) (.refl _)
  split
  · rename_i more
    exact .keep _ (.draw (ood i more) (fun _ _ strict => absurd strict Bool.false_ne_true) (.refl _))
  · exact .refl _

private theorem foldSteps_ok (π : VerifierProof) (run : Run) (start n : Nat) :
    ∀ x ∈ foldSteps π run start n, x.Allowed ∧ x.Nonempty := by
  intro x hx
  simp only [foldSteps, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
  obtain ⟨_, _, rfl | rfl⟩ := hx
  · exact ⟨trivial, Nat.succ_pos 1⟩
  · exact ⟨trivial, trivial⟩

/-- Every message of the recursive verifier has a cell, and no filter refuses a challenge. -/
private theorem script_ok {l : Layout} {s : WhirSchedule} {head : Nat → Ef} {π : VerifierProof}
    {run : Run} {x y : Ef} (queries : ∀ i < s.rounds, 0 < s.queryCount i)
    (lanes : ∀ i < s.rounds, ∀ j < s.queryCount i, (run.query i j).c0 ≠ -1) :
    ∀ z ∈ script false l s head π run x y, z.Allowed ∧ z.Nonempty := by
  have message (n : Nat) (m : Nat → Ef) (pos : 0 < n) :
      (Step.absorb n m).Allowed ∧ (Step.absorb n m).Nonempty := ⟨trivial, pos⟩
  have draw (e : Ef) : (anyDraw e).Allowed ∧ (anyDraw e).Nonempty := ⟨trivial, trivial⟩
  intro z hz
  simp only [script, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hz
  rcases hz with ((((hz | ⟨_, _, rfl⟩) | ⟨_, _, rfl | rfl⟩) | hz) | ⟨i, hi, hz⟩) | hz
  · rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact message _ _ (by decide) | exact draw _
  · exact draw _
  · exact message _ _ (by decide)
  · exact draw _
  · rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact message _ _ (by decide) | exact draw _ | exact ⟨trivial, Nat.succ_pos 0⟩
  · simp only [roundSteps, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    rcases hz with (((hz | hz) | rfl | rfl) | ⟨j, hj, rfl⟩) | rfl | rfl
    · exact foldSteps_ok _ _ _ _ _ hz
    · split at hz <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      · rcases hz with rfl | rfl | rfl <;>
          first
          | exact message _ _ (by decide)
          | exact ⟨fun strict => absurd strict Bool.false_ne_true, trivial⟩
      · exact hz ▸ message _ _ (Nat.two_pow_pos _)
    · exact message _ _ (by decide)
    · exact draw _
    · exact ⟨lanes i hi j hj, trivial⟩
    · exact message _ _ (queries i hi)
    · exact draw _
  · exact foldSteps_ok _ _ _ _ _ hz

/-- A step without its content. -/
private def Step.blank : Step → Step
  | .absorb n _ => .absorb n fun _ => 0
  | .session n _ => .session n fun _ => 0
  | .draw _ _ => .draw (fun _ => True) 0

private theorem blocksAfter_blank : ∀ (steps : List Step) (b k : Nat),
    Tape.blocksAfter b k (steps.map Step.blank) = Tape.blocksAfter b k steps
  | [], _, _ => rfl
  | .absorb _ _ :: rest, _, _ | .session _ _ :: rest, _, _ => blocksAfter_blank rest _ _
  | .draw _ _ :: rest, b, k => by
    simp only [List.map_cons, Step.blank, Tape.blocksAfter, blocksAfter_blank rest]

/-- The layout and the schedule fix how many blocks a transcript has. -/
theorem script_blocks {strict strict' : Bool} (l : Layout) (s : WhirSchedule) {head head' : Nat → Ef}
    {π π' : VerifierProof} {run run' : Run} {x y x' y' : Ef} :
    Tape.blocksAfter 0 4 (script strict l s head π run x y) =
      Tape.blocksAfter 0 4 (script strict' l s head' π' run' x' y') := by
  rw [← blocksAfter_blank, ← blocksAfter_blank (script strict' ..)]
  refine congrArg _ ?_
  have round (i : Nat) : (roundSteps strict s π run i).map Step.blank =
      (roundSteps strict' s π' run' i).map Step.blank := by
    unfold roundSteps
    split <;> simp only [foldSteps, anyDraw, List.map_append, List.map_flatMap, List.map_cons,
      List.map_nil, List.map_map, Function.comp_def, Step.blank]
  simp only [script, foldSteps, anyDraw, List.map_append, List.map_flatMap, List.map_cons,
    List.map_nil, List.map_map, Function.comp_def, Step.blank, round]

/-- The statement and the zerocheck: with witnesses for the inverses of the denominators, the
recursive equation is the native one, and no public word is at a pole. -/
theorem zerocheck_equation_iff (l : Layout) (restarts : List Nat) (program words : Nat → Ef)
    (π : VerifierProof) (run : Run) :
    (∃ inverse : Nat → Ef,
      (∀ i < 9, (Bus.publicTerm words i).den run.beta run.gamma * inverse i = 1) ∧
      rowValue l restarts program π run (sumTo inverse 9) =
        RecursiveVerifier.zerocheck run.rho run.point π.zerocheck l.rowLog) ↔
    (∀ i < 9, (Bus.publicTerm words i).den run.beta run.gamma ≠ 0) ∧
      rowValue l restarts program π run (Bus.publicSum run.beta run.gamma words) =
        Verifier.zerocheck run.rho run.point π.zerocheck l.rowLog := by
  rw [zerocheck_matches_native]
  constructor
  · intro ⟨inverse, one, equation⟩
    have ne : ∀ i < 9, (Bus.publicTerm words i).den run.beta run.gamma ≠ 0 := fun i hi =>
      Ef.exists_inverse_iff.1 ⟨_, one i hi⟩
    refine ⟨ne, equation ▸ congrArg _ (sumTo_congr fun i hi => ?_)⟩
    have left := one i hi
    have right := Ef.mul_inv_cancel (ne i hi)
    generalize (Bus.publicTerm words i).den run.beta run.gamma = d at *
    grobner
  · exact fun ⟨ne, equation⟩ => ⟨_, fun i hi => Ef.mul_inv_cancel (ne i hi), equation⟩

/-- `Checks false` with the two checks that it lacks are all checks of the model. -/
theorem Verifier.Checks.strict {l : Layout} {restarts : List Nat} {s : WhirSchedule}
    {description program : Digest} {words : Nat → Fp} {π : VerifierProof} {run : Run}
    (h : Checks false l restarts s description program words π run) (regular : Regular s π run) :
    Checks true l restarts s description program words π run :=
  { h with
    transcript := (script_sharper regular.ood).runs h.transcript
    canonical := fun _ => regular.canonical }

/-- The rows of `Checks::outside` accept exactly the points that the native filter does. -/
theorem outside_rows_iff {degree domain : Nat} (order : degree ≤ domain) {x : Ef} :
    RecursiveVerifier.Outside degree domain x ↔ outside true degree domain x := by
  have low : (∃ inverse, (pow2 x degree - 1) * inverse = 1) ↔ x ^ 2 ^ degree ≠ 1 := by
    rw [Ef.exists_inverse_iff, pow2_eq]
    exact not_congr ⟨Ef.sub_eq_zero, fun e => by rw [e, Ef.sub_self]⟩
  have high : (∃ inverse, (pow2 (pow2 x degree) (domain - degree) -
      Ef.ofBase (7 ^ 2 ^ domain)) * inverse = 1) ↔ x ^ 2 ^ domain ≠ 7 ^ 2 ^ domain := by
    rw [Ef.exists_inverse_iff, pow2_eq, pow2_eq, ← pow_mul, ← Nat.pow_add,
      Nat.add_sub_cancel' order, Ef.ofBase_pow, Ef.ofBase_ofNat]
    exact not_congr ⟨Ef.sub_eq_zero, fun e => by rw [e, Ef.sub_self]⟩
  exact ⟨fun h _ => ⟨low.1 h.subgroup, high.1 h.coset⟩, fun h =>
    have ⟨subgroup, coset⟩ := h rfl
    ⟨order, low.2 subgroup, high.2 coset⟩⟩

/-- With either kind of check for base elements, the additional rows say exactly that the
proof is `Regular`. The order of the exponents is a fact about the schedule. -/
theorem check_rows_iff_regular (check : BaseCheck) {s : WhirSchedule} {π : VerifierProof}
    {run : Run} (order : ∀ i, i + 1 < s.rounds →
      s.logDegree - FOLD_LOG * (i + 1) ≤ s.domain (i + 1)) :
    RecursiveVerifier.CheckRows check s π run ↔ Regular s π run := by
  have base {x : Ef} := check.holds_iff (x := x)
  constructor
  · intro h
    exact {
      canonical :=
        { mainRoot := base.1 h.mainRoot
          mainFirst := base.1 h.mainFirst
          auxRoot := base.1 h.auxRoot
          auxFirst := base.1 h.auxFirst
          root := fun i hi pos => base.1 (h.root i hi pos)
          nonce := fun i hi => base.1 (h.nonce i hi) }
      ood := fun i hi => (outside_rows_iff (order i hi)).1 (h.ood i hi) }
  · intro ⟨h, ood⟩
    exact {
      mainRoot := base.2 h.mainRoot
      mainFirst := base.2 h.mainFirst
      auxRoot := base.2 h.auxRoot
      auxFirst := base.2 h.auxFirst
      root := fun i hi pos => base.2 (h.root i hi pos)
      nonce := fun i hi => base.2 (h.nonce i hi)
      ood := fun i hi => (outside_rows_iff (order i hi)).2 (ood i hi) }

/-- **Legacy programs only**: those that verify a proof without a policy `AGG_*`, such as the
fixed core. They do not have the rows of `CheckRows`. They make the checks of the native
verifier for the statement in their cells, except for two. They take the first point out of the
domain, whatever it is, and do not constrain all cells that Rust decodes as base elements. A
proof that also passes these two satisfies `Accepts`. -/
theorem legacy_recursive_verifier_sound {l : Layout} {restarts : List Nat} {s : WhirSchedule}
    {description program : Digest} {words : Nat → Fp} {a : Assignment} {c : VerifierCells}
    {π : VerifierProof} {run : Run}
    (h : RecursiveVerifier.Satisfies l restarts s description a c
      (fun i => Ef.ofBase (program.lane i)) (fun i => Ef.ofBase (words i)) π run) :
    Checks false l restarts s description program words π run ∧
      (Regular s π run → Accepts l restarts s description program words π) := by
  suffices checks : Checks false l restarts s description program words π run from
    ⟨checks, fun regular => ⟨run, checks.strict regular⟩⟩
  have ⟨rows, sponge⟩ := h
  have ⟨work, lanes, tables, rounds, terminal⟩ := whir_matches_native rows
  have ⟨poles, zerocheck⟩ := (zerocheck_equation_iff ..).1 rows.zerocheck
  have wf := rows.fits.schedule
  have transcript := tape_runs_sponge rows.tape sponge
    (script_ok (fun i hi => (wf.2.2.2.2.2.2.2 i hi).1) lanes)
  rw [RecursiveVerifier.steps, aux_value_matches_native, horner_matches_native] at transcript
  exact {
    fits := rows.fits
    transcript
    canonical := fun strict => absurd strict Bool.false_ne_true
    poles, zerocheck, work, tables, rounds, terminal }

/-- The recursive verifier with the rows of `CheckRows` makes all checks of the native one for
the statement in its cells, whatever the proof is. So `Accepts` holds, the model with expanded
paths and without skips. Its docstring has the two conditions under which the native Rust verifier
accepts such a proof. -/
theorem recursive_verifier_sound {check : BaseCheck} {l : Layout} {restarts : List Nat}
    {s : WhirSchedule} {description program : Digest} {words : Nat → Fp} {a : Assignment}
    {c : VerifierCells} {π : VerifierProof} {run : Run}
    (h : RecursiveVerifier.Satisfies l restarts s description a c
      (fun i => Ef.ofBase (program.lane i)) (fun i => Ef.ofBase (words i)) π run)
    (rows : RecursiveVerifier.CheckRows check s π run) :
    Checks true l restarts s description program words π run ∧
      Accepts l restarts s description program words π :=
  have regular := (check_rows_iff_regular check fun i hi => (rows.ood i hi).order).1 rows
  have checks := (legacy_recursive_verifier_sound h).1.strict regular
  ⟨checks, run, checks⟩

end

end Rvm
