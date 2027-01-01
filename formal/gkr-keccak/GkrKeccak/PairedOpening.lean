import GkrKeccak.RingSwitch

/-!
The paired opening of `verify_batched` in `core/leanpcs/src/verify.rs`. Two claims `A(p) = vA`
and `B(q) = vB` share one chain. The prover sends the cross values `A(q)` and `B(p)`, then the
transcript draws `gamma` and `eta`. The chain opens `A + gamma B` against the weight
`eq(p, ·) + eta eq(q, ·)` and the target `vA + gamma B(p) + eta (A(q) + gamma vB)`.

If the words decode to values with `A(p) ≠ vA` or `B(q) ≠ vB`, then the opened value equals the
target for at most `2 |E| - 1` of the `|E|^2` draws, whatever cross values were sent before. These
are two root events of degree one, one in `gamma` and one in `eta`. Composed with a line exception
of `2^depth / |E|` for `A + gamma B` at level zero, which is an assumption here, and the error of
the single opening, a false paired claim passes with probability at most
`single + (2^depth + 2) / |E|`. This module is constructive.
-/
namespace GkrKeccak.PairedOpening
open ZK ZK.BinarySpace ZK.Char2Field Piop RingSwitch

variable {E : Type} [Char2Field E]

/-- `target = a.value + gamma * cross_ba + eta * (cross_ab + gamma * b.value)`. -/
def pairedTarget (vA vB crossAB crossBA gamma eta : E) : E :=
  vA + gamma * crossBA + eta * (crossAB + gamma * vB)

/-- The value of `A + gamma B` against `eq(p, ·) + eta eq(q, ·)`, from the four values
`A(p), A(q), B(p), B(q)`. -/
def pairedEval (aP aQ bP bQ gamma eta : E) : E :=
  (aP + gamma * bP) + eta * (aQ + gamma * bQ)

/-- The opened functional of the combined word is `pairedEval` of the four evaluations, for any
list of points, words and weights. -/
theorem pairedEval_functional {U : Type} (us : List U) (A B P Q : U → E) (gamma eta : E) :
    lsum us (fun u => (A u + gamma * B u) * (P u + eta * Q u)) =
      pairedEval (lsum us fun u => A u * P u) (lsum us fun u => A u * Q u)
        (lsum us fun u => B u * P u) (lsum us fun u => B u * Q u) gamma eta := by
  induction us with
  | nil =>
    show (0 : E) = (0 + gamma * 0) + eta * (0 + gamma * 0)
    simp only [mul_zero, add_zero]
  | cons u us ih =>
    show _ + lsum us _ = ((A u * P u + lsum us _) + gamma * (B u * P u + lsum us _)) +
      eta * ((A u * Q u + lsum us _) + gamma * (B u * Q u + lsum us _))
    rw [ih, pairedEval]
    simp only [mul_add, add_mul]
    ac_rfl

/-- Completeness: honest cross values give the target for every `gamma` and `eta`. -/
theorem paired_complete {aP aQ bP bQ vA vB crossAB crossBA : E} (hA : aP = vA) (hB : bQ = vB)
    (hAB : aQ = crossAB) (hBA : bP = crossBA) (gamma eta : E) :
    pairedEval aP aQ bP bQ gamma eta = pairedTarget vA vB crossAB crossBA gamma eta := by
  subst hA hB hAB hBA
  rfl

/-- The check is a polynomial of degree at most one in `gamma` and in `eta`, in the differences from
the claimed values. -/
theorem paired_diff_factor (aP aQ bP bQ vA vB crossAB crossBA gamma eta : E) :
    pairedEval aP aQ bP bQ gamma eta = pairedTarget vA vB crossAB crossBA gamma eta ↔
      ((aP + vA) + gamma * (bP + crossBA)) +
        eta * ((aQ + crossAB) + gamma * (bQ + vB)) = 0 := by
  rw [eq_iff_add_eq_zero]
  suffices e : pairedEval aP aQ bP bQ gamma eta + pairedTarget vA vB crossAB crossBA gamma eta =
      ((aP + vA) + gamma * (bP + crossBA)) + eta * ((aQ + crossAB) + gamma * (bQ + vB)) by
    rw [e]
  simp only [pairedEval, pairedTarget, mul_add]
  ac_rfl

variable [DecidableEq E]

/-- The draws `(gamma, eta)` for which the opened value matches the target. -/
def pairedBad (aP aQ bP bQ vA vB crossAB crossBA : E) (c : E × E) : Bool :=
  decide (pairedEval aP aQ bP bQ c.1 c.2 = pairedTarget vA vB crossAB crossBA c.1 c.2)

/-- The two tests of a false claim. The first is a nonzero polynomial of degree at most one in
`gamma`. If `A(p) ≠ vA`, it is the `eq(p, ·)` part, with a nonzero constant term. Otherwise
`B(q) ≠ vB`, and it is the `eq(q, ·)` part, with a nonzero coefficient of `gamma`. Where it does not
vanish, the check is a nonzero polynomial of degree at most one in `eta`. -/
def pairedStage (field : Space E) (aP aQ bP bQ vA vB crossAB crossBA : E)
    (h : aP ≠ vA ∨ bQ ≠ vB) : TwoStage (Space.prod field field) field where
  History := Unit
  histories := Space.unit
  split := ⟨fun c => ((), c), fun y => y.2, fun _ => rfl, fun _ => rfl⟩
  first _ := if aP = vA then [aQ + crossAB, bQ + vB] else [aP + vA, bP + crossBA]
  second _ gamma := [(aP + vA) + gamma * (bP + crossBA), (aQ + crossAB) + gamma * (bQ + vB)]
  first_size _ := by split <;> exact Nat.le_refl _
  first_nonzero _ := by
    split
    · next e =>
      intro all
      exact h.resolve_left (fun ne => ne e)
        ((eq_iff_add_eq_zero _ _).mpr (all _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    · next e =>
      intro all
      exact e ((eq_iff_add_eq_zero _ _).mpr (all _ List.mem_cons_self))
  second_size _ _ := Nat.le_refl _
  second_nonzero _ gamma ne := by
    split at ne
    · intro all
      apply ne
      rw [eval_pair]
      exact all _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · intro all
      apply ne
      rw [eval_pair]
      exact all _ List.mem_cons_self

private theorem pairedStage_covers (field : Space E) {aP aQ bP bQ vA vB crossAB crossBA : E}
    (h : aP ≠ vA ∨ bQ ≠ vB) :
    (pairedStage field aP aQ bP bQ vA vB crossAB crossBA h).Covers
      (pairedBad aP aQ bP bQ vA vB crossAB crossBA) := by
  intro _ gamma eta bad
  right
  show eval eta [_, _] = 0
  rw [eval_pair]
  exact (paired_diff_factor ..).mp (of_decide_eq_true bad)

/-- Exact count: a false paired claim passes for at most `2 |E| - 1` of the `|E|^2` draws of
`gamma` and `eta`, for any cross values fixed before them. -/
theorem paired_eval_bad_count (field : Space E) {aP aQ bP bQ vA vB crossAB crossBA : E}
    (h : aP ≠ vA ∨ bQ ≠ vB) :
    (Space.prod field field).points.countP (pairedBad aP aQ bP bQ vA vB crossAB crossBA) ≤
      2 * field.points.length - 1 := by
  have := (pairedStage field aP aQ bP bQ vA vB crossAB crossBA h).count_le _
    (pairedStage_covers field h)
  rwa [show (pairedStage field aP aQ bP bQ vA vB crossAB crossBA h).histories.points.length = 1
    from rfl, Nat.one_mul] at this

/-- The same as a fraction: at most `2 / |E|`, `1 / |E|` for `gamma` and `1 / |E|` for `eta`. -/
theorem paired_eval_bad_fraction (field : Space E) {aP aQ bP bQ vA vB crossAB crossBA : E}
    (h : aP ≠ vA ∨ bQ ≠ vB) :
    (Space.prod field field).points.countP (pairedBad aP aQ bP bQ vA vB crossAB crossBA) *
      field.points.length ≤ 2 * (Space.prod field field).points.length := by
  rw [Space.length_prod, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_trans (paired_eval_bad_count field h) (Nat.sub_le _ _))

/-- The root event form: one event of degree one in `gamma`, one in `eta`. Their union covers the
bad draws, and `roots_union_bound` charges `1 + 1 = 2`, the last term of `indexed_piop_degree`. -/
theorem paired_eval_root_events (field : Space E) {aP aQ bP bQ vA vB crossAB crossBA : E}
    (h : aP ≠ vA ∨ bQ ≠ vB) :
    ∃ events : List (RootEvent (Space.prod field field) field),
      events.map RootEvent.degree = [1, 1] ∧
      (∀ c, pairedBad aP aQ bP bQ vA vB crossAB crossBA c = true →
        events.any (fun e => e.bad c) = true) ∧
      (Space.prod field field).points.countP (pairedBad aP aQ bP bQ vA vB crossAB crossBA) *
        field.points.length ≤
          (events.map RootEvent.degree).sum * (Space.prod field field).points.length := by
  let t := pairedStage field aP aQ bP bQ vA vB crossAB crossBA h
  exact ⟨t.events, t.events_degree, t.events_cover _ (pairedStage_covers field h),
    t.union_bound _ (pairedStage_covers field h)⟩

/-! ## Composition with the opening -/

/-- The coins of a paired opening: `gamma`, `eta` and the draws of the opening that follow. -/
abbrev coins {R : Type} (field : Space E) (rest : Space R) : Space ((E × E) × R) :=
  Space.prod (Space.prod field field) rest

/-- The bad draws of `gamma` and `eta` on all coins: still at most `2 / |E|`. -/
theorem paired_batch_on_coins {R : Type} (field : Space E) (rest : Space R)
    {aP aQ bP bQ vA vB crossAB crossBA : E} (h : aP ≠ vA ∨ bQ ≠ vB) :
    (coins field rest).points.countP (fun ω => pairedBad aP aQ bP bQ vA vB crossAB crossBA ω.1) *
      field.points.length ≤ 2 * (coins field rest).points.length := by
  rw [coins, Space.countP_fst, Space.length_prod, Nat.mul_right_comm, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (paired_eval_bad_fraction field h)

/-- A false paired claim passes with probability at most `single + (2^depth + 2) / |E|`.

The reduction from acceptance to three events is a hypothesis: the line exception of
`A + gamma B` at level zero (`prox`), the bad draws of `gamma` and `eta` for the values that the two
words decode to, and the single opening of the combined word (`opening`). The counts of the first
and the third event, `prox` and `opening`, are hypotheses in units of `1 / |E|`. The unique decoding
bound of BCIKS20 gives `prox` its `2^depth`. The count of the second event, the batch, is proved. If the words are far from the code, the reduction need not use the
batching event, and any values with `aP ≠ vA` serve. -/
theorem paired_opening_error_bound {R : Type} (field : Space E) (rest : Space R)
    {aP aQ bP bQ vA vB crossAB crossBA : E} (h : aP ≠ vA ∨ bQ ≠ vB) (depth single : Nat)
    (accept prox opening : (E × E) × R → Bool)
    (reduction : ∀ ω, accept ω = true → prox ω = true ∨
      pairedBad aP aQ bP bQ vA vB crossAB crossBA ω.1 = true ∨ opening ω = true)
    (line : (coins field rest).points.countP prox * field.points.length ≤
      2 ^ depth * (coins field rest).points.length)
    (hopen : (coins field rest).points.countP opening * field.points.length ≤
      single * (coins field rest).points.length) :
    (coins field rest).points.countP accept * field.points.length ≤
      (single + (2 ^ depth + 2)) * (coins field rest).points.length := by
  have cover : (coins field rest).points.countP accept ≤
      (coins field rest).points.countP prox + (coins field rest).points.countP
        (fun ω => pairedBad aP aQ bP bQ vA vB crossAB crossBA ω.1) +
      (coins field rest).points.countP opening := by
    refine Nat.le_trans (List.countP_mono_left (q := fun ω =>
      (prox ω || pairedBad aP aQ bP bQ vA vB crossAB crossBA ω.1) || opening ω)
      fun ω _ hω => ?_) ?_
    · rcases reduction ω hω with e | e | e <;> simp [e]
    · exact Nat.le_trans (count_or _ _ _) (Nat.add_le_add_right (count_or _ _ _) _)
  have batched := paired_batch_on_coins field rest (aQ := aQ) (bP := bP)
    (crossAB := crossAB) (crossBA := crossBA) h
  refine Nat.le_trans (Nat.mul_le_mul_right _ cover) ?_
  rw [Nat.add_mul, Nat.add_mul]
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add line batched) hopen) (Nat.le_of_eq ?_)
  rw [Nat.add_mul, Nat.add_mul]
  exact Nat.add_comm _ _

/-- The same error split as in `indexed_piop_degree` and the pinned budgets of `PiopSoundness`:
the two roots in `gamma` and `eta` become root events of degree one on all coins, charged with the
algebraic degree, and the opening allowance keeps the line exception `2^depth` and the single
opening. Adding both gives `pairedErrorAt` of `formal/rvm`, `single + (2^depth + 2) / |E|`. -/
theorem paired_opening_root_split {R : Type} (field : Space E) (rest : Space R)
    {aP aQ bP bQ vA vB crossAB crossBA : E} (h : aP ≠ vA ∨ bQ ≠ vB) (depth single : Nat)
    (accept prox opening : (E × E) × R → Bool)
    (reduction : ∀ ω, accept ω = true → prox ω = true ∨
      pairedBad aP aQ bP bQ vA vB crossAB crossBA ω.1 = true ∨ opening ω = true)
    (line : (coins field rest).points.countP prox * field.points.length ≤
      2 ^ depth * (coins field rest).points.length)
    (hopen : (coins field rest).points.countP opening * field.points.length ≤
      single * (coins field rest).points.length) :
    ∃ events : List (RootEvent (coins field rest) field),
      events.map RootEvent.degree = [1, 1] ∧
      (∀ ω, accept ω = true → (prox ω || opening ω) = true ∨
        events.any (fun e => e.bad ω) = true) ∧
      (coins field rest).points.countP (fun ω => prox ω || opening ω) * field.points.length ≤
        (single + 2 ^ depth) * (coins field rest).points.length := by
  let t := pairedStage field aP aQ bP bQ vA vB crossAB crossBA h
  refine ⟨t.events.map (RootEvent.lift rest), rfl, fun ω hω => ?_, ?_⟩
  · rcases reduction ω hω with e | e | e
    · left; simp [e]
    · right
      have any := t.events_cover _ (pairedStage_covers field h) ω.1 e
      simpa only [List.any_map, Function.comp_def, RootEvent.lift_bad] using any
    · left; simp [e]
  · refine Nat.le_trans (Nat.mul_le_mul_right _ (count_or prox opening _)) ?_
    rw [Nat.add_mul, Nat.add_mul, Nat.add_comm (single * _)]
    exact Nat.add_le_add line hopen

end GkrKeccak.PairedOpening
