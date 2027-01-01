import Rvm.Reflect.Combinators

/-! Replaying the queries of a compiled verifier.

`Circuit::work` and `Circuit::index` are digit rows, and `Circuit::query` is a fold of two
rows. Folds are never shared and follow each other, so no evidence names them: a function
gives the position of each one. The check compares all cells of a fold with the ones of its
query: the folding coins, the value, the index from the digit row, the generator of the
domain, the batching coin and both cells of each root.

That a fold authenticates its leaf is part of `FullProgram.Realizes`. So the conclusion
`checkQueries_sound` has opened leaves with their paths, for every query of every round. -/
noncomputable section

namespace Rvm.Reflect

open Replay
open Lean.Grind (Semiring)
open WhirSchedule (FOLD_LOG)

/-- Where the rows of a verifier are in the program: folds and equality rows by their
position in their block. -/
structure RowCells where
  /-- The base fold of query `j` in round zero. -/
  table : Nat → Nat
  /-- The extension fold of query `j` in round `i > 0`. -/
  round : Nat → Nat → Nat
  /-- Equality row `k` for claim `t` of round `i`. -/
  equality : Nat → Nat → Nat → Nat

section
variable (p : FullProgram) (l : Layout)

/-- Base fold `k` of the program. -/
def baseFoldAt (k : Nat) : Option BaseFoldRow :=
  baseFoldFields (p.chunkAt (2 * k)) (p.chunkAt (2 * k + 1))
/-- Extension fold `k` of the program. -/
def extFoldAt (k : Nat) : Option FoldRow :=
  foldFields (p.chunkAt (2 * (l.baseFolds + k))) (p.chunkAt (2 * (l.baseFolds + k) + 1))
/-- Equality row `k` of the program. -/
def equalityAt (k : Nat) : EqualityRow := equalityLane (p.chunkAt (l.equalityRow + k))

/-- The cells of a verifier with the rows that the program has at these positions. -/
def verifierCells (input output coins : Nat) (rows : RowCells) : VerifierCells where
  input := input
  output := output
  coins := coins
  tables j := (baseFoldAt p (rows.table j)).getD ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  rounds i j := (extFoldAt p l (rows.round i j)).getD ⟨0, 0, 0, 0, 0, 0, 0⟩
  equality i t k := equalityAt p l (rows.equality i t k)

/-! ## The check -/

/-- `Circuit::work`. -/
def checkWork (cell width : Nat) : Replay Unit := do
  let _ ← takeDigit p l fun d =>
    Nat.beq d.input cell && Nat.beq d.output 0 && Nat.beq d.width width

/-- `Circuit::index` for the cells `query j, …, query (j + n - 1)`. The result has the cells of
the indices. -/
def checkIndices (query : Nat → Nat) (width : Nat) : Nat → Nat → Replay (List Nat)
  | 0, _ => pure []
  | n + 1, j => do
    let index ← force (query j) fun cell =>
      takeDigit p l fun d => Nat.beq d.input cell && Nat.beq d.width width
    let rest ← force (j + 1) (checkIndices query width n)
    pure (index :: rest)

/-- The base fold at position `k` is query `j` of round zero. -/
def tableCheck (π : ProofCells) (run : RunCells) (coins generator index j k : Nat) : Bool :=
  Nat.blt k l.baseFolds &&
    match baseFoldAt p k with
    | some f => Nat.beq f.coins coins && Nat.beq f.value (run.value 0 j) && Nat.beq f.index index &&
        Nat.beq f.generator generator && Nat.beq f.batch run.batch &&
        Nat.beq f.digest₀ π.auxRoot.1 && Nat.beq (f.digest₀ + 1) π.auxRoot.2 &&
        Nat.beq f.digest₁ π.mainRoot.1 && Nat.beq (f.digest₁ + 1) π.mainRoot.2
    | none => false

/-- The extension fold at position `k` is query `j` of round `i`. -/
def roundCheck (π : ProofCells) (run : RunCells) (i coins generator levels index j k : Nat) : Bool :=
  Nat.blt k l.extFolds &&
    match extFoldAt p l k with
    | some f => Nat.beq f.coins coins && Nat.beq f.value (run.value i j) && Nat.beq f.index index &&
        Nat.beq f.generator generator && Nat.beq f.digest (π.root i).1 &&
        Nat.beq (f.digest + 1) (π.root i).2 && Nat.beq f.permutations (4 + levels)
    | none => false

/-- The test holds for every index with its position, from position `j` on. -/
def eachIndex (test : Nat → Nat → Bool) : List Nat → Nat → Bool
  | [], _ => true
  | index :: rest, j => test index j && force (j + 1) (eachIndex test rest)

/-- A generator of the subgroup of order `2^log`, as a numeral. -/
def generatorOf (log : Nat) : Nat := powMod 64 7 (18446744069414584320 / 2 ^ log) 1

/-- The work, the indices and the folds of round `i`. The folding coins start at `coins`. -/
def checkRoundQueries (s : WhirSchedule) (π : ProofCells) (run : RunCells) (coins : Nat)
    (rows : RowCells) (i : Nat) : Replay Unit := do
  force (run.work i) fun cell => force (s.work i / 2) (checkWork p l cell)
  let generator ← checkConst p l (generatorOf (s.domain i))
  force (s.levels i) fun levels => force (coins + FOLD_LOG * i) fun coins => do
    let indices ← checkIndices p l (run.query i) levels (s.queryCount i) 0
    require (eachIndex (fun index j =>
      bif Nat.beq i 0 then tableCheck p l π run coins generator index j (rows.table j)
      else roundCheck p l π run i coins generator levels index j (rows.round i j)) indices 0)

/-- All rounds from round `i` on. -/
def checkQueriesFrom (s : WhirSchedule) (π : ProofCells) (run : RunCells) (coins : Nat)
    (rows : RowCells) : Nat → Nat → Replay Unit
  | 0, _ => pure ()
  | n + 1, i => do
    checkRoundQueries p l s π run coins rows i
    force (i + 1) (checkQueriesFrom s π run coins rows n)

/-- The queries of all rounds. -/
def checkQueries (s : WhirSchedule) (π : ProofCells) (run : RunCells) (coins : Nat)
    (rows : RowCells) : Replay Unit := checkQueriesFrom p l s π run coins rows s.rounds 0

end

/-! ## Soundness -/

section
variable {p : FullProgram} {l : Layout} {words : Nat → Fp} {a : Assignment}

private theorem blt_iff {m n : Nat} : Nat.blt m n = true ↔ m < n :=
  ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

private theorem beq_iff {m n : Nat} : Nat.beq m n = true ↔ m = n :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl m⟩

theorem base_fold_at_opens (h : p.Realizes l words a) {k : Nat} (hk : k < l.baseFolds)
    {f : BaseFoldRow} (e : baseFoldAt p k = some f) : ∃ path₀ path₁, f.Opens a path₀ path₁ := by
  obtain ⟨f', decode, opens⟩ := h.baseFolds k hk
  obtain rfl := Option.some.inj ((base_fold_fields_sound e).symm.trans decode)
  exact opens

theorem ext_fold_at_opens (h : p.Realizes l words a) {k : Nat} (hk : k < l.extFolds)
    {f : FoldRow} (e : extFoldAt p l k = some f) : ∃ blocks path, f.Opens a blocks path := by
  obtain ⟨f', decode, opens⟩ := h.extFolds k hk
  obtain rfl := Option.some.inj ((fold_fields_sound e).symm.trans decode)
  exact opens

theorem equality_at_holds (h : p.Realizes l words a) {k : Nat} (hk : k < l.equality) :
    (equalityAt p l k).Holds a := h.equality k hk

theorem value_generator (log : Nat) : value (generatorOf log) = Ef.ofBase (subgroup log) := by
  have small : 18446744069414584320 / 2 ^ log < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)
  rw [value, generatorOf, powMod_eq 64 _ _ _ small]
  show Ef.ofBase (1 * 7 ^ ((P - 1) / 2 ^ log)) = _
  rw [Semiring.one_mul, subgroup]

theorem checkWork_sound (h : p.Realizes l words a) (cell width : Nat) :
    (checkWork p l cell width).Ensures fun _ => Digits.Work (a cell) width := by
  refine (takeDigit_sound h _).bind fun _ ⟨d, holds, ok, _⟩ => .pure ?_
  simp only [Bool.and_eq_true, beq_iff] at ok
  obtain ⟨⟨input, output⟩, size⟩ := ok
  have holds : Digits.Check _ _ _ := holds
  rw [input, output, size, realizes_zero h] at holds
  exact holds

theorem checkIndices_sound (h : p.Realizes l words a) (query : Nat → Nat) (width : Nat) : ∀ n j,
    (checkIndices p l query width n j).Ensures fun cs => cs.length = n ∧
      ∀ i < n, Digits.Check (a (query (j + i))) (at' a cs i) width
  | 0, _ => .pure ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | n + 1, j => by
    simp only [checkIndices, force_eq]
    refine (takeDigit_sound h _).bind fun index ⟨d, holds, ok, out⟩ => ?_
    refine (checkIndices_sound h query width n (j + 1)).bind fun rest ⟨size, all⟩ => .pure
      ⟨by rw [List.length_cons, size], fun i hi => ?_⟩
    simp only [Bool.and_eq_true, beq_iff] at ok
    cases i with
    | zero =>
      have holds : Digits.Check _ _ _ := holds
      rw [ok.1, ok.2, ← out] at holds
      exact holds
    | succ i =>
      have := all i (Nat.lt_of_succ_lt_succ hi)
      rw [show j + 1 + i = j + (i + 1) by omega] at this
      exact this

private theorem each_index {test : Nat → Nat → Bool} : ∀ {cs : List Nat} {j : Nat},
    eachIndex test cs j = true → ∀ i < cs.length, test (nth 0 cs i) (j + i) = true
  | [], _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | c :: cs, j, e, i, hi => by
    rw [eachIndex, force_eq, Bool.and_eq_true] at e
    cases i with
    | zero => exact e.1
    | succ i =>
      have := each_index e.2 i (Nat.lt_of_succ_lt_succ hi)
      rwa [show j + 1 + i = j + (i + 1) by omega] at this

/-- Query `j` of round zero has this fold: the statement of `RecursiveVerifier.Rows.tables`,
with the paths and the leaves for some opening of each table. -/
def TableRow (s : WhirSchedule) (a : Assignment) (π : ProofCells) (run : RunCells) (f : BaseFoldRow)
    (j : Nat) (aux main : Opening Fp) : Prop :=
  RecursiveVerifier.QueryCells s a (run.run a) f.coins f.value f.index f.generator 0 j ∧
    a f.batch = a run.batch ∧
    ((a f.digest₀, a (f.digest₀ + 1)) = (a π.auxRoot.1, a π.auxRoot.2) ∧
      (a f.digest₁, a (f.digest₁ + 1)) = (a π.mainRoot.1, a π.mainRoot.2)) ∧
    f.Opens a aux.path main.path ∧
    ∀ k < 16, aux.leaf k = baseLeaf a f.leaf₀ k ∧ main.leaf k = baseLeaf a f.leaf₁ k

/-- Query `j` of round `i` has this fold: the statement of `RecursiveVerifier.Rows.rounds`. -/
def RoundRow (s : WhirSchedule) (a : Assignment) (π : ProofCells) (run : RunCells) (f : FoldRow)
    (i j : Nat) (o : Opening Ef) : Prop :=
  RecursiveVerifier.QueryCells s a (run.run a) f.coins f.value f.index f.generator i j ∧
    (a f.digest, a (f.digest + 1)) = (a (π.root i).1, a (π.root i).2) ∧
    f.permutations = 4 + s.levels i ∧ (∃ blocks, f.Opens a blocks o.path) ∧
    ∀ k < 16, o.leaf k = a (f.leaf + k)

/-- The cell with the fold of query `j` of round `i`. Its point is the next cell. -/
def foldCell (c : VerifierCells) (i j : Nat) : Nat :=
  if i = 0 then (c.tables j).value else (c.rounds i j).value

/-- The work of round `i`, and an opening for each of its queries. -/
def RoundHolds (s : WhirSchedule) (a : Assignment) (π : ProofCells)
    (run : RunCells) (c : VerifierCells) (i : Nat) : Prop :=
  Digits.Work (a (run.work i)) (s.work i / 2) ∧
    (i = 0 → ∀ j < s.queryCount 0, ∃ aux main, TableRow s a π run (c.tables j) j aux main) ∧
    (0 < i → ∀ j < s.queryCount i, ∃ o, RoundRow s a π run (c.rounds i j) i j o) ∧
    ∀ j < s.queryCount i, foldCell c i j = run.value i j

theorem checkRoundQueries_sound (h : p.Realizes l words a) (s : WhirSchedule) (π : ProofCells)
    (run : RunCells) (input output : Nat) {coins : Nat} (rows : RowCells) {i : Nat}
    (copies : ∀ k < FOLD_LOG, a (coins + (FOLD_LOG * i + k)) = (run.run a).coin (FOLD_LOG * i + k)) :
    (checkRoundQueries p l s π run coins rows i).Ensures fun _ =>
      RoundHolds s a π run (verifierCells p l input output coins rows) i := by
  simp only [checkRoundQueries, force_eq]
  refine (checkWork_sound h _ _).bind fun _ work => ?_
  refine (checkConst_sound h _).bind fun generator g => ?_
  refine (checkIndices_sound h _ _ _ 0).bind fun indices ⟨size, digits⟩ => ?_
  refine (ensures_require _).mono fun _ all => ?_
  unfold Denotes at g
  rw [value_generator] at g
  have each := each_index all
  rw [size] at each
  have cells {f : Nat} (j : Nat) (hj : j < s.queryCount i) {coins' value : Nat}
      (c : coins' = coins + FOLD_LOG * i) (v : value = run.value i j)
      (x : f = nth 0 indices j) : RecursiveVerifier.QueryCells s a (run.run a) coins' value f
        generator i j := by
    refine ⟨?_, g, fun k hk => ?_, by rw [v]; rfl⟩
    · have := digits j hj
      rw [Nat.zero_add] at this
      rw [x]
      exact this
    · rw [c, Nat.add_assoc]
      exact copies k hk
  suffices (i = 0 → ∀ j < s.queryCount 0, ∃ aux main, TableRow s a π run
        ((verifierCells p l input output coins rows).tables j) j aux main ∧
          ((verifierCells p l input output coins rows).tables j).value = run.value 0 j) ∧
      (0 < i → ∀ j < s.queryCount i, ∃ o, RoundRow s a π run
        ((verifierCells p l input output coins rows).rounds i j) i j o ∧
          ((verifierCells p l input output coins rows).rounds i j).value = run.value i j) by
    refine ⟨work, fun zero j hj => ?_, fun pos j hj => ?_, fun j hj => ?_⟩
    · obtain ⟨aux, main, row, _⟩ := this.1 zero j hj
      exact ⟨aux, main, row⟩
    · obtain ⟨o, row, _⟩ := this.2 pos j hj
      exact ⟨o, row⟩
    · unfold foldCell
      by_cases zero : i = 0
      · subst zero
        obtain ⟨_, _, _, same⟩ := this.1 rfl j hj
        exact same
      · rw [ite_eq_right zero]
        obtain ⟨_, _, same⟩ := this.2 (Nat.pos_of_ne_zero zero) j hj
        exact same
  refine ⟨fun zero j hj => ?_, fun pos j hj => ?_⟩
  · subst zero
    have := each j hj
    rw [Nat.zero_add] at this
    have this : tableCheck p l π run _ generator (nth 0 indices j) j (rows.table j) = true := this
    unfold tableCheck at this
    rw [Bool.and_eq_true] at this
    obtain ⟨lt, ok⟩ := this
    split at ok
    · next f e =>
      simp only [Bool.and_eq_true, beq_iff] at ok
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨c, v⟩, x⟩, gen⟩, batch⟩, d₀⟩, d₁⟩, d₂⟩, d₃⟩ := ok
      obtain ⟨path₀, path₁, opens⟩ := base_fold_at_opens h (blt_iff.1 lt) e
      have row : (verifierCells p l input output coins rows).tables j = f := by
        show (baseFoldAt p (rows.table j)).getD _ = f
        rw [e]
        rfl
      rw [row]
      exact ⟨⟨baseLeaf a f.leaf₀, path₀⟩, ⟨baseLeaf a f.leaf₁, path₁⟩, ⟨gen ▸ cells j hj c v x,
        by rw [batch], ⟨by rw [d₁, d₀], by rw [d₃, d₂]⟩, opens, fun k _ => ⟨rfl, rfl⟩⟩, v⟩
    · cases ok
  · have := each j hj
    rw [Nat.zero_add, show Nat.beq i 0 = false from
      Bool.eq_false_iff.2 fun e => Nat.ne_of_gt pos (beq_iff.1 e), Bool.cond_false] at this
    unfold roundCheck at this
    rw [Bool.and_eq_true] at this
    obtain ⟨lt, ok⟩ := this
    split at ok
    · next f e =>
      simp only [Bool.and_eq_true, beq_iff] at ok
      obtain ⟨⟨⟨⟨⟨⟨c, v⟩, x⟩, gen⟩, d₀⟩, d₁⟩, size'⟩ := ok
      obtain ⟨blocks, path, opens⟩ := ext_fold_at_opens h (blt_iff.1 lt) e
      have row : (verifierCells p l input output coins rows).rounds i j = f := by
        show (extFoldAt p l (rows.round i j)).getD _ = f
        rw [e]
        rfl
      rw [row]
      exact ⟨⟨fun k => a (f.leaf + k), path⟩, ⟨gen ▸ cells j hj c v x, by rw [d₁, d₀], size',
        ⟨blocks, opens⟩, fun k _ => rfl⟩, v⟩
    · cases ok

private theorem checkQueriesFrom_sound (h : p.Realizes l words a) (s : WhirSchedule)
    (π : ProofCells) (run : RunCells) (input output : Nat) {coins : Nat} (rows : RowCells) : ∀ n i,
    (∀ b < FOLD_LOG * (i + n), a (coins + b) = (run.run a).coin b) →
    (checkQueriesFrom p l s π run coins rows n i).Ensures fun _ => ∀ k < n,
      RoundHolds s a π run (verifierCells p l input output coins rows) (i + k)
  | 0, _, _ => .pure fun _ hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, i, copies => by
    simp only [checkQueriesFrom, force_eq]
    have fold : FOLD_LOG = 4 := rfl
    refine (checkRoundQueries_sound h s π run input output rows
      fun k hk => copies _ (by rw [fold] at *; omega)).bind fun _ first => ?_
    refine (checkQueriesFrom_sound h s π run input output rows n (i + 1)
      fun b hb => copies b (by rw [fold] at *; omega)).mono fun _ all k hk => ?_
    cases k with
    | zero => exact first
    | succ k =>
      have := all k (Nat.lt_of_succ_lt_succ hk)
      rwa [show i + 1 + k = i + (k + 1) by omega] at this

/-- The fields `work`, `tables` and `rounds` of `RecursiveVerifier.Rows`, for some opened leaves,
and the addresses of the folded values, which `checkEquality_sound` needs. `checkCoins` shows
`copies`. -/
theorem checkQueries_sound (h : p.Realizes l words a) (s : WhirSchedule) (π : ProofCells)
    (run : RunCells) (input output : Nat) {coins : Nat} (rows : RowCells)
    (folds : FOLD_LOG * s.rounds ≤ s.logDegree)
    (copies : ∀ b < s.logDegree, a (coins + b) = (run.run a).coin b) :
    (checkQueries p l s π run coins rows).Ensures fun _ =>
      let c := verifierCells p l input output coins rows
      (∀ i < s.rounds, Digits.Work ((run.run a).work i) (s.work i / 2)) ∧
      (∀ i < s.rounds, ∀ j < s.queryCount i, foldCell c i j = run.value i j) ∧
      ∃ o : Openings, (∀ j < s.queryCount 0, 0 < s.rounds →
          TableRow s a π run (c.tables j) j ((π.proof a o).auxOpening j) ((π.proof a o).mainOpening j)) ∧
        ∀ i < s.rounds, 0 < i → ∀ j < s.queryCount i,
          RoundRow s a π run (c.rounds i j) i j ((π.proof a o).opening i j) := by
  refine (checkQueriesFrom_sound h s π run input output rows s.rounds 0 fun b hb => copies b (by
    rw [Nat.zero_add] at hb
    omega)).mono fun _ all => ?_
  have all (i : Nat) (hi : i < s.rounds) := Nat.zero_add i ▸ all i hi
  refine ⟨fun i hi => (all i hi).1, fun i hi => (all i hi).2.2.2, ?_⟩
  -- Each query has an opening. This takes one for each, also where there is no query.
  have tables (j : Nat) : ∃ o : Opening Fp × Opening Fp, j < s.queryCount 0 → 0 < s.rounds →
      TableRow s a π run ((verifierCells p l input output coins rows).tables j) j o.1 o.2 := by
    by_cases hj : j < s.queryCount 0 ∧ 0 < s.rounds
    · obtain ⟨aux, main, row⟩ := (all 0 hj.2).2.1 rfl j hj.1
      exact ⟨(aux, main), fun _ _ => row⟩
    · exact ⟨default, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ hj⟩
  have rounds (i j : Nat) : ∃ o : Opening Ef, i < s.rounds → 0 < i → j < s.queryCount i →
      RoundRow s a π run ((verifierCells p l input output coins rows).rounds i j) i j o := by
    by_cases hj : i < s.rounds ∧ 0 < i ∧ j < s.queryCount i
    · obtain ⟨o, row⟩ := (all i hj.1).2.2.1 hj.2.1 j hj.2.2
      exact ⟨o, fun _ _ _ => row⟩
    · exact ⟨default, fun h₁ h₂ h₃ => absurd ⟨h₁, h₂, h₃⟩ hj⟩
  exact ⟨⟨fun j => (Classical.choose (tables j)).1, fun j => (Classical.choose (tables j)).2,
      fun i j => Classical.choose (rounds i j)⟩,
    fun j hj pos => Classical.choose_spec (tables j) hj pos,
    fun i hi pos j hj => Classical.choose_spec (rounds i j) hi pos hj⟩

end

end Rvm.Reflect
