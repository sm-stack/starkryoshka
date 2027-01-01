import Rvm.Verifier
import Rvm.Reflect.Arithmetic

/-! Replaying the formulas of the recursive verifier.

Each function here is the loop of one Rust function of `core/rvm/src/recursion.rs` over
addresses, with the operations in the same order. Its theorem says that the output cell has
the value of the function with the same name in `RecursiveVerifier`. The proof is an
induction along the recursion of that function, so it holds for every size, and a check of a
large table costs the kernel one comparison for each row.

`ProofCells` and `RunCells` have the addresses of a proof and of the challenges. With an
assignment they give a `VerifierProof` and a `Run`, and the theorems are about those. -/
namespace Rvm.Reflect

open Replay
open Lean.Grind (Semiring)
open WhirSchedule (FOLD_LOG)

/-! ## Cells of a proof and of a run -/

/-- The cells of a proof on the input tape, without the opened leaves. -/
structure ProofCells where
  mainRoot : Nat × Nat
  mainFirst : Nat
  auxRoot : Nat × Nat
  auxFirst : Nat
  zerocheck : Nat → Nat → Nat
  main : Nat → Nat
  aux : Nat → Nat
  fold : Nat → Nat → Nat
  root : Nat → Nat × Nat
  answer : Nat → Nat
  closing : Nat → Nat
  nonce : Nat → Nat

/-- The opened leaves with their paths, which are not on the tape. -/
structure Openings where
  aux : Nat → Opening Fp
  main : Nat → Opening Fp
  round : Nat → Nat → Opening Ef

/-- The cells of the challenges. `value i j` is the fold of query `j` in round `i`. -/
structure RunCells where
  beta : Nat
  gamma : Nat
  alpha : Nat
  rho : Nat → Nat
  point : Nat → Nat
  eta : Nat
  batch : Nat
  scale : Nat
  coin : Nat → Nat
  ood : Nat → Nat
  work : Nat → Nat
  query : Nat → Nat → Nat
  value : Nat → Nat → Nat
  mix : Nat → Nat

/-- The proof that the cells have. -/
def ProofCells.proof (c : ProofCells) (a : Assignment) (o : Openings) : VerifierProof where
  mainRoot := (a c.mainRoot.1, a c.mainRoot.2)
  mainFirst := a c.mainFirst
  auxRoot := (a c.auxRoot.1, a c.auxRoot.2)
  auxFirst := a c.auxFirst
  zerocheck i j := a (c.zerocheck i j)
  main i := a (c.main i)
  aux i := a (c.aux i)
  fold i j := a (c.fold i j)
  root i := (a (c.root i).1, a (c.root i).2)
  answer i := a (c.answer i)
  closing i := a (c.closing i)
  nonce i := a (c.nonce i)
  auxOpening := o.aux
  mainOpening := o.main
  opening := o.round

/-- The challenges that the cells have. -/
def RunCells.run (c : RunCells) (a : Assignment) : Run where
  beta := a c.beta
  gamma := a c.gamma
  alpha := a c.alpha
  rho i := a (c.rho i)
  point i := a (c.point i)
  eta := a c.eta
  batch := a c.batch
  scale := a c.scale
  coin i := a (c.coin i)
  ood i := a (c.ood i)
  work i := a (c.work i)
  query i j := a (c.query i j)
  value i j := a (c.value i j)
  mix i := a (c.mix i)

/-! ## Lists of cells -/

/-- The cells `f i, …, f (i + n - 1)`, as numerals. -/
def cellsFrom (f : Nat → Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, i => force (f i) fun c => c :: force (i + 1) (cellsFrom f n)

/-- The cells `f 0, …, f (n - 1)`. -/
def cells (f : Nat → Nat) (n : Nat) : List Nat := cellsFrom f n 0

section
variable {a : Assignment}

theorem cells_from_length (f : Nat → Nat) : ∀ n i, (cellsFrom f n i).length = n
  | 0, _ => rfl
  | n + 1, i => by
    rw [cellsFrom, force_eq, force_eq, List.length_cons, cells_from_length f n]

theorem cells_length (f : Nat → Nat) (n : Nat) : (cells f n).length = n := cells_from_length f n 0

private theorem at_cells_from (f : Nat → Nat) : ∀ {n i k : Nat}, k < n →
    at' a (cellsFrom f n i) k = a (f (i + k))
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, k, h => by
    rw [cellsFrom, force_eq, force_eq]
    cases k with
    | zero => rfl
    | succ k =>
      have := at_cells_from f (i := i + 1) (Nat.lt_of_succ_lt_succ h)
      rwa [Nat.add_assoc, Nat.add_comm 1 k] at this

theorem at_cells (f : Nat → Nat) {n k : Nat} (h : k < n) : at' a (cells f n) k = a (f k) := by
  rw [cells, at_cells_from f h, Nat.zero_add]

/-- The sum over the cells `f 0, …, f (n - 1)`. -/
theorem cell_sum_cells (f : Nat → Nat) (n : Nat) :
    cellSum a (cells f n) = sumTo (fun i => a (f i)) n := by
  rw [cell_sum_eq, cells_length]
  exact sumTo_congr fun i hi => at_cells f hi

theorem cell_sum_append (xs ys : List Nat) :
    cellSum a (xs ++ ys) = cellSum a xs + cellSum a ys := by
  induction xs with
  | nil => exact (Ef.zero_add _).symm
  | cons x xs ih => rw [List.cons_append, cellSum, cellSum, ih, Semiring.add_assoc]

end

/-! ## Powers -/

section
variable (p : FullProgram) (l : Layout)

/-- `n` squarings of a cell. -/
def checkSquarings : Nat → Nat → Replay Nat
  | 0, x => pure x
  | n + 1, x => do
    let y ← checkMul p l x x
    checkSquarings n y

/-- The cells of `x^(2^0), …, x^(2^n)`. -/
def checkSquares : Nat → Nat → Replay (List Nat)
  | 0, x => pure [x]
  | n + 1, x => do
    let y ← checkMul p l x x
    let ys ← checkSquares n y
    pure (x :: ys)

/-- The cells of `power gamma j, …, power gamma (j + n)`, if `x` has the first of them. -/
def checkPowersFrom (gamma : Nat) : Nat → Nat → Replay (List Nat)
  | 0, x => pure [x]
  | n + 1, x => do
    let y ← checkMul p l x gamma
    let ys ← checkPowersFrom gamma n y
    pure (x :: ys)

/-- The weights of `n` claims. -/
def checkPowers (gamma : Nat) : Nat → Replay (List Nat)
  | 0 => pure []
  | n + 1 => checkPowersFrom p l gamma n gamma

/-- `horner`. -/
def checkHorner (x : Nat) : List Nat → Replay Nat
  | [] => pure 0
  | [c] => pure c
  | c :: d :: cs => do
    let v ← checkHorner x (d :: cs)
    checkFma p l v x c

end

section
variable {p : FullProgram} {l : Layout} {words : Nat → Fp} {a : Assignment}

theorem pow2_front (x : Ef) : ∀ n, pow2 x (n + 1) = pow2 (x * x) n
  | 0 => rfl
  | n + 1 => by rw [pow2, pow2_front x n, pow2]

theorem checkSquarings_sound (h : p.Realizes l words a) : ∀ n x,
    (checkSquarings p l n x).Ensures fun c => Denotes a c (pow2 (a x) n)
  | 0, _ => .pure rfl
  | n + 1, x => (checkMul_sound h x x).bind fun y e => (checkSquarings_sound h n y).mono fun c o => by
    unfold Denotes at e o ⊢
    rw [o, e, pow2_front]

theorem checkSquares_sound (h : p.Realizes l words a) : ∀ n x,
    (checkSquares p l n x).Ensures fun cs => ∀ i ≤ n, at' a cs i = pow2 (a x) i
  | 0, x => .pure fun i hi => by
    rw [Nat.le_zero.1 hi]
    rfl
  | n + 1, x => (checkMul_sound h x x).bind fun y e => (checkSquares_sound h n y).bind fun ys o =>
    .pure fun i hi => by
      unfold Denotes at e
      cases i with
      | zero => rfl
      | succ i =>
        have := o i (Nat.le_of_succ_le_succ hi)
        rw [e, ← pow2_front] at this
        exact this

theorem checkPowersFrom_sound (h : p.Realizes l words a) (gamma : Nat) : ∀ n x j,
    a x = RecursiveVerifier.power (a gamma) j → (checkPowersFrom p l gamma n x).Ensures fun cs =>
      ∀ i ≤ n, at' a cs i = RecursiveVerifier.power (a gamma) (j + i)
  | 0, x, j, start => .pure fun i hi => by
    rw [Nat.le_zero.1 hi]
    exact start
  | n + 1, x, j, start => (checkMul_sound h x gamma).bind fun y e =>
    (checkPowersFrom_sound h gamma n y (j + 1) (by
      unfold Denotes at e
      rw [e, start, RecursiveVerifier.power])).bind fun ys o => .pure fun i hi => by
        cases i with
        | zero => exact start
        | succ i =>
          have := o i (Nat.le_of_succ_le_succ hi)
          rw [show j + 1 + i = j + (i + 1) by omega] at this
          exact this

theorem checkPowers_sound (h : p.Realizes l words a) (gamma : Nat) : ∀ n,
    (checkPowers p l gamma n).Ensures fun cs =>
      ∀ i < n, at' a cs i = RecursiveVerifier.power (a gamma) i
  | 0 => .pure fun i hi => absurd hi (Nat.not_lt_zero _)
  | n + 1 => (checkPowersFrom_sound h gamma n gamma 0 rfl).mono fun cs o i hi => by
    rw [o i (Nat.le_of_lt_succ hi), Nat.zero_add]

theorem horner_congr (x : Ef) : ∀ {n : Nat} {c d : Nat → Ef}, (∀ i < n, c i = d i) →
    RecursiveVerifier.horner x n c = RecursiveVerifier.horner x n d
  | 0, _, _, _ => rfl
  | 1, _, _, e => e 0 (by decide)
  | n + 2, c, d, e => by
    rw [RecursiveVerifier.horner, RecursiveVerifier.horner, e 0 (by omega),
      horner_congr x (n := n + 1) fun i hi => e (i + 1) (by omega)]

private theorem horner_list (h : p.Realizes l words a) (x : Nat) : ∀ cs,
    (checkHorner p l x cs).Ensures fun c =>
      Denotes a c (RecursiveVerifier.horner (a x) cs.length (at' a cs))
  | [] => .pure (realizes_zero h)
  | [_] => .pure rfl
  | c :: d :: cs => (horner_list h x (d :: cs)).bind fun v e => (checkFma_sound h v x c).mono
    fun o r => by
      unfold Denotes at e r ⊢
      rw [r, e]
      rfl

theorem checkHorner_sound (h : p.Realizes l words a) (x : Nat) (f : Nat → Nat) (n : Nat) :
    (checkHorner p l x (cells f n)).Ensures fun c =>
      Denotes a c (RecursiveVerifier.horner (a x) n fun i => a (f i)) :=
  (horner_list h x _).mono fun c e => by
    unfold Denotes at e ⊢
    rw [e, cells_length]
    exact horner_congr _ fun i hi => at_cells f hi

end

/-! ## Zerocheck and the opened values -/

section
variable (p : FullProgram) (l : Layout)

/-- The zerocheck rounds of `verify`, with the cells of a message of eight coefficients. -/
def checkZero (rho point : Nat → Nat) (m : Nat → Nat → Nat) : Nat → Replay Nat
  | 0 => pure 0
  | j + 1 => do
    let claim ← checkZero rho point m j
    let message := cells (m j) Verifier.DEGREE
    let sum ← checkSum p l message
    let value ← force (point j) fun r => checkHorner p l r message
    let minus ← force (rho j) (checkSub p l 0)
    force (point j) fun r => checkDot p l [(minus, sum), (r, value)] claim

/-- The value of the auxiliary openings. `squares` has the powers `eta^(2^i)`. -/
def checkAux (aux : Nat → Nat) (eta : Nat) (squares : List Nat) : Replay Nat := do
  let sum ← checkHorner p l eta (cells aux 3)
  let pairs ← checkHorner p l eta (cells (fun i => aux (3 + i)) 36)
  let next ← checkHorner p l eta (cells (fun i => aux (39 + i)) 3)
  let place ← checkMul p l (squares.getD 2 0) (squares.getD 4 0)
  checkDot p l [(place, pairs), (squares.getD 6 0, next)] sum

end

section
variable {p : FullProgram} {l : Layout} {words : Nat → Fp} {a : Assignment}

theorem checkZero_sound (h : p.Realizes l words a) (rho point : Nat → Nat) (m : Nat → Nat → Nat) :
    ∀ n, (checkZero p l rho point m n).Ensures fun c => Denotes a c
      (RecursiveVerifier.zerocheck (fun i => a (rho i)) (fun i => a (point i))
        (fun i j => a (m i j)) n)
  | 0 => .pure (realizes_zero h)
  | j + 1 => by
    simp only [checkZero, force_eq]
    refine (checkZero_sound h rho point m j).bind fun claim e => ?_
    refine (checkSum_sound h _).bind fun sum s => ?_
    refine (checkHorner_sound h _ _ _).bind fun value v => ?_
    refine (checkSub_sound h _ _).bind fun minus k => ?_
    refine (checkDot_sound h _ _).mono fun c o => ?_
    unfold Denotes at *
    rw [cell_sum_cells] at s
    simp only [o, pairSum, e, s, v, k, realizes_zero h, RecursiveVerifier.zerocheck]
    grobner

theorem checkAux_sound (h : p.Realizes l words a) (aux : Nat → Nat) (eta : Nat) {squares : List Nat}
    (powers : ∀ i ≤ 6, at' a squares i = pow2 (a eta) i) :
    (checkAux p l aux eta squares).Ensures fun c =>
      Denotes a c (RecursiveVerifier.auxValue (fun i => a (aux i)) (a eta)) := by
  refine (checkHorner_sound h _ _ _).bind fun sum s => ?_
  refine (checkHorner_sound h _ _ _).bind fun pairs q => ?_
  refine (checkHorner_sound h _ _ _).bind fun next n => ?_
  refine (checkMul_sound h _ _).bind fun place e => ?_
  refine (checkDot_sound h _ _).mono fun c o => ?_
  have p₂ : a (squares.getD 2 0) = _ := powers 2 (by decide)
  have p₄ : a (squares.getD 4 0) = _ := powers 4 (by decide)
  have p₆ : a (squares.getD 6 0) = _ := powers 6 (by decide)
  unfold Denotes at *
  simp only [o, pairSum, e, s, q, n, p₂, p₄, p₆, RecursiveVerifier.auxValue]
  grobner

end

/-! ## Claims -/

section
variable (p : FullProgram) (l : Layout)

/-- One step of `fold` in `whir`. The numerals are `3/2`, `1/2`, `-1`, `2`, `-7/2` and `-1/2`. -/
def checkSumcheck (claim m₀ m₁ r : Nat) : Replay Nat := do
  let second ← checkLinear p l [(9223372034707292162, m₀), (9223372034707292161, m₁),
    (18446744069414584320, claim)] 0
  let slope ← checkLinear p l [(2, claim), (9223372034707292157, m₀), (9223372034707292160, m₁)] 0
  let slope ← checkFma p l r second slope
  checkFma p l r slope m₀

/-- `n` such steps from the variable `start`. -/
def checkFolded (π : ProofCells) (run : RunCells) (start claim : Nat) : Nat → Replay Nat
  | 0 => pure claim
  | k + 1 => do
    let claim ← checkFolded π run start claim k
    force (π.fold (start + k) 0) fun m₀ => force (π.fold (start + k) 1) fun m₁ =>
      force (run.coin (start + k)) (checkSumcheck p l claim m₀ m₁)

/-- The first claim of `whir`. -/
def checkFirstClaim (π : ProofCells) (run : RunCells) (auxValue mainValue : Nat) : Replay Nat := do
  let first ← checkFma p l run.batch π.mainFirst π.auxFirst
  let value ← checkFma p l run.batch mainValue auxValue
  checkFma p l run.scale value first

/-- The value of claim `t` of round `i`. -/
def claimCell (s : WhirSchedule) (π : ProofCells) (run : RunCells) (i t : Nat) : Nat :=
  bif Nat.blt (i + 1) s.rounds then bif Nat.beq t 0 then π.answer i else run.value i (t - 1)
  else run.value i t

/-- Pairs of cells at the same positions. -/
def pairUp : List Nat → List Nat → List (Nat × Nat)
  | x :: xs, y :: ys => (x, y) :: pairUp xs ys
  | _, _ => []

/-- `n` rounds from round `i` on, and the last folds. The result is the last claim and the cells
of the weights of all claims, a list for each round. -/
def checkClaimsFrom (s : WhirSchedule) (π : ProofCells) (run : RunCells) :
    Nat → Nat → Nat → Replay (Nat × List (List Nat))
  | 0, i, claim => do
    let last ← checkFolded p l π run (FOLD_LOG * i) claim s.closing
    pure (last, [])
  | n + 1, i, claim => do
    let claim ← checkFolded p l π run (FOLD_LOG * i) claim FOLD_LOG
    let weights ← force (run.mix i) fun gamma => checkPowers p l gamma (s.claims i)
    let claim ← checkDot p l (pairUp weights (cells (claimCell s π run i) (s.claims i))) claim
    let rest ← force (i + 1) fun i => checkClaimsFrom s π run n i claim
    pure (rest.1, weights :: rest.2)

/-- All claims of `whir`, from the two opened values to the claim about the last polynomial. -/
def checkClaims (s : WhirSchedule) (π : ProofCells) (run : RunCells) (auxValue mainValue : Nat) :
    Replay (Nat × List (List Nat)) := do
  let claim ← checkFirstClaim p l π run auxValue mainValue
  checkClaimsFrom p l s π run s.rounds 0 claim

end

/-- Cell `t` of list `i`. -/
def at₂ (cells : List (List Nat)) (i t : Nat) : Nat := (cells.getD i []).getD t 0

section
variable {p : FullProgram} {l : Layout} {words : Nat → Fp} {a : Assignment}

private theorem numerals :
    value 9223372034707292162 = Ef.ofBase (Fp.ofNat 3 * Digits.HALF) ∧
      value 9223372034707292161 = Ef.ofBase (Fp.ofNat 1 * Digits.HALF) ∧
      value 9223372034707292157 = -Ef.ofBase (Fp.ofNat 7 * Digits.HALF) ∧
      value 9223372034707292160 = -Ef.ofBase (Fp.ofNat 1 * Digits.HALF) ∧ value 2 = 2 := by
  decide

theorem checkSumcheck_sound (h : p.Realizes l words a) (claim m₀ m₁ r : Nat) {m : Nat → Ef}
    (first : a m₀ = m 0) (second : a m₁ = m 1) :
    (checkSumcheck p l claim m₀ m₁ r).Ensures fun c =>
      Denotes a c (RecursiveVerifier.sumcheck (a claim) m (a r)) := by
  refine (checkLinear_sound h _ _).bind fun x e => ?_
  refine (checkLinear_sound h _ _).bind fun y f => ?_
  refine (checkFma_sound h _ _ _).bind fun z g => ?_
  refine (checkFma_sound h _ _ _).mono fun c o => ?_
  have ⟨n₁, n₂, n₃, n₄, n₅⟩ := numerals
  unfold Denotes at *
  simp only [o, g, e, f, termSum, n₁, n₂, n₃, n₄, n₅, value_minus_one, realizes_zero h, first, second,
    RecursiveVerifier.sumcheck]
  generalize Ef.ofBase (Fp.ofNat 3 * Digits.HALF) = h₃
  generalize Ef.ofBase (Fp.ofNat 1 * Digits.HALF) = h₁
  generalize Ef.ofBase (Fp.ofNat 7 * Digits.HALF) = h₇
  grobner

theorem checkFolded_sound (h : p.Realizes l words a) (π : ProofCells) (run : RunCells)
    (o : Openings) (start claim : Nat) : ∀ n, (checkFolded p l π run start claim n).Ensures fun c =>
      Denotes a c (RecursiveVerifier.folded (π.proof a o) (run.run a) start (a claim) n)
  | 0 => .pure rfl
  | k + 1 => by
    simp only [checkFolded, force_eq]
    refine (checkFolded_sound h π run o start claim k).bind fun x e => ?_
    refine (checkSumcheck_sound h x _ _ _ (m := (π.proof a o).fold (start + k)) rfl rfl).mono
      fun c r => ?_
    unfold Denotes at e r ⊢
    rw [r, e]
    rfl

private theorem pair_up : ∀ xs ys : List Nat, xs.length = ys.length →
    pairSum a (pairUp xs ys) = sumTo (fun i => at' a xs i * at' a ys i) ys.length
  | [], [], _ => rfl
  | x :: xs, y :: ys, e => by
    rw [pairUp, pairSum, pair_up xs ys (Nat.succ.inj e), List.length_cons, sumTo_front]
    rfl

theorem checkPowers_length (gamma : Nat) : ∀ n,
    (checkPowers p l gamma n).Ensures fun cs => cs.length = n
  | 0 => .pure rfl
  | n + 1 => by
    have from' : ∀ n x, (checkPowersFrom p l gamma n x).Ensures fun cs => cs.length = n + 1 := by
      intro n
      induction n with
      | zero => exact fun _ => .pure rfl
      | succ n ih =>
        exact fun x => Ensures.bind (Q := fun _ => True) (fun _ _ _ _ => trivial) fun y _ =>
          (ih y).bind fun ys e => .pure (by rw [List.length_cons, e])
    exact from' n gamma

theorem claim_cell (s : WhirSchedule) (π : ProofCells) (run : RunCells) (o : Openings) (i t : Nat) :
    a (claimCell s π run i t) =
      Verifier.entry s i (π.proof a o).answer (run.run a).value t := by
  unfold claimCell Verifier.entry
  by_cases more : i + 1 < s.rounds
  · rw [show Nat.blt (i + 1) s.rounds = true from Nat.ble_eq_true_of_le more, ite_eq_left more]
    cases t with
    | zero => rfl
    | succ t => rfl
  · rw [ite_eq_right more, show Nat.blt (i + 1) s.rounds = false from
      Bool.eq_false_iff.2 fun e => more (Nat.le_of_ble_eq_true e)]
    rfl

theorem checkClaimsFrom_sound (h : p.Realizes l words a) (s : WhirSchedule) (π : ProofCells)
    (run : RunCells) (o : Openings) (auxValue mainValue : Ef) : ∀ n i claim,
    a claim = RecursiveVerifier.claimBefore s (π.proof a o) (run.run a) auxValue mainValue i →
    (checkClaimsFrom p l s π run n i claim).Ensures fun r =>
      Denotes a r.1 (RecursiveVerifier.folded (π.proof a o) (run.run a) (FOLD_LOG * (i + n))
        (RecursiveVerifier.claimBefore s (π.proof a o) (run.run a) auxValue mainValue (i + n))
          s.closing) ∧
      ∀ j < n, ∀ t < s.claims (i + j),
        a (at₂ r.2 j t) = RecursiveVerifier.power ((run.run a).mix (i + j)) t
  | 0, i, claim, start => (checkFolded_sound h π run o _ claim _).bind fun last e =>
    .pure ⟨by rw [Nat.add_zero, ← start]; exact e, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | n + 1, i, claim, start => by
    simp only [checkClaimsFrom, force_eq]
    refine (checkFolded_sound h π run o _ claim _).bind fun x e => ?_
    refine ((checkPowers_sound h (run.mix i) (s.claims i)).and (checkPowers_length _ _)).bind
      fun weights ⟨w, size⟩ => ?_
    refine (checkDot_sound h _ _).bind fun y f => ?_
    refine (checkClaimsFrom_sound h s π run o auxValue mainValue n (i + 1) y ?_).bind
      fun rest ⟨last, more⟩ => .pure ⟨?_, fun j hj t ht => ?_⟩
    · unfold Denotes at e f
      rw [f, e, start, pair_up _ _ (by rw [size, cells_length]), cells_length,
        RecursiveVerifier.claimBefore]
      refine congrArg (· + _) (sumTo_congr fun t ht => ?_)
      rw [w t ht, at_cells _ ht, claim_cell (a := a) s π run o]
      rfl
    · rw [show i + 1 + n = i + (n + 1) by omega] at last
      exact last
    · cases j with
      | zero => exact w t ht
      | succ j =>
        have := more j (Nat.lt_of_succ_lt_succ hj) t (by
          rwa [show i + 1 + j = i + (j + 1) by omega])
        rw [show i + 1 + j = i + (j + 1) by omega] at this
        exact this

theorem checkClaims_sound (h : p.Realizes l words a) (s : WhirSchedule) (π : ProofCells)
    (run : RunCells) (o : Openings) (auxValue mainValue : Nat) :
    (checkClaims p l s π run auxValue mainValue).Ensures fun r =>
      Denotes a r.1 (RecursiveVerifier.lastClaim s (π.proof a o) (run.run a) (a auxValue)
        (a mainValue)) ∧
      ∀ i < s.rounds, ∀ t < s.claims i,
        a (at₂ r.2 i t) = RecursiveVerifier.power ((run.run a).mix i) t := by
  refine ((checkFma_sound h _ _ _).bind fun first e => (checkFma_sound h _ _ _).bind fun value f =>
    (checkFma_sound h _ _ _).mono fun claim g => ?_ :
      (checkFirstClaim p l π run auxValue mainValue).Ensures fun c => a c =
        RecursiveVerifier.claimBefore s (π.proof a o) (run.run a) (a auxValue) (a mainValue) 0).bind
    fun claim start => ?_
  · unfold Denotes at *
    rw [g, e, f]
    rfl
  · refine (checkClaimsFrom_sound h s π run o _ _ s.rounds 0 claim start).mono fun r ⟨last, w⟩ => ?_
    rw [Nat.zero_add] at last
    exact ⟨last, fun i hi t ht => by
      have := w i hi t (by rwa [Nat.zero_add])
      rwa [Nat.zero_add] at this⟩

end

/-! ## Multilinear evaluation -/

section
variable (p : FullProgram) (l : Layout)

/-- The products of all cells of a list with `x`. -/
def checkScale (x : Nat) : List Nat → Replay (List Nat)
  | [] => pure []
  | v :: vs => do
    let h ← checkMul p l v x
    let hs ← checkScale x vs
    pure (h :: hs)

/-- The differences of two lists of cells. -/
def checkMinus : List Nat → List Nat → Replay (List Nat)
  | v :: vs, h :: hs => do
    let d ← checkSub p l v h
    let ds ← checkMinus vs hs
    pure (d :: ds)
  | _, _ => pure []

/-- `eq_table` of `n` coordinates. -/
def checkEqTable (point : Nat → Nat) : Nat → Replay (List Nat)
  | 0 => pure [1]
  | n + 1 => do
    let table ← checkEqTable point n
    let high ← force (point n) fun x => checkScale p l x table
    let low ← checkMinus p l table high
    pure (low ++ high)

/-- The inner products of `low` with `n` rows of the table, from row `i` on, each paired with
its weight. A row has `size` cells. -/
def checkTableRows (low : List Nat) (size : Nat) (table : Nat → Nat) :
    List Nat → Nat → Replay (List (Nat × Nat))
  | [], _ => pure []
  | h :: hs, i => do
    let row ← checkDot p l (pairUp low (cells (fun j => table (i * size + j)) size)) 0
    let rest ← force (i + 1) (checkTableRows low size table hs)
    pure ((h, row) :: rest)

/-- `multilinear`. -/
def checkMultilinear (n : Nat) (table point : Nat → Nat) : Replay Nat := do
  let low ← checkEqTable p l point (n / 2)
  let high ← checkEqTable p l (fun b => point (n / 2 + b)) (n - n / 2)
  let rows ← force (2 ^ (n / 2)) fun size => checkTableRows p l low size table high 0
  checkDot p l rows 0

end

section
variable {p : FullProgram} {l : Layout} {words : Nat → Fp} {a : Assignment}

private theorem check_scale (h : p.Realizes l words a) (x : Nat) : ∀ vs,
    (checkScale p l x vs).Ensures fun hs => hs.length = vs.length ∧
      ∀ i < vs.length, at' a hs i = at' a vs i * a x
  | [] => .pure ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | v :: vs => (checkMul_sound h v x).bind fun c e => (check_scale h x vs).bind fun hs ⟨size, all⟩ =>
    .pure ⟨by rw [List.length_cons, List.length_cons, size], fun i hi => by
      cases i with
      | zero => exact e
      | succ i => exact all i (Nat.lt_of_succ_lt_succ hi)⟩

private theorem check_minus (h : p.Realizes l words a) : ∀ vs hs : List Nat, hs.length = vs.length →
    (checkMinus p l vs hs).Ensures fun ds => ds.length = vs.length ∧
      ∀ i < vs.length, at' a ds i = at' a vs i - at' a hs i
  | [], [], _ => .pure ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | v :: vs, x :: hs, size => (checkSub_sound h v x).bind fun d e =>
    (check_minus h vs hs (Nat.succ.inj size)).bind fun ds ⟨size, all⟩ =>
      .pure ⟨by rw [List.length_cons, List.length_cons, size], fun i hi => by
        cases i with
        | zero => exact e
        | succ i => exact all i (Nat.lt_of_succ_lt_succ hi)⟩

private theorem at_append (xs ys : List Nat) (i : Nat) :
    at' a (xs ++ ys) i = if i < xs.length then at' a xs i else at' a ys (i - xs.length) := by
  unfold at'
  simp only [List.getD_eq_getElem?_getD]
  split
  · next lt => rw [List.getElem?_append_left lt]
  · next ge => rw [List.getElem?_append_right (Nat.le_of_not_lt ge)]

theorem checkEqTable_sound (h : p.Realizes l words a) (point : Nat → Nat) : ∀ n,
    (checkEqTable p l point n).Ensures fun t => t.length = 2 ^ n ∧
      ∀ i < 2 ^ n, at' a t i = RecursiveVerifier.eqTable (fun b => a (point b)) n i
  | 0 => .pure ⟨rfl, fun i hi => by
      rw [Nat.lt_one_iff.1 hi]
      exact realizes_one h⟩
  | n + 1 => by
    simp only [checkEqTable, force_eq]
    refine (checkEqTable_sound h point n).bind fun t ⟨size, all⟩ => ?_
    refine (check_scale h _ t).bind fun high ⟨highSize, highs⟩ => ?_
    refine (check_minus h t high highSize).bind fun low ⟨lowSize, lows⟩ => .pure ⟨?_, fun i hi => ?_⟩
    · rw [List.length_append, lowSize, highSize, size, Nat.pow_succ]
      omega
    · rw [Nat.pow_succ] at hi
      rw [at_append, lowSize, size, RecursiveVerifier.eqTable]
      by_cases lt : i < 2 ^ n
      · rw [ite_eq_left lt, ite_eq_left lt, lows i (by omega), highs i (by omega), all i lt]
      · rw [ite_eq_right lt, ite_eq_right lt, highs _ (by omega), all _ (by omega)]

private theorem check_table_rows (h : p.Realizes l words a) (low : List Nat) (size : Nat)
    (table : Nat → Nat) (hlow : low.length = size) : ∀ hs i,
    (checkTableRows p l low size table hs i).Ensures fun rows => pairSum a rows =
      sumTo (fun k => at' a hs k *
        sumTo (fun j => at' a low j * a (table ((i + k) * size + j))) size) hs.length
  | [], _ => .pure rfl
  | x :: hs, i => by
    simp only [checkTableRows, force_eq]
    refine (checkDot_sound h _ _).bind fun row e => ?_
    refine (check_table_rows h low size table hlow hs (i + 1)).bind fun rest r => .pure ?_
    unfold Denotes at e
    rw [pairSum, r, e, List.length_cons, sumTo_front, pair_up _ _ (by rw [hlow, cells_length]),
      cells_length, realizes_zero h, Semiring.add_zero]
    refine congr (congrArg _ (congrArg _ (sumTo_congr fun j hj => ?_)))
      (sumTo_congr fun k _ => ?_)
    · rw [at_cells _ hj, Nat.add_zero]
    · rw [show i + 1 + k = i + (k + 1) by omega]
      rfl

theorem checkMultilinear_sound (h : p.Realizes l words a) (n : Nat) (table point : Nat → Nat) :
    (checkMultilinear p l n table point).Ensures fun c => Denotes a c
      (RecursiveVerifier.multilinear n (fun i => a (table i)) fun b => a (point b)) := by
  simp only [checkMultilinear, force_eq]
  refine (checkEqTable_sound h _ _).bind fun low ⟨lowSize, lows⟩ => ?_
  refine (checkEqTable_sound h _ _).bind fun high ⟨highSize, highs⟩ => ?_
  refine (check_table_rows h low _ table lowSize high 0).bind fun rows r => ?_
  refine (checkDot_sound h _ _).mono fun c e => ?_
  unfold Denotes at e ⊢
  rw [e, r, realizes_zero h, Semiring.add_zero, highSize]
  refine sumTo_congr fun i hi => ?_
  rw [highs i hi, Nat.zero_add]
  exact congrArg _ (sumTo_congr fun j hj => by rw [lows j hj])

end

/-! ## The functional -/

/-- The cells of the kernels. -/
structure KernelCells where
  equal : Nat
  shifted : Nat
  carry : Nat

section
variable (p : FullProgram) (l : Layout)

/-- The kernels in `functional`, after `n` coordinates. -/
def checkKernels (point coins : Nat → Nat) : Nat → Replay KernelCells
  | 0 => pure ⟨1, 0, 1⟩
  | b + 1 => do
    let k ← checkKernels point coins b
    force (point b) fun y => force (coins b) fun x => do
      let both ← checkMul p l y x
      let onlyY ← checkSub p l y both
      let onlyX ← checkSub p l x both
      let same ← checkLinear p l [(18446744069414584320, y), (18446744069414584320, onlyX),
        (1, both)] 1
      let shifted ← checkDot p l [(k.shifted, same), (k.carry, onlyX)] 0
      let carry ← checkMul p l k.carry onlyY
      let equal ← checkMul p l k.equal same
      pure ⟨equal, shifted, carry⟩

/-- `1 - x` for these cells. -/
def checkComplements : List Nat → Replay (List Nat)
  | [] => pure []
  | x :: xs => do
    let c ← checkSub p l 1 x
    let cs ← checkComplements xs
    pure (c :: cs)

/-- `x eta + less` for the cells at the same positions of three lists. -/
def checkColumnFactors : List Nat → List Nat → List Nat → Replay (List Nat)
  | x :: xs, eta :: etas, less :: rest => do
    let f ← checkFma p l x eta less
    let fs ← checkColumnFactors xs etas rest
    pure (f :: fs)
  | _, _, _ => pure []

/-- `functional`. `squares` has the powers `eta^(2^i)`. -/
def checkFunctional (rowLog : Nat) (point : Nat → Nat) (squares : List Nat) (coins : Nat → Nat) :
    Replay Nat := do
  let k ← checkKernels p l point coins rowLog
  let cols := cells (fun b => coins (rowLog + b)) 6
  let less ← checkComplements p l cols
  let factors ← checkColumnFactors p l cols squares less
  let four ← checkMul p l (factors.getD 0 0) (factors.getD 1 0)
  let eight ← checkMul p l four (factors.getD 2 0)
  let sixteen ← checkMul p l eight (factors.getD 3 0)
  let most ← checkMul p l sixteen (factors.getD 4 0)
  let all ← checkMul p l most (factors.getD 5 0)
  let first ← checkMul p l (less.getD 4 0) sixteen
  let second ← checkMul p l (less.getD 2 0) (less.getD 3 0)
  let second ← checkMul p l second four
  let scale ← checkMul p l (cols.getD 4 0) (squares.getD 4 0)
  let leading ← checkFma p l second scale first
  let leading ← checkMul p l leading (less.getD 5 0)
  let leading ← checkMul p l leading (squares.getD 6 0)
  checkDot p l [(k.equal, all), (k.shifted, leading)] 0

end

section
variable {p : FullProgram} {l : Layout} {words : Nat → Fp} {a : Assignment}

/-- The cells have these kernels. -/
def KernelCells.Denotes (a : Assignment) (c : KernelCells) (k : Verifier.Kernels) : Prop :=
  a c.equal = k.equal ∧ a c.shifted = k.shifted ∧ a c.carry = k.carry

theorem checkKernels_sound (h : p.Realizes l words a) (point coins : Nat → Nat) : ∀ n,
    (checkKernels p l point coins n).Ensures fun c =>
      c.Denotes a (RecursiveVerifier.kernels (fun b => a (point b)) (fun b => a (coins b)) n)
  | 0 => .pure ⟨realizes_one h, realizes_zero h, realizes_one h⟩
  | b + 1 => by
    simp only [checkKernels, force_eq]
    refine (checkKernels_sound h point coins b).bind fun k ⟨e, s, c⟩ => ?_
    refine (checkMul_sound h _ _).bind fun both e₁ => ?_
    refine (checkSub_sound h _ _).bind fun onlyY e₂ => ?_
    refine (checkSub_sound h _ _).bind fun onlyX e₃ => ?_
    refine (checkLinear_sound h _ _).bind fun same e₄ => ?_
    refine (checkDot_sound h _ _).bind fun shifted e₅ => ?_
    refine (checkMul_sound h _ _).bind fun carry e₆ => ?_
    refine (checkMul_sound h _ _).bind fun equal e₇ => .pure ?_
    unfold Denotes at *
    have same : a same = -1 * a (point b) + -1 * a onlyX + 1 * a both + 1 := by
      simp only [e₄, termSum, value_minus_one, value_one, realizes_one h]
      grobner
    rw [same, e₃, e₁] at e₇
    simp only [pairSum, same, e₃, e₁, realizes_zero h] at e₅
    rw [e₂, e₁] at e₆
    refine ⟨?_, ?_, ?_⟩
    · show a equal = _
      rw [e₇, e]
      rfl
    · show a shifted = (RecursiveVerifier.kernels _ _ b).shifted * _ +
        (RecursiveVerifier.kernels _ _ b).carry * _
      rw [e₅, s, c]
      grobner
    · show a carry = _
      rw [e₆, c]
      rfl

theorem checkComplements_sound (h : p.Realizes l words a) : ∀ xs,
    (checkComplements p l xs).Ensures fun cs => ∀ i < xs.length, at' a cs i = 1 - at' a xs i
  | [] => .pure fun _ hi => absurd hi (Nat.not_lt_zero _)
  | x :: xs => (checkSub_sound h 1 x).bind fun c e => (checkComplements_sound h xs).bind fun cs all =>
    .pure fun i hi => by
      cases i with
      | zero =>
        unfold Denotes at e
        rw [realizes_one h] at e
        exact e
      | succ i => exact all i (Nat.lt_of_succ_lt_succ hi)

private theorem check_column_factors (h : p.Realizes l words a) : ∀ xs etas less : List Nat,
    (checkColumnFactors p l xs etas less).Ensures fun fs => ∀ i < xs.length, i < etas.length →
      i < less.length → at' a fs i = at' a xs i * at' a etas i + at' a less i
  | [], _, _ => fun _ _ _ _ _ hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, [], _ => fun _ _ _ _ _ _ hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, _ :: _, [] => fun _ _ _ _ _ _ _ hi => absurd hi (Nat.not_lt_zero _)
  | x :: xs, eta :: etas, less :: rest => (checkFma_sound h x eta less).bind fun f e =>
    (check_column_factors h xs etas rest).bind fun fs all => .pure fun i hx he hl => by
      cases i with
      | zero => exact e
      | succ i =>
        exact all i (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ he)
          (Nat.lt_of_succ_lt_succ hl)

private theorem checkComplements_length : ∀ xs,
    (checkComplements p l xs).Ensures fun cs => cs.length = xs.length
  | [] => .pure rfl
  | x :: xs => Ensures.bind (Q := fun _ => True) (fun _ _ _ _ => trivial) fun c _ =>
    (checkComplements_length xs).bind fun cs e => .pure (by rw [List.length_cons, List.length_cons, e])

theorem checkSquares_length : ∀ n x,
    (checkSquares p l n x).Ensures fun cs => cs.length = n + 1
  | 0, _ => .pure rfl
  | n + 1, x => Ensures.bind (Q := fun _ => True) (fun _ _ _ _ => trivial) fun y _ =>
    (checkSquares_length n y).bind fun cs e => .pure (by rw [List.length_cons, e])

theorem checkFunctional_sound (h : p.Realizes l words a) (rowLog : Nat) (point coins : Nat → Nat)
    {squares : List Nat} {eta : Ef} (size : squares.length = 7)
    (powers : ∀ i ≤ 6, at' a squares i = pow2 eta i) :
    (checkFunctional p l rowLog point squares coins).Ensures fun c => Denotes a c
      (RecursiveVerifier.functional rowLog (fun b => a (point b)) (pow2 eta) fun b => a (coins b)) := by
  refine (checkKernels_sound h _ _ _).bind fun k ⟨e, s, _⟩ => ?_
  refine ((checkComplements_sound h _).and (checkComplements_length _)).bind fun less ⟨ls, lsize⟩ => ?_
  rw [cells_length] at ls lsize
  refine (check_column_factors h _ _ _).bind fun factors fs => ?_
  rw [cells_length, size, lsize] at fs
  have col (i : Nat) (hi : i < 6) := at_cells (a := a) (fun b => coins (rowLog + b)) hi
  have less' (i : Nat) (hi : i < 6) : a (less.getD i 0) = 1 - a (coins (rowLog + i)) :=
    (ls i hi).trans (congrArg _ (col i hi))
  have factor (i : Nat) (hi : i < 6) : a (factors.getD i 0) =
      a (coins (rowLog + i)) * pow2 eta i + (1 - a (coins (rowLog + i))) :=
    (fs i hi (by omega) hi).trans (by rw [col i hi, powers i (by omega), ls i hi, col i hi])
  have square (i : Nat) (hi : i ≤ 6) : a (squares.getD i 0) = pow2 eta i := powers i hi
  have col₄ : a ((cells (fun b => coins (rowLog + b)) 6).getD 4 0) = _ := col 4 (by decide)
  refine (checkMul_sound h _ _).bind fun four e₁ => ?_
  refine (checkMul_sound h _ _).bind fun eight e₂ => ?_
  refine (checkMul_sound h _ _).bind fun sixteen e₃ => ?_
  refine (checkMul_sound h _ _).bind fun most e₄ => ?_
  refine (checkMul_sound h _ _).bind fun all e₅ => ?_
  refine (checkMul_sound h _ _).bind fun first e₆ => ?_
  refine (checkMul_sound h _ _).bind fun second e₇ => ?_
  refine (checkMul_sound h _ _).bind fun second' e₈ => ?_
  refine (checkMul_sound h _ _).bind fun scale e₉ => ?_
  refine (checkFma_sound h _ _ _).bind fun leading f₁ => ?_
  refine (checkMul_sound h _ _).bind fun leading' f₂ => ?_
  refine (checkMul_sound h _ _).bind fun leading'' f₃ => ?_
  refine (checkDot_sound h _ _).mono fun c o => ?_
  unfold Denotes at *
  rw [factor 0 (by decide), factor 1 (by decide)] at e₁
  rw [e₁, factor 2 (by decide)] at e₂
  rw [e₂, factor 3 (by decide)] at e₃
  rw [e₃, factor 4 (by decide)] at e₄
  rw [e₄, factor 5 (by decide)] at e₅
  rw [less' 4 (by decide), e₃] at e₆
  rw [less' 2 (by decide), less' 3 (by decide)] at e₇
  rw [e₇, e₁] at e₈
  rw [col₄, square 4 (by decide)] at e₉
  rw [e₈, e₉, e₆] at f₁
  rw [f₁, less' 5 (by decide)] at f₂
  rw [f₂, square 6 (by decide)] at f₃
  simp only [pairSum, realizes_zero h, Semiring.add_zero] at o
  rw [o, e, s, e₅, f₃]
  rfl

end

/-! ## The last equation -/

/-- The cells of a list of lists in order. -/
def flat : List (List Nat) → List Nat
  | [] => []
  | xs :: rest => xs ++ flat rest

section
variable (p : FullProgram) (l : Layout)

/-- `prod (1 - x)` over `n` cells. -/
def checkOrigin (coins : Nat → Nat) : Nat → Replay Nat
  | 0 => pure 1
  | n + 1 => do
    let v ← checkOrigin coins n
    let less ← force (coins n) (checkSub p l 1)
    checkMul p l v less

/-- The sum of `total` and all cells, sixteen at a time. The first argument bounds the number
of parts. -/
def checkTotal : Nat → List Nat → Nat → Replay Nat
  | _, [], total => pure total
  | 0, _ :: _, _ => fail
  | n + 1, c :: cs, total => do
    let part ← checkSum p l ((c :: cs).take 16)
    let total ← checkSum p l [total, part]
    checkTotal n ((c :: cs).drop 16) total

/-- The end of `whir`: the value of the last polynomial times the weights of all claims is the
last claim. `coins` are the copies of the folding coins, and `sums` the outputs of the equality
rows, a list for each round. `rowLog` is the one of the machine whose proof is verified. -/
def checkTerminal (rowLog : Nat) (s : WhirSchedule) (π : ProofCells) (run : RunCells) (coins : Nat → Nat)
    (squares : List Nat) (sums : List (List Nat)) (claim : Nat) : Replay Unit := do
  let origin ← checkOrigin p l coins s.logDegree
  let projection ← checkFunctional p l rowLog run.point squares coins
  let total ← checkFma p l run.scale projection origin
  let total ← checkTotal p l (flat sums).length (flat sums) total
  let value ← checkMultilinear p l s.closing π.closing fun b => coins (FOLD_LOG * s.rounds + b)
  let check ← checkMul p l value total
  checkEq p l check claim

end

section
variable {p : FullProgram} {l : Layout} {words : Nat → Fp} {a : Assignment}

private theorem kernels_congr {point coins coins' : Nat → Ef} : ∀ {n : Nat},
    (∀ b < n, coins b = coins' b) →
      RecursiveVerifier.kernels point coins n = RecursiveVerifier.kernels point coins' n
  | 0, _ => rfl
  | n + 1, e => by
    rw [RecursiveVerifier.kernels, RecursiveVerifier.kernels, e n (Nat.lt_succ_self n),
      kernels_congr fun b hb => e b (Nat.lt_succ_of_lt hb)]

private theorem functional_congr {rowLog : Nat} {point eta coins coins' : Nat → Ef}
    (e : ∀ b < rowLog + 6, coins b = coins' b) :
    RecursiveVerifier.functional rowLog point eta coins =
      RecursiveVerifier.functional rowLog point eta coins' := by
  unfold RecursiveVerifier.functional
  dsimp only
  rw [kernels_congr fun b hb => e b (by omega), e (rowLog + 0) (by omega), e (rowLog + 1) (by omega),
    e (rowLog + 2) (by omega), e (rowLog + 3) (by omega), e (rowLog + 4) (by omega),
    e (rowLog + 5) (by omega)]

private theorem eq_table_congr {point point' : Nat → Ef} : ∀ {n : Nat} (_ : ∀ b < n, point b = point' b)
    (i : Nat), RecursiveVerifier.eqTable point n i = RecursiveVerifier.eqTable point' n i
  | 0, _, _ => rfl
  | n + 1, e, i => by
    have ih := eq_table_congr fun b hb => e b (Nat.lt_succ_of_lt hb)
    rw [RecursiveVerifier.eqTable, RecursiveVerifier.eqTable, e n (Nat.lt_succ_self n), ih, ih]

private theorem multilinear_congr {n : Nat} {table point point' : Nat → Ef}
    (e : ∀ b < n, point b = point' b) :
    RecursiveVerifier.multilinear n table point = RecursiveVerifier.multilinear n table point' := by
  unfold RecursiveVerifier.multilinear
  refine sumTo_congr fun i _ => ?_
  rw [eq_table_congr fun b hb => e (n / 2 + b) (by omega)]
  refine congrArg _ (sumTo_congr fun j _ => ?_)
  rw [eq_table_congr fun b hb => e b (by omega)]

private theorem check_origin (h : p.Realizes l words a) (coins : Nat → Nat) : ∀ n,
    (checkOrigin p l coins n).Ensures fun c => Denotes a c (prodTo (fun b => 1 - a (coins b)) n)
  | 0 => .pure (realizes_one h)
  | n + 1 => by
    simp only [checkOrigin, force_eq]
    refine (check_origin h coins n).bind fun v e => ?_
    refine (checkSub_sound h _ _).bind fun less f => ?_
    refine (checkMul_sound h _ _).mono fun c o => ?_
    unfold Denotes at *
    rw [o, e, f, realizes_one h, prodTo]

theorem checkTotal_sound (h : p.Realizes l words a) : ∀ n cs total,
    (checkTotal p l n cs total).Ensures fun c => Denotes a c (a total + cellSum a cs)
  | 0, [], _ | _ + 1, [], _ => .pure (Semiring.add_zero _).symm
  | 0, _ :: _, _ => ensures_fail
  | n + 1, c :: cs, total => by
    rw [checkTotal]
    refine (checkSum_sound h _).bind fun part e => ?_
    refine (checkSum_sound h _).bind fun next f => ?_
    refine (checkTotal_sound h n _ next).mono fun o g => ?_
    unfold Denotes at *
    have parts := cell_sum_append (a := a) ((c :: cs).take 16) ((c :: cs).drop 16)
    rw [List.take_append_drop] at parts
    rw [g, f, parts, cellSum, cellSum, cellSum, e]
    grobner

private theorem flat_sum : ∀ sums : List (List Nat), cellSum a (flat sums) =
    sumTo (fun i => cellSum a (sums.getD i [])) sums.length
  | [] => rfl
  | xs :: rest => by
    rw [flat, cell_sum_append, flat_sum rest, List.length_cons, sumTo_front]
    rfl

/-- The lists have one cell for every claim. -/
def ClaimShape (s : WhirSchedule) (sums : List (List Nat)) : Prop :=
  sums.length = s.rounds ∧ ∀ i < s.rounds, (sums.getD i []).length = s.claims i

theorem checkTerminal_sound (h : p.Realizes l words a) (inner : Layout) (s : WhirSchedule)
    (π : ProofCells) (run : RunCells) (o : Openings) (coins : Nat → Nat) {squares : List Nat}
    {sums : List (List Nat)} {claim : Nat} {auxValue mainValue : Ef}
    (columns : inner.rowLog + 6 ≤ s.logDegree) (folds : FOLD_LOG * s.rounds + s.closing = s.logDegree)
    (copies : ∀ b < s.logDegree, a (coins b) = (run.run a).coin b) (size : squares.length = 7)
    (powers : ∀ i ≤ 6, at' a squares i = pow2 (run.run a).eta i) (shape : ClaimShape s sums)
    (last : a claim =
      RecursiveVerifier.lastClaim s (π.proof a o) (run.run a) auxValue mainValue) :
    (checkTerminal p l inner.rowLog s π run coins squares sums claim).Ensures fun _ =>
      RecursiveVerifier.multilinear s.closing (π.proof a o).closing
          (fun b => (run.run a).coin (FOLD_LOG * s.rounds + b)) *
        RecursiveVerifier.total inner s (run.run a) (fun i t => a (at₂ sums i t)) =
      RecursiveVerifier.lastClaim s (π.proof a o) (run.run a) auxValue mainValue := by
  refine (check_origin h _ _).bind fun origin e₁ => ?_
  refine (checkFunctional_sound h _ _ _ size powers).bind fun projection e₂ => ?_
  refine (checkFma_sound h _ _ _).bind fun start e₃ => ?_
  refine (checkTotal_sound h _ _ _).bind fun total e₄ => ?_
  refine (checkMultilinear_sound h _ _ _).bind fun v e₅ => ?_
  refine (checkMul_sound h _ _).bind fun check e₆ => ?_
  refine (checkEq_sound h _ _).mono fun _ e₇ => ?_
  unfold Denotes at *
  have same := functional_congr (rowLog := inner.rowLog) (point := (run.run a).point)
    (eta := pow2 (run.run a).eta) fun b hb => copies b (by omega)
  have point := multilinear_congr (n := s.closing) (table := (π.proof a o).closing)
    (point := fun b => a (coins (FOLD_LOG * s.rounds + b)))
    (point' := fun b => (run.run a).coin (FOLD_LOG * s.rounds + b)) fun b hb => copies _ (by omega)
  have origin' : a origin = prodTo (fun b => 1 - (run.run a).coin b) s.logDegree := by
    have prod : ∀ n ≤ s.logDegree, prodTo (fun b => 1 - a (coins b)) n =
        prodTo (fun b => 1 - (run.run a).coin b) n := by
      intro n
      induction n with
      | zero => exact fun _ => rfl
      | succ n ih => exact fun hn => by rw [prodTo, prodTo, ih (by omega), copies n (by omega)]
    rw [e₁, prod _ (Nat.le_refl _)]
  have sum : cellSum a (flat sums) =
      sumTo (fun i => sumTo (fun t => a (at₂ sums i t)) (s.claims i)) s.rounds := by
    rw [flat_sum, shape.1]
    exact sumTo_congr fun i hi => by
      rw [cell_sum_eq, shape.2 i hi]
      rfl
  rw [← last, ← e₇, e₆, e₅, e₄, e₃, e₂, origin', sum, ← point, RecursiveVerifier.total, ← same]
  rfl

end

end Rvm.Reflect
