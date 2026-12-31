import Rvm.Batch
import Rvm.Compiled.Poseidon2Keys

/-! The Poseidon2 permutation of width 16 and the three rows that prove it.

`permute` follows the gadgets in `core/rvm/src/gadgets.rs`: an external layer, four full rounds, 22
partial rounds and four full rounds. `first`, `second` and `third` follow the methods
of the same names of `Chips` in `core/rvm/src/air.rs`, without the chain logic of the
third one. Two shortcuts of the AIR are proved here. It applies the transposed
external layer to the powers of the challenge and not the layer to the state, and it
advances the partial rounds by three at a time. -/
namespace Rvm.Poseidon2

open Lean.Grind (Semiring)

/-- Sixteen lanes. -/
abbrev State := Fin 16 → Ef

/-- Lane `i`, for arithmetic on positions. -/
def get (s : State) (i : Nat) : Ef := s (Fin.ofNat 16 i)

theorem get_val (s : State) (i : Fin 16) : get s i = s i :=
  congrArg s (Fin.ext (Nat.mod_eq_of_lt i.isLt))

private theorem ext_get {s t : State} (h : ∀ i < 16, get s i = get t i) : s = t :=
  funext fun i => (get_val s i).symm.trans ((h i i.isLt).trans (get_val t i))

/-! ## The permutation -/

/-- `KEYS_16`. -/
def key (i : Nat) : Ef := Ef.ofBase (Fp.ofNat (Compiled.Poseidon2.keys.getD i 0))
/-- `DIAG_16`. -/
def diag (i : Nat) : Ef := Ef.ofBase (Fp.ofNat (Compiled.Poseidon2.diag.getD i 0))
/-- `full_key`, for the rounds `0..8`. -/
def fullKey (r i : Nat) : Ef := key (if r < 4 then 16 * r + i else 86 + 16 * (r - 4) + i)
/-- `partial_key`, for the rounds `0..22`. -/
def partialKey (j : Nat) : Ef := key (64 + j)

/-- Output `j` of the matrix `BLOCK` on four lanes. -/
def mix (a b c d : Ef) (j : Nat) : Ef :=
  match j with
  | 0 => 2 * a + 3 * b + c + d
  | 1 => a + 2 * b + 3 * c + d
  | 2 => a + b + 2 * c + 3 * d
  | _ => 3 * a + b + c + 2 * d

/-- `BLOCK` on each of the four blocks. -/
def mixed (s : State) (i : Nat) : Ef :=
  let b := i / 4 * 4
  mix (get s b) (get s (b + 1)) (get s (b + 2)) (get s (b + 3)) (i % 4)

/-- `external`: the blocks, and to each lane the sum of the same lane of all blocks. -/
def external (s : State) : State := fun i =>
  let j := i.val % 4
  mixed s i + (mixed s j + mixed s (j + 4) + mixed s (j + 8) + mixed s (j + 12))

/-- `internal`: the sum of all lanes plus a multiple of the own one. -/
def internal (s : State) : State := fun i => sumTo (get s) 16 + s i * diag i

/-- A state with another first lane. -/
def replace (s : State) (x : Ef) : State := fun i => if i = 0 then x else s i

/-- `full`: keys, seventh powers and the external layer. -/
def full (r : Nat) (s : State) : State := external fun i => (s i + fullKey r i) ^ 7

/-- One partial round: a key and a seventh power on the first lane. -/
def partialRound (j : Nat) (s : State) : State := internal (replace s ((s 0 + partialKey j) ^ 7))

/-- The first `n` partial rounds. -/
def partialRounds (s : State) : Nat → State
  | 0 => s
  | n + 1 => partialRound n (partialRounds s n)

/-- `Poseidon2::permute`, on extension elements. -/
def permute (s : State) : State :=
  let s := full 3 (full 2 (full 1 (full 0 (external s))))
  let s := partialRounds s 22
  full 7 (full 6 (full 5 (full 4 s)))

/-! ## The transposed external layer -/

/-- `-sum_j BLOCK[j][i] v_j`. -/
def column (v : Nat → Ef) (i : Nat) : Ef :=
  match i with
  | 0 => -(2 * v 0 + v 1 + v 2 + 3 * v 3)
  | 1 => -(3 * v 0 + 2 * v 1 + v 2 + v 3)
  | 2 => -(v 0 + 3 * v 1 + 2 * v 2 + v 3)
  | _ => -(v 0 + v 1 + 3 * v 2 + 2 * v 3)

/-- `external_transposed`, on the powers of `alpha`. -/
def externalTransposed (alpha : Ef) (i : Nat) : Ef :=
  let shared := fun j => alpha ^ j + alpha ^ (j + 4) + alpha ^ (j + 8) + alpha ^ (j + 12)
  alpha ^ (i / 4 * 4) * column (alpha ^ ·) (i % 4) + column shared (i % 4)

private theorem column_mix (c : Ef) (v w : Nat → Ef) (a b x y : Ef) :
    (c * column v 0 + column w 0) * a + (c * column v 1 + column w 1) * b +
      (c * column v 2 + column w 2) * x + (c * column v 3 + column w 3) * y =
    -((c * v 0 + w 0) * mix a b x y 0 + (c * v 1 + w 1) * mix a b x y 1 +
      (c * v 2 + w 2) * mix a b x y 2 + (c * v 3 + w 3) * mix a b x y 3) := by
  simp only [column, mix]
  grobner

private theorem weights_block (alpha : Ef) (z : State) (b : Nat) :
    let shared := fun j => alpha ^ j + alpha ^ (j + 4) + alpha ^ (j + 8) + alpha ^ (j + 12)
    externalTransposed alpha (4 * b) * get z (4 * b) +
        externalTransposed alpha (4 * b + 1) * get z (4 * b + 1) +
        externalTransposed alpha (4 * b + 2) * get z (4 * b + 2) +
        externalTransposed alpha (4 * b + 3) * get z (4 * b + 3) =
      -((alpha ^ (4 * b) + shared 0) * mixed z (4 * b) +
        (alpha ^ (4 * b + 1) + shared 1) * mixed z (4 * b + 1) +
        (alpha ^ (4 * b + 2) + shared 2) * mixed z (4 * b + 2) +
        (alpha ^ (4 * b + 3) + shared 3) * mixed z (4 * b + 3)) := by
  intro shared
  have h := column_mix (alpha ^ (4 * b)) (alpha ^ ·) shared (get z (4 * b)) (get z (4 * b + 1))
    (get z (4 * b + 2)) (get z (4 * b + 3))
  simp only [← Semiring.pow_add, Nat.add_zero] at h
  simp only [externalTransposed, mixed, show 4 * b / 4 * 4 = 4 * b by omega,
    show (4 * b + 1) / 4 * 4 = 4 * b by omega, show (4 * b + 2) / 4 * 4 = 4 * b by omega,
    show (4 * b + 3) / 4 * 4 = 4 * b by omega, show 4 * b % 4 = 0 by omega,
    show (4 * b + 1) % 4 = 1 by omega, show (4 * b + 2) % 4 = 2 by omega,
    show (4 * b + 3) % 4 = 3 by omega]
  exact h

private theorem external_block (z : State) (b : Nat) (hb : b < 4) {j : Nat} (hj : j < 4) :
    get (external z) (4 * b + j) = mixed z (4 * b + j) +
      (mixed z j + mixed z (j + 4) + mixed z (j + 8) + mixed z (j + 12)) := by
  have h : (Fin.ofNat 16 (4 * b + j)).val = 4 * b + j := Nat.mod_eq_of_lt (by omega)
  simp only [get, external, h, show (4 * b + j) % 4 = j by omega]

private theorem sum_blocks (f : Nat → Ef) : sumTo f 16 = sumTo (fun b =>
    f (4 * b) + f (4 * b + 1) + f (4 * b + 2) + f (4 * b + 3)) 4 := by
  simp only [sumTo, Nat.mul_zero, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd]
  grobner

/-- The weights move the external layer from the state to the challenge. -/
theorem external_transposed_correct (alpha : Ef) (z : State) :
    sumTo (fun i => externalTransposed alpha i * get z i) 16 =
      -sumTo (fun i => alpha ^ i * get (external z) i) 16 := by
  have right : ∀ b < 4, alpha ^ (4 * b) * get (external z) (4 * b) +
      alpha ^ (4 * b + 1) * get (external z) (4 * b + 1) +
      alpha ^ (4 * b + 2) * get (external z) (4 * b + 2) +
      alpha ^ (4 * b + 3) * get (external z) (4 * b + 3) = _ := fun b hb => by
    rw [show get (external z) (4 * b) = _ from external_block z b hb (j := 0) (by decide),
      external_block z b hb (j := 1) (by decide), external_block z b hb (j := 2) (by decide),
      external_block z b hb (j := 3) (by decide)]
  rw [sum_blocks, sum_blocks, sumTo_congr fun b _ => weights_block alpha z b, sumTo_congr right]
  simp only [sumTo, Nat.mul_zero, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd]
  grobner

/-- `Chips::round`: the batched constraints of full round `r` from `s` to `out`. -/
def round (alpha : Ef) (r : Nat) (s out : State) : Ef :=
  sumTo (fun i => alpha ^ i * get out i +
    externalTransposed alpha i * (get s i + fullKey r i) ^ 7) 16

theorem round_eq (alpha : Ef) (r : Nat) (s out : State) :
    round alpha r s out = batch alpha 16 fun i => get out i - get (full r s) i := by
  have weights := external_transposed_correct alpha fun i => (s i + fullKey r i) ^ 7
  rw [batch_sub, batch_eq_sum, batch_eq_sum, round, sumTo_add]
  have keyed : ∀ i < 16, get (fun i : Fin 16 => (s i + fullKey r i) ^ 7) i =
      (get s i + fullKey r i) ^ 7 := fun i hi => by
    simp only [get, show (Fin.ofNat 16 i).val = i from Nat.mod_eq_of_lt hi]
  rw [sumTo_congr fun i hi => by rw [keyed i hi]] at weights
  rw [weights, full]
  grobner

/-- The round constraint vanishes at sixteen challenges exactly if `out` is the
state after the round. -/
theorem round_iff {r : Nat} {s out : State} {points : List Ef} (nodup : points.Nodup)
    (enough : 16 ≤ points.length) :
    (∀ alpha ∈ points, round alpha r s out = 0) ↔ out = full r s := by
  simp only [round_eq, batch_zero_iff nodup enough]
  exact ⟨fun h => ext_get fun i hi => Ef.sub_eq_zero (h i hi),
    fun h i _ => h ▸ Ef.sub_self _⟩

/-! ## Partial rounds in steps of three -/

/-- The states of the partial rounds if `y` are the outputs of their seventh powers.
Every lane is linear in `s` and `y`. -/
def linear (s : State) (y : Nat → Ef) : Nat → State
  | 0 => s
  | n + 1 => internal (replace (linear s y n) (y n))

/-- `sum_(i in 1..16) DIAG_16[i]^e s[i]`. -/
def rest (s : State) (e : Nat) : Ef := sumTo (fun i => diag (i + 1) ^ e * get s (i + 1)) 15
/-- `sum_(i in 1..16) DIAG_16[i]^e`. -/
def diagPowers (e : Nat) : Ef := sumTo (fun i => diag (i + 1) ^ e) 15

/-- `sums[t]` of `Chips::second`, for `t < 3`: the sum of all lanes in round `t` of a
step, after the seventh power. -/
def sums (s : State) (y : Nat → Ef) (t : Nat) : Ef :=
  let a := y 0 + rest s 0
  let b := y 1 + (rest s 1 + diagPowers 0 * a)
  match t with
  | 0 => a
  | 1 => b
  | _ => y 2 + (rest s 2 + diagPowers 1 * a + diagPowers 0 * b)

/-- `s[0]` of `Chips::second` before round `t` of a step. -/
def lead (s : State) (y : Nat → Ef) (t : Nat) : Ef :=
  if t = 0 then s 0 else diag 0 * y (t - 1) + sums s y (t - 1)

/-- The state of `Chips::second` after a step of one, two or three rounds. -/
def after (s : State) (y : Nat → Ef) (steps : Nat) : State := fun i =>
  if i = 0 then lead s y steps
  else if steps = 1 then diag i ^ 1 * s i + sums s y 0
  else if steps = 2 then diag i ^ 2 * s i + diag i ^ 1 * sums s y 0 + sums s y 1
  else diag i ^ 3 * s i + (diag i ^ 2 * sums s y 0 + diag i ^ 1 * sums s y 1) + sums s y 2

private theorem sum_replace (s : State) (y : Ef) :
    sumTo (get (replace s y)) 16 = y + sumTo (fun i => get s (i + 1)) 15 := by
  rw [sumTo_front (get (replace s y)) 15]
  refine congrArg (y + ·) ?_
  refine sumTo_congr fun i hi => ite_eq_right fun e => ?_
  have := congrArg Fin.val e
  rw [show (Fin.ofNat 16 (i + 1)).val = i + 1 from Nat.mod_eq_of_lt (by omega)] at this
  exact absurd this (Nat.succ_ne_zero i)

/-- The next state from the sum of the lanes. -/
private theorem linear_succ (s : State) (y : Nat → Ef) (n : Nat) (i : Fin 16) :
    linear s y (n + 1) i = y n + sumTo (fun i => get (linear s y n) (i + 1)) 15 +
      (if i = 0 then y n else linear s y n i) * diag i := by
  rw [linear, internal, sum_replace, replace]

/-- The sum of the other lanes of a state that is given lane by lane. -/
private theorem sum_lanes {s t : State} {u v w : Nat → Ef} {a b : Ef}
    (h : ∀ i : Fin 16, i ≠ 0 → t i = u i * s i + v i * a + w i * b) :
    sumTo (fun i => get t (i + 1)) 15 = sumTo (fun i => u (i + 1) * get s (i + 1)) 15 +
      a * sumTo (fun i => v (i + 1)) 15 + b * sumTo (fun i => w (i + 1)) 15 := by
  rw [← sumTo_mul, ← sumTo_mul, ← sumTo_add, ← sumTo_add]
  refine sumTo_congr fun i hi => ?_
  have val : (Fin.ofNat 16 (i + 1)).val = i + 1 := Nat.mod_eq_of_lt (by omega)
  have := h (Fin.ofNat 16 (i + 1)) fun e => by
    have := congrArg Fin.val e
    rw [val] at this
    exact absurd this (Nat.succ_ne_zero i)
  rw [val] at this
  rw [get, this, get]
  grobner

private theorem linear_steps (s : State) (y : Nat → Ef) :
    (∀ i : Fin 16, i ≠ 0 → linear s y 1 i = diag i ^ 1 * s i + sums s y 0) ∧
    (∀ i : Fin 16, i ≠ 0 →
      linear s y 2 i = diag i ^ 2 * s i + diag i ^ 1 * sums s y 0 + sums s y 1) ∧
    (∀ i : Fin 16, i ≠ 0 → linear s y 3 i =
      diag i ^ 3 * s i + (diag i ^ 2 * sums s y 0 + diag i ^ 1 * sums s y 1) + sums s y 2) ∧
    ∀ t < 3, y t + sumTo (fun i => get (linear s y t) (i + 1)) 15 = sums s y t := by
  have zero : y 0 + sumTo (fun i => get (linear s y 0) (i + 1)) 15 = sums s y 0 := by
    have := sum_lanes (t := s) (s := s) (u := fun i => diag i ^ 0) (v := fun _ => 0)
      (w := fun _ => 0) (a := 0) (b := 0) fun i _ => by grobner
    show y 0 + sumTo (fun i => get s (i + 1)) 15 = y 0 + rest s 0
    rw [this, rest]
    grobner
  have one : ∀ i : Fin 16, i ≠ 0 → linear s y 1 i = diag i ^ 1 * s i + sums s y 0 := fun i hi => by
    rw [linear_succ, zero, ite_eq_right hi, linear]
    grobner
  have first : y 1 + sumTo (fun i => get (linear s y 1) (i + 1)) 15 = sums s y 1 := by
    have := sum_lanes (t := linear s y 1) (s := s) (u := fun i => diag i ^ 1)
      (v := fun i => diag i ^ 0) (w := fun _ => 0) (a := sums s y 0) (b := 0) fun i hi => by
        rw [one i hi]
        grobner
    rw [this]
    show _ = y 1 + (rest s 1 + diagPowers 0 * sums s y 0)
    rw [rest, diagPowers]
    grobner
  have two : ∀ i : Fin 16, i ≠ 0 →
      linear s y 2 i = diag i ^ 2 * s i + diag i ^ 1 * sums s y 0 + sums s y 1 := fun i hi => by
    rw [linear_succ, first, ite_eq_right hi, one i hi]
    grobner
  have second : y 2 + sumTo (fun i => get (linear s y 2) (i + 1)) 15 = sums s y 2 := by
    have := sum_lanes (t := linear s y 2) (s := s) (u := fun i => diag i ^ 2)
      (v := fun i => diag i ^ 1) (w := fun i => diag i ^ 0) (a := sums s y 0) (b := sums s y 1)
      fun i hi => by
        rw [two i hi]
        grobner
    rw [this]
    show _ = y 2 + (rest s 2 + diagPowers 1 * sums s y 0 + diagPowers 0 * sums s y 1)
    rw [rest, diagPowers, diagPowers]
    grobner
  refine ⟨one, two, fun i hi => ?_, fun t ht => ?_⟩
  · rw [linear_succ, second, ite_eq_right hi, two i hi]
    grobner
  · match t, ht with
    | 0, _ => exact zero
    | 1, _ => exact first
    | 2, _ => exact second

/-- A step of one, two or three rounds of `Chips::second` is the same as that many
rounds one by one, for any outputs `y` of the seventh powers. The lane that enters
the next seventh power is right before each of them. -/
theorem second_partial_step_correct (s : State) (y : Nat → Ef) :
    (∀ t ≤ 3, lead s y t = linear s y t 0) ∧
      ∀ steps, 1 ≤ steps → steps ≤ 3 → after s y steps = linear s y steps := by
  obtain ⟨one, two, three, sum⟩ := linear_steps s y
  have lane : ∀ t ≤ 3, lead s y t = linear s y t 0 := fun t ht => by
    match t with
    | 0 => rfl
    | t + 1 =>
      rw [linear_succ, sum t (by omega), ite_eq_left rfl, lead, ite_eq_right (Nat.succ_ne_zero t),
        Nat.add_sub_cancel]
      show _ = sums s y t + y t * diag 0
      grobner
  refine ⟨lane, fun steps pos le => funext fun i => ?_⟩
  unfold after
  by_cases hi : i = 0
  · rw [ite_eq_left hi, hi, lane steps le]
  · rw [ite_eq_right hi]
    match steps, pos, le with
    | 1, _, _ => rw [ite_eq_left rfl, one i hi]
    | 2, _, _ => rw [ite_eq_right (by decide), ite_eq_left rfl, two i hi]
    | 3, _, _ => rw [ite_eq_right (by decide), ite_eq_right (by decide), three i hi]

private theorem linear_add (s : State) (y : Nat → Ef) (m : Nat) :
    ∀ n, linear (linear s y m) (fun i => y (m + i)) n = linear s y (m + n)
  | 0 => rfl
  | n + 1 => by rw [linear, linear_add s y m n]; rfl

private theorem linear_congr {s : State} {y z : Nat → Ef} : ∀ {n : Nat}, (∀ j < n, y j = z j) →
    linear s y n = linear s z n
  | 0, _ => rfl
  | n + 1, h => by rw [linear, linear, linear_congr fun j hj => h j (by omega), h n (by omega)]

/-- The state of `Chips::second` after `n` steps of three rounds. -/
def steps (s : State) (y : Nat → Ef) : Nat → State
  | 0 => s
  | n + 1 => after (steps s y n) (fun i => y (3 * n + i)) 3

/-- `s[0]` before partial round `j`. -/
def partialLead (s : State) (y : Nat → Ef) (j : Nat) : Ef :=
  lead (steps s y (j / 3)) (fun i => y (j / 3 * 3 + i)) (j % 3)

/-- The state after all 22 partial rounds: seven steps of three rounds, and one more. -/
def partialEnd (s : State) (y : Nat → Ef) : State := after (steps s y 7) (fun i => y (21 + i)) 1

/-- The eight steps of the loop are the 22 partial rounds. If each `y j` is the seventh
power of the first lane before round `j`, they compute `partialRounds`. -/
theorem second_partial_22_correct (s : State) (y : Nat → Ef) :
    (∀ j < 22, partialLead s y j = linear s y j 0) ∧ partialEnd s y = linear s y 22 ∧
    ((∀ j < 22, y j = (partialLead s y j + partialKey j) ^ 7) ↔
      ∀ j < 22, y j = (partialRounds s j 0 + partialKey j) ^ 7) ∧
    ((∀ j < 22, y j = (partialLead s y j + partialKey j) ^ 7) →
      partialEnd s y = partialRounds s 22) := by
  have loop : ∀ n, steps s y n = linear s y (3 * n) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [steps, (second_partial_step_correct _ _).2 3 (by decide) (by decide), ih, linear_add]
      rfl
  have leads (j : Nat) : partialLead s y j = linear s y j 0 := by
    rw [partialLead, (second_partial_step_correct _ _).1 _ (by omega), loop,
      Nat.mul_comm 3 (j / 3), linear_add, Nat.div_add_mod']
  have last : partialEnd s y = linear s y 22 := by
    rw [partialEnd, (second_partial_step_correct _ _).2 1 (by decide) (by decide), loop, linear_add]
  have honest : ∀ n, (∀ j < n, y j = (linear s y j 0 + partialKey j) ^ 7) →
      linear s y n = partialRounds s n := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro h
      rw [linear, h n (by omega), ih fun j hj => h j (by omega)]
      rfl
  have honest' : ∀ n, (∀ j < n, y j = (partialRounds s j 0 + partialKey j) ^ 7) →
      linear s y n = partialRounds s n := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro h
      rw [linear, h n (by omega), ih fun j hj => h j (by omega)]
      rfl
  refine ⟨fun j _ => leads j, last, ⟨fun h j hj => ?_, fun h j hj => ?_⟩, fun h => ?_⟩
  · rw [← honest j fun i hi => leads i ▸ h i (by omega), ← leads]
    exact h j hj
  · rw [leads, honest' j fun i hi => h i (by omega)]
    exact h j hj
  · rw [last]
    exact honest 22 fun j hj => leads j ▸ h j hj

/-! ## The three rows

`m₀`, `m₁` and `m₂` are the main columns of the rows. A row also reads the first 20
columns of the next one. -/

/-- Sixteen columns from `start`. -/
def columns (m : Nat → Ef) (start : Nat) : State := fun i => m (start + i)

/-- `carry`: the next row repeats four lanes. -/
def carry (alpha : Ef) (m next : Nat → Ef) (start : Nat) : Ef :=
  batch alpha 4 fun i => next (16 + i) - m (start + i)

/-- `Chips::first`: the external layer and the first four full rounds. -/
def first (alpha : Ef) (m next : Nat → Ef) : Ef :=
  round alpha 0 (external (columns m 0)) (columns m 16) +
    (alpha ^ 16 * round alpha 1 (columns m 16) (columns m 32) +
      alpha ^ 32 * round alpha 2 (columns m 32) (columns m 48) +
      alpha ^ 48 * round alpha 3 (columns m 48) (columns next 0) + alpha ^ 64 * carry alpha m next 0)

/-- `Chips::second`: the 22 partial rounds and two full rounds. -/
def second (alpha : Ef) (m next : Nat → Ef) : Ef :=
  let y := fun j => m (20 + j)
  sumTo (fun j => alpha ^ j * y j +
      -1 * alpha ^ j * (partialLead (columns m 0) y j + partialKey j) ^ 7) 22 +
    (alpha ^ 22 * round alpha 4 (partialEnd (columns m 0) y) (columns m 42) +
      alpha ^ 38 * round alpha 5 (columns m 42) (columns next 0) + alpha ^ 54 * carry alpha m next 16)

/-- The two rounds of `Chips::third`, as in `permutation_rows`. -/
def third (alpha : Ef) (m : Nat → Ef) : Ef :=
  round alpha 6 (columns m 0) (columns m 20) + alpha ^ 16 * round alpha 7 (columns m 20) (columns m 36)

/-- The constraints that `first` batches. -/
def firstEquation (m next : Nat → Ef) (i : Nat) : Ef :=
  piece 0 16 (fun i => m (16 + i) - get (full 0 (external (columns m 0))) i) i +
  piece 16 16 (fun i => m (32 + i) - get (full 1 (columns m 16)) i) i +
  piece 32 16 (fun i => m (48 + i) - get (full 2 (columns m 32)) i) i +
  piece 48 16 (fun i => next i - get (full 3 (columns m 48)) i) i +
  piece 64 4 (fun i => next (16 + i) - m i) i

/-- The constraints that `second` batches. -/
def secondEquation (m next : Nat → Ef) (i : Nat) : Ef :=
  let y := fun j => m (20 + j)
  piece 0 22 (fun j => y j - (partialLead (columns m 0) y j + partialKey j) ^ 7) i +
  piece 22 16 (fun i => m (42 + i) - get (full 4 (partialEnd (columns m 0) y)) i) i +
  piece 38 16 (fun i => next i - get (full 5 (columns m 42)) i) i +
  piece 54 4 (fun i => next (16 + i) - m (16 + i)) i

/-- The constraints that `third` batches. -/
def thirdEquation (m : Nat → Ef) (i : Nat) : Ef :=
  piece 0 16 (fun i => m (20 + i) - get (full 6 (columns m 0)) i) i +
  piece 16 16 (fun i => m (36 + i) - get (full 7 (columns m 20)) i) i

private theorem get_columns {m : Nat → Ef} {start i : Nat} (h : i < 16) :
    get (columns m start) i = m (start + i) :=
  congrArg (fun i => m (start + i)) (Nat.mod_eq_of_lt h)

private theorem round_columns (alpha : Ef) (r : Nat) (s : State) (m : Nat → Ef) (start : Nat) :
    round alpha r s (columns m start) =
      batch alpha 16 fun i => m (start + i) - get (full r s) i := by
  rw [round_eq]
  exact batch_congr fun i hi => by rw [get_columns hi]

theorem first_eq_batch (alpha : Ef) (m next : Nat → Ef) {n : Nat} (h : 68 ≤ n) :
    first alpha m next = batch alpha n (firstEquation m next) := by
  unfold firstEquation first carry
  simp only [batch_add, batch_piece alpha _ (show 0 + 16 ≤ n by omega),
    batch_piece alpha _ (show 16 + 16 ≤ n by omega), batch_piece alpha _ (show 32 + 16 ≤ n by omega),
    batch_piece alpha _ (show 48 + 16 ≤ n by omega), batch_piece alpha _ (show 64 + 4 ≤ n by omega),
    round_columns, Nat.zero_add, Semiring.pow_zero]
  grobner

theorem second_eq_batch (alpha : Ef) (m next : Nat → Ef) {n : Nat} (h : 58 ≤ n) :
    second alpha m next = batch alpha n (secondEquation m next) := by
  unfold secondEquation second carry
  have partials (y z : Nat → Ef) : sumTo (fun j => alpha ^ j * y j + -1 * alpha ^ j * z j) 22 =
      batch alpha 22 fun j => y j - z j := by
    rw [batch_eq_sum]
    exact sumTo_congr fun i _ => by grobner
  simp only [batch_add, batch_piece alpha _ (show 0 + 22 ≤ n by omega),
    batch_piece alpha _ (show 22 + 16 ≤ n by omega), batch_piece alpha _ (show 38 + 16 ≤ n by omega),
    batch_piece alpha _ (show 54 + 4 ≤ n by omega), partials, round_columns, Nat.zero_add,
    Semiring.pow_zero]
  grobner

theorem third_eq_batch (alpha : Ef) (m : Nat → Ef) {n : Nat} (h : 32 ≤ n) :
    third alpha m = batch alpha n (thirdEquation m) := by
  unfold thirdEquation third
  simp only [batch_add, batch_piece alpha _ (show 0 + 16 ≤ n by omega),
    batch_piece alpha _ (show 16 + 16 ≤ n by omega), round_columns, Semiring.pow_zero]
  grobner

/-- The columns of the three rows hold the states and the seventh powers of the
permutation of the first sixteen, and the last two rows repeat four input lanes. -/
structure IsTrace (m₀ m₁ m₂ : Nat → Ef) : Prop where
  round0 : columns m₀ 16 = full 0 (external (columns m₀ 0))
  round1 : columns m₀ 32 = full 1 (columns m₀ 16)
  round2 : columns m₀ 48 = full 2 (columns m₀ 32)
  round3 : columns m₁ 0 = full 3 (columns m₀ 48)
  partials : ∀ j < 22, m₁ (20 + j) = (partialRounds (columns m₁ 0) j 0 + partialKey j) ^ 7
  round4 : columns m₁ 42 = full 4 (partialRounds (columns m₁ 0) 22)
  round5 : columns m₂ 0 = full 5 (columns m₁ 42)
  round6 : columns m₂ 20 = full 6 (columns m₂ 0)
  round7 : columns m₂ 36 = full 7 (columns m₂ 20)
  carry1 : ∀ i < 4, m₁ (16 + i) = m₀ i
  carry2 : ∀ i < 4, m₂ (16 + i) = m₁ (16 + i)

private theorem columns_iff {m : Nat → Ef} {start : Nat} {s : State} :
    columns m start = s ↔ ∀ i < 16, m (start + i) - get s i = 0 := by
  constructor
  · intro h i hi
    rw [← h, get_columns hi]
    exact Ef.sub_self _
  · exact fun h => ext_get fun i hi => (get_columns hi).trans (Ef.sub_eq_zero (h i hi))

/-- The constraints of the three rows hold exactly if the columns are a trace. -/
theorem equations_iff {m₀ m₁ m₂ : Nat → Ef} :
    ((∀ i < 68, firstEquation m₀ m₁ i = 0) ∧ (∀ i < 58, secondEquation m₁ m₂ i = 0) ∧
      ∀ i < 32, thirdEquation m₂ i = 0) ↔ IsTrace m₀ m₁ m₂ := by
  constructor
  · intro ⟨h₀, h₁, h₂⟩
    have a0 : ∀ i < 16, m₀ (16 + i) - get (full 0 (external (columns m₀ 0))) i = 0 := fun i hi => by
      have := h₀ (0 + i) (by omega)
      rw [firstEquation, piece_at _ hi, piece_off _ (by omega), piece_off _ (by omega),
        piece_off _ (by omega), piece_off _ (by omega)] at this
      simpa only [Ef.zero_add, Semiring.add_zero] using this
    have a1 : ∀ i < 16, m₀ (32 + i) - get (full 1 (columns m₀ 16)) i = 0 := fun i hi => by
      have := h₀ (16 + i) (by omega)
      rw [firstEquation, piece_off _ (by omega), piece_at _ hi, piece_off _ (by omega),
        piece_off _ (by omega), piece_off _ (by omega)] at this
      simpa only [Ef.zero_add, Semiring.add_zero] using this
    have a2 : ∀ i < 16, m₀ (48 + i) - get (full 2 (columns m₀ 32)) i = 0 := fun i hi => by
      have := h₀ (32 + i) (by omega)
      rw [firstEquation, piece_off _ (by omega), piece_off _ (by omega), piece_at _ hi,
        piece_off _ (by omega), piece_off _ (by omega)] at this
      simpa only [Ef.zero_add, Semiring.add_zero] using this
    have a3 : ∀ i < 16, m₁ (0 + i) - get (full 3 (columns m₀ 48)) i = 0 := fun i hi => by
      have := h₀ (48 + i) (by omega)
      rw [firstEquation, piece_off _ (by omega), piece_off _ (by omega), piece_off _ (by omega),
        piece_at _ hi, piece_off _ (by omega)] at this
      simpa only [Nat.zero_add, Ef.zero_add, Semiring.add_zero] using this
    have a4 : ∀ i < 4, m₁ (16 + i) - m₀ i = 0 := fun i hi => by
      have := h₀ (64 + i) (by omega)
      rw [firstEquation, piece_off _ (by omega), piece_off _ (by omega), piece_off _ (by omega),
        piece_off _ (by omega), piece_at _ hi] at this
      simpa only [Ef.zero_add, Semiring.add_zero] using this
    have b0 : ∀ i < 22,
        m₁ (20 + i) - (partialLead (columns m₁ 0) (fun j => m₁ (20 + j)) i + partialKey i) ^ 7 = 0 := fun i hi => by
      have := h₁ (0 + i) (by omega)
      rw [secondEquation, piece_at _ hi, piece_off _ (by omega), piece_off _ (by omega),
        piece_off _ (by omega)] at this
      simpa only [Ef.zero_add, Semiring.add_zero] using this
    have b1 : ∀ i < 16,
        m₁ (42 + i) - get (full 4 (partialEnd (columns m₁ 0) fun j => m₁ (20 + j))) i = 0 := fun i hi => by
      have := h₁ (22 + i) (by omega)
      rw [secondEquation, piece_off _ (by omega), piece_at _ hi, piece_off _ (by omega),
        piece_off _ (by omega)] at this
      simpa only [Ef.zero_add, Semiring.add_zero] using this
    have b2 : ∀ i < 16, m₂ (0 + i) - get (full 5 (columns m₁ 42)) i = 0 := fun i hi => by
      have := h₁ (38 + i) (by omega)
      rw [secondEquation, piece_off _ (by omega), piece_off _ (by omega), piece_at _ hi,
        piece_off _ (by omega)] at this
      simpa only [Nat.zero_add, Ef.zero_add, Semiring.add_zero] using this
    have b3 : ∀ i < 4, m₂ (16 + i) - m₁ (16 + i) = 0 := fun i hi => by
      have := h₁ (54 + i) (by omega)
      rw [secondEquation, piece_off _ (by omega), piece_off _ (by omega), piece_off _ (by omega),
        piece_at _ hi] at this
      simpa only [Ef.zero_add, Semiring.add_zero] using this
    have c0 : ∀ i < 16, m₂ (20 + i) - get (full 6 (columns m₂ 0)) i = 0 := fun i hi => by
      have := h₂ (0 + i) (by omega)
      rw [thirdEquation, piece_at _ hi, piece_off _ (by omega)] at this
      simpa only [Ef.zero_add, Semiring.add_zero] using this
    have c1 : ∀ i < 16, m₂ (36 + i) - get (full 7 (columns m₂ 20)) i = 0 := fun i hi => by
      have := h₂ (16 + i) (by omega)
      rw [thirdEquation, piece_off _ (by omega), piece_at _ hi] at this
      simpa only [Ef.zero_add, Semiring.add_zero] using this
    have ⟨_, _, honest, last⟩ := second_partial_22_correct (columns m₁ 0) fun j => m₁ (20 + j)
    have partials := fun j hj => Ef.sub_eq_zero (b0 j hj)
    exact ⟨columns_iff.2 a0, columns_iff.2 a1, columns_iff.2 a2, columns_iff.2 a3,
      honest.1 partials, last partials ▸ columns_iff.2 b1, columns_iff.2 b2, columns_iff.2 c0,
      columns_iff.2 c1, fun i hi => Ef.sub_eq_zero (a4 i hi), fun i hi => Ef.sub_eq_zero (b3 i hi)⟩
  · intro t
    have ⟨_, _, honest, last⟩ := second_partial_22_correct (columns m₁ 0) fun j => m₁ (20 + j)
    have partials := honest.2 t.partials
    have equal {x y : Ef} (h : x = y) : x - y = 0 := h ▸ Ef.sub_self x
    have a3 := columns_iff.1 t.round3
    have b2 := columns_iff.1 t.round5
    simp only [Nat.zero_add] at a3 b2
    refine ⟨fun i _ => ?_, fun i _ => ?_, fun i _ => ?_⟩
    · rw [firstEquation, piece_zero (columns_iff.1 t.round0), piece_zero (columns_iff.1 t.round1),
        piece_zero (columns_iff.1 t.round2), piece_zero a3,
        piece_zero fun i hi => equal (t.carry1 i hi)]
      simp only [Semiring.add_zero]
    · rw [secondEquation, piece_zero fun j hj => equal (partials j hj), last partials,
        piece_zero (columns_iff.1 t.round4), piece_zero b2,
        piece_zero fun i hi => equal (t.carry2 i hi)]
      simp only [Semiring.add_zero]
    · rw [thirdEquation, piece_zero (columns_iff.1 t.round6), piece_zero (columns_iff.1 t.round7),
        Semiring.add_zero]

/-- The output of a trace is the permutation of its input. -/
theorem IsTrace.output {m₀ m₁ m₂ : Nat → Ef} (t : IsTrace m₀ m₁ m₂) :
    columns m₂ 36 = permute (columns m₀ 0) ∧ ∀ i < 4, m₂ (16 + i) = m₀ i :=
  ⟨by rw [t.round7, t.round6, t.round5, t.round4, t.round3, t.round2, t.round1, t.round0]; rfl,
    fun i hi => (t.carry2 i hi).trans (t.carry1 i hi)⟩

/-- The first row of the honest prover. -/
def row₀ (s : State) (i : Nat) : Ef :=
  let r₀ := full 0 (external s)
  let r₁ := full 1 r₀
  if i < 16 then get s i else if i < 32 then get r₀ (i - 16)
  else if i < 48 then get r₁ (i - 32) else get (full 2 r₁) (i - 48)

/-- The second row. -/
def row₁ (s : State) (i : Nat) : Ef :=
  let r₃ := full 3 (full 2 (full 1 (full 0 (external s))))
  if i < 16 then get r₃ i else if i < 20 then get s (i - 16)
  else if i < 42 then (partialRounds r₃ (i - 20) 0 + partialKey (i - 20)) ^ 7
  else get (full 4 (partialRounds r₃ 22)) (i - 42)

/-- The third row. -/
def row₂ (s : State) (i : Nat) : Ef :=
  let r₅ := full 5 (columns (row₁ s) 42)
  let r₆ := full 6 r₅
  if i < 16 then get r₅ i else if i < 20 then get s (i - 16)
  else if i < 36 then get r₆ (i - 20) else get (full 7 r₆) (i - 36)

private theorem columns_of {m : Nat → Ef} {start : Nat} {s : State}
    (h : ∀ i < 16, m (start + i) = get s i) : columns m start = s :=
  ext_get fun i hi => (get_columns hi).trans (h i hi)

/-- Every input has a trace. -/
theorem rows_trace (s : State) :
    columns (row₀ s) 0 = s ∧ IsTrace (row₀ s) (row₁ s) (row₂ s) := by
  -- Column `start + i` of a row lies in the range of this start.
  have c0 : columns (row₀ s) 0 = s := columns_of fun i hi => by
    dsimp only [row₀]
    rw [ite_eq_left (by omega), Nat.zero_add]
  have c1 : columns (row₀ s) 16 = full 0 (external s) := columns_of fun i hi => by
    dsimp only [row₀]
    rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  have c2 : columns (row₀ s) 32 = full 1 (full 0 (external s)) := columns_of fun i hi => by
    dsimp only [row₀]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      Nat.add_sub_cancel_left]
  have c3 : columns (row₀ s) 48 = full 2 (full 1 (full 0 (external s))) :=
    columns_of fun i hi => by
      dsimp only [row₀]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        Nat.add_sub_cancel_left]
  have c4 : columns (row₁ s) 0 = full 3 (full 2 (full 1 (full 0 (external s)))) :=
    columns_of fun i hi => by
      dsimp only [row₁]
      rw [ite_eq_left (by omega), Nat.zero_add]
  have c5 : columns (row₁ s) 42 = full 4 (partialRounds (columns (row₁ s) 0) 22) := by
    rw [c4]
    refine columns_of fun i hi => ?_
    dsimp only [row₁]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      Nat.add_sub_cancel_left]
  have c6 : columns (row₂ s) 0 = full 5 (columns (row₁ s) 42) := by
    refine columns_of fun i hi => ?_
    dsimp only [row₂]
    rw [ite_eq_left (by omega), Nat.zero_add]
  have c7 : columns (row₂ s) 20 = full 6 (columns (row₂ s) 0) := by
    rw [c6]
    refine columns_of fun i hi => ?_
    dsimp only [row₂]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      Nat.add_sub_cancel_left]
  have c8 : columns (row₂ s) 36 = full 7 (columns (row₂ s) 20) := by
    rw [c7, c6]
    refine columns_of fun i hi => ?_
    dsimp only [row₂]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      Nat.add_sub_cancel_left]
  have d1 : ∀ i < 4, row₁ s (16 + i) = get s i := fun i hi => by
    dsimp only [row₁]
    rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  have d2 : ∀ i < 4, row₂ s (16 + i) = get s i := fun i hi => by
    dsimp only [row₂]
    rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  refine ⟨c0, by rw [c0, c1], by rw [c2, c1], by rw [c3, c2], by rw [c4, c3], fun j hj => ?_, c5,
    c6, c7, c8, fun i hi => ?_, fun i hi => (d2 i hi).trans (d1 i hi).symm⟩
  · rw [c4]
    dsimp only [row₁]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      Nat.add_sub_cancel_left]
  · rw [d1 i hi]
    exact (ite_eq_left (show i < 16 by omega)).symm

/-- Rows that satisfy the batched constraints at 68 distinct challenges are a trace,
and a trace satisfies them at all. -/
theorem three_rows_trace {points : List Ef} (nodup : points.Nodup) (enough : 68 ≤ points.length)
    {m₀ m₁ m₂ : Nat → Ef} :
    (∀ alpha ∈ points, first alpha m₀ m₁ = 0 ∧ second alpha m₁ m₂ = 0 ∧ third alpha m₂ = 0) ↔
      IsTrace m₀ m₁ m₂ := by
  rw [← equations_iff, ← batch_zero_iff nodup enough,
    ← batch_zero_iff nodup (Nat.le_trans (by decide : 58 ≤ 68) enough),
    ← batch_zero_iff nodup (Nat.le_trans (by decide : 32 ≤ 68) enough)]
  simp only [first_eq_batch _ _ _ (Nat.le_refl 68), second_eq_batch _ _ _ (Nat.le_refl 58),
    third_eq_batch _ _ (Nat.le_refl 32)]
  exact ⟨fun h => ⟨fun a m => (h a m).1, fun a m => (h a m).2.1, fun a m => (h a m).2.2⟩,
    fun h a m => ⟨h.1 a m, h.2.1 a m, h.2.2 a m⟩⟩

/-- Three rows accepted at 68 distinct challenges prove one permutation. For an input, an
output and four lanes, there are such rows with them exactly if the output is the
permutation of the input and the lanes are its first four. The other columns are
witnesses, so the output alone does not make given rows valid. -/
theorem poseidon2_three_rows_iff {points : List Ef} (nodup : points.Nodup)
    (enough : 68 ≤ points.length) (s out : State) (lanes : Nat → Ef) :
    (∃ m₀ m₁ m₂ : Nat → Ef, columns m₀ 0 = s ∧ columns m₂ 36 = out ∧
      (∀ i < 4, m₂ (16 + i) = lanes i) ∧
      ∀ alpha ∈ points, first alpha m₀ m₁ = 0 ∧ second alpha m₁ m₂ = 0 ∧ third alpha m₂ = 0) ↔
    out = permute s ∧ ∀ i < 4, lanes i = get s i := by
  simp only [three_rows_trace nodup enough]
  constructor
  · rintro ⟨m₀, m₁, m₂, rfl, rfl, same, t⟩
    refine ⟨t.output.1, fun i hi => ?_⟩
    rw [← same i hi, t.output.2 i hi, get_columns (by omega), Nat.zero_add]
  · rintro ⟨rfl, same⟩
    have ⟨input, t⟩ := rows_trace s
    refine ⟨_, _, _, input, ?_, fun i hi => ?_, t⟩
    · rw [t.output.1, input]
    · rw [t.output.2 i hi, same i hi]
      exact ite_eq_left (show i < 16 by omega)

end Rvm.Poseidon2
