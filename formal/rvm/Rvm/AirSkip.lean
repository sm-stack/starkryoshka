import Rvm.Compiled.Verifier
import Rvm.Memory
import Rvm.Spec.Types

/-! Blocks that the native evaluation of `core/rvm/src/air.rs` skips.

`Native::absent` is `v == Ef::ZERO`. Where `evaluate_with`, `terms_with`, `program_hash` and
`chains` ask it about a selector or a sum of selectors that is zero, they leave out a block. The
recorder, the recursive verifier and the circuits never skip. So `Bus.rowConstraint` is what these
compute (`rust_air_symbolic_equiv`), and `nativeConstraint` here is the same formula with every
guard of Rust. It is written by hand, and `native_skips_only_zero_blocks` in the Rust tests compares
the two functions of the crate.

Most blocks are a multiple of their own guard. Four are not, and for these it is a property of the
selectors that the skipped block is zero (`SkipExact`). Every row of a valid machine has it
(`skip_exact_on_rows`). Arbitrary selectors need not have it, and not even zeros and ones do: with
no selector but `TRANSCRIPT` the native evaluation skips the capacity equation of the third
permutation row. No condition can be dropped (`skip_conditions_needed`). -/
namespace Rvm

open Spec (AirInputs)
open Lean.Grind (Semiring)

/-- A block that Rust skips if all of its guards are zero. -/
def skip (guards : List Ef) (x : Ef) : Ef := if guards.all (· == 0) then 0 else x

namespace Bus

section
variable (l : Layout) (s m n : Nat → Ef)

/-- Slots `0..16` with the guard of `rate`, which corrects the first two. -/
def nativePortTerm (k : Nat) : Term where
  num := portReads s k - s Sel.MEMORY * m (48 + k) +
    (if k < 2 then skip [s Sel.TRANSCRIPT + s Sel.TO_CHAIN] (s Sel.TO_CHAIN * stop m * m 59) else 0)
  entry := fun j =>
    let chain := if k < 2 then s Sel.TO_CHAIN else 0
    let rate := skip [s Sel.TRANSCRIPT + s Sel.TO_CHAIN]
    tuple [1, portAddress l s m k + rate (chain * (((4 + k : Nat) : Ef) + m 52)),
      m (3 * k) + rate (chain * (tail n k 0 - m (3 * k))),
      m (3 * k + 1) + rate (chain * (tail n k 1 - m (3 * k + 1))),
      m (3 * k + 2) + rate (chain * (tail n k 2 - m (3 * k + 2)))] j

/-- The terms of `rate`. -/
def nativeRateTerm (j : Nat) : Term where
  num := skip [s Sel.TRANSCRIPT + s Sel.TO_CHAIN] (rateTerm l s m n j).num
  entry := fun i => skip [s Sel.TRANSCRIPT + s Sel.TO_CHAIN] ((rateTerm l s m n j).entry i)

/-- Slots `16..24` with the guards of `rate`, `requests`, `instructions`, `program_hash` and
`chains`. -/
def nativeOtherTerm (k : Nat) : Term :=
  let requests := skip [fold s]
  let instructions := skip [program s]
  let constants := skip [s Sel.CONSTANT]
  let hash := skip [s Sel.HASH]
  let own := skip [s Sel.CHAIN]
  let chain := skip [s Sel.TO_CHAIN]
  let base := s (Sel.BASE + 1)
  match k with
  | 16 => ⟨(nativeRateTerm l s m n 0).num + requests base,
      fun j => (nativeRateTerm l s m n 0).entry j + requests (base * request s m 1 0 j)⟩
  | 17 => ⟨(nativeRateTerm l s m n 1).num - requests base,
      fun j => (nativeRateTerm l s m n 1).entry j + requests (base * request s m 1 1 j)⟩
  | 18 => ⟨(nativeRateTerm l s m n 2).num - requests base,
      fun j => (nativeRateTerm l s m n 2).entry j + requests (base * request s m 1 2 j)⟩
  | 19 => nativeRateTerm l s m n 3
  | 20 => ⟨instructions (program s) + constants (s Sel.CONSTANT) - hash (s Sel.HASH) -
        own (s Sel.CHAIN), fun j => instructions (instruction l s m j) +
      constants (s Sel.CONSTANT * constantChunk l s m 0 j) + hash (s Sel.HASH * hashChunk s n 0 j) +
      own (s Sel.CHAIN * ownState s m j)⟩
  | 21 => ⟨requests (fold s) + constants (s Sel.CONSTANT) - hash (s Sel.HASH) +
        chain (s Sel.TO_CHAIN * (1 - stop m)), fun j => requests (fold s * request s m 0 0 j) +
      constants (s Sel.CONSTANT * constantChunk l s m 1 j) + hash (s Sel.HASH * hashChunk s n 1 j) +
      chain (s Sel.TO_CHAIN * nextState s m j)⟩
  | 22 => ⟨constants (s Sel.CONSTANT) - requests (fold s) - hash (s Sel.HASH) +
        own (s Sel.CHAIN * stop m), fun j => requests (fold s * request s m 0 1 j) +
      constants (s Sel.CONSTANT * constantChunk l s m 2 j) + hash (s Sel.HASH * hashChunk s n 2 j) +
      own (s Sel.CHAIN * ownEnd s m j)⟩
  | _ => ⟨constants (s Sel.CONSTANT) - requests (fold s) + chain (s Sel.TO_CHAIN * stop m),
      fun j => requests (fold s * request s m 0 2 j) +
      constants (s Sel.CONSTANT * constantChunk l s m 3 j) + chain (s Sel.TO_CHAIN * nextStart s m j)⟩

/-- The terms of a row, as the native evaluation computes them. -/
def nativeTerm (k : Nat) : Term :=
  if k < 16 then nativePortTerm l s m n k else nativeOtherTerm l s m n k

end

/-- `rowConstraint` with the guards of `evaluate_with`. -/
def nativeConstraint (s m next program : Nat → Ef) (hashEnd : Ef) (lookups : Nat → Ef)
    (alpha : Ef) : Ef :=
  let on := fun i x => skip [s i] (s i * x)
  skip [s 0, s 1, s 2] (on 0 (Poseidon2.first alpha m next) + on 1 (Poseidon2.second alpha m next) +
    skip [s 2] (s 2 * (Poseidon2.third alpha m + alpha ^ 36 * batch alpha 4 (Chips.placed m next) +
        alpha ^ 40 * batch alpha 12 (Chips.flags s m)) +
      alpha ^ 52 * capacity s (Chips.thirdRow m next) alpha +
      hashEnd * (alpha ^ 56 * batch alpha 4 fun i => m (36 + i) - program i))) +
  skip [s Sel.BASE, s (Sel.BASE + 1), s Sel.EXT, s (Sel.EXT + 1), s Sel.EQUALITY, s Sel.DOT,
      s Sel.SBOX, s Sel.GATE, s Sel.FIXED, s Sel.CONSTANT]
    (skip [s Sel.BASE, s (Sel.BASE + 1), s Sel.EXT, s (Sel.EXT + 1)]
        (batch alpha Chips.COUNT (Chips.folds s m next)) +
      on Sel.EQUALITY (batch alpha 8 (Chips.equality m)) +
      on Sel.DOT (batch alpha 2 (Chips.dot m)) +
      on Sel.SBOX (batch alpha 8 (Chips.sbox m)) +
      on Sel.GATE (batch alpha 4 (Chips.gate m)) +
      on Sel.FIXED (batch alpha 4 (Chips.fixed m)) +
      on Sel.CONSTANT (batch alpha 16 (Chips.constant m))) +
  on Sel.DIGITS (batch alpha 47 (Digits.equation m)) +
  alpha ^ Chips.COUNT * batch alpha LOOKUPS lookups

end Bus

/-- The constraint of a row with its lookups, as in `rust_air_symbolic_equiv`. -/
def rowValue (l : Layout) (restarts : List Nat) (x : AirInputs) : Ef :=
  Bus.rowConstraint x.selectors x.main x.next x.program (hashEnd l restarts x.selectors)
    (Bus.lookup (fun k => (Bus.term l x.selectors x.main x.next k).num)
      (fun k => (Bus.term l x.selectors x.main x.next k).den x.beta x.gamma)
      (fun k => triple x.aux (3 + 3 * k)) (triple x.aux 0) (triple x.aux 39) x.publicSum
      (x.selectors Sel.FIRST) (x.selectors Sel.LAST)) x.alpha

/-- The same with all guards. -/
def nativeRowValue (l : Layout) (restarts : List Nat) (x : AirInputs) : Ef :=
  Bus.nativeConstraint x.selectors x.main x.next x.program (hashEnd l restarts x.selectors)
    (Bus.lookup (fun k => (Bus.nativeTerm l x.selectors x.main x.next k).num)
      (fun k => (Bus.nativeTerm l x.selectors x.main x.next k).den x.beta x.gamma)
      (fun k => triple x.aux (3 + 3 * k)) (triple x.aux 0) (triple x.aux 39) x.publicSum
      (x.selectors Sel.FIRST) (x.selectors Sel.LAST)) x.alpha

/-- One condition on the selectors for each block that is no multiple of its own guard: if Rust skips
it, the selectors in it are zero. -/
def SkipCondition (s : Nat → Ef) : Nat → Prop
  /- `rate` is skipped if `TRANSCRIPT + TO_CHAIN` is zero. -/
  | 0 => s Sel.TRANSCRIPT + s Sel.TO_CHAIN = 0 → s Sel.TO_CHAIN = 0
  /- `requests` is skipped if the second rows of both folds add up to zero. -/
  | 1 => Bus.fold s = 0 → s (Sel.BASE + 1) = 0
  /- `instructions` is skipped if all program rows add up to zero. -/
  | 2 => Bus.program s = 0 → Bus.wired s = 0 ∧ Bus.fold s + s Sel.DIGITS = 0
  /- `third` is skipped without a third permutation row. It also has the capacity and the end of the
  program hash, which have selectors of their own. -/
  | _ => s (Sel.P + 2) = 0 → s Sel.TO_CHAIN = 0 ∧ s Sel.HASH + s Sel.TRANSCRIPT = 0 ∧
    s Sel.HASH_FIRST = 0 ∧ s Sel.HASH_LAST = 0

instance (s : Nat → Ef) (i : Nat) : Decidable (SkipCondition s i) := by
  unfold SkipCondition
  split <;> infer_instance

/-- All four conditions. -/
def SkipExact (s : Nat → Ef) : Prop := ∀ i < 4, SkipCondition s i

/-! ## The native evaluation is exact -/

private theorem skip_eq {guards : List Ef} {x : Ef} (h : (∀ g ∈ guards, g = 0) → x = 0) :
    skip guards x = x := by
  unfold skip
  split
  · next all => exact (h fun g m => eq_of_beq (List.all_eq_true.1 all g m)).symm
  · rfl

private theorem skip_one {g x : Ef} (h : g = 0 → x = 0) : skip [g] x = x :=
  skip_eq fun all => h (all g (.head _))

/-- A multiple of the guard. -/
private theorem skip_mul (g x : Ef) : skip [g] (g * x) = g * x :=
  skip_one fun e => by rw [e, Semiring.zero_mul]

private theorem skip_self (g : Ef) : skip [g] g = g := skip_one id

private theorem tuple_zero : ∀ {xs : List Ef}, (∀ x ∈ xs, x = 0) → ∀ i, Bus.tuple xs i = 0
  | [], _, _ => rfl
  | x :: _, h, 0 => h x (.head _)
  | _ :: xs, h, i + 1 => tuple_zero (xs := xs) (fun x m => h x (.tail _ m)) i

private theorem hash_end_of_zero {s : Nat → Ef} (zero : s Sel.HASH_LAST = 0) (l : Layout)
    (restarts : List Nat) : hashEnd l restarts s = 0 := by
  rw [hashEnd, zero]
  induction restarts with
  | nil => rfl
  | cons block restarts ih => rw [List.foldl_cons, Semiring.zero_mul, ih]

private theorem term_ext {t u : Bus.Term} (num : t.num = u.num) (entry : ∀ i, t.entry i = u.entry i) :
    t = u := by
  cases t
  cases u
  cases num
  cases funext entry
  rfl

section
variable {l : Layout} {s : Nat → Ef}

private theorem native_port (rate : SkipCondition s 0) (m n : Nat → Ef) (k : Nat) :
    Bus.nativePortTerm l s m n k = Bus.portTerm l s m n k := by
  have chain (x : Ef) : skip [s Sel.TRANSCRIPT + s Sel.TO_CHAIN] (s Sel.TO_CHAIN * x) =
      s Sel.TO_CHAIN * x := skip_one fun e => by rw [rate e, Semiring.zero_mul]
  have none (x : Ef) : skip [s Sel.TRANSCRIPT + s Sel.TO_CHAIN] (0 * x) = 0 * x :=
    skip_one fun _ => Semiring.zero_mul x
  unfold Bus.nativePortTerm Bus.portTerm
  by_cases h : k < 2
  · simp only [h, ite_true, Semiring.mul_assoc, chain]
  · simp only [h, ite_false, none]

private theorem native_rate (rate : SkipCondition s 0) (m n : Nat → Ef) (j : Nat) :
    Bus.nativeRateTerm l s m n j = Bus.rateTerm l s m n j := by
  have both (e : s Sel.TRANSCRIPT + s Sel.TO_CHAIN = 0) : s Sel.TRANSCRIPT = 0 ∧ s Sel.TO_CHAIN = 0 := by
    have chain := rate e
    rw [chain, Semiring.add_zero] at e
    exact ⟨e, chain⟩
  refine term_ext (skip_one fun e => ?_) fun i => skip_one fun e => ?_
  · obtain ⟨tape, chain⟩ := both e
    show s Sel.TRANSCRIPT + s Sel.TO_CHAIN - s Sel.TO_CHAIN * m 61 = 0
    rw [tape, chain]
    grobner
  · obtain ⟨tape, chain⟩ := both e
    refine tuple_zero (fun x m => ?_) i
    simp only [tape, chain, Semiring.zero_mul, Semiring.add_zero, List.mem_cons, List.not_mem_nil,
      or_false, or_self] at m
    exact m

private theorem native_other (rate : SkipCondition s 0)
    (requests : SkipCondition s 1) (instructions : SkipCondition s 2) (m n : Nat → Ef) (k : Nat) :
    Bus.nativeOtherTerm l s m n k = Bus.otherTerm l s m n k := by
  have base : skip [Bus.fold s] (s (Sel.BASE + 1)) = s (Sel.BASE + 1) := skip_one requests
  have base' (x : Ef) : skip [Bus.fold s] (s (Sel.BASE + 1) * x) = s (Sel.BASE + 1) * x :=
    skip_one fun e => by rw [requests e, Semiring.zero_mul]
  have sent (j : Nat) : skip [Bus.program s] (Bus.instruction l s m j) = Bus.instruction l s m j :=
    skip_one fun e => by
      obtain ⟨wired, rest⟩ := instructions e
      have second : 0 + Bus.fold s + s Sel.DIGITS = 0 := by rw [Semiring.add_assoc, rest]; rfl
      refine tuple_zero (fun x m => ?_) j
      simp only [e, wired, second, Semiring.zero_mul, List.mem_cons, List.not_mem_nil, or_false,
        or_self] at m
      exact m
  unfold Bus.nativeOtherTerm Bus.otherTerm
  dsimp only
  simp only [native_rate rate, skip_mul, skip_self, base, base', sent]
  split <;> first | rfl | (split <;> first | rfl | contradiction)

private theorem native_term_eq (rate : SkipCondition s 0)
    (requests : SkipCondition s 1) (instructions : SkipCondition s 2) (m n : Nat → Ef) (k : Nat) :
    Bus.nativeTerm l s m n k = Bus.term l s m n k := by
  rw [Bus.nativeTerm, Bus.term, native_port rate,
    native_other rate requests instructions]

private theorem native_constraint_eq (third : SkipCondition s 3) (restarts : List Nat)
    (m next program lookups : Nat → Ef) (alpha : Ef) :
    Bus.nativeConstraint s m next program (hashEnd l restarts s) lookups alpha =
      Bus.rowConstraint s m next program (hashEnd l restarts s) lookups alpha := by
  have gone (e : s 2 = 0) : capacity s (Chips.thirdRow m next) alpha = 0 ∧
      hashEnd l restarts s = 0 := by
    obtain ⟨chain, sponge, start, turn⟩ := third e
    refine ⟨?_, hash_end_of_zero turn l restarts⟩
    simp only [capacity, chain, sponge, start, turn]
    grobner
  have row (x z : Ef) : skip [s 2] (s 2 * x +
      alpha ^ 52 * capacity s (Chips.thirdRow m next) alpha + hashEnd l restarts s * z) =
      s 2 * x + alpha ^ 52 * capacity s (Chips.thirdRow m next) alpha +
        hashEnd l restarts s * z := skip_one fun e => by
    rw [e, (gone e).1, (gone e).2]
    grobner
  have folds : (∀ g ∈ [s Sel.BASE, s (Sel.BASE + 1), s Sel.EXT, s (Sel.EXT + 1)], g = 0) →
      batch alpha Chips.COUNT (Chips.folds s m next) = 0 := fun zero =>
    batch_zero fun i _ => Chips.folds_absent (zero _ (.head _)) (zero _ (.tail _ (.tail _ (.head _))))
      (zero _ (.tail _ (.head _))) (zero _ (.tail _ (.tail _ (.tail _ (.head _))))) i
  unfold Bus.nativeConstraint Bus.rowConstraint Chips.evaluate
  simp only [skip_mul, row, skip_eq folds]
  rw [skip_eq fun zero => ?first, skip_eq fun zero => ?second]
  case first =>
    have e : s 2 = 0 := zero _ (.tail _ (.tail _ (.head _)))
    rw [zero (s 0) (.head _), zero (s 1) (.tail _ (.head _)), e, (gone e).1, (gone e).2]
    grobner
  case second =>
    simp only [List.forall_mem_cons] at zero
    obtain ⟨base, base', ext, ext', equality, dot, sbox, gate, fixed, constant, _⟩ := zero
    rw [folds (by simp only [List.forall_mem_cons]; exact ⟨base, base', ext, ext', nofun⟩), equality,
      dot, sbox, gate, fixed, constant]
    grobner
  grobner

/-- The native evaluation is the constraint of the model, for any columns and challenges. -/
theorem native_skip_exact (restarts : List Nat) {x : AirInputs} (exact : SkipExact x.selectors) :
    nativeRowValue l restarts x = rowValue l restarts x := by
  rw [nativeRowValue, rowValue, native_constraint_eq (exact 3 (by decide))]
  simp only [native_term_eq (exact 0 (by decide)) (exact 1 (by decide)) (exact 2 (by decide))]

end

/-! ## Rows of a trace -/

/-- The second of two flags is zero if their sum is. -/
private theorem flag_sum {p q : Prop} [Decidable p] [Decidable q] (h : flag p + flag q = 0) :
    flag q = 0 := by
  by_cases hq : q
  · rw [flag_true hq] at h
    by_cases hp : p
    · rw [flag_true hp] at h
      exact absurd h (by decide)
    · rw [flag_false hp] at h
      exact absurd h (by decide)
  · exact flag_false hq

/-- On every row of a valid machine a skipped block is zero. -/
theorem skip_exact_on_rows {l : Layout} {restarts : List Nat} (valid : l.Valid)
    (fits : RestartsValid l restarts) (row : Nat) : SkipExact (markedAtRow l restarts row)
  | 0, _ => fun h => by
    rw [Trace.selector_eq l restarts row (by decide), Trace.selector_eq l restarts row (by decide)] at h
    rw [Trace.selector_eq l restarts row (by decide)]
    exact flag_sum h
  | 1, _ => fun h => by
    rw [Bus.fold, Trace.selector_eq l restarts row (by decide),
      Trace.selector_eq l restarts row (by decide), Semiring.add_comm] at h
    rw [Trace.selector_eq l restarts row (by decide)]
    exact flag_sum h
  | 2, _ => fun h => by
    let Here (i : Nat) := (¬row < 3 * l.permutations ∧ l.programStart ≤ row) ∧ l.block row = some i
    have value (i : Nat) (low : 9 ≤ i) (high : i < 18) :
        markedAtRow l restarts row i = flag (Here i) := by
      rw [Trace.selector_eq l restarts row
        ⟨fun e => by unfold Sel.HASH_LAST at e; omega, fun e => by unfold Sel.INDEX at e; omega⟩]
      refine flag_congr ?_
      match i, low, high with
      | 9, _, _ | 10, _, _ | 11, _, _ | 12, _, _ | 13, _, _ | 14, _, _ | 15, _, _ | 16, _, _
      | 17, _, _ => exact and_assoc.symm
      | i + 18, _, high => omega
    -- A row has at most one of these blocks, so the sum of their selectors is zero or one.
    have none (i : Nat) (low : 9 ≤ i) (high : i < 18) : ¬Here i := fun here => by
      have value (j : Nat) (low : 9 ≤ j) (high : j < 18) :
          markedAtRow l restarts row j = if j = i then 1 else 0 := by
        rw [value j low high]
        by_cases e : j = i
        · rw [ite_eq_left e, flag_true (e ▸ here)]
        · rw [ite_eq_right e, flag_false fun c => e (Option.some.inj (c.2.symm.trans here.2))]
      rw [Bus.program, Bus.wired, Bus.fold, Bus.leaf, value Sel.GATE (by decide) (by decide),
        value Sel.DOT (by decide) (by decide), value Sel.SBOX (by decide) (by decide),
        value (Sel.BASE + 1) (by decide) (by decide), value (Sel.EXT + 1) (by decide) (by decide),
        value Sel.BASE (by decide) (by decide), value Sel.EXT (by decide) (by decide),
        value Sel.DIGITS (by decide) (by decide), value Sel.EQUALITY (by decide) (by decide)] at h
      revert h
      match i, low, high with
      | 9, _, _ | 10, _, _ | 11, _, _ | 12, _, _ | 13, _, _ | 14, _, _ | 15, _, _ | 16, _, _
      | 17, _, _ => decide
      | i + 18, _, high => omega
    have zero (i : Nat) (low : 9 ≤ i) (high : i < 18) : markedAtRow l restarts row i = 0 :=
      (value i low high).trans (flag_false (none i low high))
    rw [Bus.wired, Bus.fold, zero Sel.GATE (by decide) (by decide), zero Sel.DOT (by decide) (by decide),
      zero Sel.SBOX (by decide) (by decide), zero (Sel.BASE + 1) (by decide) (by decide),
      zero (Sel.EXT + 1) (by decide) (by decide), zero Sel.DIGITS (by decide) (by decide)]
    decide
  | 3, _ => fun h => by
    rw [Trace.selector_eq l restarts row (by decide)] at h
    have out : ¬(row < 3 * l.permutations ∧ row % 3 = 2) := fun set => by
      rw [flag_true (show l.isSet row (Sel.P + 2) from set)] at h
      exact absurd h (by decide)
    have zero (i : Nat) (hi : i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 7) : markedAtRow l restarts row i = 0 := by
      rcases hi with rfl | rfl | rfl | rfl <;>
        exact (Trace.selector_eq l restarts row (by decide)).trans (flag_false fun set => out set.1)
    refine ⟨zero 5 (by decide), ?_, zero 7 (by decide), ?_⟩
    · rw [show markedAtRow l restarts row Sel.HASH = 0 from zero 3 (by decide),
        show markedAtRow l restarts row Sel.TRANSCRIPT = 0 from zero 4 (by decide)]
      rfl
    · have order := valid.order
      rw [markedAtRow, ite_eq_right, Layout.selectorsAtRow, ite_eq_right (by decide)]
      · exact flag_false fun set => out set.1
      · rintro ⟨-, m⟩
        obtain ⟨block, mem, rfl⟩ := List.mem_map.1 m
        have := fits.2 block mem
        unfold turn at out
        omega
  | i + 4, high => absurd high (Nat.not_lt_of_le (Nat.le_add_left 4 i))

/-! ## Other selectors -/

/-- Selectors that are zero apart from these. -/
def sparse (xs : List (Nat × Ef)) (i : Nat) : Ef := ((xs.find? (·.1 == i)).map (·.2)).getD 0

/-- Any columns and challenges, with these selectors. -/
def probe (xs : List (Nat × Ef)) : AirInputs where
  main i := (i : Nat)
  next i := (i + 1 : Nat)
  aux i := (i + 2 : Nat)
  selectors := sparse xs
  program i := (i : Nat)
  alphas i := 2 ^ i
  betas i := 3 ^ i
  gamma := 5
  publicSum := 7
  beta := 3
  alpha := 2
  words i := (i : Nat)
  point _ := 0

/-- Only the lookups differ. -/
private theorem lookups_differ {l : Layout} {x : AirInputs} (third : SkipCondition x.selectors 3)
    (h : x.alpha ^ Chips.COUNT * batch x.alpha Bus.LOOKUPS
        (Bus.lookup (fun k => (Bus.nativeTerm l x.selectors x.main x.next k).num)
          (fun k => (Bus.nativeTerm l x.selectors x.main x.next k).den x.beta x.gamma)
          (fun k => triple x.aux (3 + 3 * k)) (triple x.aux 0) (triple x.aux 39) x.publicSum
          (x.selectors Sel.FIRST) (x.selectors Sel.LAST)) ≠
      x.alpha ^ Chips.COUNT * batch x.alpha Bus.LOOKUPS
        (Bus.lookup (fun k => (Bus.term l x.selectors x.main x.next k).num)
          (fun k => (Bus.term l x.selectors x.main x.next k).den x.beta x.gamma)
          (fun k => triple x.aux (3 + 3 * k)) (triple x.aux 0) (triple x.aux 39) x.publicSum
          (x.selectors Sel.FIRST) (x.selectors Sel.LAST))) :
    nativeRowValue l [] x ≠ rowValue l [] x := fun e => h (by
  rw [nativeRowValue, rowValue, native_constraint_eq third, Bus.rowConstraint, Bus.rowConstraint] at e
  generalize Chips.evaluate _ _ _ _ _ _ = y at e
  grobner)

private theorem only_transcript (i : Nat) :
    (probe [(Sel.TRANSCRIPT, 1)]).selectors i = if i = Sel.TRANSCRIPT then 1 else 0 := by
  show sparse _ _ = _
  by_cases e : i = Sel.TRANSCRIPT
  · rw [e]
    rfl
  · have no : (Sel.TRANSCRIPT == i) = false := Bool.eq_false_iff.2 fun c => e (eq_of_beq c).symm
    rw [ite_eq_right e, sparse, List.find?_cons, no]
    rfl

/-- With no selector but this one, the capacity of the next permutation is skipped. -/
private theorem capacity_differs : nativeRowValue Compiled.Verifier.Child.layout []
    (probe [(Sel.TRANSCRIPT, 1)]) ≠ rowValue Compiled.Verifier.Child.layout []
      (probe [(Sel.TRANSCRIPT, 1)]) := by
  intro e
  rw [nativeRowValue, rowValue] at e
  simp only [native_term_eq (l := Compiled.Verifier.Child.layout)
    (s := (probe [(Sel.TRANSCRIPT, 1)]).selectors) (by decide) (by decide) (by decide)] at e
  have cancel {x y z : Ef} (h : x + z = y + z) : x = y := by grobner
  have e := cancel e
  simp only [Chips.evaluate, only_transcript 0, only_transcript 1, only_transcript 2,
    only_transcript Sel.DIGITS, ite_eq_right (show 0 ≠ Sel.TRANSCRIPT by decide),
    ite_eq_right (show 1 ≠ Sel.TRANSCRIPT by decide), ite_eq_right (show 2 ≠ Sel.TRANSCRIPT by decide),
    ite_eq_right (show Sel.DIGITS ≠ Sel.TRANSCRIPT by decide), Semiring.zero_mul] at e
  exact absurd e (by decide +kernel)

/-- No condition can be dropped: for each one there are selectors with the other three for which the
native evaluation has another value. Selectors that are zero or one are no exception. -/
theorem skip_conditions_needed :
    (∀ i < 4, ∃ x : AirInputs, (∀ j < 4, j ≠ i → SkipCondition x.selectors j) ∧
      nativeRowValue Compiled.Verifier.Child.layout [] x ≠
        rowValue Compiled.Verifier.Child.layout [] x) ∧
    ∃ x : AirInputs, (∀ i, x.selectors i = if i = Sel.TRANSCRIPT then 1 else 0) ∧
      nativeRowValue Compiled.Verifier.Child.layout [] x ≠
        rowValue Compiled.Verifier.Child.layout [] x := by
  refine ⟨fun i hi => ?_, probe [(Sel.TRANSCRIPT, 1)], only_transcript, capacity_differs⟩
  match i, hi with
  | 0, _ => exact ⟨probe [(Sel.TRANSCRIPT, -1), (Sel.TO_CHAIN, 1), (Sel.P + 2, 1)], by decide,
      lookups_differ (by decide) (by decide +kernel)⟩
  | 1, _ => exact ⟨probe [(Sel.BASE + 1, 1), (Sel.EXT + 1, -1)], by decide,
      lookups_differ (by decide) (by decide +kernel)⟩
  | 2, _ => exact ⟨probe [(Sel.GATE, 1), (Sel.EQUALITY, -1)], by decide,
      lookups_differ (by decide) (by decide +kernel)⟩
  | 3, _ => exact ⟨probe [(Sel.TRANSCRIPT, 1)], by decide, capacity_differs⟩

end Rvm
