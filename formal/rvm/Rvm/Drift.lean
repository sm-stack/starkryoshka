import Rvm.Memory
import Rvm.Reflect.Table
import Rvm.Spec.Inputs

/-! The hand-written formulas against values that the Rust crate computes.

`Compiled/Drift` has the values of the selectors, of every chip, of the lookup terms and
of the whole constraint at one arbitrary row and point, and one Poseidon2 permutation. The
kernel evaluates the models at the same arguments. A formula that changes on one side
only then differs there, unless the point happens to be a zero of the
difference.

`Compiled/Verifier` has one proof of a small machine that the native verifier accepts, with
its challenges. The kernel evaluates the parts of `Verifier.Accepts` on it that the
theorems at the end list. The other paths and most of the transcript are left out, because
each permutation takes the kernel time. This module is constructive. -/
noncomputable section

namespace Rvm

open Reflect (force force_eq nth nth_eq nth_drop)

/-! ## Strict evaluation

The kernel evaluates lazily. In the loop of `residues` every value enters the
next step several times, and its unevaluated terms would fill the memory. The
functions below pass on numerals. -/

section
variable {α : Type}

private def forceEf (x : Ef) (k : Ef → α) : α :=
  force x.c0.val fun a => force x.c1.val fun b => force x.c2.val fun c =>
    k ⟨Fp.ofNat a, Fp.ofNat b, Fp.ofNat c⟩

private theorem forceEf_eq (x : Ef) (k : Ef → α) : forceEf x k = k x := by
  unfold forceEf
  rw [force_eq, force_eq, force_eq, Fp.ofNat_val, Fp.ofNat_val, Fp.ofNat_val]

/-- `s x + r y`, with one expression of numerals for each coordinate. The kernel multiplies numerals
much faster than it unfolds the operations of `Fp`. -/
private def lerp (s r x y : Ef) : Ef :=
  let a := fun (x : Ef) => x.c0.val
  let b := fun (x : Ef) => x.c1.val
  let c := fun (x : Ef) => x.c2.val
  ⟨Fp.ofNat (Nat.add (Nat.add (Nat.mul (a s) (a x)) (Nat.add (Nat.mul (b s) (c x)) (Nat.mul (c s) (b x))))
      (Nat.add (Nat.mul (a r) (a y)) (Nat.add (Nat.mul (b r) (c y)) (Nat.mul (c r) (b y))))),
    Fp.ofNat (Nat.add
      (Nat.add (Nat.add (Nat.add (Nat.mul (a s) (b x)) (Nat.mul (b s) (a x)))
        (Nat.add (Nat.mul (b s) (c x)) (Nat.mul (c s) (b x)))) (Nat.mul (c s) (c x)))
      (Nat.add (Nat.add (Nat.add (Nat.mul (a r) (b y)) (Nat.mul (b r) (a y)))
        (Nat.add (Nat.mul (b r) (c y)) (Nat.mul (c r) (b y)))) (Nat.mul (c r) (c y)))),
    Fp.ofNat (Nat.add
      (Nat.add (Nat.add (Nat.add (Nat.mul (a s) (c x)) (Nat.mul (b s) (b x))) (Nat.mul (c s) (a x)))
        (Nat.mul (c s) (c x)))
      (Nat.add (Nat.add (Nat.add (Nat.mul (a r) (c y)) (Nat.mul (b r) (b y))) (Nat.mul (c r) (a y)))
        (Nat.mul (c r) (c y))))⟩

private theorem lerp_eq (s r x y : Ef) : lerp s r x y = s * x + r * y := by
  have add (m n : Nat) : Fp.ofNat (Nat.add m n) = Fp.ofNat m + Fp.ofNat n := Fp.ofNat_add m n
  have mul (m n : Nat) : Fp.ofNat (Nat.mul m n) = Fp.ofNat m * Fp.ofNat n := Fp.ofNat_mul m n
  simp only [lerp, add, mul, Fp.ofNat_val]
  rfl

/-- The three residues. -/
private def three (a b c : Ef) : Nat → Ef
  | 0 => a
  | 1 => b
  | _ => c

private theorem three_eq (f : Nat → Ef) {i : Nat} (hi : i < 3) : three (f 0) (f 1) (f 2) i = f i :=
  match i, hi with
  | 0, _ | 1, _ | 2, _ => rfl
  | _ + 3, h => absurd h (by omega)

private def forceThree (f : Nat → Ef) (k : (Nat → Ef) → α) : α :=
  forceEf (f 0) fun a => forceEf (f 1) fun b => forceEf (f 2) fun c => k (three a b c)

private theorem forceThree_eq (f : Nat → Ef) (k : (Nat → Ef) → α) :
    forceThree f k = k (three (f 0) (f 1) (f 2)) := by
  unfold forceThree
  rw [forceEf_eq, forceEf_eq, forceEf_eq]

/-- `residues` for one of the ends: `k all below`. -/
private def residues (r : Nat → Ef) (ends : List Nat) (e : Nat) :
    Nat → ((Nat → Ef) → (Nat → Ef) → α) → α
  | 0, k => k (three 1 0 0) (three 0 0 0)
  | b + 1, k => residues r ends e b fun all below =>
    forceThree (fun i =>
      if ends.any fun e => e / 2 ^ b / 2 ≠ 0 then
        lerp (1 - r b) (r b) (all i) (all ((i + 3 - weight b) % 3))
      else all i) fun all' =>
    forceThree (fun i =>
      if e / 2 ^ b % 2 = 1 then lerp (1 - r b) (r b) (all i) (below ((i + 3 - weight b) % 3))
      else if e % 2 ^ b ≠ 0 then (1 - r b) * below i
      else below i) fun below' => k all' below'

private theorem residues_eq (r : Nat → Ef) (ends : List Nat) (e : Nat) :
    ∀ (b : Nat) (k : (Nat → Ef) → (Nat → Ef) → α), residues r ends e b k =
      k (three (allMod r ends b 0) (allMod r ends b 1) (allMod r ends b 2))
        (three (belowMod r ends e b 0) (belowMod r ends e b 1) (belowMod r ends e b 2))
  | 0, _ => rfl
  | b + 1, k => by
    have shift (i : Nat) : (i + 3 - weight b) % 3 < 3 := Nat.mod_lt _ (by decide)
    rw [residues, residues_eq r ends e b, forceThree_eq, forceThree_eq]
    simp only [lerp_eq, three_eq (allMod r ends b) (shift _), three_eq (belowMod r ends e b) (shift _)]
    rfl

end

/-- `belowMod`, evaluated strictly. -/
private def below (r : Nat → Ef) (ends : List Nat) (e n i : Nat) : Ef :=
  residues r ends e n fun _ below => below i

private theorem below_eq (r : Nat → Ef) (ends : List Nat) (e n : Nat) {i : Nat} (hi : i < 3) :
    below r ends e n i = belowMod r ends e n i := by
  unfold below
  rw [residues_eq, three_eq _ hi]

/-- `markedAtPoint` with the strict loop in the selectors that use it. -/
private def strictSelectors (l : Layout) (restarts : List Nat) (r : Nat → Ef) (i : Nat) : Ef :=
  let n := l.rowLog
  let start := l.hash + l.transcript
  let ends := [3 * l.hash, 3 * start, 3 * (start + l.chain)]
  let rows := below r [3 * l.permutations] (3 * l.permutations) n
  match i with
  | 0 | 1 | 2 => rows i
  | 3 => below r ends (3 * l.hash) n 2
  | 4 => below r ends (3 * start) n 2 - below r ends (3 * l.hash) n 2
  | 5 => below r ends (3 * (start + l.chain)) n 2 - below r ends (3 * start) n 2
  | 6 => rows 2 - (below r ends (3 * start) n 2 + rowAtPoint r (3 * start + 2) n)
  | i => markedAtPoint l restarts r i

private theorem strict_selectors_eq (l : Layout) (restarts : List Nat) (r : Nat → Ef) (i : Nat) :
    strictSelectors l restarts r i = markedAtPoint l restarts r i := by
  have two : 2 < 3 := by decide
  unfold strictSelectors
  split
  · exact below_eq _ _ _ _ (by decide)
  · exact below_eq _ _ _ _ (by decide)
  · exact below_eq _ _ _ _ (by decide)
  · exact below_eq _ _ _ _ two
  · dsimp only
    rw [below_eq _ _ _ _ two, below_eq _ _ _ _ two]
    rfl
  · dsimp only
    rw [below_eq _ _ _ _ two, below_eq _ _ _ _ two]
    rfl
  · dsimp only
    rw [below_eq _ _ _ _ two, below_eq _ _ _ _ two]
    rfl
  · rfl

/-! ### The permutation of base elements

All samples of the permutation have base elements. The functions below compute with
numerals modulo `P`, and `Computes` says that they follow `permute`. -/

/-- The base element of a numeral. -/
private def base (n : Nat) : Ef := Ef.ofBase (Fp.ofNat n)

private theorem base_add (m n : Nat) : base (m + n) = base m + base n := by
  rw [base, Fp.ofNat_add, Ef.ofBase_add]
  rfl

private theorem base_mul (m n : Nat) : base (m * n) = base m * base n := by
  rw [base, Fp.ofNat_mul, Ef.ofBase_mul]
  rfl

private theorem base_pow (m : Nat) : ∀ n, base (m ^ n) = base m ^ n
  | 0 => rfl
  | n + 1 => by
    rw [Nat.pow_succ, base_mul, base_pow m n]
    rfl

private theorem base_mod (n : Nat) : base (n % P) = base n :=
  congrArg Ef.ofBase (Fp.ext (Nat.mod_mod n P))

namespace Poseidon2
variable {α : Type}

private def lift (f : Nat → Nat) : State := fun i => base (f i)

private theorem get_lift (f : Nat → Nat) {i : Nat} (hi : i < 16) : get (lift f) i = base (f i) :=
  congrArg (fun i => base (f i)) (Nat.mod_eq_of_lt hi)

private def forceList : List Nat → (List Nat → α) → α
  | [], k => k []
  | x :: xs, k => force x fun x => forceList xs fun xs => k (x :: xs)

private theorem forceList_eq : ∀ (xs : List Nat) (k : List Nat → α), forceList xs k = k xs
  | [], _ => rfl
  | x :: xs, k => by rw [forceList, force_eq, forceList_eq xs]

/-- `run k` is `k` of the lanes of `s`. -/
private def Computes (run : ((Nat → Nat) → α) → α) (s : State) : Prop :=
  ∃ f, (∀ k, run k = k f) ∧ lift f = s

private theorem Computes.bind {run : ((Nat → Nat) → α) → α} {s t : State}
    {next : (Nat → Nat) → ((Nat → Nat) → α) → α} (first : Computes run s)
    (second : ∀ f, lift f = s → Computes (next f) t) :
    Computes (fun k => run fun f => next f k) t :=
  have ⟨f, e, same⟩ := first
  have ⟨g, e', same'⟩ := second f same
  ⟨g, fun k => (e _).trans (e' k), same'⟩

/-- All lanes modulo `P`. -/
private def lanes (f : Nat → Nat) (k : (Nat → Nat) → α) : α :=
  forceList ((List.range 16).map fun i => f i % P) fun xs => k (nth 0 xs)

private theorem lanes_computes (f : Nat → Nat) : Computes (α := α) (lanes f) (lift f) := by
  refine ⟨_, fun k => forceList_eq _ _, funext fun i => ?_⟩
  show base (nth 0 _ i.val) = base (f i)
  rw [nth_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt]
  exact base_mod _

/-! Inside the permutation a state is a list of sixteen numerals, and each layer walks it once. -/

/-- `run k` is `k` of a list with the lanes of `s`. -/
private def Lists (run : (List Nat → α) → α) (s : State) : Prop :=
  ∃ xs, xs.length = 16 ∧ (∀ k, run k = k xs) ∧ lift (nth 0 xs) = s

private theorem Lists.bind {run : (List Nat → α) → α} {s t : State}
    {next : List Nat → (List Nat → α) → α} (first : Lists run s)
    (second : ∀ xs, xs.length = 16 → lift (nth 0 xs) = s → Lists (next xs) t) :
    Lists (fun k => run fun xs => next xs k) t :=
  have ⟨xs, size, e, same⟩ := first
  have ⟨ys, size', e', same'⟩ := second xs size same
  ⟨ys, size', fun k => (e _).trans (e' k), same'⟩

/-- The entries `g x y` modulo `P` of two lists. -/
private def zipThen (g : Nat → Nat → Nat) (xs : List Nat) : List Nat → (List Nat → α) → α :=
  List.rec (motive := fun _ => List Nat → (List Nat → α) → α) (fun _ k => k [])
    (fun x _ rest ys k => List.rec (motive := fun _ => α) (k []) (fun y ys _ =>
      force (Nat.mod (g x y) P) fun z => rest ys fun zs => k (z :: zs)) ys) xs

private theorem zipThen_eq (g : Nat → Nat → Nat) : ∀ (xs ys : List Nat) (k : List Nat → α),
    zipThen g xs ys k = k (List.zipWith (fun x y => g x y % P) xs ys)
  | [], _, _ | _ :: _, [], _ => rfl
  | x :: xs, y :: ys, k => by
    show force _ (fun z => zipThen g xs ys fun zs => k (z :: zs)) = _
    rw [force_eq, zipThen_eq g xs ys]
    rfl

private theorem nth_zip (f : Nat → Nat → Nat) : ∀ {xs ys : List Nat} {i : Nat}, i < xs.length →
    i < ys.length → nth 0 (List.zipWith f xs ys) i = f (nth 0 xs i) (nth 0 ys i)
  | [], _, _, h, _ | _ :: _, [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _ :: _, 0, _, _ => rfl
  | _ :: xs, _ :: ys, i + 1, h, h' =>
    nth_zip f (xs := xs) (ys := ys) (i := i) (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ h')

private theorem zip_lists (g : Nat → Nat → Nat) {xs ys : List Nat} (hx : xs.length = 16)
    (hy : 16 ≤ ys.length) : Lists (α := α) (zipThen g xs ys)
      (fun i => base (g (nth 0 xs i) (nth 0 ys i))) := by
  refine ⟨_, ?_, zipThen_eq g xs ys, funext fun i => ?_⟩
  · rw [List.length_zipWith, hx, Nat.min_eq_left hy]
  · show base (nth 0 _ i.val) = _
    rw [nth_zip _ (Nat.lt_of_lt_of_eq i.isLt hx.symm) (Nat.lt_of_lt_of_le i.isLt hy)]
    exact base_mod _

private def mixBase (a b c d j : Nat) : Nat :=
  match j with
  | 0 => 2 * a + 3 * b + c + d
  | 1 => a + 2 * b + 3 * c + d
  | 2 => a + b + 2 * c + 3 * d
  | _ => 3 * a + b + c + 2 * d

private theorem mix_base (a b c d j : Nat) :
    base (mixBase a b c d j) = mix (base a) (base b) (base c) (base d) j := by
  unfold mixBase mix
  split <;> simp only [base_add, base_mul] <;> rfl

/-- The next four entries and the others. -/
private def fourThen (xs : List Nat) (k : Nat → Nat → Nat → Nat → List Nat → α) (none : α) : α :=
  List.rec (motive := fun _ => α) none (fun a xs _ => List.rec (motive := fun _ => α) none
    (fun b xs _ => List.rec (motive := fun _ => α) none (fun c xs _ =>
      List.rec (motive := fun _ => α) none (fun d xs _ => k a b c d xs) xs) xs) xs) xs

/-- The products of `n` blocks with `BLOCK`, and the sums of their columns. -/
private def blocksList (n : Nat) : List Nat → Nat → Nat → Nat → Nat →
    (List Nat → Nat → Nat → Nat → Nat → α) → α :=
  Nat.rec (motive := fun _ => List Nat → Nat → Nat → Nat → Nat →
      (List Nat → Nat → Nat → Nat → Nat → α) → α) (fun _ s₀ s₁ s₂ s₃ k => k [] s₀ s₁ s₂ s₃)
    (fun _ next xs s₀ s₁ s₂ s₃ k => fourThen xs (fun a b c d xs =>
      force (Nat.add (Nat.add (Nat.add (Nat.mul 2 a) (Nat.mul 3 b)) c) d) fun x =>
      force (Nat.add (Nat.add (Nat.add a (Nat.mul 2 b)) (Nat.mul 3 c)) d) fun y =>
      force (Nat.add (Nat.add (Nat.add a b) (Nat.mul 2 c)) (Nat.mul 3 d)) fun z =>
      force (Nat.add (Nat.add (Nat.add (Nat.mul 3 a) b) c) (Nat.mul 2 d)) fun w =>
        next xs (Nat.add s₀ x) (Nat.add s₁ y) (Nat.add s₂ z) (Nat.add s₃ w) fun ms =>
          k (x :: y :: z :: w :: ms)) (k [] s₀ s₁ s₂ s₃)) n

private theorem blocks_step (n a b c d : Nat) (xs : List Nat) (s₀ s₁ s₂ s₃ : Nat)
    (k : List Nat → Nat → Nat → Nat → Nat → α) :
    blocksList (n + 1) (a :: b :: c :: d :: xs) s₀ s₁ s₂ s₃ k =
      blocksList n xs (s₀ + mixBase a b c d 0) (s₁ + mixBase a b c d 1) (s₂ + mixBase a b c d 2)
        (s₃ + mixBase a b c d 3) fun ms => k (mixBase a b c d 0 :: mixBase a b c d 1 ::
          mixBase a b c d 2 :: mixBase a b c d 3 :: ms) := by
  simp only [blocksList, fourThen, force_eq]
  rfl

private def externalList (xs : List Nat) (k : List Nat → α) : α :=
  blocksList 4 xs 0 0 0 0 fun ms a b c d =>
    zipThen Nat.add ms [a, b, c, d, a, b, c, d, a, b, c, d, a, b, c, d] k

/-- Lane `i` of the blocks. -/
private def mixedBase (f : Nat → Nat) (i : Nat) : Nat :=
  let b := i / 4 * 4
  mixBase (f b) (f (b + 1)) (f (b + 2)) (f (b + 3)) (i % 4)

private theorem external_list : ∀ {xs : List Nat}, xs.length = 16 → ∀ k : List Nat → α,
    externalList xs k = k ((List.range 16).map fun i =>
      (mixedBase (nth 0 xs) i + (mixedBase (nth 0 xs) (i % 4) + mixedBase (nth 0 xs) (i % 4 + 4) +
        mixedBase (nth 0 xs) (i % 4 + 8) + mixedBase (nth 0 xs) (i % 4 + 12))) % P)
  | [x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉, xa, xb, xc, xd, xe, xf], _, k => by
    show blocksList (0 + 1 + 1 + 1 + 1) _ 0 0 0 0 _ = _
    simp only [blocks_step, zipThen_eq, Nat.zero_add]
    rfl

private theorem external_lists {xs : List Nat} (size : xs.length = 16) :
    Lists (α := α) (externalList xs) (external (lift (nth 0 xs))) := by
  refine ⟨_, ?_, external_list size, funext fun i => ?_⟩
  · rw [List.length_map, List.length_range]
  · have lane (i : Nat) (hi : i < 16) : base (mixedBase (nth 0 xs) i) = mixed (lift (nth 0 xs)) i := by
      refine (mix_base _ _ _ _ _).trans ?_
      unfold mixed
      dsimp only
      rw [get_lift _ (by omega), get_lift _ (by omega), get_lift _ (by omega), get_lift _ (by omega)]
    show base (nth 0 _ i.val) = _
    rw [nth_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt]
    show base (_ % P) = _
    rw [base_mod, base_add, base_add, base_add, base_add, lane _ i.isLt, lane _ (by omega),
      lane _ (by omega), lane _ (by omega), lane _ (by omega)]
    rfl

private def fullList (r : Nat) (xs : List Nat) (k : List Nat → α) : α :=
  zipThen (fun x key => Nat.pow (Nat.add x key) 7) xs
    (Compiled.Poseidon2.keys.drop (if r < 4 then 16 * r else 86 + 16 * (r - 4))) fun ys =>
      externalList ys k

private theorem full_lists {r : Nat} (hr : r < 8) {xs : List Nat} (size : xs.length = 16) :
    Lists (α := α) (fullList r xs) (full r (lift (nth 0 xs))) := by
  have keys : 16 ≤ (Compiled.Poseidon2.keys.drop
      (if r < 4 then 16 * r else 86 + 16 * (r - 4))).length := by
    rw [List.length_drop, show Compiled.Poseidon2.keys.length = 150 from rfl]
    split <;> omega
  refine (zip_lists _ size keys).bind fun ys size' same => ?_
  have : (fun i => (lift (nth 0 xs) i + fullKey r i) ^ 7) = lift (nth 0 ys) := same.symm ▸
    funext fun i => by
      show _ = base (_ ^ 7)
      rw [base_pow, show base (Nat.add _ _) = _ from base_add _ _, nth_drop, fullKey]
      split <;> rfl
  rw [full, this]
  exact external_lists size'

private def sumList (xs : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun x _ sum => Nat.add x sum) xs

private theorem sum_list : ∀ xs : List Nat,
    base (sumList xs) = sumTo (fun i => base (nth 0 xs i)) xs.length := by
  have front (f : Nat → Nat) : ∀ n, sumTo (fun i => base (f i)) (n + 1) =
      base (f 0) + sumTo (fun i => base (f (i + 1))) n := by
    have total (g : Nat → Nat) : ∀ n, sumTo (fun i => base (g i)) n =
        base (Nat.rec 0 (fun i sum => sum + g i) n) := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [sumTo, ih, ← base_add]
    intro n
    rw [total, total, ← base_add]
    refine congrArg base ?_
    induction n with
    | zero => exact (Nat.zero_add _).trans (Nat.add_zero _).symm
    | succ n ih =>
      dsimp only at ih ⊢
      rw [ih, Nat.add_assoc]
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, front]
    exact (base_add _ _).trans (congrArg (base x + ·) ih)

private def partialList (j : Nat) (xs : List Nat) (k : List Nat → α) : α :=
  List.rec (motive := fun _ => α) (k []) (fun x rest _ =>
    force (Nat.mod (Nat.pow (Nat.add x (nth 0 (Compiled.Poseidon2.keys.drop 64) j)) 7) P) fun y =>
      force (Nat.mod (Nat.add y (sumList rest)) P) fun sum =>
        zipThen (fun x d => Nat.add sum (Nat.mul x d)) (y :: rest) Compiled.Poseidon2.diag k) xs

private theorem partial_lists (j : Nat) : ∀ {xs : List Nat}, xs.length = 16 →
    Lists (α := α) (partialList j xs) (partialRound j (lift (nth 0 xs)))
  | x :: rest, size => by
    unfold partialList
    simp only [force_eq]
    generalize h : Nat.mod (Nat.pow (Nat.add x (nth 0 (Compiled.Poseidon2.keys.drop 64) j)) 7) P = y
    have first : base y = (base x + partialKey j) ^ 7 := by
      rw [← h]
      refine (base_mod _).trans ((base_pow _ 7).trans (congrArg (· ^ 7) ((base_add _ _).trans ?_)))
      rw [nth_drop]
      rfl
    have same : replace (lift (nth 0 (x :: rest))) ((lift (nth 0 (x :: rest)) 0 + partialKey j) ^ 7) =
        lift (nth 0 (y :: rest)) := funext fun i => by
      match i with
      | ⟨0, _⟩ => exact first.symm
      | ⟨i + 1, hi⟩ => exact ite_eq_right fun e => absurd (congrArg Fin.val e) (Nat.succ_ne_zero i)
    have sum : base (Nat.mod (Nat.add y (sumList rest)) P) = sumTo (get (lift (nth 0 (y :: rest)))) 16 := by
      refine (base_mod _).trans ((sum_list (y :: rest)).trans ?_)
      rw [show (y :: rest).length = 16 from size]
      have : ∀ n ≤ 16, sumTo (fun i => base (nth 0 (y :: rest) i)) n =
          sumTo (get (lift (nth 0 (y :: rest)))) n := by
        intro n
        induction n with
        | zero => exact fun _ => rfl
        | succ n ih => intro hn; rw [sumTo, sumTo, ih (by omega), get_lift _ (by omega)]
      exact this 16 (Nat.le_refl _)
    have out := zip_lists (α := α) (fun x d => Nat.add (Nat.mod (Nat.add y (sumList rest)) P) (Nat.mul x d))
      (xs := y :: rest) (ys := Compiled.Poseidon2.diag) size (by decide)
    have : partialRound j (lift (nth 0 (x :: rest))) = fun i : Fin 16 => base (Nat.add
        (Nat.mod (Nat.add y (sumList rest)) P) (Nat.mul (nth 0 (y :: rest) i)
          (nth 0 Compiled.Poseidon2.diag i))) := by
      rw [partialRound, same]
      funext i
      refine Eq.trans ?_ (base_add _ _).symm
      rw [sum, show base (Nat.mul _ _) = _ from base_mul _ _, nth_eq 0 Compiled.Poseidon2.diag]
      rfl
    rw [this]
    exact out

private def partialsList (xs : List Nat) : Nat → (List Nat → α) → α
  | 0, k => k xs
  | n + 1, k => partialsList xs n fun xs => partialList n xs k

private theorem partials_lists {xs : List Nat} (size : xs.length = 16) :
    ∀ n, Lists (α := α) (partialsList xs n) (partialRounds (lift (nth 0 xs)) n)
  | 0 => ⟨xs, size, fun _ => rfl, rfl⟩
  | n + 1 => (partials_lists size n).bind fun ys size' same => by
    rw [partialRounds, ← same]
    exact partial_lists n size'

private def permuteBase (f : Nat → Nat) (k : (Nat → Nat) → α) : α :=
  forceList ((List.range 16).map fun i => f i % P) fun xs => externalList xs fun xs =>
    fullList 0 xs fun xs => fullList 1 xs fun xs => fullList 2 xs fun xs => fullList 3 xs fun xs =>
      partialsList xs 22 fun xs => fullList 4 xs fun xs => fullList 5 xs fun xs =>
        fullList 6 xs fun xs => fullList 7 xs fun xs => k (nth 0 xs)

private theorem permute_computes (f : Nat → Nat) :
    Computes (α := α) (permuteBase f) (permute (lift f)) := by
  have start : Lists (α := α) (forceList ((List.range 16).map fun i => f i % P)) (lift f) := by
    refine ⟨_, ?_, forceList_eq _, funext fun i => ?_⟩
    · rw [List.length_map, List.length_range]
    · show base (nth 0 _ i.val) = base (f i)
      rw [nth_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt]
      exact base_mod _
  have full {r : Nat} (hr : r < 8) {s : State} (xs : List Nat) (size : xs.length = 16)
      (same : lift (nth 0 xs) = s) : Lists (α := α) (fullList r xs) (full r s) :=
    same ▸ full_lists hr size
  have all : Lists (α := α) _ (permute (lift f)) :=
    start.bind fun _ n e => (show Lists _ _ from e ▸ external_lists n).bind fun _ n e =>
      (full (r := 0) (by decide) _ n e).bind fun _ n e => (full (r := 1) (by decide) _ n e).bind fun _ n e =>
      (full (r := 2) (by decide) _ n e).bind fun _ n e => (full (r := 3) (by decide) _ n e).bind fun _ n e =>
      (show Lists _ _ from e ▸ partials_lists n 22).bind fun _ n e =>
      (full (r := 4) (by decide) _ n e).bind fun _ n e => (full (r := 5) (by decide) _ n e).bind fun _ n e =>
      (full (r := 6) (by decide) _ n e).bind fun _ n e => full (r := 7) (by decide) _ n e
  obtain ⟨xs, _, e, same⟩ := all
  exact ⟨nth 0 xs, fun k => e fun xs => k (nth 0 xs), same⟩

end Poseidon2

section
open Poseidon2
variable {α : Type}

private theorem Poseidon2.lift_eq {s : State} (h : ∀ i, (s i).isBase) :
    lift (fun i => (get s i).c0.val) = s := funext fun i => by
  show base (get s i.val).c0.val = s i
  rw [base, Fp.ofNat_val, get_val, ← Ef.isBase_iff.1 (h i)]

private theorem tagged_isBase (a t : Fp) (c : Prop) [Decidable c] :
    (Ef.ofBase a + if c then Ef.ofBase t else 0).isBase := by
  split <;> exact ⟨rfl, rfl⟩

private def digestThen (f : Nat → Nat) (k : Digest → α) : α :=
  lanes f fun f => permuteBase f fun g =>
    force ((g 0 + f 0) % P) fun a => force ((g 1 + f 1) % P) fun b =>
      force ((g 2 + f 2) % P) fun c => force ((g 3 + f 3) % P) fun d =>
        k (⟨Fp.ofNat a, Fp.ofNat b, Fp.ofNat c⟩, Fp.ofNat d)

private theorem digestThen_eq {f : Nat → Nat} {s : State} (h : lift f = s) (k : Digest → α) :
    digestThen f k = k (.ofState s) := by
  obtain ⟨f', e, same⟩ := lanes_computes (α := α) f
  obtain ⟨g, e', out⟩ := permute_computes (α := α) f'
  rw [same, h] at out
  rw [h] at same
  unfold digestThen
  rw [e, e', force_eq, force_eq, force_eq, force_eq]
  have lane (i : Nat) (hi : i < 16) :
      Fp.ofNat ((g i + f' i) % P) = (get (permute s) i + get s i).c0 := by
    rw [← out, ← same, get_lift _ hi, get_lift _ hi, ← base_add, ← base_mod]
    rfl
  rw [lane 0 (by decide), lane 1 (by decide), lane 2 (by decide), lane 3 (by decide)]
  rfl

/-- `k (merkleRoot d path)`. -/
private def rootThen (k : Digest → α) : List Level → Digest → α
  | [], d => k d
  | v :: path, d => digestThen
      (fun i => (get (nodeState fun j => if j = v.child then d else v.digests j) i).c0.val)
      fun d => rootThen k path d

private theorem rootThen_eq (k : Digest → α) : ∀ (path : List Level) (d : Digest),
    rootThen k path d = k (merkleRoot d path)
  | [], _ => rfl
  | _ :: path, _ => (digestThen_eq (Poseidon2.lift_eq fun _ => tagged_isBase _ _ _) _).trans
      (rootThen_eq k path _)

/-- `leafState cells n`. -/
private def leafBase (cells : Nat → Ef) : Nat → ((Nat → Nat) → α) → α
  | 0, k => lanes (fun i => (get (leafState cells 0) i).c0.val) k
  | n + 1, k => leafBase cells n fun f => permuteBase f fun g =>
      lanes (fun i => if i < 12 then ((cells (4 * (n + 1) + i / 3)).limb (i % 3)).val else g i) k

private theorem leaf_computes (cells : Nat → Ef) :
    ∀ n, Computes (α := α) (leafBase cells n) (leafState cells n)
  | 0 => by
    have start : ∀ i, (leafState cells 0 i).isBase := fun i => by
      unfold leafState
      split
      · exact Ef.ofBase_isBase _
      · split
        · exact Ef.ofBase_isBase _
        · exact ⟨rfl, rfl⟩
    have := lanes_computes (α := α) fun i => (get (leafState cells 0) i).c0.val
    rwa [lift_eq start] at this
  | n + 1 => (leaf_computes cells n).bind fun f same => (permute_computes f).bind fun g out => by
    have : leafState cells (n + 1) = lift fun i =>
        if i < 12 then ((cells (4 * (n + 1) + i / 3)).limb (i % 3)).val else g i := funext fun i => by
      rw [leafState, ← same, ← out]
      show (if i.val < 12 then _ else lift g i) = base (if i.val < 12 then _ else _)
      split
      · rw [base, Fp.ofNat_val]
      · rfl
    exact this ▸ lanes_computes _

/-- `k` of the digest of a leaf with `n + 1` blocks. -/
private def blocksThen (cells : Nat → Ef) (n : Nat) (k : Digest → α) : α :=
  leafBase cells n fun f => digestThen f k

private theorem blocksThen_eq (cells : Nat → Ef) (n : Nat) (k : Digest → α) :
    blocksThen cells n k = k (quaternaryLeaf cells (n + 1)) := by
  obtain ⟨f, e, same⟩ := leaf_computes (α := α) cells n
  exact (e _).trans (digestThen_eq same k)

private def leafThen (cells : Fin 8 → Ef) (k : Digest → α) : α :=
  blocksThen (fun i => cells (Fin.ofNat 8 i)) 1 k

private theorem leafThen_eq (cells : Fin 8 → Ef) (k : Digest → α) :
    leafThen cells k = k (quaternaryLeaf8 cells) := blocksThen_eq _ 1 k

private def runThen (count : Fp) : List (Leaf × Leaf) → Digest → (Digest → α) → α
  | [], s, k => k s
  | p :: ps, s, k => leafThen (absorb count s p) fun s => runThen count ps s k

private theorem runThen_eq (count : Fp) : ∀ (ps : List (Leaf × Leaf)) (s : Digest) (k : Digest → α),
    runThen count ps s k = k (run quaternaryLeaf8 count s ps)
  | [], _, _ => rfl
  | p :: ps, s, k => by
    rw [runThen, leafThen_eq, runThen_eq count ps, run, run, List.foldl_cons]

/-- `aggregatePublicHash` with `quaternaryLeaf8`, evaluated strictly. -/
private def strictHash (leaves : List Leaf) (k : Digest → α) : Option α :=
  if ∃ l ∈ leaves, l.zkvm = AGGREGATE_ID then none
  else match inPairs leaves with
    | none | some [] => none
    | some (p :: ps) => some (runThen (Fp.ofNat leaves.length) (p :: ps) (0, 0) k)

private theorem strictHash_eq (leaves : List Leaf) (k : Digest → α) :
    strictHash leaves k = (aggregatePublicHash quaternaryLeaf8 leaves).map k := by
  unfold strictHash aggregatePublicHash
  split
  · rfl
  · generalize inPairs leaves = pairs
    match pairs with
    | none | some [] => rfl
    | some (_ :: _) =>
      dsimp only
      rw [runThen_eq]
      rfl

/-! ### Transcripts -/

/-- `Sponge.block`: four cells in the rate, and one permutation. -/
private def blockBase (cells : Nat → Ef) (f : Nat → Nat) (k : (Nat → Nat) → α) : α :=
  lanes (fun i => if i < 12 then ((cells (i / 3)).limb (i % 3)).val else f i) fun f => permuteBase f k

private theorem block_computes (cells : Nat → Ef) (f : Nat → Nat) (d : Nat) :
    Computes (α := α) (blockBase cells f) ((Sponge.mk (lift f) d).block cells).state := by
  refine (lanes_computes _).bind fun g same => ?_
  have : (fun i : Fin 16 => if i.val < 12 then Ef.ofBase ((cells (i / 3)).limb (i % 3))
      else lift f i) = lift g := same.symm ▸ funext fun i => by
    show _ = base (if i.val < 12 then _ else _)
    split
    · rw [base, Fp.ofNat_val]
    · rfl
  rw [Sponge.block, this]
  exact permute_computes g

private def blocksBase (m : Nat → Ef) (f : Nat → Nat) :
    Nat → ((Nat → Nat) → α) → α
  | 0, k => k f
  | b + 1, k => blocksBase m f b fun f => blockBase (fun i => m (4 * b + i)) f k

private theorem blocks_computes (m : Nat → Ef) (f : Nat → Nat) (d : Nat) :
    ∀ b, Computes (α := α) (blocksBase m f b) ((Sponge.mk (lift f) d).blocks m b).state
  | 0 => ⟨f, fun _ => rfl, rfl⟩
  | b + 1 => (blocks_computes m f d b).bind fun g same => by
    have := block_computes (α := α) (fun i => m (4 * b + i)) g
      ((Sponge.mk (lift f) d).blocks m b).drawn
    rwa [same] at this

/-- A step whose challenge has no filter. -/
private inductive Plain where
  | absorb (n : Nat) (m : Nat → Ef)
  | session (n : Nat) (m : Nat → Ef)
  | draw (x : Ef)

private def Plain.step : Plain → Step
  | absorb n m => .absorb n m
  | session n m => .session n m
  | draw x => Verifier.anyDraw x

/-- Whether the sponge gives these challenges. -/
private def strictRuns : List Plain → (Nat → Nat) → Nat → Bool
  | [], _, _ => true
  | .absorb n m :: rest, f, _ => decide (0 < n) &&
      blocksBase (fun i => if i < n then m i else 0) f ((n + 3) / 4) fun f => strictRuns rest f 0
  | .session n m :: rest, f, _ => decide (0 < n) &&
      blocksBase (fun i => if i < n then m i else 0) (fun i => if i < 12 then 0 else f i)
        ((n + 3) / 4) fun f => strictRuns rest f 0
  | .draw x :: rest, f, d =>
    if d < 4 then decide (challenge (lift f) d = x) && strictRuns rest f (d + 1)
    else blockBase (fun _ => 0) f fun f => decide (challenge (lift f) 0 = x) && strictRuns rest f 1

private theorem absorbed {n d : Nat} (pos : 0 < n) (m : Nat → Ef) (f : Nat → Nat)
    {next : (Nat → Nat) → Bool} (h : blocksBase (fun i => if i < n then m i else 0) f ((n + 3) / 4)
      next = true) : ∃ g, next g = true ∧ (Sponge.mk (lift f) d).absorb n m = ⟨lift g, 0⟩ := by
  obtain ⟨g, e, same⟩ := blocks_computes (α := Bool) (fun i => if i < n then m i else 0) f d
    ((n + 3) / 4)
  refine ⟨g, (e next).symm.trans h, ?_⟩
  rw [Sponge.absorb, same]
  obtain ⟨b, hb⟩ : ∃ b, (n + 3) / 4 = b + 1 := ⟨(n + 3) / 4 - 1, by omega⟩
  rw [hb]
  rfl

private theorem first_draw {t : Sponge} {x : Ef} {rest : List Step} (h : t.draw.1 = x)
    (runs : t.draw.2.Runs rest) : t.Runs (Verifier.anyDraw x :: rest) :=
  ⟨0, fun _ h => absurd h (Nat.not_lt_zero _), trivial, h, runs⟩

private theorem strict_runs : ∀ {steps : List Plain} {f : Nat → Nat} {d : Nat},
    strictRuns steps f d = true → (Sponge.mk (lift f) d).Runs (steps.map Plain.step)
  | [], _, _, _ => trivial
  | .absorb n m :: rest, f, d, h => by
    have ⟨pos, h⟩ := Bool.and_eq_true_iff.1 h
    have ⟨g, h, e⟩ := absorbed (d := d) (of_decide_eq_true pos) m f h
    show ((Sponge.mk (lift f) d).absorb n m).Runs _
    exact e ▸ strict_runs h
  | .session n m :: rest, f, d, h => by
    have ⟨pos, h⟩ := Bool.and_eq_true_iff.1 h
    have ⟨g, h, e⟩ := absorbed (d := 4) (of_decide_eq_true pos) m _ h
    have start : (Sponge.mk (lift f) d).session = ⟨lift fun i => if i < 12 then 0 else f i, 4⟩ := by
      refine congrArg (Sponge.mk · 4) (funext fun i => ?_)
      show (if i.val < 12 then _ else get (lift f) (12 + (i.val - 12))) = base (if i.val < 12 then _ else _)
      split
      · rfl
      · rw [show 12 + (i.val - 12) = i.val by omega, get_lift _ i.isLt]
    show ((Sponge.mk (lift f) d).session.absorb n m).Runs _
    rw [start, e]
    exact strict_runs h
  | .draw x :: rest, f, d, h => by
    unfold strictRuns at h
    by_cases more : d < 4
    · rw [ite_eq_left more] at h
      have ⟨value, h⟩ := Bool.and_eq_true_iff.1 h
      have draw : (Sponge.mk (lift f) d).draw = (challenge (lift f) d, ⟨lift f, d + 1⟩) := by
        rw [Sponge.draw, ite_eq_left more]
      exact first_draw (by rw [draw]; exact of_decide_eq_true value) (by rw [draw]; exact strict_runs h)
    · rw [ite_eq_right more] at h
      obtain ⟨g, e, same⟩ := block_computes (α := Bool) (fun _ => 0) f d
      rw [e] at h
      have ⟨value, h⟩ := Bool.and_eq_true_iff.1 h
      have draw : (Sponge.mk (lift f) d).draw = (challenge (lift g) 0, ⟨lift g, 1⟩) := by
        rw [Sponge.draw, ite_eq_right more, same]
        rfl
      exact first_draw (by rw [draw]; exact of_decide_eq_true value) (by rw [draw]; exact strict_runs h)

end

/-! ## Agreement -/

open Compiled (Drift.main Drift.point Drift.alpha Drift.digits Drift.selectors)

/-- `elements`, which the kernel reads faster. -/
private def cells (xs : List (Nat × Nat × Nat)) (i : Nat) : Ef := element (nth (0, 0, 0) xs i)

private theorem elements_eq : elements = cells :=
  funext fun xs => funext fun i => congrArg element (nth_eq (0, 0, 0) xs i).symm

/-- Each of the 47 digit equations has the value of the Rust constraint. -/
theorem compiled_digits_agree : Drift.digits.length = 47 ∧
    ∀ i < 47, Digits.equation (elements Drift.main) i = elements Drift.digits i := by
  rw [elements_eq]
  decide +kernel

/-- The capacity equation of both relations. -/
theorem compiled_capacity_agrees :
    ∀ value ∈ [Compiled.Drift.Two.capacity, Compiled.Drift.Four.capacity],
      capacity (elements Drift.selectors) driftRow (element Drift.alpha) = element value := by
  rw [elements_eq]
  decide +kernel

/-- The end of the program hash of both relations. -/
theorem compiled_hash_end_agrees :
    hashEnd Compiled.Two.machine.layout Compiled.Two.machine.restarts (elements Drift.selectors) =
      element Compiled.Drift.Two.hashEnd ∧
    hashEnd Compiled.Four.machine.layout Compiled.Four.machine.restarts (elements Drift.selectors) =
      element Compiled.Drift.Four.hashEnd := by
  rw [elements_eq]
  decide +kernel

/-- All selectors of both keys at a point that is not on the hypercube. -/
theorem compiled_selectors_agree :
    (∀ i < Sel.COUNT, markedAtPoint Compiled.Two.machine.layout Compiled.Two.machine.restarts
      (elements Drift.point) i = elements Compiled.Drift.Two.selectors i) ∧
    (∀ i < Sel.COUNT, markedAtPoint Compiled.Four.machine.layout Compiled.Four.machine.restarts
      (elements Drift.point) i = elements Compiled.Drift.Four.selectors i) := by
  simp only [← strict_selectors_eq, elements_eq]
  decide +kernel

/-- Every chip but the digits: its equations at the exported row. The rows of a fold are
sampled together with arbitrary selectors, and a third permutation row without its rounds
and its capacity. -/
theorem compiled_chips_agree :
    (∀ i < 4, Chips.gate (elements Drift.main) i = elements Compiled.Drift.gate i) ∧
    (∀ i < 2, Chips.dot (elements Drift.main) i = elements Compiled.Drift.dot i) ∧
    (∀ i < 8, Chips.sbox (elements Drift.main) i = elements Compiled.Drift.sbox i) ∧
    (∀ i < 8, Chips.equality (elements Drift.main) i = elements Compiled.Drift.equality i) ∧
    (∀ i < 4, Chips.fixed (elements Drift.main) i = elements Compiled.Drift.fixed i) ∧
    (∀ i < 16, Chips.constant (elements Drift.main) i = elements Compiled.Drift.constant i) ∧
    (∀ i < 11, Chips.folds driftSelectors (elements Drift.main) (elements Compiled.Drift.next) i =
      elements Compiled.Drift.folds i) ∧
    (∀ i < 4, Chips.placed (elements Drift.main) (elements Compiled.Drift.next) i =
      elements Compiled.Drift.placed i) ∧
    ∀ i < 12, Chips.flags driftSelectors (elements Drift.main) i =
      elements Compiled.Drift.flags i := by
  rw [elements_eq]
  decide +kernel

/-- The constraints of the three permutation rows. -/
theorem compiled_permutation_rows_agree :
    Poseidon2.first (element Drift.alpha) (elements Drift.main) (elements Compiled.Drift.next) =
      elements Compiled.Drift.permutationRows 0 ∧
    Poseidon2.second (element Drift.alpha) (elements Drift.main) (elements Compiled.Drift.next) =
      elements Compiled.Drift.permutationRows 1 ∧
    Poseidon2.third (element Drift.alpha) (elements Drift.main) =
      elements Compiled.Drift.permutationRows 2 := by
  rw [elements_eq]
  decide +kernel

/-- One permutation of base elements. -/
theorem compiled_permutation_agrees :
    (List.range 16).map (Poseidon2.get (Poseidon2.permute driftState)) =
      Compiled.Drift.permuted.map fun x => Ef.ofBase (Fp.ofNat x) := by
  obtain ⟨f, e, out⟩ := Poseidon2.permute_computes (α := List Ef)
    fun i => (Poseidon2.get driftState i).c0.val
  rw [Poseidon2.lift_eq (s := driftState) fun _ => Ef.ofBase_isBase _] at out
  rw [← out]
  refine (e fun f => (List.range 16).map (Poseidon2.get (Poseidon2.lift f))).symm.trans ?_
  decide +kernel

/-- The hashes of the quaternary trees: a leaf of eight cells, a leaf of sixteen base
elements and a node. -/
theorem compiled_tree_hashes_agree :
    quaternaryLeaf8 (fun i => elements Compiled.Drift.Tree.cells i) =
      driftDigest Compiled.Drift.Tree.leaf8 ∧
    quaternaryLeaf16 (fun i => Fp.ofNat (Compiled.Drift.Tree.values.getD i 0)) =
      driftDigest Compiled.Drift.Tree.leaf16 ∧
    quaternaryNode (fun i => driftDigest (Compiled.Drift.Tree.children.drop (4 * i))) =
      driftDigest Compiled.Drift.Tree.node := by
  refine ⟨(leafThen_eq _ id).symm.trans ?_,
    (digestThen_eq (s := leaf16State _) (Poseidon2.lift_eq fun _ => tagged_isBase _ _ _) id).symm.trans ?_,
    (digestThen_eq (s := nodeState _) (Poseidon2.lift_eq fun _ => tagged_isBase _ _ _) id).symm.trans ?_⟩ <;>
    decide +kernel

private theorem strict_root {path : List Level} {d root : Digest} (h : rootThen id path d = root) :
    merkleRoot d path = root := (rootThen_eq id path d).symm.trans h

/-- A path of two levels that `Tree::verify` accepts leads from the leaf of eight cells to the
root, and its position is the index of the leaf. -/
theorem compiled_path_agrees :
    driftPath.length = 2 ∧
    merkleRoot (driftDigest Compiled.Drift.Tree.leaf8) driftPath =
      driftDigest Compiled.Drift.Tree.root ∧
    pathIndex driftPath = Compiled.Drift.Tree.index :=
  ⟨by decide +kernel, strict_root (by decide +kernel), by decide +kernel⟩

/-- `aggregate_public_hash` of two and of four leaves, from bytes to bytes. The chain keys and
the hashes of the public values have the bytes that `encode` gives to their lanes. -/
theorem compiled_batches_agree :
    (aggregatePublicHash quaternaryLeaf8 (driftLeaves 2)).map digestBytes =
      some Compiled.Drift.Tree.hash2 ∧
    (aggregatePublicHash quaternaryLeaf8 (driftLeaves 4)).map digestBytes =
      some Compiled.Drift.Tree.hash4 ∧
    Compiled.Drift.Tree.batch.length = 4 ∧
    ∀ x ∈ Compiled.Drift.Tree.batch, digestBytes (digestOfBytes x.2.1) = x.2.1 ∧
      digestBytes (digestOfBytes x.2.2) = x.2.2 := by
  refine ⟨(strictHash_eq _ _).symm.trans ?_, (strictHash_eq _ _).symm.trans ?_, rfl, ?_⟩ <;>
    decide +kernel

/-- The public side of the bus. -/
theorem compiled_public_sum_agrees :
    Bus.publicSum (element Compiled.Drift.Bus.beta) (element Compiled.Drift.Bus.gamma)
      (elements Compiled.Drift.Bus.words) = element Compiled.Drift.Bus.publicSum := by
  rw [elements_eq]
  decide +kernel

/-- All lookup terms of both keys, with every selector on. -/
theorem compiled_terms_agree :
    (∀ k < Bus.TERMS, (driftTerm Compiled.Two.machine.layout k).num =
        elements Compiled.Drift.Bus.Two.nums k ∧
      (driftTerm Compiled.Two.machine.layout k).den (element Compiled.Drift.Bus.beta)
        (element Compiled.Drift.Bus.gamma) = elements Compiled.Drift.Bus.Two.dens k) ∧
    ∀ k < Bus.TERMS, (driftTerm Compiled.Four.machine.layout k).num =
        elements Compiled.Drift.Bus.Four.nums k ∧
      (driftTerm Compiled.Four.machine.layout k).den (element Compiled.Drift.Bus.beta)
        (element Compiled.Drift.Bus.gamma) = elements Compiled.Drift.Bus.Four.dens k := by
  rw [elements_eq]
  decide +kernel

/-- The twelve pairs, the running sum and its start. -/
theorem compiled_lookups_agree :
    (∀ i < Bus.LOOKUPS, driftLookup (elements Compiled.Drift.Bus.Two.nums)
      (elements Compiled.Drift.Bus.Two.dens) i = elements Compiled.Drift.Bus.Two.lookups i) ∧
    ∀ i < Bus.LOOKUPS, driftLookup (elements Compiled.Drift.Bus.Four.nums)
      (elements Compiled.Drift.Bus.Four.dens) i = elements Compiled.Drift.Bus.Four.lookups i := by
  rw [elements_eq]
  decide +kernel

/-- The whole constraint of both keys with every selector on: the chips, and after them
the lookups. `driftConstraint` and `Trace.constraint` are both `Bus.rowConstraint`, so this
compares the function that the soundness theorems use. By `Bus.row_constraint_eq_batch` it
is a batch of 82 equations. That proof needs `Classical.choice`, so it is not used here. -/
theorem compiled_constraint_agrees :
    driftConstraint Compiled.Two.machine.layout Compiled.Two.machine.restarts
      (elements Compiled.Drift.Bus.Two.lookups) = element Compiled.Drift.Bus.Two.constraint ∧
    driftConstraint Compiled.Four.machine.layout Compiled.Four.machine.restarts
      (elements Compiled.Drift.Bus.Four.lookups) = element Compiled.Drift.Bus.Four.constraint := by
  simp only [driftConstraint, Bus.rowConstraint, Chips.evaluate, compiled_permutation_rows_agree.1,
    compiled_permutation_rows_agree.2.1, compiled_permutation_rows_agree.2.2]
  rw [elements_eq]
  decide +kernel

/-! ### The verifier

`sampleProof` and `sampleRun` are a part of a proof of a small machine that Rust accepts, and
its challenges. The leaves and paths of most queries are missing in `sampleProof`, so it is
a partial projection and no witness of `Verifier.Accepts`. No theorem here says that one
exists. The native `aux_value` is private in Rust, so `Sample.auxValue` comes from the tape
of the recursive verifier. -/

section
variable {α : Type}
open Compiled.Verifier Verifier
open Lean.Grind (Semiring)

/-! Powers with the exponent `2^n` by `n` squarings. The ring laws of `Ef` in `Rvm.Field` need
`Classical.choice`, so the two that this takes have their own proofs. -/

private theorem mul_assoc' (x y z : Ef) : x * y * z = x * (y * z) := by
  have comm : Std.Commutative (α := Fp) (· + ·) := ⟨Semiring.add_comm⟩
  have assoc : Std.Associative (α := Fp) (· + ·) := ⟨Semiring.add_assoc⟩
  simp only [Ef.mul_def, Semiring.left_distrib, Semiring.right_distrib, Semiring.mul_assoc]
  congr 1 <;> ac_rfl

private theorem pow_double (x : Ef) : ∀ n : Nat, (x * x) ^ n = x ^ (n + n)
  | 0 => rfl
  | n + 1 => by
    show (x * x) ^ n * (x * x) = x ^ (n + 1 + (n + 1))
    rw [pow_double x n, show n + 1 + (n + 1) = n + n + 1 + 1 by omega, ← mul_assoc']
    rfl

private def squareThen : Nat → Ef → (Ef → α) → α
  | 0, x, k => k x
  | n + 1, x, k => forceEf (x * x) fun y => squareThen n y k

private theorem squareThen_eq : ∀ (n : Nat) (x : Ef) (k : Ef → α),
    squareThen n x k = k (x ^ 2 ^ n)
  | 0, x, k => by
    show k x = k (1 * x)
    refine congrArg k ?_
    simp only [Ef.mul_def, Ef.one_def, Semiring.one_mul, Semiring.zero_mul, Semiring.add_zero]
  | n + 1, x, k => by
    rw [squareThen, forceEf_eq, squareThen_eq n, pow_double, Nat.pow_succ, Nat.mul_two]

private theorem outside_of {strict : Bool} {m n : Nat} {x : Ef}
    (h : (squareThen m x fun y => decide (y ≠ 1)) = true ∧
      (squareThen n x fun y => squareThen n 7 fun z => decide (y ≠ z)) = true) :
    outside strict m n x := by
  rw [squareThen_eq, squareThen_eq, squareThen_eq] at h
  exact fun _ => ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩

/-- The two checks that a legacy recursive verifier does not make hold for this proof. The
point out of the domain is not in the subgroup of the folded polynomial, of order `2^10`, nor
in the shifted evaluation coset, of order `2^20`. -/
theorem compiled_sample_regular : Regular Sample.schedule sampleProof sampleRun where
  canonical :=
    { mainRoot := by decide +kernel
      mainFirst := by decide +kernel
      auxRoot := by decide +kernel
      auxFirst := by decide +kernel
      root := by decide +kernel
      nonce := by decide +kernel }
  ood i hi := by
    have rounds : Sample.schedule.rounds = 2 := rfl
    obtain rfl : i = 0 := by omega
    exact outside_of (m := 10) (n := 20) (by decide +kernel)

/-- The formulas of the native verifier at the opened values and challenges of the proof:
both kernels, the functional, the batch of `aux`, that of `main` with `horner`, and the public
side of the bus. -/
theorem compiled_verifier_formulas_agree :
    ((kernels sampleRun.point sampleRun.coin Sample.layout.rowLog).equal =
        elements Sample.kernels 0 ∧
      (kernels sampleRun.point sampleRun.coin Sample.layout.rowLog).shifted =
        elements Sample.kernels 1) ∧
    functional Sample.layout.rowLog sampleRun.point sampleRun.eta sampleRun.coin =
      element Sample.functional ∧
    auxValue sampleProof.aux sampleRun.eta = element Sample.auxValue ∧
    batch sampleRun.eta MAIN_OPENINGS sampleProof.main = element Sample.mainValue ∧
    Bus.publicSum sampleRun.beta sampleRun.gamma (fun i => Ef.ofBase (sampleWords i)) =
      element Sample.publicSum := by
  unfold sampleProof sampleRun
  rw [elements_eq]
  decide +kernel

/-- `recursion::outer_statement` of the key and the statement of the proof. -/
theorem compiled_outer_statement_agrees :
    ∀ i < 9, outerStatement sampleProgram sampleWords i = Fp.ofNat (Sample.outer.getD i 0) := by
  have key : registryStep sampleProgram (fun k => sampleWords (1 + k)) =
      driftDigest (Sample.outer.drop 1) :=
    (leafThen_eq _ id).symm.trans (by decide +kernel)
  simp only [outerStatement, key]
  decide +kernel

private theorem strict_leaf (cells : Nat → Ef) (n : Nat) :
    quaternaryLeaf cells (n + 1) = blocksThen cells n id := (blocksThen_eq cells n id).symm

/-- `quaternary::leaf` of sixteen extension elements, four blocks. The cells are the leaf that
the first query of round one opens. -/
theorem compiled_extension_leaf_agrees :
    quaternaryLeaf (elements Sample.leaf) 4 = driftDigest Sample.leafDigest :=
  (strict_leaf _ 3).trans (by decide +kernel)

/-- Four entries of the middle part of `Verifier.script`. -/
private theorem middle {α : Type} {n : Nat} (a b c : List α) (x y z p q r s : α) (d e : List α)
    (h : n = (a ++ b ++ c).length + 3) :
    ((a ++ b ++ c ++ [x, y, z, p, q, r, s] ++ d ++ e).drop n).take 4 = [p, q, r, s] := by
  rw [List.append_assoc, List.append_assoc, h, ← List.drop_drop, List.drop_left]
  rfl

/-- Two parts of the transcript of the proof. The first ten steps absorb the statement with
the description of the key and both commitments, and draw `beta`, `gamma`, `alpha` and four
coordinates of `rho`, the last one after a block of zeros. The other four are the start of
WHIR: a new session from the capacity that the native transcript has there, two messages
of one cell and two challenges. -/
theorem compiled_transcript_agrees :
    (Sponge.new emptyCapacity).Runs (sampleScript.take 10) ∧
    (Sponge.new fun i => Ef.ofBase (Fp.ofNat (Sample.capacity.getD i 0))).Runs
      ((sampleScript.drop 33).take 4) := by
  have start (capacity : Nat → Nat) (steps : List Plain)
      (h : strictRuns steps (fun i => if i < 12 then 0 else capacity (i - 12)) 4 = true) :
      (Sponge.new fun i => Ef.ofBase (Fp.ofNat (capacity i))).Runs (steps.map Plain.step) := by
    have := strict_runs h
    rwa [show Poseidon2.lift (fun i => if i < 12 then 0 else capacity (i - 12)) =
      (Sponge.new fun i => Ef.ofBase (Fp.ofNat (capacity i))).state from funext fun i => by
        show base (if i.val < 12 then _ else _) = if i.val < 12 then _ else _
        split <;> rfl] at this
  have empty : emptyCapacity = fun i => Ef.ofBase (Fp.ofNat (if i = 0 then TRANSCRIPT_TAG.val else 0)) :=
    funext fun i => by
      unfold emptyCapacity
      split
      · rw [Fp.ofNat_val]
      · rfl
  rw [empty, sampleScript, script.eq_def, middle (h := by decide +kernel)]
  exact ⟨start _ [.absorb 17 (headCells (driftDigest Sample.description)
        (fun i => Ef.ofBase (sampleProgram.lane i)) fun i => Ef.ofBase (sampleWords i)),
      .absorb 3 (commitCells sampleProof.mainRoot sampleProof.mainFirst), .draw sampleRun.beta,
      .draw sampleRun.gamma, .absorb 3 (commitCells sampleProof.auxRoot sampleProof.auxFirst),
      .draw sampleRun.alpha, .draw (sampleRun.rho 0), .draw (sampleRun.rho 1),
      .draw (sampleRun.rho 2), .draw (sampleRun.rho 3)] (by decide +kernel),
    start (fun i => Sample.capacity.getD i 0)
      [.session 1 fun _ => auxValue sampleProof.aux sampleRun.eta,
        .absorb 1 fun _ => batch sampleRun.eta MAIN_OPENINGS sampleProof.main,
        .draw sampleRun.batch, .draw sampleRun.scale] (by decide +kernel)⟩

/-- The zerocheck of the proof. The selectors at its point and the lookup equations at the
opened row have the values of Rust, and with the exported value of the chips they give the
last claim. `compiled_constraint_agrees` compares the chips. -/
theorem compiled_zerocheck_agrees :
    (∀ i < Sel.COUNT, markedAtPoint Sample.layout [] sampleRun.point i =
      elements Sample.selectors i) ∧
    batch sampleRun.alpha Bus.LOOKUPS (openedLookups Sample.layout [] sampleProof sampleRun
      (element Sample.publicSum)) = element Sample.rowLookups ∧
    element Sample.rowChips + sampleRun.alpha ^ Chips.COUNT * element Sample.rowLookups =
      zerocheck sampleRun.rho sampleRun.point sampleProof.zerocheck Sample.layout.rowLog := by
  unfold sampleProof sampleRun
  rw [elements_eq]
  decide +kernel

/-- The indices of all queries, four of round zero and three of round one, are those in the
fold rows of the recursive verifier. The first query of round one, on sixteen extension
elements: its path of eight levels to the root, and the fold of the leaf. The first query of
round zero: the fold of the combination of both leaves. -/
theorem compiled_query_agrees :
    ((List.range Sample.schedule.rounds).flatMap fun i =>
      (List.range (Sample.schedule.queryCount i)).map (queryIndex Sample.schedule sampleRun i)) =
        Sample.indices ∧
    Authentic (sampleProof.opening 1 0) (quaternaryLeaf (sampleProof.opening 1 0).leaf 4)
      (sampleProof.root 1) (Sample.schedule.levels 1) (queryIndex Sample.schedule sampleRun 1 0) ∧
    sampleRun.value 1 0 = readFold (sampleProof.opening 1 0).leaf
      (queryPoint Sample.schedule sampleRun 1 0).inv
        (fun k => sampleRun.coin (WhirSchedule.FOLD_LOG + k)) ∧
    sampleRun.value 0 0 = readFold (fun k => Ef.ofBase ((sampleProof.auxOpening 0).leaf k) +
      sampleRun.batch * Ef.ofBase ((sampleProof.mainOpening 0).leaf k))
        (queryPoint Sample.schedule sampleRun 0 0).inv sampleRun.coin := by
  refine ⟨by decide +kernel, ⟨by decide +kernel, by decide +kernel, ?_⟩, by decide +kernel,
    by decide +kernel⟩
  show merkleRoot (quaternaryLeaf (elements Sample.leaf) 4) samplePath = _
  rw [compiled_extension_leaf_agrees]
  exact strict_root (by decide +kernel)

/-- The work of both rounds, the folded claims of all rounds and the last equation of the
opening, with every coin, message and claim of the proof. -/
theorem compiled_terminal_agrees :
    (∀ i < Sample.schedule.rounds, (sampleRun.work i).c0.val % 2 ^ Sample.schedule.work i = 0) ∧
    terminal Sample.layout Sample.schedule sampleProof sampleRun =
      lastClaim Sample.schedule sampleProof sampleRun (element Sample.auxValue)
        (element Sample.mainValue) := by
  unfold sampleProof sampleRun
  rw [elements_eq]
  decide +kernel

end

end Rvm
