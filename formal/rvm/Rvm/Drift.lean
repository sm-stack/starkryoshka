import Rvm.Memory
import Rvm.Spec.Inputs

/-! The hand-written formulas against values that the Rust crate computes.

`Compiled/Drift` has the values of the selectors, of every chip, of the lookup terms and
of the whole constraint at one arbitrary row and point, and one Poseidon2 permutation. The
kernel evaluates the models at the same arguments. A formula that changes on one side
only then differs there, unless the point happens to be a zero of the
difference. This module is constructive. -/
namespace Rvm

/-! ## Strict evaluation

The kernel evaluates lazily. In the loop of `residues` every value enters the
next step several times, and its unevaluated terms would fill the memory. The
functions below pass on numerals. -/

section
variable {α : Type}

/-- `k n` after the reduction of `n` to a numeral. -/
private def force (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | n + 1 => k (n + 1)

private theorem force_eq (n : Nat) (k : Nat → α) : force n k = k n := by
  cases n <;> rfl

private def forceEf (x : Ef) (k : Ef → α) : α :=
  force x.c0.val fun a => force x.c1.val fun b => force x.c2.val fun c =>
    k ⟨Fp.ofNat a, Fp.ofNat b, Fp.ofNat c⟩

private theorem forceEf_eq (x : Ef) (k : Ef → α) : forceEf x k = k x := by
  unfold forceEf
  rw [force_eq, force_eq, force_eq, Fp.ofNat_val, Fp.ofNat_val, Fp.ofNat_val]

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
        (1 - r b) * all i + r b * all ((i + 3 - weight b) % 3)
      else all i) fun all' =>
    forceThree (fun i =>
      if e / 2 ^ b % 2 = 1 then (1 - r b) * all i + r b * below ((i + 3 - weight b) % 3)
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
    simp only [three_eq (allMod r ends b) (shift _), three_eq (belowMod r ends e b) (shift _)]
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

/-- `xs.getD i 0`. The kernel needs one step of each recursor for a position. -/
private noncomputable def pick (xs : List Nat) : Nat → Nat :=
  List.rec (fun _ => 0) (fun x _ rest i => Nat.casesOn i x rest) xs

private theorem pick_eq : ∀ (xs : List Nat) (i : Nat), pick xs i = xs.getD i 0
  | [], _ | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => pick_eq xs i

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
private noncomputable def lanes (f : Nat → Nat) (k : (Nat → Nat) → α) : α :=
  forceList ((List.range 16).map fun i => f i % P) fun xs => k (pick xs)

private theorem lanes_computes (f : Nat → Nat) : Computes (α := α) (lanes f) (lift f) := by
  refine ⟨_, fun k => forceList_eq _ _, funext fun i => ?_⟩
  show base (pick _ i.val) = base (f i)
  rw [pick_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt]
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

private noncomputable def externalBase (f : Nat → Nat) (k : (Nat → Nat) → α) : α :=
  lanes (fun i => let b := i / 4 * 4
    mixBase (f b) (f (b + 1)) (f (b + 2)) (f (b + 3)) (i % 4)) fun m =>
  lanes (fun i => let j := i % 4
    m i + (m j + m (j + 4) + m (j + 8) + m (j + 12))) k

private theorem external_computes (f : Nat → Nat) :
    Computes (α := α) (externalBase f) (external (lift f)) := by
  refine (lanes_computes _).bind fun m same => ?_
  have lane (i : Nat) (hi : i < 16) : base (m i) = mixed (lift f) i := by
    refine (congrFun same ⟨i, hi⟩).trans ((mix_base _ _ _ _ _).trans ?_)
    unfold mixed
    dsimp only
    rw [get_lift _ (by omega), get_lift _ (by omega), get_lift _ (by omega), get_lift _ (by omega)]
  have out : external (lift f) = lift fun i => let j := i % 4
      m i + (m j + m (j + 4) + m (j + 8) + m (j + 12)) := funext fun i => by
    show _ = base (m i + (m (i % 4) + m (i % 4 + 4) + m (i % 4 + 8) + m (i % 4 + 12)))
    rw [base_add, base_add, base_add, base_add, lane _ i.isLt, lane _ (by omega), lane _ (by omega),
      lane _ (by omega), lane _ (by omega)]
    rfl
  rw [out]
  exact lanes_computes _

private noncomputable def keyBase : Nat → Nat := pick Compiled.Poseidon2.keys

private theorem key_base (i : Nat) : base (keyBase i) = key i := by
  rw [keyBase, pick_eq]
  rfl

private noncomputable def fullBase (r : Nat) (f : Nat → Nat) (k : (Nat → Nat) → α) : α :=
  lanes (fun i => (f i + keyBase (if r < 4 then 16 * r + i else 86 + 16 * (r - 4) + i)) ^ 7) fun f =>
    externalBase f k

private theorem full_computes (r : Nat) (f : Nat → Nat) :
    Computes (α := α) (fullBase r f) (full r (lift f)) := by
  refine (lanes_computes _).bind fun g same => ?_
  have : (fun i => (lift f i + fullKey r i) ^ 7) = lift g := same.symm ▸ funext fun i => by
    show _ = base (_ ^ 7)
    rw [base_pow, base_add, key_base]
    rfl
  rw [full, this]
  exact external_computes g

private def sumBase (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumBase f n + f n

private def replaceBase (f : Nat → Nat) (x i : Nat) : Nat := if i = 0 then x else f i

private noncomputable def partialBase (j : Nat) (f : Nat → Nat) (k : (Nat → Nat) → α) : α :=
  force ((f 0 + keyBase (64 + j)) ^ 7 % P) fun x =>
    force (sumBase (replaceBase f x) 16 % P) fun sum =>
      lanes (fun i => sum + replaceBase f x i * pick Compiled.Poseidon2.diag i) k

private theorem partial_computes (j : Nat) (f : Nat → Nat) :
    Computes (α := α) (partialBase j f) (partialRound j (lift f)) := by
  unfold partialBase
  simp only [force_eq]
  generalize h : replaceBase f ((f 0 + keyBase (64 + j)) ^ 7 % P) = g
  have same : replace (lift f) ((lift f 0 + partialKey j) ^ 7) = lift g := funext fun i => by
    rw [← h]
    show (if i = 0 then _ else _) = base (if i.val = 0 then _ else _)
    by_cases first : i = 0
    · rw [ite_eq_left first, ite_eq_left (show i.val = 0 from congrArg Fin.val first), base_mod, base_pow, base_add,
        key_base]
      rfl
    · rw [ite_eq_right first, ite_eq_right fun e : i.val = 0 => first (Fin.ext e)]
      rfl
  have sum : ∀ n ≤ 16, base (sumBase g n) = sumTo (get (lift g)) n := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro hn
      rw [sumBase, base_add, ih (by omega), sumTo, get_lift _ (by omega)]
  have out : partialRound j (lift f) =
      lift fun i => sumBase g 16 % P + g i * pick Compiled.Poseidon2.diag i := by
    rw [partialRound, same]
    funext i
    unfold internal
    show _ = base _
    rw [base_add, base_mul, base_mod, sum 16 (Nat.le_refl _), pick_eq]
    rfl
  rw [out]
  exact lanes_computes _

private noncomputable def partialsBase (f : Nat → Nat) : Nat → ((Nat → Nat) → α) → α
  | 0, k => k f
  | n + 1, k => partialsBase f n fun f => partialBase n f k

private theorem partials_computes (f : Nat → Nat) :
    ∀ n, Computes (α := α) (partialsBase f n) (partialRounds (lift f) n)
  | 0 => ⟨f, fun _ => rfl, rfl⟩
  | n + 1 => (partials_computes f n).bind fun g same => by
    rw [partialRounds, ← same]
    exact partial_computes n g

private noncomputable def permuteBase (f : Nat → Nat) (k : (Nat → Nat) → α) : α :=
  externalBase f fun f => fullBase 0 f fun f => fullBase 1 f fun f => fullBase 2 f fun f =>
    fullBase 3 f fun f => partialsBase f 22 fun f => fullBase 4 f fun f => fullBase 5 f fun f =>
      fullBase 6 f fun f => fullBase 7 f k

private theorem permute_computes (f : Nat → Nat) :
    Computes (α := α) (permuteBase f) (permute (lift f)) := by
  have full (r : Nat) {s : State} (g : Nat → Nat) (same : lift g = s) :
      Computes (α := α) (fullBase r g) (full r s) := same ▸ full_computes r g
  exact (external_computes f).bind fun _ e => (full 0 _ e).bind fun _ e => (full 1 _ e).bind fun _ e =>
    (full 2 _ e).bind fun _ e => (full 3 _ e).bind fun g e =>
      (show Computes (partialsBase g 22) _ from e ▸ partials_computes g 22).bind fun _ e =>
        (full 4 _ e).bind fun _ e => (full 5 _ e).bind fun _ e => (full 6 _ e).bind fun _ e => full 7 _ e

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

private noncomputable def digestThen (f : Nat → Nat) (k : Digest → α) : α :=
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
private noncomputable def rootThen (k : Digest → α) : List Level → Digest → α
  | [], d => k d
  | v :: path, d => digestThen
      (fun i => (get (nodeState fun j => if j = v.child then d else v.digests j) i).c0.val)
      fun d => rootThen k path d

private theorem rootThen_eq (k : Digest → α) : ∀ (path : List Level) (d : Digest),
    rootThen k path d = k (merkleRoot d path)
  | [], _ => rfl
  | _ :: path, _ => (digestThen_eq (Poseidon2.lift_eq fun _ => tagged_isBase _ _ _) _).trans
      (rootThen_eq k path _)

private noncomputable def leafThen (cells : Fin 8 → Ef) (k : Digest → α) : α :=
  permuteBase (fun i => (get (leafState (fun i => cells (Fin.ofNat 8 i)) 0) i).c0.val) fun g =>
    digestThen (fun i =>
      if i < 12 then ((cells (Fin.ofNat 8 (4 * (0 + 1) + i / 3))).limb (i % 3)).val else g i) k

private theorem leafThen_eq (cells : Fin 8 → Ef) (k : Digest → α) :
    leafThen cells k = k (quaternaryLeaf8 cells) := by
  have start : ∀ i, (leafState (fun i => cells (Fin.ofNat 8 i)) 0 i).isBase := fun i => by
    unfold leafState
    split
    · exact Ef.ofBase_isBase _
    · split
      · exact Ef.ofBase_isBase _
      · exact ⟨rfl, rfl⟩
  obtain ⟨g, e, out⟩ := permute_computes (α := α)
    fun i => (get (leafState (fun i => cells (Fin.ofNat 8 i)) 0) i).c0.val
  rw [lift_eq start] at out
  unfold leafThen
  rw [e]
  refine digestThen_eq (s := leafState (fun i => cells (Fin.ofNat 8 i)) (0 + 1)) (funext fun i => ?_) k
  unfold leafState
  rw [← out]
  show base (if i.val < 12 then _ else _) = _
  split
  · rw [base, Fp.ofNat_val]
  · rfl

private noncomputable def runThen (count : Fp) : List (Leaf × Leaf) → Digest → (Digest → α) → α
  | [], s, k => k s
  | p :: ps, s, k => leafThen (absorb count s p) fun s => runThen count ps s k

private theorem runThen_eq (count : Fp) : ∀ (ps : List (Leaf × Leaf)) (s : Digest) (k : Digest → α),
    runThen count ps s k = k (run quaternaryLeaf8 count s ps)
  | [], _, _ => rfl
  | p :: ps, s, k => by
    rw [runThen, leafThen_eq, runThen_eq count ps, run, run, List.foldl_cons]

/-- `aggregatePublicHash` with `quaternaryLeaf8`, evaluated strictly. -/
private noncomputable def strictHash (leaves : List Leaf) (k : Digest → α) : Option α :=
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

end

/-! ## Agreement -/

open Compiled (Drift.main Drift.point Drift.alpha Drift.digits Drift.selectors)

/-- Each of the 47 digit equations has the value of the Rust constraint. -/
theorem compiled_digits_agree : Drift.digits.length = 47 ∧
    ∀ i < 47, Digits.equation (elements Drift.main) i = elements Drift.digits i := by
  decide +kernel

/-- The capacity equation of both relations. -/
theorem compiled_capacity_agrees :
    ∀ value ∈ [Compiled.Drift.Two.capacity, Compiled.Drift.Four.capacity],
      capacity (elements Drift.selectors) driftRow (element Drift.alpha) = element value := by
  decide +kernel

/-- The end of the program hash of both relations. -/
theorem compiled_hash_end_agrees :
    hashEnd Compiled.Two.machine.layout Compiled.Two.machine.restarts (elements Drift.selectors) =
      element Compiled.Drift.Two.hashEnd ∧
    hashEnd Compiled.Four.machine.layout Compiled.Four.machine.restarts (elements Drift.selectors) =
      element Compiled.Drift.Four.hashEnd := by
  decide +kernel

/-- All selectors of both keys at a point that is not on the hypercube. -/
theorem compiled_selectors_agree :
    (∀ i < Sel.COUNT, markedAtPoint Compiled.Two.machine.layout Compiled.Two.machine.restarts
      (elements Drift.point) i = elements Compiled.Drift.Two.selectors i) ∧
    (∀ i < Sel.COUNT, markedAtPoint Compiled.Four.machine.layout Compiled.Four.machine.restarts
      (elements Drift.point) i = elements Compiled.Drift.Four.selectors i) := by
  simp only [← strict_selectors_eq]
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
  decide +kernel

/-- The constraints of the three permutation rows. -/
theorem compiled_permutation_rows_agree :
    Poseidon2.first (element Drift.alpha) (elements Drift.main) (elements Compiled.Drift.next) =
      elements Compiled.Drift.permutationRows 0 ∧
    Poseidon2.second (element Drift.alpha) (elements Drift.main) (elements Compiled.Drift.next) =
      elements Compiled.Drift.permutationRows 1 ∧
    Poseidon2.third (element Drift.alpha) (elements Drift.main) =
      elements Compiled.Drift.permutationRows 2 := by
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
    (digestThen_eq (Poseidon2.lift_eq fun _ => tagged_isBase _ _ _) id).symm.trans ?_,
    (digestThen_eq (Poseidon2.lift_eq fun _ => tagged_isBase _ _ _) id).symm.trans ?_⟩ <;>
    decide +kernel

/-- A path of two levels that `Tree::verify` accepts leads from the leaf of eight cells to the
root, and its position is the index of the leaf. -/
theorem compiled_path_agrees :
    driftPath.length = 2 ∧
    merkleRoot (driftDigest Compiled.Drift.Tree.leaf8) driftPath =
      driftDigest Compiled.Drift.Tree.root ∧
    pathIndex driftPath = Compiled.Drift.Tree.index := by
  have strict (path : List Level) (d root : Digest) (h : rootThen id path d = root) :
      merkleRoot d path = root := (rootThen_eq id path d).symm.trans h
  exact ⟨by decide +kernel, strict _ _ _ (by decide +kernel), by decide +kernel⟩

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
  decide +kernel

/-- The twelve pairs, the running sum and its start. -/
theorem compiled_lookups_agree :
    (∀ i < Bus.LOOKUPS, driftLookup (elements Compiled.Drift.Bus.Two.nums)
      (elements Compiled.Drift.Bus.Two.dens) i = elements Compiled.Drift.Bus.Two.lookups i) ∧
    ∀ i < Bus.LOOKUPS, driftLookup (elements Compiled.Drift.Bus.Four.nums)
      (elements Compiled.Drift.Bus.Four.dens) i = elements Compiled.Drift.Bus.Four.lookups i := by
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
  decide +kernel

end Rvm
