import Rvm.Memory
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
each permutation takes the kernel about a fifth of a second. This module is constructive. -/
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

/-- The sum of the lanes in one column. -/
private def columnSum (a b c d j : Nat) : Nat :=
  match j with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

private noncomputable def externalBase (f : Nat → Nat) (k : (Nat → Nat) → α) : α :=
  lanes (fun i => let b := i / 4 * 4
    mixBase (f b) (f (b + 1)) (f (b + 2)) (f (b + 3)) (i % 4)) fun m =>
  force (m 0 + m 4 + m 8 + m 12) fun a => force (m 1 + m 5 + m 9 + m 13) fun b =>
  force (m 2 + m 6 + m 10 + m 14) fun c => force (m 3 + m 7 + m 11 + m 15) fun d =>
  lanes (fun i => m i + columnSum a b c d (i % 4)) k

private theorem external_computes (f : Nat → Nat) :
    Computes (α := α) (externalBase f) (external (lift f)) := by
  refine (lanes_computes _).bind fun m same => ?_
  have lane (i : Nat) (hi : i < 16) : base (m i) = mixed (lift f) i := by
    refine (congrFun same ⟨i, hi⟩).trans ((mix_base _ _ _ _ _).trans ?_)
    unfold mixed
    dsimp only
    rw [get_lift _ (by omega), get_lift _ (by omega), get_lift _ (by omega), get_lift _ (by omega)]
  have sums : ∀ j < 4, columnSum (m 0 + m 4 + m 8 + m 12) (m 1 + m 5 + m 9 + m 13)
      (m 2 + m 6 + m 10 + m 14) (m 3 + m 7 + m 11 + m 15) j =
        m j + m (j + 4) + m (j + 8) + m (j + 12)
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    | _ + 4, h => absurd h (by omega)
  have out : external (lift f) = lift fun i => m i + columnSum (m 0 + m 4 + m 8 + m 12)
      (m 1 + m 5 + m 9 + m 13) (m 2 + m 6 + m 10 + m 14) (m 3 + m 7 + m 11 + m 15) (i % 4) :=
    funext fun i => by
      show _ = base (m i + columnSum _ _ _ _ (i % 4))
      rw [sums _ (Nat.mod_lt _ (by decide)), base_add, base_add, base_add, base_add, lane _ i.isLt,
        lane _ (by omega), lane _ (by omega), lane _ (by omega), lane _ (by omega)]
      rfl
  simp only [force_eq]
  rw [out]
  exact lanes_computes _

/-- Round key `m + i`. The kernel keeps the list without the first `m` keys. -/
private noncomputable def keyBase (m : Nat) : Nat → Nat := pick (Compiled.Poseidon2.keys.drop m)

private theorem key_base (m i : Nat) : base (keyBase m i) = key (m + i) := by
  rw [keyBase, pick_eq, List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
  rfl

private noncomputable def fullBase (r : Nat) (f : Nat → Nat) (k : (Nat → Nat) → α) : α :=
  lanes (fun i => (f i + keyBase (if r < 4 then 16 * r else 86 + 16 * (r - 4)) i) ^ 7) fun f =>
    externalBase f k

private theorem full_computes (r : Nat) (f : Nat → Nat) :
    Computes (α := α) (fullBase r f) (full r (lift f)) := by
  refine (lanes_computes _).bind fun g same => ?_
  have : (fun i => (lift f i + fullKey r i) ^ 7) = lift g := same.symm ▸ funext fun i => by
    show _ = base (_ ^ 7)
    rw [base_pow, base_add, key_base, fullKey]
    split <;> rfl
  rw [full, this]
  exact external_computes g

private def sumBase (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumBase f n + f n

private noncomputable def replaceBase (f : Nat → Nat) (x i : Nat) : Nat :=
  Nat.casesOn i x fun j => f (j + 1)

private noncomputable def partialBase (j : Nat) (f : Nat → Nat) (k : (Nat → Nat) → α) : α :=
  force ((f 0 + keyBase 64 j) ^ 7 % P) fun x =>
    force (sumBase (replaceBase f x) 16 % P) fun sum =>
      lanes (fun i => sum + replaceBase f x i * pick Compiled.Poseidon2.diag i) k

private theorem partial_computes (j : Nat) (f : Nat → Nat) :
    Computes (α := α) (partialBase j f) (partialRound j (lift f)) := by
  unfold partialBase
  simp only [force_eq]
  generalize h : replaceBase f ((f 0 + keyBase 64 j) ^ 7 % P) = g
  have same : replace (lift f) ((lift f 0 + partialKey j) ^ 7) = lift g := funext fun i => by
    rw [← h]
    match i with
    | ⟨0, _⟩ =>
      show _ = base (_ % P)
      rw [base_mod, base_pow, base_add, key_base]
      rfl
    | ⟨i + 1, hi⟩ => exact ite_eq_right fun e => absurd (congrArg Fin.val e) (Nat.succ_ne_zero i)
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

/-- `leafState cells n`. -/
private noncomputable def leafBase (cells : Nat → Ef) : Nat → ((Nat → Nat) → α) → α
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
private noncomputable def blocksThen (cells : Nat → Ef) (n : Nat) (k : Digest → α) : α :=
  leafBase cells n fun f => digestThen f k

private theorem blocksThen_eq (cells : Nat → Ef) (n : Nat) (k : Digest → α) :
    blocksThen cells n k = k (quaternaryLeaf cells (n + 1)) := by
  obtain ⟨f, e, same⟩ := leaf_computes (α := α) cells n
  exact (e _).trans (digestThen_eq same k)

private noncomputable def leafThen (cells : Fin 8 → Ef) (k : Digest → α) : α :=
  blocksThen (fun i => cells (Fin.ofNat 8 i)) 1 k

private theorem leafThen_eq (cells : Fin 8 → Ef) (k : Digest → α) :
    leafThen cells k = k (quaternaryLeaf8 cells) := blocksThen_eq _ 1 k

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

/-! ### Transcripts -/

/-- `Sponge.block`: four cells in the rate, and one permutation. -/
private noncomputable def blockBase (cells : Nat → Ef) (f : Nat → Nat) (k : (Nat → Nat) → α) : α :=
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

private noncomputable def blocksBase (m : Nat → Ef) (f : Nat → Nat) :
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
private noncomputable def strictRuns : List Plain → (Nat → Nat) → Nat → Bool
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
  decide +kernel

/-- `recursion::outer_statement` of the key and the statement of the proof. -/
theorem compiled_outer_statement_agrees :
    ∀ i < 9, outerStatement sampleProgram sampleWords i = Fp.ofNat (Sample.outer.getD i 0) := by
  have key : registryStep sampleProgram (fun k => sampleWords (1 + k)) =
      driftDigest (Sample.outer.drop 1) :=
    (leafThen_eq _ id).symm.trans (by decide +kernel)
  simp only [outerStatement, key]
  decide +kernel

/-- `quaternary::leaf` of sixteen extension elements, four blocks. The cells are the leaf that
the first query of round one opens. -/
theorem compiled_extension_leaf_agrees :
    quaternaryLeaf (elements Sample.leaf) 4 = driftDigest Sample.leafDigest :=
  (blocksThen_eq _ 3 id).symm.trans (by decide +kernel)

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
  decide +kernel

end

end Rvm
