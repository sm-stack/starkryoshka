import Std

/-! Abstract hash graph for the standard 160-bit verifier. Hash arguments
are typed fields of the compressed addresses, before byte serialization.
The initial message hash includes the fixed version domain. -/
namespace GkrKeccak.Sphincs
variable {Node : Type}

/-- A chain address advances even when verification starts in the middle. -/
def chainIter (H : Nat → Node → Node) (start : Nat) : Nat → Node → Node
  | 0, x => x
  | n+1, x => H (start+n) (chainIter H start n x)

theorem chain_iter_compose (H : Nat → Node → Node) (start a b : Nat) (x : Node) :
    chainIter H (start+a) b (chainIter H start a x) = chainIter H start (a+b) x := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change H (start+a+b) _ = H (start+(a+b)) (chainIter H start (a+b) x)
    rw [ih, Nat.add_assoc]

theorem chain_complete (H : Nat → Node → Node) (d : Nat) (hd : d ≤ 15) (x : Node) :
    chainIter H d (15-d) (chainIter H 0 d x) = chainIter H 0 15 x := by
  simpa only [Nat.zero_add, Nat.add_sub_of_le hd] using chain_iter_compose H 0 d (15-d) x

def total : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _+1, d => d 0 + total (fun i => d i.succ)

private theorem compare_digits {n : Nat} (a b : Fin n → Nat) :
    (∃ i, b i < a i) ∨ total a < total b ∨ a = b := by
  induction n with
  | zero => exact .inr (.inr (funext fun i => Fin.elim0 i))
  | succ n ih =>
    by_cases h : b 0 < a 0
    · exact .inl ⟨0,h⟩
    have le := Nat.le_of_not_lt h
    rcases ih (fun i => a i.succ) (fun i => b i.succ) with ⟨i,lt⟩ | lt | eq
    · exact .inl ⟨i.succ,lt⟩
    · exact .inr (.inl (Nat.add_lt_add_of_le_of_lt le lt))
    · rcases Nat.eq_or_lt_of_le le with e | lt
      · exact .inr (.inr (funext fun i => Fin.cases e (fun j => congrFun eq j) i))
      · right; left
        rw [total, total, eq]
        exact Nat.add_lt_add_right lt _

theorem target_sum_no_dominance {n : Nat} (d other : Fin n → Nat) (target : Nat)
    (hd : total d = target) (ho : total other = target) (ne : d ≠ other) :
    ∃ i, other i < d i := by
  rcases compare_digits d other with lt | lt | eq
  · exact lt
  · rw [hd, ho] at lt
    exact (Nat.lt_irrefl _ lt).elim
  · exact (ne eq).elim

abbrev Layer := Fin 3
abbrev Chain := Fin 40
abbrev Code := Chain → Nat
abbrev Message := BitVec 320

def height (j : Layer) := if j.val = 2 then 20 else 5

structure Key (Node : Type) where
  seed : Node
  root : Node

structure Address (Node : Type) where
  seed : Node
  layer : Layer
  tree : Nat
  leaf : Nat

structure Signature (Node : Type) where
  randomness : Node
  forest : Fin 17 → Node
  forestPath : Fin 17 → Fin 10 → Node
  salt : Layer → BitVec 32
  chains : Layer → Chain → Node
  path : (j : Layer) → Fin (height j) → Node

/-- Each function includes the seed and domain. Kinds 0,1,2,3,4,7 use
separate typed inputs. Kind 2 clears the leaf component of the address. -/
structure Hash (Node : Type) where
  message : Node → Key Node → Message → BitVec 256
  chain : Address Node → Chain → Nat → Node → Node
  leaf : Address Node → (Chain → Node) → Node
  tree : Address Node → Nat → Nat → Node → Node → Node
  forestLeaf : Address Node → Nat → Node → Node
  forestTree : Address Node → Nat → Nat → Node → Node → Node
  forestRoot : Address Node → (Fin 17 → Node) → Node
  encoding : Address Node → Node → BitVec 32 → BitVec 160

/-- Extract a big-endian field starting at bit offset start. -/
def field {n : Nat} (x : BitVec n) (start len : Nat) : Nat :=
  x.toNat / 2^(n - (start + len)) % 2^len

-- ceil(17*10/8)*8 = 176. Use 25 bits of the tree word and five
-- low bits of the following byte. Subsequent layers peel off low bits.
def address (seed : Node) (d : BitVec 256) (j : Layer) : Address Node :=
  let tree := field d (176+32-25) 25
  let leaf := field d (176+40-5) 5
  ⟨seed, j, if j.val = 0 then tree else if j.val = 1 then tree / 32 else 0,
   if j.val = 0 then leaf else if j.val = 1 then tree % 32 else tree / 32⟩

abbrev Branch (Node : Type) := Nat → Nat → Node → Node → Node

def ascend (H : Branch Node) : {n : Nat} → Nat → Nat → Node → (Fin n → Node) → Node
  | 0, _, _, x, _ => x
  | n+1, level, idx, x, path =>
    let join := H (level+1) (idx/2)
    let parent := if idx % 2 = 0 then join x (path 0) else join (path 0) x
    ascend (n := n) H (level+1) (idx/2) parent (fun j => path j.succ)

variable (H : Hash Node)

def forest (a : Address Node) (d : BitVec 256) (sig : Signature Node) : Node :=
  H.forestRoot a fun i =>
    let idx := i.val * 1024 + field d (10*i.val) 10
    ascend (H.forestTree a) 0 idx (H.forestLeaf a idx (sig.forest i)) (sig.forestPath i)

def ends (a : Address Node) (code : Code) (nodes : Chain → Node) : Chain → Node :=
  fun i => chainIter (H.chain a i) (code i) (15-code i) (nodes i)

def layerRoot (a : Address Node) (code : Code) (nodes : Chain → Node)
    (path : Fin (height a.layer) → Node) :=
  ascend (H.tree {a with leaf := 0}) 0 a.leaf (H.leaf a (ends H a code nodes)) path

def digits (a : Address Node) (signed : Node) (salt : BitVec 32) : Code :=
  fun i => field (H.encoding a signed salt) (4*i.val) 4

def rootAt (pk : Key Node) (msg : Message) (sig : Signature Node)
    (codes : Layer → Code) (j : Layer) : Node :=
  let d := H.message sig.randomness pk msg
  let a : Address Node := address pk.seed d j
  layerRoot H a (codes j) (sig.chains j) (sig.path j)

def signedAt (pk : Key Node) (msg : Message) (sig : Signature Node)
    (codes : Layer → Code) (j : Layer) : Node :=
  let d := H.message sig.randomness pk msg
  if j.val = 0 then forest H (address pk.seed d 0) d sig
  else rootAt H pk msg sig codes ⟨j.val-1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩

def ValidCode (d : Code) := (∀ i, d i ≤ 15) ∧ total d = 375

def Accepted (pk : Key Node) (msg : Message) (sig : Signature Node) (codes : Layer → Code) :=
  let d := H.message sig.randomness pk msg
  (∀ j, ValidCode (codes j) ∧ codes j =
    digits H (address pk.seed d j) (signedAt H pk msg sig codes j) (sig.salt j)) ∧
  rootAt H pk msg sig codes 2 = pk.root

/-- At fixed addresses, equal outputs bind the compared preimages.
This is an ideal hash hypothesis, not an assertion about finite Keccak. -/
structure Binding : Prop where
  chain : ∀ a i j x y, H.chain a i j x = H.chain a i j y → x = y
  leaf : ∀ a x y, H.leaf a x = H.leaf a y → x = y
  tree : ∀ a h k x y u v, H.tree a h k x y = H.tree a h k u v → x = u ∧ y = v

private theorem ascend_unique (B : Binding H) (a : Address Node) {n : Nat}
    (h k : Nat) (x y : Node) (p q : Fin n → Node)
    (eq : ascend (H.tree a) h k x p = ascend (H.tree a) h k y q) :
    x = y ∧ p = q := by
  induction n generalizing h k x y with
  | zero => exact ⟨eq, funext fun i => Fin.elim0 i⟩
  | succ n ih =>
    rw [ascend, ascend] at eq
    obtain ⟨node,tail⟩ := ih _ _ _ _ _ _ eq
    have head : x = y ∧ p 0 = q 0 := by
      split at node
      · exact B.tree _ _ _ _ _ _ _ node
      · exact (B.tree _ _ _ _ _ _ _ node).symm
    exact ⟨head.1, funext fun i => Fin.cases head.2 (fun j => congrFun tail j) i⟩

theorem layer_binding (B : Binding H) (a : Address Node) (d : Code) (x y : Chain → Node)
    (p q : Fin (height a.layer) → Node)
    (eq : layerRoot H a d x p = layerRoot H a d y q) :
    ends H a d x = ends H a d y ∧ p = q ∧ x = y := by
  obtain ⟨leaf,path⟩ := ascend_unique H B _ _ _ _ _ _ _ eq
  have same := B.leaf _ _ _ leaf
  refine ⟨same, path, funext fun i => ?_⟩
  have e := congrFun same i
  unfold ends at e
  generalize 15 - d i = n at e
  induction n with
  | zero => exact e
  | succ n ih => exact ih (B.chain _ _ _ _ _ e)

variable (pk : Key Node) (msg : Message) (sig : Signature Node)

theorem encoding_unique (d e : Layer → Code) (hd : Accepted H pk msg sig d)
    (he : Accepted H pk msg sig e) : d = e := by
  have step (j : Layer) (h : signedAt H pk msg sig d j = signedAt H pk msg sig e j) :
      d j = e j := by
    rw [(hd.1 j).2, (he.1 j).2, h]
  have first := step 0 rfl
  have next (j : Layer) (hj : j.val ≠ 0)
      (prev : d ⟨j.val-1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ =
              e ⟨j.val-1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩) :
      d j = e j := by
    apply step
    simp only [signedAt, ite_eq_right hj, rootAt, prev]
  have second := next 1 (by decide) first
  have third := next 2 (by decide) second
  funext j
  exact Fin.cases first (fun k => Fin.cases second
    (fun r => Fin.cases third (fun i => Fin.elim0 i) r) k) j

/-- Uniqueness is relative to the supplied signature (including randomness
and salts). For those digits, every layer binds the endpoint vector, path
and starting signature nodes. The final layer is checked against PK.root. -/
theorem sphincs_verify_sound (B : Binding H) (d : Layer → Code) (ok : Accepted H pk msg sig d) :
    (∀ j, ValidCode (d j)) ∧ (∀ e, Accepted H pk msg sig e → e = d) ∧
    rootAt H pk msg sig d 2 = pk.root ∧
    ∀ j (nodes : Chain → Node) (path : Fin (height j) → Node),
      let digest := H.message sig.randomness pk msg
      let a := address pk.seed digest j
      layerRoot H a (d j) nodes path = rootAt H pk msg sig d j →
        ends H a (d j) nodes = ends H a (d j) (sig.chains j) ∧
        path = sig.path j ∧ nodes = sig.chains j := by
  refine ⟨fun j => (ok.1 j).1, fun e he => encoding_unique H pk msg sig e d he ok,
    ok.2, ?_⟩
  intro j nodes path digest a eq
  exact layer_binding H B a (d j) nodes (sig.chains j) path (sig.path j) eq

end GkrKeccak.Sphincs
