import Rvm.Compiled.Budget
import Rvm.Compiled.Machines
import Rvm.Field

/-! The error budget of both aggregates, as in `soundcalc_wrapper/aggregate.py`.

`Compiled/Budget` has the exact errors that `soundcalc` computes for each layer
and each kind of child. This module takes them as they are. `Rvm.Soundcalc.RvmLayer` and
`Rvm.Soundcalc.Profiles` derive every one of them from the schedules. The error of the
aggregate itself is computed again from the exported layouts. The theorems add the layers in
exact arithmetic for every batch of admitted children, and show which children
and bridges do not fit. This module is constructive. -/
namespace Rvm.Soundness

open Compiled Compiled.Budget

/-- The error of 128 bits. Admission requires `2 * total ≤ limit`, which is 129 bits. -/
def limit : Q := Q.pow2 128
/-- The error of 131 bits, for each layer below the L1 verifier. -/
def layerLimit : Q := Q.pow2 131

theorem layerLimit_eq : 8 * layerLimit ≈ limit := by decide +kernel

/-! ## The aggregate layer -/

/-- Size of `Ef`. -/
def extSize : Nat := P ^ 3

def constraints : Nat := 82
def degree : Nat := 8
def termsPerRow : Nat := 24
def publicTerms : Nat := 9
def tupleDegree : Nat := 7

/-- Cells of the memory. -/
def cells (l : Layout) : Nat := Layout.PORTS * l.memory

/-- The numbers behind `aggregate_layer`, in the order of `Budget.relation2`. -/
def relation (l : Layout) : List Nat :=
  [l.rowLog, l.usedRows, cells l, constraints, degree, termsPerRow, publicTerms, tupleDegree]

/-- `n / |Ef|`. -/
def overExt (n : Nat) : Q := ⟨n, extSize, by decide +kernel⟩

def zerocheck (l : Layout) : Q := overExt (constraints - 1 + l.rowLog * (1 + degree))
def logup (l : Layout) : Q := overExt (2 * tupleDegree * (termsPerRow * l.rows + publicTerms))
/-- Work of `b` bits multiplies every error by `1 + (2^b - 1) / P`. -/
def inflation (b : Nat) : Q := 1 + ⟨2 ^ b - 1, P, by decide +kernel⟩

/-- `aggregate_layer`, on top of the pinned error of the commitment. -/
def aggregateLayerError (l : Layout) : Q :=
  (aggBridgePcs + zerocheck l + logup l) * inflation work

/-- Exact agreement with `soundcalc`, at least 131 bits and the size limits of the machine. -/
def LayerExact (l : Layout) (relation' : List Nat) (pinned : Q) : Prop :=
  relation l = relation' ∧ aggregateLayerError l ≈ pinned ∧ aggregateLayerError l ≤ layerLimit ∧
    l.usedRows ≤ 2 ^ 16 ∧ cells l ≤ 2 ^ 15

theorem aggregate2_layer_exact : LayerExact Two.machine.layout relation2 aggregateLayer2 := by
  unfold LayerExact
  decide +kernel

theorem aggregate4_layer_exact : LayerExact Four.machine.layout relation4 aggregateLayer4 := by
  unfold LayerExact
  decide +kernel

/-! ## Layers of a batch -/

/-- A child below an aggregate: its profile and the error of its bridge. -/
structure Child where
  bridge : Q
  profile : Profile

/-- A child with the bridge that the bound requires, `AGG_BRIDGE_N22`. -/
def strong (p : Profile) : Child := ⟨aggBridgeN22, p⟩
/-- A child with the bridge of a single chain, `BRIDGE_N22`. -/
def single (p : Profile) : Child := ⟨singleBridgeN22, p⟩

/-- Every layer below the L1 verifier, for an aggregate with error `aggregate`:
first proof, bridge and n20 for each child, then the aggregate, n20 and n19. -/
def layers (aggregate : Q) (children : List Child) : List Q :=
  children.flatMap (fun c => [c.profile.first, c.bridge, aggShrinkN20]) ++
    [aggregate, shrinkN20, fixedN19]

/-- The union bound: all layers, the L1 verifier and the clients. -/
def total (aggregate : Q) (children : List Child) : Q :=
  Q.sum (layers aggregate children ++ stageBN17 :: children.map (·.profile.client))

/-- What a batch costs before its first child. -/
def tail (aggregate : Q) : Q := Q.sum [aggregate, shrinkN20, fixedN19, stageBN17]
/-- What one child costs. -/
def cost (c : Child) : Q := Q.sum [c.profile.first, c.bridge, aggShrinkN20, c.profile.client]

/-- The sum is linear in the children. -/
theorem total_eq (aggregate : Q) (children : List Child) :
    total aggregate children ≈ tail aggregate + Q.sum (children.map cost) := by
  have perm : (layers aggregate children ++ stageBN17 :: children.map (·.profile.client)).Perm
      ([aggregate, shrinkN20, fixedN19, stageBN17] ++ children.flatMap fun c =>
        [c.profile.first, c.bridge, aggShrinkN20, c.profile.client]) := by
    induction children with
    | nil => exact .refl _
    | cons c cs ih =>
      have client := List.perm_middle (a := c.profile.client)
        (l₁ := layers aggregate cs ++ [stageBN17]) (l₂ := cs.map (·.profile.client))
      rw [List.append_assoc, List.append_assoc] at client
      exact ((client.trans (ih.cons _)).append_left
        [c.profile.first, c.bridge, aggShrinkN20]).trans <| List.perm_append_comm_assoc
          [c.profile.first, c.bridge, aggShrinkN20, c.profile.client]
          [aggregate, shrinkN20, fixedN19, stageBN17] _
  exact Q.eqv_trans (Q.sum_perm perm) <| Q.eqv_trans (Q.sum_append ..) <|
    Q.add_congr (Q.eqv_refl _) (Q.sum_flatMap ..)

/-- The order of the children does not matter. -/
theorem total_perm (aggregate : Q) {children children' : List Child}
    (h : children.Perm children') : total aggregate children ≈ total aggregate children' :=
  Q.eqv_trans (total_eq ..) <| Q.eqv_trans
    (Q.add_congr (Q.eqv_refl _) (Q.sum_perm (h.map cost))) (Q.eqv_symm (total_eq ..))

/-- If `K` equal children are within the limit for every profile in `S`, then so
are any `K` children with profiles in `S`, in every combination and order. The
function `f` adds the bridge. -/
theorem batch_admitted {K : Nat} (pos : 0 < K) {aggregate : Q} (f : Profile → Child)
    (S : Profile → Prop) (equal : ∀ p, S p → 2 * (tail aggregate + (K : Q) * cost (f p)) ≤ limit)
    {ps : List Profile} (length : ps.length = K) (mem : ∀ p ∈ ps, S p) :
    2 * total aggregate (ps.map f) ≤ limit := by
  refine (Q.eqv_le_iff (Q.mul_congr_left (total_eq ..) 2)).2 <|
    Q.batch_le pos (S := fun q => ∃ p, S p ∧ cost (f p) = q) ?_ ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact equal p hp
  · rw [List.length_map, List.length_map, length]
  · intro q hq
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
    exact ⟨p, mem p hp, rfl⟩

/-- If `K` equal children are above the limit for every profile in `S`, then so
are any `K` children with profiles in `S`. -/
theorem batch_refused {K : Nat} (pos : 0 < K) {aggregate : Q} (f : Profile → Child)
    (S : Profile → Prop) (equal : ∀ p, S p → limit < 2 * (tail aggregate + (K : Q) * cost (f p)))
    {ps : List Profile} (length : ps.length = K) (mem : ∀ p ∈ ps, S p) :
    limit < 2 * total aggregate (ps.map f) := by
  refine (Q.lt_eqv_iff (Q.mul_congr_left (total_eq ..) 2)).2 <|
    Q.lt_batch pos (S := fun q => ∃ p, S p ∧ cost (f p) = q) ?_ ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact equal p hp
  · rw [List.length_map, List.length_map, length]
  · intro q hq
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
    exact ⟨p, mem p hp, rfl⟩

/-- A batch costs at most as much as copies of a child that costs the most. -/
theorem total_le_equal {aggregate : Q} {f : Profile → Child} {ps : List Profile} {worst : Profile}
    (h : ∀ p ∈ ps, cost (f p) ≤ cost (f worst)) :
    total aggregate (ps.map f) ≤ total aggregate (ps.map fun _ => f worst) := by
  refine (Q.eqv_le_iff (total_eq ..)).2 <| (Q.le_eqv_iff (total_eq ..)).2 <|
    Q.add_le_add (Q.le_refl _) ?_
  clear aggregate
  induction ps with
  | nil => exact Q.le_refl _
  | cons p ps ih =>
    exact Q.add_le_add (h p List.mem_cons_self) (ih fun p hp => h p (List.mem_cons_of_mem _ hp))

private theorem layers_le {aggregate : Q} {children : List Profile}
    (fixed : ∀ e ∈ [aggBridgeN22, aggShrinkN20, aggregate, shrinkN20, fixedN19], e ≤ layerLimit)
    (first : ∀ p ∈ children, p.first ≤ layerLimit) :
    ∀ e ∈ layers aggregate (children.map strong), e ≤ layerLimit := by
  intro e he
  rcases List.mem_append.1 he with he | he
  · obtain ⟨c, hc, he⟩ := List.mem_flatMap.1 he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
    rcases List.mem_cons.1 he with rfl | he
    · exact first p hp
    · rcases List.mem_cons.1 he with rfl | he
      · exact fixed _ (.head _)
      · exact fixed _ (List.mem_singleton.1 he ▸ .tail _ (.head _))
  · exact fixed e (.tail _ (.tail _ he))

/-! ## Two children -/

/-- `aggregate_layer(AIR)`. -/
def aggregateLayerError2 : Q := aggregateLayerError Two.machine.layout
/-- Layers below the L1 verifier for two children with the required bridge. -/
def layers2 (p₁ p₂ : Profile) : List Q := layers aggregateLayerError2 [strong p₁, strong p₂]
def totalError2 (p₁ p₂ : Profile) : Q := total aggregateLayerError2 [strong p₁, strong p₂]

private theorem pair {S : Profile → Prop} {p₁ p₂ : Profile} (h₁ : S p₁) (h₂ : S p₂) :
    ∀ p ∈ [p₁, p₂], S p := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro p (rfl | rfl)
  · exact h₁
  · exact h₂

/-- Every pair of admitted children, in both orders: at least 131 bits for each
layer below the L1 verifier and at least 129 bits for the sum. -/
theorem aggregate2_all_pairs_admitted : ∀ p₁ ∈ admitted2, ∀ p₂ ∈ admitted2,
    (∀ e ∈ layers2 p₁ p₂, e ≤ layerLimit) ∧ 2 * totalError2 p₁ p₂ ≤ limit := by
  have equal : ∀ p ∈ admitted2, p.first ≤ layerLimit ∧
      2 * (tail aggregateLayerError2 + (2 : Nat) * cost (strong p)) ≤ limit := by decide +kernel
  exact fun p₁ h₁ p₂ h₂ => ⟨layers_le (children := [p₁, p₂]) (by decide +kernel)
      (pair (equal _ h₁).1 (equal _ h₂).1),
    batch_admitted (by decide) strong (· ∈ admitted2) (fun p hp => (equal p hp).2)
      (ps := [p₁, p₂]) rfl (pair h₁ h₂)⟩

/-- The worst pair is twice gkr-keccak at full height, with 129.004265 bits. -/
theorem aggregate2_worst_pair : worst2 ∈ admitted2 ∧
    (∀ p₁ ∈ admitted2, ∀ p₂ ∈ admitted2, totalError2 p₁ p₂ ≤ totalError2 worst2 worst2) ∧
    (totalError2 worst2 worst2).RoundsTo 129 4265 := by
  have max : ∀ p ∈ admitted2, cost (strong p) ≤ cost (strong worst2) := by decide +kernel
  refine ⟨by simp only [admitted2, List.mem_cons, true_or, or_true], fun p₁ h₁ p₂ h₂ =>
    total_le_equal (ps := [p₁, p₂]) (pair (max _ h₁) (max _ h₂)), ?_⟩
  exact Q.RoundsTo.between (lower := ⟨66910778, 2 ^ 155, by decide +kernel⟩)
    (upper := ⟨66910779, 2 ^ 155, by decide +kernel⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- One child with a `BRIDGE_N22` bridge refuses the worst pair, in either place by
`total_perm`. Two such bridges refuse every pair from `refusedWeak4`, which are
twelve of the fifteen profiles. The aggregate accepts the keys of such children,
so an allowlist for its leaves must exclude them. -/
theorem single_chain_bridge_refused_k2 :
    limit < 2 * total aggregateLayerError2 [single worst2, strong worst2] ∧
    ∀ p₁ ∈ refusedWeak4, ∀ p₂ ∈ refusedWeak4,
      limit < 2 * total aggregateLayerError2 [single p₁, single p₂] := by
  have equal : ∀ p ∈ refusedWeak4,
      limit < 2 * (tail aggregateLayerError2 + (2 : Nat) * cost (single p)) := by decide +kernel
  exact ⟨by decide +kernel, fun p₁ h₁ p₂ h₂ => batch_refused (by decide) single
    (· ∈ refusedWeak4) equal (ps := [p₁, p₂]) rfl (pair h₁ h₂)⟩

/-- The other three profiles, leanVM, ZisK and leanPCS Rate16, leave enough room
in a pair for two `BRIDGE_N22` bridges. The bound alone does not exclude these. -/
theorem single_chain_bridge_fits_k2 : ∀ p₁ ∈ admittedBoth, ∀ p₂ ∈ admittedBoth,
    2 * total aggregateLayerError2 [single p₁, single p₂] ≤ limit := by
  have equal : ∀ p ∈ admittedBoth,
      2 * (tail aggregateLayerError2 + (2 : Nat) * cost (single p)) ≤ limit := by decide +kernel
  exact fun p₁ h₁ p₂ h₂ => batch_admitted (by decide) single (· ∈ admittedBoth) equal
    (ps := [p₁, p₂]) rfl (pair h₁ h₂)

/-- `admittedBoth` and `refusedWeak4` are all of `admitted2`. -/
theorem admitted2_split : ∀ p, p ∈ admitted2 ↔ p ∈ admittedBoth ∨ p ∈ refusedWeak4 := by
  intro p
  simp only [admitted2, admittedBoth, refusedWeak4, worst2, List.mem_cons, List.not_mem_nil,
    or_false]
  constructor
  · rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;>
      simp only [h, true_or, or_true]
  · rintro ((h | h | h) | (h | h | h | h | h | h | h | h | h | h | h | h)) <;>
      simp only [h, true_or, or_true]

/-! ## Four children -/

/-- `aggregate_layer(AIR4)`. -/
def aggregateLayerError4 : Q := aggregateLayerError Four.machine.layout
/-- Layers below the L1 verifier for four children with the required bridge. -/
def layers4 (p₁ p₂ p₃ p₄ : Profile) : List Q :=
  layers aggregateLayerError4 [strong p₁, strong p₂, strong p₃, strong p₄]
def totalError4 (p₁ p₂ p₃ p₄ : Profile) : Q :=
  total aggregateLayerError4 [strong p₁, strong p₂, strong p₃, strong p₄]

private theorem quad {S : Profile → Prop} {p₁ p₂ p₃ p₄ : Profile}
    (h₁ : S p₁) (h₂ : S p₂) (h₃ : S p₃) (h₄ : S p₄) : ∀ p ∈ [p₁, p₂, p₃, p₄], S p := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro p (rfl | rfl | rfl | rfl)
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄

/-- Every batch of four admitted children, in every order: at least 131 bits for
each layer below the L1 verifier and at least 129 bits for the sum. -/
theorem aggregate4_all_quads_admitted :
    ∀ p₁ ∈ admitted4, ∀ p₂ ∈ admitted4, ∀ p₃ ∈ admitted4, ∀ p₄ ∈ admitted4,
      (∀ e ∈ layers4 p₁ p₂ p₃ p₄, e ≤ layerLimit) ∧ 2 * totalError4 p₁ p₂ p₃ p₄ ≤ limit := by
  have equal : ∀ p ∈ admitted4, p.first ≤ layerLimit ∧
      2 * (tail aggregateLayerError4 + (4 : Nat) * cost (strong p)) ≤ limit := by decide +kernel
  exact fun p₁ h₁ p₂ h₂ p₃ h₃ p₄ h₄ => ⟨layers_le (children := [p₁, p₂, p₃, p₄])
      (by decide +kernel) (quad (equal _ h₁).1 (equal _ h₂).1 (equal _ h₃).1 (equal _ h₄).1),
    batch_admitted (by decide) strong (· ∈ admitted4) (fun p hp => (equal p hp).2)
      (ps := [p₁, p₂, p₃, p₄]) rfl (quad h₁ h₂ h₃ h₄)⟩

/-- The worst batch is four times gkr-keccak at full height, with 129.004061 bits. -/
theorem aggregate4_worst_quad : worst4 ∈ admitted4 ∧
    (∀ p₁ ∈ admitted4, ∀ p₂ ∈ admitted4, ∀ p₃ ∈ admitted4, ∀ p₄ ∈ admitted4,
      totalError4 p₁ p₂ p₃ p₄ ≤ totalError4 worst4 worst4 worst4 worst4) ∧
    (totalError4 worst4 worst4 worst4 worst4).RoundsTo 129 4061 := by
  have max : ∀ p ∈ admitted4, cost (strong p) ≤ cost (strong worst4) := by decide +kernel
  refine ⟨by simp only [admitted4, List.mem_cons, true_or, or_true],
    fun p₁ h₁ p₂ h₂ p₃ h₃ p₄ h₄ => total_le_equal (ps := [p₁, p₂, p₃, p₄])
      (quad (max _ h₁) (max _ h₂) (max _ h₃) (max _ h₄)), ?_⟩
  exact Q.RoundsTo.between (lower := ⟨66920226, 2 ^ 155, by decide +kernel⟩)
    (upper := ⟨66920227, 2 ^ 155, by decide +kernel⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- No four admitted children fit with `BRIDGE_N22` bridges below all of them, and
one such bridge refuses the worst batch. -/
theorem single_chain_bridge_refused_k4 :
    (∀ p₁ ∈ admitted4, ∀ p₂ ∈ admitted4, ∀ p₃ ∈ admitted4, ∀ p₄ ∈ admitted4,
      limit < 2 * total aggregateLayerError4 [single p₁, single p₂, single p₃, single p₄]) ∧
    limit < 2 * total aggregateLayerError4
      [single worst4, strong worst4, strong worst4, strong worst4] := by
  have equal : ∀ p ∈ admitted4,
      limit < 2 * (tail aggregateLayerError4 + (4 : Nat) * cost (single p)) := by decide +kernel
  exact ⟨fun p₁ h₁ p₂ h₂ p₃ h₃ p₄ h₄ => batch_refused (by decide) single (· ∈ admitted4) equal
    (ps := [p₁, p₂, p₃, p₄]) rfl (quad h₁ h₂ h₃ h₄), by decide +kernel⟩

private theorem refused4 {ps : List Profile}
    (equal : ∀ p ∈ ps, limit < 2 * (tail aggregateLayerError4 + (4 : Nat) * cost (strong p)))
    {p₁ p₂ p₃ p₄ : Profile} (h₁ : p₁ ∈ ps) (h₂ : p₂ ∈ ps) (h₃ : p₃ ∈ ps) (h₄ : p₄ ∈ ps) :
    limit < 2 * totalError4 p₁ p₂ p₃ p₄ :=
  batch_refused (by decide) strong (· ∈ ps) equal (ps := [p₁, p₂, p₃, p₄]) rfl
    (quad h₁ h₂ h₃ h₄)

/-- Any four of these twelve profiles do not fit, equal or mixed, although any two
of them do in an aggregate of two. Their first proofs have the work of a single
chain and need that of `MoreWork`, which the aggregate does not enforce. Batches
that mix them with profiles in `admitted4` are not covered. -/
theorem weak_first_proofs_refused_k4 :
    ∀ p₁ ∈ refusedWeak4, ∀ p₂ ∈ refusedWeak4, ∀ p₃ ∈ refusedWeak4, ∀ p₄ ∈ refusedWeak4,
      limit < 2 * totalError4 p₁ p₂ p₃ p₄ :=
  fun _ h₁ _ h₂ _ h₃ _ h₄ => refused4 (by decide +kernel) h₁ h₂ h₃ h₄

/-- leanPCS with its client does not fit, with either work of the first proof. One
such child refuses a batch with three of the worst admitted ones, even with more
work. -/
theorem leanpcs_end_to_end_refused_k4 :
    (∀ p₁ ∈ leanpcsClient ++ leanpcsClientMoreWork, ∀ p₂ ∈ leanpcsClient ++ leanpcsClientMoreWork,
      ∀ p₃ ∈ leanpcsClient ++ leanpcsClientMoreWork,
      ∀ p₄ ∈ leanpcsClient ++ leanpcsClientMoreWork, limit < 2 * totalError4 p₁ p₂ p₃ p₄) ∧
    ∀ p ∈ leanpcsClientMoreWork, limit < 2 * totalError4 p worst4 worst4 worst4 :=
  ⟨fun _ h₁ _ h₂ _ h₃ _ h₄ => refused4 (by decide +kernel) h₁ h₂ h₃ h₄, by decide +kernel⟩

/-- The error of the leanPCS client alone is too large for four children, whatever
their first proofs are. -/
theorem leanpcs_client_refused_k4 {ps : List Profile} (length : ps.length = 4)
    (mem : ∀ p ∈ ps, ∃ q ∈ leanpcsClientMoreWork, q.client = p.client) :
    limit < 2 * total aggregateLayerError4 (ps.map strong) := by
  have free : ∀ q ∈ leanpcsClientMoreWork, limit <
      2 * (tail aggregateLayerError4 + (4 : Nat) * cost (strong ⟨"", 0, q.client⟩)) := by
    decide +kernel
  refine batch_refused (by decide) strong
    (fun p => ∃ q ∈ leanpcsClientMoreWork, q.client = p.client) ?_ length mem
  rintro ⟨_, first, _⟩ ⟨q, hq, rfl⟩
  exact Q.lt_of_lt_of_le (free q hq) <| Q.mul_le_mul_left (Q.add_le_add (Q.le_refl _)
    (Q.mul_le_mul_left (Q.add_le_add_right (Q.zero_le first) _) _)) 2

end Rvm.Soundness
