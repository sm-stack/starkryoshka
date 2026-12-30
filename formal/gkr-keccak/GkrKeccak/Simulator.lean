import GkrKeccak.SumcheckZk
import GkrKeccak.OpeningZk

/-!
Conditional perfect simulation at fixed honest challenges, scoped to two
parts of the proof: the masked arithmetic sumcheck stream and the batched
opening view `Opening.View` (queries, per-row fold coordinates, per-lane
index contractions, both claims and six mixed message pairs). Uniform
choices are represented by a complete enumeration of their finite product.
No witness is an argument of idealSim, including its public right inverse.

Four further prover messages are outside the modeled view. Rust aborts
unless each runtime guard holds, and their simulation is not proved here:
1. the 64 ring-switch slices, guarded by `full_rank` on the mask columns of
   the opening's equality kernel (`PcsError::MaskRank`);
2. the three values sent after the `product` sumcheck, blinded by the dummy
   row 255 and guarded by `e[255] ≠ 0`;
3. the batched mask vector, guarded by `β ≠ 0` and a nonzero last constant
   coefficient of the first cubic sumcheck;
4. the final `Z`-blinded sumcheck, guarded by `blind_rank`.

The real side requires terminal consistency for every mask draw. The Rust
implementation must realize these arithmetic tapes, the physical support
and the linear maps and rank witnesses in BatchGuard. Fresh uniform masks,
a hiding Merkle interface and programmable Fiat–Shamir are external to
this algebraic model. The proof gives no abort or random-oracle bound.
-/

namespace GkrKeccak.ZK
open BinarySpace Char2Field

variable {K E : Type} [Char2Field K] [Char2Field E] {n : Nat}

private theorem undoMix (ρ a x : E) (hr : ρ ≠ 0) : (a + mix ρ a x)*ρ⁻¹ = x := by
  rw [mix, ← add_assoc, add_self, zero_add, mul_comm ρ x, mul_assoc, mul_inv_cancel ρ hr, mul_one]

private theorem redoMix (ρ a x : E) (hr : ρ ≠ 0) : mix ρ a ((a+x)*ρ⁻¹) = x := by
  rw [mix, scale_inv ρ _ hr, ← add_assoc, add_self, zero_add]

/-- Change variables from independent arithmetic masks to independent
public coefficients, including the public incoming claim. -/
def publicDraw (ρ : E) (hr : ρ ≠ 0) (a : Tape E n) : Bijection (Tape E n) (Tape E n) where
  toFun := mixTape ρ a
  invFun t := ((a.1+t.1)*ρ⁻¹, fun j => shiftTriple ρ (a.2 j) (t.2 j))
  left_inv x := by
    apply Prod.ext (undoMix ρ _ _ hr)
    funext j
    exact Prod.ext (undoMix ρ _ _ hr) (Prod.ext (undoMix ρ _ _ hr) (undoMix ρ _ _ hr))
  right_inv x := by
    apply Prod.ext (redoMix ρ _ _ hr)
    funext j
    exact Prod.ext (redoMix ρ _ _ hr) (Prod.ext (redoMix ρ _ _ hr) (redoMix ρ _ _ hr))

variable {l i : Nat} [Ext3 K E]
local notation "N" => ZkLayout.committed_n l i

/-- Public parameters fixed before comparing witnesses. -/
structure Game (K E : Type) [Char2Field K] [Char2Field E] (l i n : Nat) where
  opening : Opening K E l i
  ρ : E
  challenges : Fin n → E

/-- The table at the opening can depend arbitrarily on the arithmetic masks. -/
structure Witness (K E : Type) (l i n : Nat) where
  hidden : Tape E n
  data : Tape E n → Data K (ZkLayout.committed_n l i)

abbrev Coins (K E : Type) (l i n : Nat) := Tape E n × Pads K (ZkLayout.committed_n l i)

variable (g : Game K E l i n)

def Valid (w : Witness K E l i n) : Prop :=
  ∀ m, g.opening.claim (w.data m) = (maskedStream g.ρ g.challenges w.hidden m).2

def real (w : Witness K E l i n) (coins : Coins K E l i n) :=
  (maskedStream g.ρ g.challenges w.hidden coins.1, g.opening.view (w.data coins.1) coins.2)

/-- Choose a public preimage for every possible simulated terminal claim.
This is a separate spanning condition from the rank-three index correction. -/
structure ClaimSolver where
  solve : (Limb → K) → Lane × Half N → K
  right : ∀ y, g.opening.masked.run (solve y) = y

def dummy (s : ClaimSolver g) (target : E) : Data K N :=
  fun a r => s.solve (Ext3.limbs target) (a,r)

theorem dummy_consistent (s : ClaimSolver g) (target : E) :
    g.opening.claim (dummy g s target) = target := by
  change Ext3.fromLimbs (g.opening.masked.run (s.solve (Ext3.limbs target))) = target
  rw [s.right, Ext3.from_limbs]

def idealSim (s : ClaimSolver g) (coins : Coins K E l i n) :=
  let out := stream g.challenges coins.1
  (out, g.opening.view (dummy g s out.2) coins.2)

variable (guard : g.opening.BatchGuard)

def witnessShift (a b : Witness K E l i n) :
    Bijection (Coins K E l i n) (Coins K E l i n) :=
  let f := streamShift g.ρ a.hidden b.hidden
  f.skew fun m => g.opening.padShift guard (a.data m) (b.data (f.toFun m))

/-- Two valid witnesses give the same stream and opening view after a
bijection of the coins. This covers only the modeled view. -/
theorem stream_opening_witness_indistinguishable (hr : g.ρ ≠ 0) (a b : Witness K E l i n)
    (ha : Valid g a) (hb : Valid g b) (coins : Coins K E l i n) :
    real g a coins = real g b ((witnessShift g guard a b).toFun coins) := by
  let f := streamShift g.ρ a.hidden b.hidden
  have eq := sumcheck_stream_perfect_zk g.ρ hr g.challenges a.hidden b.hidden coins.1
  exact Prod.ext eq (g.opening.kernel_complement_blinding guard _ _ _ (ha coins.1)
    ((hb (f.toFun coins.1)).trans (congrArg Prod.snd eq.symm)) coins.2)

/-- The pad correction depends on the first draw. The inverse first recovers
that draw, then applies the same involution to the second draw. -/
def simulatorShift (s : ClaimSolver g) (hr : g.ρ ≠ 0) (w : Witness K E l i n) :
    Bijection (Coins K E l i n) (Coins K E l i n) :=
  let f := publicDraw g.ρ hr w.hidden
  f.skew fun m =>
    let out := stream g.challenges (f.toFun m)
    g.opening.padShift guard (w.data m) (dummy g s out.2)

private theorem coupleDraw (s : ClaimSolver g) (hr : g.ρ ≠ 0)
    (w : Witness K E l i n) (coins : Coins K E l i n)
    (h : g.opening.claim (w.data coins.1) = (maskedStream g.ρ g.challenges w.hidden coins.1).2) :
    real g w coins = idealSim g s ((simulatorShift g guard s hr w).toFun coins) := by
  have eq := stream_coupling g.ρ g.challenges w.hidden coins.1
  exact Prod.ext eq (g.opening.kernel_complement_blinding guard _ _ _
    (h.trans (congrArg Prod.snd eq)) (dummy_consistent g s _) coins.2)

/-- Perfect simulation of the masked stream and the batched opening view at
fixed honest challenges, by a bijection of the coins. The four guarded
messages listed in the module header are outside this view. -/
theorem stream_opening_perfect_hvzk (s : ClaimSolver g) (hr : g.ρ ≠ 0)
    (w : Witness K E l i n) (hw : Valid g w) (coins : Coins K E l i n) :
    real g w coins = idealSim g s ((simulatorShift g guard s hr w).toFun coins) :=
  coupleDraw g guard s hr w coins (hw coins.1)

include guard in
theorem perfect_hvzk_counts (s : ClaimSolver g) (hr : g.ρ ≠ 0)
    (w : Witness K E l i n) (hw : Valid g w) (domain : List (Coins K E l i n))
    (unique : domain.Nodup) (all : Complete domain)
    (event : Stream E × Opening.View K E N g.opening.qs → Bool) :
    domain.countP (event ∘ real g w) = domain.countP (event ∘ idealSim g s) :=
  bijection_preserves_count domain unique all _ _ (simulatorShift g guard s hr w)
    (stream_opening_perfect_hvzk g guard s hr w hw) event

/-- Fix the initial public claim and specify the quadratic rounds. The
corresponding real mask starts at zero. Cubic rounds remain unrestricted. -/
def shaped (initial : E) (quadratic : Fin n → Bool) (a : Tape E n) : Prop :=
  a.1 = initial ∧ ∀ j, quadratic j = true → (a.2 j).2.2 = 0

theorem mix_shaped_iff (ρ : E) (hr : ρ ≠ 0) (initial : E) (q : Fin n → Bool)
    (a m : Tape E n) (ha : shaped initial q a) :
    shaped initial q (mixTape ρ a m) ↔ shaped 0 q m := by
  have same (x y z : E) (h : x = z) : mix ρ x y = z ↔ y = 0 := by
    subst z
    constructor
    · intro e
      rw [← undoMix ρ x y hr, e, add_self, zero_mul]
    · rintro rfl
      simp [mix]
  exact and_congr (same _ _ _ ha.1) (forall_congr' fun j =>
    forall_congr' fun h => same _ _ _ (ha.2 j h))

abbrev ShapedCoins (K : Type) (l i : Nat) (initial : E) (q : Fin n → Bool) :=
  {x : Coins K E l i n // shaped initial q x.1}

include guard in
theorem fixed_claim_simulator (s : ClaimSolver g) (hr : g.ρ ≠ 0)
    (initial : E) (q : Fin n → Bool) (w : Witness K E l i n)
    (ha : shaped initial q w.hidden)
    (hw : ∀ m, shaped 0 q m →
      g.opening.claim (w.data m) = (maskedStream g.ρ g.challenges w.hidden m).2) :
    ∃ f : Bijection (ShapedCoins K l i (0 : E) q) (ShapedCoins K l i initial q),
      ∀ x, real g w x.val = idealSim g s (f.toFun x).val := by
  let b := simulatorShift g guard s hr w
  have spec (x : Coins K E l i n) : shaped initial q (b.toFun x).1 ↔ shaped 0 q x.1 :=
    mix_shaped_iff g.ρ hr initial q w.hidden x.1 ha
  let f : Bijection (ShapedCoins K l i (0 : E) q) (ShapedCoins K l i initial q) :=
    { toFun := fun x => ⟨b.toFun x.val, (spec x.val).mpr x.property⟩
      invFun := fun y => ⟨b.invFun y.val, (spec _).mp (by rw [b.right_inv]; exact y.property)⟩
      left_inv := fun x => Subtype.ext (b.left_inv x.val)
      right_inv := fun y => Subtype.ext (b.right_inv y.val) }
  exact ⟨f, fun x => coupleDraw g guard s hr w x.val (hw x.val.1 x.property)⟩

end GkrKeccak.ZK
