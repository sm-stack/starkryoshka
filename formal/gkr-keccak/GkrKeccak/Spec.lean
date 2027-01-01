import GkrKeccak.GadgetProofs
import GkrKeccak.Collision
import GkrKeccak.Frontier
import GkrKeccak.Layout
import GkrKeccak.ZkLayout
import GkrKeccak.Simulator
import GkrKeccak.PiopSoundness
import GkrKeccak.RingSwitch
import GkrKeccak.PairedOpening
import GkrKeccak.Sphincs
import GkrKeccak.ProtocolField

/-! What this package proves about gkr-keccak.

Every field below is a complete statement with all of its hypotheses. The file has no proofs.
`GkrKeccak.SecurityClaims` proves `Phase1Claims`, and `GkrKeccak.SecurityClaimsConstructive` proves
`Phase2Claims` and `Phase3Claims` without `Classical.choice` and without native evaluation. To
check a claim, read its statement here and the definitions that it names.

No claim covers the following:

* **The Rust code.** The compiled fixtures of phase 1 are exported from Rust and compared byte for
  byte. The semantics of a constraint, the frontier, the layouts, the opening and the verifier steps
  are models written by hand. Of `field.rs`, the reference product, `spread`, `reduce`, the six
  products of `extension_product` and the formula of `E::inv` are compared with the fields here.
  The integer multiplications inside `clmul` and the addition chain of `K::inv` are not.
* **Four prover messages in phase 2**, listed in `GkrKeccak.Simulator`, the hiding Merkle trees, the
  randomness of the prover and aborts.
* **That the good events of phase 2 can hold.** `Opening.BatchGuard`, `ClaimSolver` and `Valid` are
  hypotheses. Rust tests the corresponding ranks and aborts if they fail.
* **The reduction in phase 3.** That the acceptance of a false claim implies one of the counted root
  events, a wrapper error or an opening error is a hypothesis of `l1_bound` and
  `paired_opening_error`. So is the line exception `2^depth / |E|` of unique decoding in level zero.
* **Fiat–Shamir and concrete hash security.** Binding is stated as an extractor that returns a
  colliding pair. -/
namespace GkrKeccak.Spec

open Compiled

/-! ## Phase 1: compiled gadgets, binding and layout -/

/-- `Satisfies t p cs` says that the table `t` with public words `p` meets the constraints `cs`. The
constraint lists are exported from Rust. -/
structure Phase1Claims : Prop where
  /-- Checked 64-bit addition: a satisfying table has no overflow and the right sum, and every pair
  without overflow has a satisfying table. -/
  checked_add64 :
    (∀ t p : Table, Satisfies t p Add64.constraints →
      (t Add64.a).toNat + (t Add64.b).toNat < 2^64 ∧ t Add64.out = t Add64.a + t Add64.b) ∧
    (∀ (a b : W) (p : Table), a.toNat + b.toNat < 2^64 →
      ∃ t : Table, Satisfies t p Add64.constraints ∧ t Add64.a = a ∧ t Add64.b = b ∧
        t Add64.out = a + b)

  /-- The 64-bit comparison is satisfiable exactly when `a ≤ b`. -/
  assert_le64 : ∀ (a b : W) (p : Table),
    (∃ t : Table, Satisfies t p Le64.constraints ∧ t Le64.a = a ∧ t Le64.b = b) ↔
      a.toNat ≤ b.toNat

  /-- The range check of a 96-bit word bounds its high limb by `2^32`. -/
  word96_canonical : ∀ t p : Table, Satisfies t p Canonical.constraints →
    (t Canonical.hi).toNat < 2^32

  /-- Checked 96-bit addition on two limbs. `value lo hi` is the 128-bit concatenation and
  `canonical hi` is `hi < 2^32`, so an overflow past 96 bits would be visible. -/
  checked_add96 :
    (∀ t p : Table, Satisfies t p Add96.constraints →
      canonical (t Add96.hi) ∧ canonical (t Add96.hiB) ∧ canonical (t Add96.outHi) ∧
      value (t Add96.lo) (t Add96.hi) + value (t Add96.loB) (t Add96.hiB) < 2^96 ∧
      value (t Add96.outLo) (t Add96.outHi) =
        value (t Add96.lo) (t Add96.hi) + value (t Add96.loB) (t Add96.hiB)) ∧
    (∀ (a b c d : W) (p : Table), canonical b → canonical d → value a b + value c d < 2^96 →
      ∃ t : Table, Satisfies t p Add96.constraints ∧ t Add96.lo = a ∧ t Add96.hi = b ∧
        t Add96.loB = c ∧ t Add96.hiB = d)

  /-- The 96-bit comparison is satisfiable exactly for two canonical words in order. -/
  assert_le96 : ∀ (a b c d : W) (p : Table),
    (∃ t : Table, Satisfies t p Le96.constraints ∧ t Le96.lo = a ∧ t Le96.hi = b ∧
      t Le96.loB = c ∧ t Le96.hiB = d) ↔
    canonical b ∧ canonical d ∧ value a b ≤ value c d

  /-- Both layouts of a selector return `b, a` for a nonzero bit and `a, b` for zero. -/
  select :
    (∀ t p : Table, Satisfies t p Standard.constraints →
      t Standard.out = (if t Standard.bit ≠ 0 then t Standard.b else t Standard.a) ∧
      t Standard.rev = (if t Standard.bit ≠ 0 then t Standard.a else t Standard.b)) ∧
    (∀ t p : Table, Satisfies t p Compact.constraints →
      t Compact.out = (if t Compact.bit ≠ 0 then t Compact.b else t Compact.a) ∧
      t Compact.rev = (if t Compact.bit ≠ 0 then t Compact.a else t Compact.b))

  /-- A depth-four append increments a count below 15 and writes slot `i` exactly when bit `i`
  changes from 0 to 1. -/
  frontier_step : ∀ t p : Table, Satisfies t p FrontierStep.constraints →
    t FrontierStep.next = t FrontierStep.count + 1 ∧ t FrontierStep.count < 15 ∧
    t FrontierStep.write0 = writeBit (t FrontierStep.count) (t FrontierStep.next) 0 ∧
    t FrontierStep.write1 = writeBit (t FrontierStep.count) (t FrontierStep.next) 1 ∧
    t FrontierStep.write2 = writeBit (t FrontierStep.count) (t FrontierStep.next) 2 ∧
    t FrontierStep.write3 = writeBit (t FrontierStep.count) (t FrontierStep.next) 3

  /-- The xor gadget with a packed literal accepts a public word exactly when it is the packed
  value of the three inputs. -/
  xor_pack_public : ∀ (a b c : W) (pub : Table),
    (∃ tab : Table, Satisfies tab pub XorPackPin.constraints ∧ tab XorPackPin.x = a ∧
      tab XorPackPin.y = b ∧ tab XorPackPin.z = c) ↔ pub 0 = xorPack a b c

  /-- The fixtures above use all eleven kinds of constraint. -/
  fixtures_cover_constraints : ∀ c : Constraint,
    c.tag < 11 ∧ ∃ cs ∈ compiledFixtures, ∃ d ∈ cs, d.tag = c.tag

  /-- A frontier represents the padded Merkle tree of its leaves. It starts empty, an append keeps
  it valid, its folded root is the root of the tree, and closing the last slot gives the full
  tree. `FrontierInv H d f n xs` says that `f` holds the `n` leaves `xs` at depth `d`. -/
  frontier_is_tree : ∀ {D : Type} (H : D → D → D),
    (∀ f : List D, FrontierInv H f.length f 0 []) ∧
    (∀ (x : D) {d n : Nat} {f xs : List D}, d ≤ 64 → FrontierInv H d f n xs → n + 1 < 2^d →
      FrontierInv H d (update H f n (n+1) x) (n+1) (xs ++ [x])) ∧
    (∀ (z : D) {d n : Nat} {f xs : List D}, d ≤ 64 → FrontierInv H d f n xs →
      foldRoot H f n z z = tree H d z xs) ∧
    (∀ (z x : D) {d n : Nat} {f xs : List D}, d ≤ 64 → FrontierInv H d f n xs → n = 2^d - 1 →
      close H f x = tree H d z (xs ++ [x]))

  /-- Two frontier openings with equal count commitments have the same count and leaves, or
  `extractFrontierCollision` returns two distinct inputs with equal output, of the count hash `B` or
  of the node compression `H`. -/
  frontier_binding : ∀ {D : Type} [DecidableEq D] (H : D → D → D) (B : D → BitVec 64 → D) (z : D)
    {d n m : Nat} {f g xs ys : List D}, d ≤ 64 → FrontierInv H d f n xs → FrontierInv H d g m ys →
    bound H B z f n = bound H B z g m →
    Extracted (Sum.elim (IsCollision (Function.uncurry B)) (IsCollision (Function.uncurry H)))
      (n = m ∧ xs = ys) (extractFrontierCollision H d z f n xs g m ys)

  /-- Every compressing hash on bit vectors has a collision. This is why binding names the pair, and
  does not only say that one exists. -/
  collisions_exist :
    (∀ {n : Nat} (B : BitVec n → BitVec 64 → BitVec n), Collision (Function.uncurry B)) ∧
    (∀ {n : Nat} (H : BitVec (n+1) → BitVec (n+1) → BitVec (n+1)),
      Collision (Function.uncurry H))

  /-- For batch logs 6 to 16, the six fields of an entry do not overlap and every field is read
  back. So an entry is nonzero and determines its fields. -/
  entry_layout : ∀ log : Nat, 6 ≤ log → log ≤ 16 →
    (∀ t : Layout.Fields, Layout.Valid (Layout.layout log) t →
      let l := Layout.layout log
      Layout.Disjoint t.k (t.slot <<< l.slot) (t.lane <<< l.lane) (t.src <<< l.src)
        (t.dst <<< l.dst) (Layout.flags (decide (l.slot = 22)) t.kind <<< l.kind) ∧
      Layout.Decodes l t (Layout.entry l t) ∧ Layout.entry l t ≠ 0) ∧
    (∀ a b : Layout.Fields,
      Layout.Valid (Layout.layout log) a → Layout.Valid (Layout.layout log) b →
      Layout.entry (Layout.layout log) a = Layout.entry (Layout.layout log) b → a = b)

  /-- The bit ranges of an entry are nonempty and at most 7 or 8 wide, which gives the degrees of
  the address and incidence sumchecks. Extra outputs have addresses inside the slot field. -/
  entry_degrees : ∀ log : Nat, 6 ≤ log → log ≤ 16 →
    (∀ r ∈ Layout.ranges (Layout.layout log),
      r.1 < r.2 ∧ r.2 - r.1 ≤ (if log > 12 then 8 else 7)) ∧
    Layout.degrees (Layout.layout log) = (if log > 12 then (9,12) else (8,11)) ∧
    ∀ j < 21 * 2^log, ((j / 21) ||| ((4 + j % 21) <<< Layout.slotBits (Layout.layout log))) <
      2^(Layout.layout log).slot

  /-- In the committed column, the masks fit in their limb block, and the masked witness and the
  index occupy different quadrants. Both addresses are inside the column. -/
  zk_layout_disjoint : ∀ l : Nat, 6 ≤ l → l ≤ 16 →
    ZkLayout.active l ≤ ZkLayout.size l ∧
    ∀ i : Nat, 16 ≤ i → i ≤ 26 →
      ∀ x y : Nat, x < ZkLayout.blocks l * (2 * ZkLayout.size l) → y < 2^i →
        let n := ZkLayout.committed_n l i
        ZkLayout.masked l n x < 2^n ∧ ZkLayout.embed n i y < 2^n ∧
        ZkLayout.masked l n x / ZkLayout.width n % 4 = 1 ∧
        (ZkLayout.embed n i y / ZkLayout.width n % 4 = 0 ∨
          (ZkLayout.stride n i = 2 ∧ ZkLayout.embed n i y / ZkLayout.width n % 4 = 2)) ∧
        ZkLayout.masked l n x ≠ ZkLayout.embed n i y

/-! ## Phase 2: conditional perfect simulation

`real g w coins` is the modeled transcript of a witness: the masked sumcheck stream and the view of
the batched opening. `idealSim g s coins` is the output of the simulator. It has no witness
argument. `Valid g w` says that the opening claim of the witness is the terminal claim of the
sumcheck for every mask draw. -/

structure Phase2Claims : Prop where
  /-- The mask of a sumcheck does not change the claims: fixing `k` coordinates and summing over the
  others gives the running claim of round `k`. -/
  mask_partial_sums : ∀ {F : Type} [ZK.Char2Field F] {n : Nat} (k : Nat) (hk : k ≤ n) (sum : F)
    (u : Fin n → ZK.Triple F) (r : Fin n → F),
    ZK.suffixSum k r (ZK.evalMask sum u) =
      ZK.evalMask (n := k) sum (fun i => u (i.castLE hk)) (fun i => r (i.castLE hk))

  /-- Over any two fields of characteristic two with a basis of three limbs: for fixed honest
  challenges with the good events `BatchGuard` and a nonzero multiplier, a bijection of the coins
  turns the real transcript of a valid witness into the simulated one. -/
  stream_opening_hvzk : ∀ {K E : Type} [ZK.Char2Field K] [ZK.Char2Field E] [ZK.Ext3 K E]
    {l i n : Nat} (g : ZK.Game K E l i n), g.opening.BatchGuard → ∀ s : ZK.ClaimSolver g, g.ρ ≠ 0 →
    ∀ w : ZK.Witness K E l i n, ZK.Valid g w →
      ∃ f : ZK.Bijection (ZK.Coins K E l i n) (ZK.Coins K E l i n),
        ∀ coins, ZK.real g w coins = ZK.idealSim g s (f.toFun coins)

  /-- Two valid witnesses have the same transcripts after a bijection of the coins. This needs no
  simulator and no `ClaimSolver`. -/
  witness_indistinguishable : ∀ {K E : Type} [ZK.Char2Field K] [ZK.Char2Field E] [ZK.Ext3 K E]
    {l i n : Nat} (g : ZK.Game K E l i n), g.opening.BatchGuard → g.ρ ≠ 0 →
    ∀ a b : ZK.Witness K E l i n, ZK.Valid g a → ZK.Valid g b →
      ∃ f : ZK.Bijection (ZK.Coins K E l i n) (ZK.Coins K E l i n),
        ∀ coins, ZK.real g a coins = ZK.real g b (f.toFun coins)

  /-- The same with a fixed public claim and quadratic rounds: the bijection maps the masks with
  zero correction to the tapes with that claim. -/
  fixed_claim_hvzk : ∀ {K E : Type} [ZK.Char2Field K] [ZK.Char2Field E] [ZK.Ext3 K E]
    {l i n : Nat} (g : ZK.Game K E l i n), g.opening.BatchGuard → ∀ s : ZK.ClaimSolver g, g.ρ ≠ 0 →
    ∀ (initial : E) (q : Fin n → Bool) (w : ZK.Witness K E l i n), ZK.shaped initial q w.hidden →
    (∀ m, ZK.shaped 0 q m →
      g.opening.claim (w.data m) = (ZK.maskedStream g.ρ g.challenges w.hidden m).2) →
      ∃ f : ZK.Bijection (ZK.ShapedCoins K l i (0 : E) q) (ZK.ShapedCoins K l i initial q),
        ∀ x, ZK.real g w x.val = ZK.idealSim g s (f.toFun x).val

  /-- Over the fields of the protocol, `K = GF(2^64)` and `E = GF(2^192)`: every event has the same
  count for the real and the simulated transcript over the list `coinSpace` of all coins. The two
  distributions are equal. -/
  hvzk_protocol_field : ∀ {l i n : Nat} (g : ZK.Game ProtocolField.K64 ProtocolField.E192 l i n),
    g.opening.BatchGuard → ∀ s : ZK.ClaimSolver g, g.ρ ≠ 0 →
    ∀ w : ZK.Witness ProtocolField.K64 ProtocolField.E192 l i n, ZK.Valid g w →
    ∀ event : ZK.Stream ProtocolField.E192 × ZK.Opening.View ProtocolField.K64 ProtocolField.E192
        (ZkLayout.committed_n l i) g.opening.qs → Bool,
      (ProtocolField.coinSpace l i n).points.countP (event ∘ ZK.real g w) =
        (ProtocolField.coinSpace l i n).points.countP (event ∘ ZK.idealSim g s)

/-! ## Phase 3: the field of the protocol, soundness and binding

`field.points` is a list of all elements of a field without repetition, and `countP` counts the
draws with a property. A `RootEvent` of degree `d` is a nonzero polynomial of degree at most `d`
that depends only on earlier draws, evaluated at a fresh draw. -/

section
open ProtocolField RingSwitch PairedOpening Piop

structure Phase3Claims : Prop where
  /-- Rabin's test for degree 64. If 64 squarings modulo `p` return `x`, and `p` and `x^(2^32) + x`
  have no common divisor, then `p` has no factorization into two factors of positive degree. Bit `i`
  of `Poly2.bits` is the coefficient of `x^i`. -/
  rabin : ∀ p : Poly2, Poly2.deg p = 64 → frobMod p 64 Poly2.X = Poly2.X →
    Poly2.polyGcd p (frobMod p 32 Poly2.X + Poly2.X) = 1 →
    1 ≤ Poly2.deg p ∧ ∀ a b, p = a * b → Poly2.deg a = 0 ∨ Poly2.deg b = 0

  /-- The modulus `x^64 + x^4 + x^3 + x + 1` of `field.rs` is irreducible over `GF(2)`. -/
  modulus_irreducible :
    P64.bits = 2^64 + 2^4 + 2^3 + 2 + 1 ∧ 1 ≤ Poly2.deg P64 ∧
      ∀ a b, P64 = a * b → Poly2.deg a = 0 ∨ Poly2.deg b = 0

  /-- `K64` is a field with `2^64` elements, one for each 64-bit word, and `y^3 + y + 1` has no root
  in it. -/
  field_K : Nonempty (ZK.Char2Field K64) ∧ K64.space.points.length = 2^64 ∧
    (∀ a b : K64, a.word = b.word → a = b) ∧ (∀ a : K64, a ≠ 0 → a * a⁻¹ = 1) ∧
    (∀ a : K64, frob 64 a = a) ∧ ∀ a : K64, a * a * a + a + 1 ≠ 0

  /-- `E192` is a field with `2^192` elements. It is `K64[y] / (y^3 + y + 1)` with the basis
  `1, y, y^2`. -/
  field_E : Nonempty (ZK.Char2Field E192) ∧ Nonempty (ZK.Ext3 K64 E192) ∧
    E192.space.points.length = 2^192 ∧ (∀ a : E192, a ≠ 0 → a * a⁻¹ = 1) ∧
    (∀ a : E192, frob 192 a = a) ∧ E192.y * E192.y * E192.y = E192.y + 1 ∧
    ∀ a : E192, a = ⟨a.c0, 0, 0⟩ + ⟨a.c1, 0, 0⟩ * E192.y + ⟨a.c2, 0, 0⟩ * (E192.y * E192.y)

  /-- On all words, `K64` has the reference product and the square of `field.rs`, and `E192` has its
  product by six carry-less products, its Frobenius map and its inverse. -/
  field_matches_rust :
    (∀ a b : K64, (a * b).word = GF64.mul a.word b.word) ∧
    (∀ a : K64, (sq a).word = GF64.reduce (GF64.spread a.word)) ∧
    (∀ a b : E192, ((a * b).c0.word, (a * b).c1.word, (a * b).c2.word) =
      extensionProduct a.c0.word a.c1.word a.c2.word b.c0.word b.c1.word b.c2.word) ∧
    (∀ a : E192, frob 64 a = ⟨a.c0, a.c2, a.c1 + a.c2⟩) ∧
    ∀ a : E192, let m := frob 64 a * frob 64 (frob 64 a)
      a⁻¹ = m * ⟨(a * m).c0⁻¹, 0, 0⟩

  /-- The generator `E::GEN` is the word 2. It returns after 64 squarings, and its 64 conjugates are
  distinct. -/
  generator_orbit : (E192.gen.c0.word = 2 ∧ E192.gen.c1 = 0 ∧ E192.gen.c2 = 0) ∧
    frob 64 E192.gen = E192.gen ∧ ((List.range 64).map fun k => frob k E192.gen).Nodup

  /-- Completeness of the ring switch: the weight `Φ(eq(r, ·))` against the packed witness gives the
  target of its 64 slices, and `ring_weight` computes this weight at Boolean points. -/
  ring_switch_complete : ∀ {m : Nat} (f g : Fin 8 → E192) (r : Fin m → E192),
    (∀ (cube : List (Fin m → Bool)) (w : (Fin m → Bool) → Fin 64 → Bool),
      lsum cube (fun u => phi f g (eqAt r u) * RingSwitch.pack E192.gen (w u)) =
        ringTarget E192.gen (slices r cube w) f g) ∧
    ∀ u : Fin m → Bool,
      phi f g (eqAt r u) = ringWeight r (fun n => bit (u n)) (ringCoefficients f g)

  /-- The Moore matrix argument: a nonzero difference `Δ` of slices survives in some Frobenius row
  `∑_i x^i Δ_i^(2^(8p+b))`. -/
  moore_row_survives : ∀ Δ : Fin 64 → E192, (∃ i, Δ i ≠ 0) →
    ∃ p b : Fin 8, row E192.gen Δ (8 * p.val + b.val) ≠ 0

  /-- Soundness of the ring switch: slices that differ from the true ones give the true target for
  at most `2 / 2^192` of the 16 challenges. -/
  ring_switch_sound : ∀ {s s' : Fin 64 → E192}, (∃ i, s i ≠ s' i) →
    (challenges E192.space).points.length = (2^192)^16 ∧
    (challenges E192.space).points.countP (fun fg => decide
      (ringTarget E192.gen s' fg.1 fg.2 = ringTarget E192.gen s fg.1 fg.2)) * 2^192 ≤
        2 * (challenges E192.space).points.length

  /-- The batch of a paired opening. Honest cross values always pass. If `A(p) ≠ vA` or
  `B(q) ≠ vB`, then at most `2 · 2^192 - 1` of the `2^384` draws of `gamma` and `eta` pass, for any
  cross values fixed before them. Two root events of degree one cover these draws. -/
  paired_batch :
    (∀ aP aQ bP bQ gamma eta : E192,
      pairedEval aP aQ bP bQ gamma eta = pairedTarget aP bQ aQ bP gamma eta) ∧
    ∀ {aP aQ bP bQ vA vB crossAB crossBA : E192}, aP ≠ vA ∨ bQ ≠ vB →
      (Space.prod E192.space E192.space).points.length = 2^192 * 2^192 ∧
      (Space.prod E192.space E192.space).points.countP
        (pairedBad aP aQ bP bQ vA vB crossAB crossBA) ≤ 2 * 2^192 - 1 ∧
      ∃ events : List (RootEvent (Space.prod E192.space E192.space) E192.space),
        events.map RootEvent.degree = [1, 1] ∧
        ∀ c, pairedBad aP aQ bP bQ vA vB crossAB crossBA c = true →
          events.any (fun e => e.bad c) = true

  /-- A false paired claim passes with probability at most `(single + 2^depth + 2) / 2^192`. That an
  accepted claim implies one of three events is a hypothesis. So are the counts of two of them, the
  line exception `prox` and the single opening `opening`. -/
  paired_opening_error : ∀ {R : Type} (rest : Space R) {aP aQ bP bQ vA vB crossAB crossBA : E192},
    aP ≠ vA ∨ bQ ≠ vB → ∀ (depth single : Nat) (accept prox opening : (E192 × E192) × R → Bool),
    (∀ ω, accept ω = true → prox ω = true ∨
      pairedBad aP aQ bP bQ vA vB crossAB crossBA ω.1 = true ∨ opening ω = true) →
    (coins E192.space rest).points.countP prox * 2^192 ≤
      2^depth * (coins E192.space rest).points.length →
    (coins E192.space rest).points.countP opening * 2^192 ≤
      single * (coins E192.space rest).points.length →
    (coins E192.space rest).points.countP accept * 2^192 ≤
      (single + (2^depth + 2)) * (coins E192.space rest).points.length

  /-- The union bound: some event of a list holds for at most the sum of the degrees over
  `2^192`. The events need not be independent. -/
  root_event_union : ∀ {Ω : Type} {space : Space Ω} (events : List (RootEvent space E192.space)),
    space.points.countP (fun x => events.any (fun e => e.bad x)) * 2^192 ≤
      (events.map RootEvent.degree).sum * space.points.length

  /-- The algebraic degrees of every supported shape: 33 depths, 11 batch logs, and 11 batch logs by
  11 index sizes. The tests of `soundcalc` compare the same 165 numbers. -/
  degree_grid :
    (List.range 33).map depth32_piop_degree =
      [1167, 1167, 1167, 1244, 1244, 1244, 1244, 1321, 1321, 1321, 1321, 1321, 1321, 1321, 1321,
       1398, 1398, 1398, 1398, 1398, 1398, 1398, 1398, 1398, 1398, 1398, 1398, 1398, 1398, 1398,
       1398, 1475, 1475] ∧
    (List.range 11).map (fun b => blueprint_piop_degree (b+6)) =
      [9786, 18250, 35094, 68710, 135860, 270084, 538452, 1075108, 2148340, 4294724, 8587412] ∧
    (List.range 11).map (fun b => (List.range 11).map (fun i => indexed_piop_degree (b+6) (i+16))) =
      [[11002, 11023, 11044, 11065, 11086, 11107, 11128, 11149, 11170, 11191, 11212],
       [20235, 20256, 20277, 20298, 20319, 20340, 20361, 20382, 20403, 20424, 20445],
       [38616, 38637, 38658, 38679, 38700, 38721, 38742, 38763, 38784, 38805, 38826],
       [75305, 75326, 75347, 75368, 75389, 75410, 75431, 75452, 75473, 75494, 75515],
       [148600, 148621, 148642, 148663, 148684, 148705, 148726, 148747, 148768, 148789, 148810],
       [295113, 295134, 295155, 295176, 295197, 295218, 295239, 295260, 295281, 295302, 295323],
       [588058, 588079, 588100, 588121, 588142, 588163, 588184, 588205, 588226, 588247, 588268],
       [1173899, 1173922, 1173945, 1173968, 1173991, 1174014, 1174037, 1174060, 1174083, 1174106,
        1174129],
       [2345436, 2345459, 2345482, 2345505, 2345528, 2345551, 2345574, 2345597, 2345620, 2345643,
        2345666],
       [4688429, 4688452, 4688475, 4688498, 4688521, 4688544, 4688567, 4688590, 4688613, 4688636,
        4688659],
       [9374334, 9374357, 9374380, 9374403, 9374426, 9374449, 9374472, 9374495, 9374518, 9374541,
        9374564]]

  /-- These degrees are below `2^-170` and `2^-150` of the field. -/
  degree_bounds :
    (∀ d ≤ 32, depth32_piop_degree d * 2^170 ≤ 2^192) ∧
    (∀ b, 6 ≤ b → b ≤ 16 → blueprint_piop_degree b * 2^150 ≤ 2^192) ∧
    ∀ b i, 6 ≤ b → b ≤ 16 → 16 ≤ i → i ≤ 26 → indexed_piop_degree b i * 2^150 ≤ 2^192

  /-- A false claim is accepted on L1 with probability at most `2^-129`, for the four pinned budgets
  in units of `2^-192`. `failure` counts the draws that accept it. The hypotheses are the reduction
  of `failure` to a wrapper error, root events over `E` and an opening error, and the bounds on the
  two external errors. -/
  l1_bound : ∀ {Ω : Type} {space : Space Ω}, ∀ p ∈ pinned,
    ∀ events : List (RootEvent space E192.space), 0 < space.points.length →
    (events.map RootEvent.degree).sum ≤ p.degree → ∀ failure wrapper opening : Nat,
    failure ≤ wrapper + space.points.countP (fun x => events.any (fun e => e.bad x)) + opening →
    wrapper * 2^192 ≤ p.wrapper * space.points.length →
    opening * 2^192 ≤ p.opening * space.points.length →
    failure * 2^129 ≤ space.points.length

  /-- The hash graph of SPHINCS. For an accepted signature the digits are unique and sum to 375 in
  every layer, and the top root is that of the key. Another opening of a layer with the same root is
  equal, or the extractor returns a collision of a chain step, the leaf or a tree node at the
  address of that layer. The chains of the fixed circuit, `fixedEnds`, have the same ends. -/
  sphincs_binding : ∀ {Node : Type} [DecidableEq Node] (H : Sphincs.Hash Node)
    (pk : Sphincs.Key Node) (msg : Sphincs.Message) (sig : Sphincs.Signature Node)
    (d : Sphincs.Layer → Sphincs.Code), Sphincs.Accepted H pk msg sig d →
    (∀ j, Sphincs.ValidCode (d j)) ∧ (∀ e, Sphincs.Accepted H pk msg sig e → e = d) ∧
    Sphincs.rootAt H pk msg sig d 2 = pk.root ∧
    ∀ j (nodes : Sphincs.Chain → Node) (path : Fin (Sphincs.height j) → Node),
      let a := Sphincs.address pk.seed (H.message sig.randomness pk msg) j
      Sphincs.fixedEnds H a (d j) nodes = Sphincs.ends H a (d j) nodes ∧
      (Sphincs.layerRoot H a (d j) nodes path = Sphincs.rootAt H pk msg sig d j →
        Extracted (Sphincs.LayerCollision.Valid H a)
          (Sphincs.ends H a (d j) nodes = Sphincs.ends H a (d j) (sig.chains j) ∧
            path = sig.path j ∧ nodes = sig.chains j)
          (Sphincs.extractLayerCollision H a (d j) nodes (sig.chains j) path (sig.path j)))

end

end GkrKeccak.Spec
