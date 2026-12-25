import Refine.Lim
import Refine.AirW2
import Refine.AirF

/-!
# Registers representing elements of `F` (Phase B7c, Leg C)

`Rep B a x`: the limbs of the word `a` are below `B` and `a` is `x` in `F`.
Each word operation of the verifier carries `Rep` with an explicit bound,
so a frame's word value (`Refine.AirW`) reads as its field value.
-/

namespace Refine

open StageB.Bounds Refine.AirW

/-- `a` has limbs below `B` and is `x`. -/
def Rep (B a : ℕ) (x : F) : Prop := Lim B a ∧ toF a = x


theorem Rep.mono {B C a : ℕ} {x : F} (h : Rep B a x) (hBC : B ≤ C) : Rep C a x := ⟨h.1.mono hBC, h.2⟩

theorem Rep.wide {B a : ℕ} {x : F} (h : Rep B a x) (hB : B ≤ 0x100000000000000000000) : Wide a := h.1.wide hB

theorem Rep.congr {B a : ℕ} {x y : F} (h : Rep B a x) (e : x = y) : Rep B a y := e ▸ h

theorem rep_wadd {A B a b : ℕ} {x y : F} (ha : Rep A a x) (hb : Rep B b y)
    (h : A + B ≤ 0x100000000000000000000) : Rep (A + B) (Tarn.wadd a b) (x + y) := by
  obtain ⟨l, t⟩ := lim_wadd ha.1 hb.1 h
  exact ⟨l, by rw [t, ha.2, hb.2]⟩

theorem rep_wmul {k A a : ℕ} {x : F} (ha : Rep A a x) (hk0 : 0 < k) (hk : k * A ≤ 0x100000000000000000000) :
    Rep (k * A) (Tarn.wmul k a) ((k : F) * x) := by
  obtain ⟨l, t⟩ := lim_wmul ha.1 hk0 hk
  exact ⟨l, by rw [t, ha.2]⟩

theorem rep_times {A B a b : ℕ} {x y : F} (ha : Rep A a x) (hb : Rep B b y)
    (hA : A ≤ 0x100000000000000000000) (hB : B ≤ 0x100000000000000000000) :
    Rep 0xffffffff00000001 (StageB.times a b) (x * y) := by
  obtain ⟨l, t⟩ := lim_times (ha.wide hA) (hb.wide hB)
  exact ⟨l, by rw [t, ha.2, hb.2]⟩

theorem rep_mul {A B a b : ℕ} {x y : F} (ha : Rep A a x) (hb : Rep B b y)
    (hA : A ≤ 0x100000000000000000000) (hB : B ≤ 0x100000000000000000000) :
    Rep 0xffffffff00000001 (StageB.Air.mul a b) (x * y) := rep_times ha hb hA hB

theorem rep_times1 {A a k : ℕ} {x : F} (ha : Rep A a x) (hA : A ≤ 0x100000000000000000000)
    (hk : k < 0x100000000000000000000) : Rep 0xffffffff00000001 (StageB.times1 a k) (x * k) := by
  obtain ⟨l, t⟩ := lim_times1 (ha.wide hA) hk
  exact ⟨l, by rw [t, ha.2]⟩

theorem rep_sum2 {A B C D a b c d : ℕ} {x y z w : F} (ha : Rep A a x) (hb : Rep B b y) (hc : Rep C c z)
    (hd : Rep D d w) (hA : A ≤ 0x100000000000000000000) (hB : B ≤ 0x100000000000000000000)
    (hC : C ≤ 0x100000000000000000000) (hD : D ≤ 0x100000000000000000000) :
    Rep 0xffffffff00000001 (StageB.sum2 a b c d) (x * y + z * w) := by
  have wa := ha.wide hA; have wb := hb.wide hB; have wc := hc.wide hC; have wd := hd.wide hD
  refine ⟨?_, by rw [toF_sum2 wa wb wc wd, ha.2, hb.2, hc.2, hd.2]⟩
  rw [sum2_exact wa wb wc wd]; exact lim_pack _ _ _

theorem rep_dot2 {A B C D a b c d : ℕ} {x y z w : F} (ha : Rep A a x) (hb : Rep B b y) (hc : Rep C c z)
    (hd : Rep D d w) (hA : A ≤ 0x100000000000000000000) (hB : B ≤ 0x100000000000000000000)
    (hC : C ≤ 0x100000000000000000000) (hD : D ≤ 0x100000000000000000000) :
    Rep 0xffffffff00000001 (StageB.Air.dot2 a b c d) (x * y + z * w) := rep_sum2 ha hb hc hd hA hB hC hD


theorem rep_sub {A B a b : ℕ} {x y : F} (ha : Rep A a x) (hb : Rep B b y)
    (hA : A ≤ 0xff0000000000000000ff) (hB : B ≤ 0xffffffff0000000101) :
    Rep (A + 0xffffffff0000000100) (StageB.sub a b) (x - y) := by
  obtain ⟨a0, a1, a2⟩ := ha.1
  obtain ⟨b0, b1, b2⟩ := hb.1
  obtain ⟨e, t⟩ := toF_sub (a := a) (b := b) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨?_, by rw [t, ha.2, hb.2]⟩
  rw [e]; exact lim_reg (by omega) (by omega) (by omega) (by omega)


theorem rep_wsub {A B a b : ℕ} {x y : F} (ha : Rep A a x) (hb : Rep B b y)
    (hA : A ≤ 0xc0000000000000000000) (hB : B ≤ 0x3fffffffc00000004001) :
    Rep (A + 0x3fffffffc00000004000) (StageB.wsub a b) (x - y) := by
  obtain ⟨a0, a1, a2⟩ := ha.1
  obtain ⟨b0, b1, b2⟩ := hb.1
  obtain ⟨e, t⟩ := toF_wsub (a := a) (b := b) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨?_, by rw [t, ha.2, hb.2]⟩
  rw [e]; exact lim_reg (by omega) (by omega) (by omega) (by omega)

theorem rep_one : Rep 2 StageB.one 1 := by
  refine ⟨?_, toF_one⟩
  rw [one_reg]; exact lim_reg (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rep_zero : Rep 1 0 0 := by
  refine ⟨⟨by simp [l0, Tarn.wshr], by simp [l1, Tarn.wshr, Tarn.wand], by simp [l2, Tarn.wand]⟩, ?_⟩
  simp [toF, lift3, l0, l1, l2, Tarn.wshr, Tarn.wand]

theorem rep_ofBase {k : ℕ} (hk : k < 0x10000000000000000) : Rep 0x10000000000000000 (StageB.ofBase k) k := by
  have e : StageB.ofBase k = reg k 0 0 := by
    unfold StageB.ofBase; rw [wshl_eq _ _ (by decide)]; unfold reg; omega
  refine ⟨?_, toF_ofBase (by omega)⟩
  rw [e]; exact lim_reg hk (by norm_num) (by norm_num) (by norm_num)

theorem rep_square {A a : ℕ} {x : F} (ha : Rep A a x) (hA : A ≤ 0x100000000000000000000) :
    Rep 0xffffffff00000001 (StageB.square a) (x ^ 2) := by
  have wa := ha.wide hA
  refine ⟨?_, by rw [toF_square wa, ha.2]⟩
  rw [square_exact wa]; exact lim_pack _ _ _

theorem rep_sbox {A a : ℕ} {x : F} (ha : Rep A a x) (hA : A ≤ 0x100000000000000000000) :
    Rep 0xffffffff00000001 (StageB.Air.sbox a) (x ^ 7) := by
  unfold StageB.Air.sbox
  have h1 := rep_square ha hA
  have h2 := rep_times h1 ha (by norm_num) hA
  have h3 := rep_square h2 (by norm_num)
  exact (rep_times h3 ha (by norm_num) hA).congr (by ring)

set_option maxRecDepth 100000 in
theorem keys_all : StageB.Air.keys16.toList.all (fun k => decide (k < 0x10000000000000000)) = true := by decide

set_option maxRecDepth 100000 in
theorem keyW_lt (i : ℕ) : keyW i < 0x10000000000000000 := by
  unfold keyW
  have hs : StageB.Air.keys16.size = 178 := by decide
  have hi : i % 178 < StageB.Air.keys16.size := hs ▸ Nat.mod_lt _ (by decide)
  have h := List.all_eq_true.1 keys_all _ (Array.getElem_mem_toList hi)
  rw [getElem!_pos StageB.Air.keys16 (i % 178) hi]
  simpa using h

theorem rep_key (i : ℕ) : Rep 0x10000000000000000 (StageB.ofBase (keyW i)) (AirF.key i) :=
  (rep_ofBase (keyW_lt i)).congr rfl

/-! ### Horner folds -/

/-- The bound of a Horner accumulator over entries below `E`. -/
theorem rep_hW {A E g a : ℕ} {G α : F} {L : List ℕ} {M : List F} (hg : Rep A g G) (ha : Rep 0xffffffff00000001 a α)
    (hL : List.Forall₂ (Rep E) L M) (hA : A ≤ 0xffffffff00000001 + E) (hE : 0xffffffff00000001 + E ≤ 0x100000000000000000000) :
    Rep (0xffffffff00000001 + E) (hW g a L) (M.foldl (fun t e => t * α + e) G) := by
  induction hL generalizing g G A with
  | nil => simpa [hW_nil] using hg.mono hA
  | cons h _ ih =>
    rw [hW_cons, List.foldl_cons]
    exact ih (rep_wadd (rep_times hg ha (by omega) (by norm_num)) h hE) le_rfl

theorem forall2_range {E : ℕ} {f : ℕ → ℕ} {g : ℕ → F} (n : ℕ) (h : ∀ i, i < n → Rep E (f i) (g i)) :
    List.Forall₂ (Rep E) ((List.range n).map f) ((List.range n).map g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_append]
    exact List.rel_append (ih fun i hi => h i (by omega)) (List.Forall₂.cons (h n (by omega)) .nil)

theorem hornerW_eq_hW (g a : ℕ) (T X : ℕ → ℕ) : ∀ n,
    hornerW g a T X n = hW g a ((List.range n).map fun l => StageB.sub (T l) (X l))
  | 0 => by simp [hornerW, hW_nil]
  | n + 1 => by rw [hornerW, hW_range_succ, hornerW_eq_hW g a T X n]

end Refine
