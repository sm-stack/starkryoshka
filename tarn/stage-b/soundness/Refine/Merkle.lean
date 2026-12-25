import Refine.Exec
import Queries

/-!
# Merkle paths, raw (Phase B7b, Mathlib-free)

`upS` is a Merkle path for an arbitrary `Chain.hash`: from index, node and
header, each level decrements the header, hashes the node with a sibling
in the order the index bit gives, and halves the index. `climb` is `upS`
over call-data siblings, and `logTwo` is the position of the top bit.
-/

namespace Refine.Raw

open Tarn Tarn.Surface Refine.Exec

/-- One level: the node and sibling hashed under `hdr`, ordered by the low
bit of the index, as the source writes it. -/
def hstep (cd : Call) (index node hdr sib : Nat) : Nat :=
  keccakOf cd [(hdr, 10, 22), (wxor node (wmul (wxor node sib) (wand index 1)), 0, 32), (32, 28, 4),
    (wxor sib (wmul (wxor node sib) (wand index 1)), 0, 32)]

/-- The plain keccak of a level. -/
def mh (cd : Call) (hdr left right : Nat) : Nat :=
  keccakOf cd [(hdr, 10, 22), (left, 0, 32), (32, 28, 4), (right, 0, 32)]

theorem wand1 (x : Nat) : wand x 1 = x % 2 := Nat.and_one_is_mod x

theorem xor_lt {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) : wxor a b < 2 ^ 256 :=
  Nat.xor_lt_two_pow ha hb

theorem hstep_even {cd : Call} {index node hdr sib : Nat} (h : index % 2 = 0) :
    hstep cd index node hdr sib = mh cd hdr node sib := by
  unfold hstep mh
  rw [wand1, h, show wmul (wxor node sib) 0 = 0 by unfold wmul; rw [Nat.mul_zero]]
  show keccakOf cd [(hdr, 10, 22), (node ^^^ 0, 0, 32), (32, 28, 4), (sib ^^^ 0, 0, 32)] = _
  rw [Nat.xor_zero, Nat.xor_zero]

theorem hstep_odd {cd : Call} {index node hdr sib : Nat} (h : index % 2 = 1)
    (hn : node < 2 ^ 256) (hs : sib < 2 ^ 256) :
    hstep cd index node hdr sib = mh cd hdr sib node := by
  unfold hstep mh
  rw [wand1, h, show wmul (wxor node sib) 1 = wxor node sib by
    unfold wmul; rw [Nat.mul_one]; exact Nat.mod_eq_of_lt (xor_lt hn hs)]
  show keccakOf cd [(hdr, 10, 22), (node ^^^ (node ^^^ sib), 0, 32), (32, 28, 4),
    (sib ^^^ (node ^^^ sib), 0, 32)] = _
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_comm node sib, ← Nat.xor_assoc, Nat.xor_self,
    Nat.zero_xor]

/-- A left and a right child give the same parent from either side. -/
theorem hstep_pair {cd : Call} {i n m hdr : Nat} (h : i % 2 = 0) (hn : n < 2 ^ 256) (hm : m < 2 ^ 256) :
    hstep cd i n hdr m = hstep cd (i + 1) m hdr n := by
  rw [hstep_even h, hstep_odd (by omega) hm hn]

theorem hstep_lt (cd : Call) (index node hdr sib : Nat) : hstep cd index node hdr sib < 2 ^ 256 :=
  keccakOf_lt _ _

/-- A path: the state after `L` levels, with sibling `sib l` at level `l`. -/
def upS (cd : Call) (index node hdr : Nat) (sib : Nat → Nat) : Nat → Nat × Nat × Nat
  | 0 => (index, node, hdr)
  | L + 1 =>
    let st := upS cd index node hdr sib L
    (wshr 1 st.1, hstep cd st.1 st.2.1 (wsub st.2.2 4294967296) (sib L), wsub st.2.2 4294967296)

/-- Headers after `L` levels. -/
def hdrs (h : Nat) : Nat → Nat
  | 0 => h
  | L + 1 => wsub (hdrs h L) 4294967296

theorem upS_hdr (cd : Call) (index node hdr : Nat) (sib : Nat → Nat) :
    ∀ L, (upS cd index node hdr sib L).2.2 = hdrs hdr L
  | 0 => rfl
  | L + 1 => by simp only [upS, hdrs]; rw [upS_hdr cd index node hdr sib L]

theorem wshr1 (x : Nat) : wshr 1 x = x / 2 := by unfold wshr; rw [if_t (by decide), Nat.pow_one]

theorem upS_idx (cd : Call) (index node hdr : Nat) (sib : Nat → Nat) :
    ∀ L, (upS cd index node hdr sib L).1 = index / 2 ^ L
  | 0 => by simp [upS]
  | L + 1 => by
    simp only [upS]; rw [wshr1, upS_idx cd index node hdr sib L, Nat.div_div_eq_div_mul, Nat.pow_succ]

theorem upS_node_lt (cd : Call) (index node hdr : Nat) (sib : Nat → Nat) (hn : node < 2 ^ 256) :
    ∀ L, (upS cd index node hdr sib L).2.1 < 2 ^ 256
  | 0 => hn
  | _ + 1 => hstep_lt _ _ _ _ _

theorem upS_congr (cd : Call) (index node hdr : Nat) {sib sib' : Nat → Nat} :
    ∀ L, (∀ l, l < L → sib l = sib' l) → upS cd index node hdr sib L = upS cd index node hdr sib' L
  | 0, _ => rfl
  | L + 1, h => by
    simp only [upS]; rw [upS_congr cd index node hdr L (fun l hl => h l (by omega)), h L (by omega)]

/-- One more level of a path. -/
theorem upS_succ (cd : Call) (index node hdr : Nat) (sib : Nat → Nat) (L : Nat) :
    upS cd index node hdr sib (L + 1) =
      ((upS cd index node hdr sib L).1 / 2,
        hstep cd (upS cd index node hdr sib L).1 (upS cd index node hdr sib L).2.1
          (wsub (upS cd index node hdr sib L).2.2 4294967296) (sib L),
        wsub (upS cd index node hdr sib L).2.2 4294967296) := by
  simp only [upS]; rw [wshr1]

theorem wshl_wlt (k a b : Nat) (hk : k < 8) : wshl k (wlt a b) = if a < b then 2 ^ k else 0 := by
  unfold wshl wlt; rw [if_t (by omega)]
  split
  · rw [Nat.one_mul]; exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  · rw [Nat.zero_mul]

theorem wshr_eq' {k x : Nat} (hk : k < 256) : wshr k x = x / 2 ^ k := by unfold wshr; rw [if_t hk]

/-- The bit position of `logTwo`. -/
theorem logTwo_spec {x r : Nat} {cd : Call} (hx1 : 1 ≤ x) (hx : x < 2 ^ 32)
    (e : StdDo.run (monadLift (StageB.logTwo x) : StdDo.Action Nat) cd = .ok r) :
    2 ^ r ≤ x ∧ x < 2 ^ (r + 1) ∧ r < 32 := by
  have e' : StageB.logTwo x cd = .ok r := e
  unfold StageB.logTwo at e'
  have e'' := run_pure_ok e'
  subst e''
  have hA : ∀ y, wlt 1 y = if 1 < y then 1 else 0 := fun y => rfl
  rw [wshl_wlt 4 _ _ (by decide)]
  by_cases a : 65535 < x
  · rw [if_t a, wshr_eq' (by decide), wshl_wlt 3 _ _ (by decide)]
    by_cases b : 255 < x / 2 ^ 16
    · rw [if_t b, wshr_eq' (by decide), wshl_wlt 2 _ _ (by decide)]
      by_cases c : 15 < x / 2 ^ 16 / 2 ^ 8
      · rw [if_t c, wshr_eq' (by decide), wshl_wlt 1 _ _ (by decide)]
        by_cases d : 3 < x / 2 ^ 16 / 2 ^ 8 / 2 ^ 4
        · rw [if_t d, wshr_eq' (by decide), hA]
          by_cases f : 1 < x / 2 ^ 16 / 2 ^ 8 / 2 ^ 4 / 2 ^ 2 <;> simp only [f, ite_true, ite_false] <;>
            simp only [wadd, Nat.reducePow, Nat.reduceAdd, Nat.reduceMod] at * <;> omega
        · rw [if_f d, wshr_eq' (by decide), hA]
          by_cases f : 1 < x / 2 ^ 16 / 2 ^ 8 / 2 ^ 4 / 2 ^ 0 <;> simp only [f, ite_true, ite_false] <;>
            simp only [wadd, Nat.reducePow, Nat.reduceAdd, Nat.reduceMod] at * <;> omega
      · rw [if_f c, wshr_eq' (by decide), wshl_wlt 1 _ _ (by decide)]
        by_cases d : 3 < x / 2 ^ 16 / 2 ^ 8 / 2 ^ 0
        · rw [if_t d, wshr_eq' (by decide), hA]
          by_cases f : 1 < x / 2 ^ 16 / 2 ^ 8 / 2 ^ 0 / 2 ^ 2 <;> simp only [f, ite_true, ite_false] <;>
            simp only [wadd, Nat.reducePow, Nat.reduceAdd, Nat.reduceMod] at * <;> omega
        · rw [if_f d, wshr_eq' (by decide), hA]
          by_cases f : 1 < x / 2 ^ 16 / 2 ^ 8 / 2 ^ 0 / 2 ^ 0 <;> simp only [f, ite_true, ite_false] <;>
            simp only [wadd, Nat.reducePow, Nat.reduceAdd, Nat.reduceMod] at * <;> omega
    · rw [if_f b, wshr_eq' (by decide), wshl_wlt 2 _ _ (by decide)]
      by_cases c : 15 < x / 2 ^ 16 / 2 ^ 0
      · rw [if_t c, wshr_eq' (by decide), wshl_wlt 1 _ _ (by decide)]
        by_cases d : 3 < x / 2 ^ 16 / 2 ^ 0 / 2 ^ 4
        · rw [if_t d, wshr_eq' (by decide), hA]
          by_cases f : 1 < x / 2 ^ 16 / 2 ^ 0 / 2 ^ 4 / 2 ^ 2 <;> simp only [f, ite_true, ite_false] <;>
            simp only [wadd, Nat.reducePow, Nat.reduceAdd, Nat.reduceMod] at * <;> omega
        · rw [if_f d, wshr_eq' (by decide), hA]
          by_cases f : 1 < x / 2 ^ 16 / 2 ^ 0 / 2 ^ 4 / 2 ^ 0 <;> simp only [f, ite_true, ite_false] <;>
            simp only [wadd, Nat.reducePow, Nat.reduceAdd, Nat.reduceMod] at * <;> omega
      · rw [if_f c, wshr_eq' (by decide), wshl_wlt 1 _ _ (by decide)]
        by_cases d : 3 < x / 2 ^ 16 / 2 ^ 0 / 2 ^ 0
        · rw [if_t d, wshr_eq' (by decide), hA]
          by_cases f : 1 < x / 2 ^ 16 / 2 ^ 0 / 2 ^ 0 / 2 ^ 2 <;> simp only [f, ite_true, ite_false] <;>
            simp only [wadd, Nat.reducePow, Nat.reduceAdd, Nat.reduceMod] at * <;> omega
        · rw [if_f d, wshr_eq' (by decide), hA]
          by_cases f : 1 < x / 2 ^ 16 / 2 ^ 0 / 2 ^ 0 / 2 ^ 0 <;> simp only [f, ite_true, ite_false] <;>
            simp only [wadd, Nat.reducePow, Nat.reduceAdd, Nat.reduceMod] at * <;> omega
  · rw [if_f a, wshr_eq' (by decide), wshl_wlt 3 _ _ (by decide)]
    by_cases b : 255 < x / 2 ^ 0
    · rw [if_t b, wshr_eq' (by decide), wshl_wlt 2 _ _ (by decide)]
      by_cases c : 15 < x / 2 ^ 0 / 2 ^ 8
      · rw [if_t c, wshr_eq' (by decide), wshl_wlt 1 _ _ (by decide)]
        by_cases d : 3 < x / 2 ^ 0 / 2 ^ 8 / 2 ^ 4
        · rw [if_t d, wshr_eq' (by decide), hA]
          by_cases f : 1 < x / 2 ^ 0 / 2 ^ 8 / 2 ^ 4 / 2 ^ 2 <;> simp only [f, ite_true, ite_false] <;>
            simp only [wadd, Nat.reducePow, Nat.reduceAdd, Nat.reduceMod] at * <;> omega
        · rw [if_f d, wshr_eq' (by decide), hA]
          by_cases f : 1 < x / 2 ^ 0 / 2 ^ 8 / 2 ^ 4 / 2 ^ 0 <;> simp only [f, ite_true, ite_false] <;>
            simp only [wadd, Nat.reducePow, Nat.reduceAdd, Nat.reduceMod] at * <;> omega
      · rw [if_f c, wshr_eq' (by decide), wshl_wlt 1 _ _ (by decide)]
        by_cases d : 3 < x / 2 ^ 0 / 2 ^ 8 / 2 ^ 0
        · rw [if_t d, wshr_eq' (by decide), hA]
          by_cases f : 1 < x / 2 ^ 0 / 2 ^ 8 / 2 ^ 0 / 2 ^ 2 <;> simp only [f, ite_true, ite_false] <;>
            simp only [wadd, Nat.reducePow, Nat.reduceAdd, Nat.reduceMod] at * <;> omega
        · rw [if_f d, wshr_eq' (by decide), hA]
          by_cases f : 1 < x / 2 ^ 0 / 2 ^ 8 / 2 ^ 0 / 2 ^ 0 <;> simp only [f, ite_true, ite_false] <;>
            simp only [wadd, Nat.reducePow, Nat.reduceAdd, Nat.reduceMod] at * <;> omega
    · rw [if_f b, wshr_eq' (by decide), wshl_wlt 2 _ _ (by decide)]
      by_cases c : 15 < x / 2 ^ 0 / 2 ^ 0
      · rw [if_t c, wshr_eq' (by decide), wshl_wlt 1 _ _ (by decide)]
        by_cases d : 3 < x / 2 ^ 0 / 2 ^ 0 / 2 ^ 4
        · rw [if_t d, wshr_eq' (by decide), hA]
          by_cases f : 1 < x / 2 ^ 0 / 2 ^ 0 / 2 ^ 4 / 2 ^ 2 <;> simp only [f, ite_true, ite_false] <;>
            simp only [wadd, Nat.reducePow, Nat.reduceAdd, Nat.reduceMod] at * <;> omega
        · rw [if_f d, wshr_eq' (by decide), hA]
          by_cases f : 1 < x / 2 ^ 0 / 2 ^ 0 / 2 ^ 4 / 2 ^ 0 <;> simp only [f, ite_true, ite_false] <;>
            simp only [wadd, Nat.reducePow, Nat.reduceAdd, Nat.reduceMod] at * <;> omega
      · rw [if_f c, wshr_eq' (by decide), wshl_wlt 1 _ _ (by decide)]
        by_cases d : 3 < x / 2 ^ 0 / 2 ^ 0 / 2 ^ 0
        · rw [if_t d, wshr_eq' (by decide), hA]
          by_cases f : 1 < x / 2 ^ 0 / 2 ^ 0 / 2 ^ 0 / 2 ^ 2 <;> simp only [f, ite_true, ite_false] <;>
            simp only [wadd, Nat.reducePow, Nat.reduceAdd, Nat.reduceMod] at * <;> omega
        · rw [if_f d, wshr_eq' (by decide), hA]
          by_cases f : 1 < x / 2 ^ 0 / 2 ^ 0 / 2 ^ 0 / 2 ^ 0 <;> simp only [f, ite_true, ite_false] <;>
            simp only [wadd, Nat.reducePow, Nat.reduceAdd, Nat.reduceMod] at * <;> omega

/-- **`climb`** is a path over call-data siblings `step` bytes apart. -/
theorem climb_spec {index0 node0 pos0 step header0 levels r : Nat} {cd : Call}
    (hpos : pos0 + step * 32 < 2 ^ 200)
    (e : StdDo.run (monadLift (StageB.climb index0 node0 pos0 step header0 levels) : StdDo.Action Nat) cd = .ok r) :
    r = (upS cd index0 node0 header0 (fun l => cd (pos0 + step * l)) (wand levels 31)).2.1 := by
  have e' : StageB.climb index0 node0 pos0 step header0 levels cd = .ok r := e
  unfold StageB.climb at e'
  rw [withCall_run] at e'
  obtain ⟨x, hx, e1⟩ := run_bind_ok e'
  have ef := run_pure_ok e1
  subst ef
  have hL : wand levels 31 ≤ 31 := Nat.and_le_right
  generalize wand levels 31 = L at hx hL ⊢
  have I := forIn_inv0 (fun i st =>
      st = ((upS cd index0 node0 header0 (fun l => cd (pos0 + step * l)) i).1,
        (upS cd index0 node0 header0 (fun l => cd (pos0 + step * l)) i).2.1, pos0 + step * i,
        (upS cd index0 node0 header0 (fun l => cd (pos0 + step * l)) i).2.2)) (by simp [upS]) ?_ hx
  · rw [I]
  intro i st r hi hs hr
  subst hs
  obtain ⟨d, hd, hr⟩ := run_bind_ok hr
  have hd := run_keccak_ok hd
  have hr := run_pure_ok hr
  subst hr hd
  refine ⟨_, rfl, ?_⟩
  have hp : wadd (pos0 + step * i) step = pos0 + step * (i + 1) := by
    have : step * i + step ≤ step * 32 := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    rw [wadd_small (by omega), Nat.mul_succ, Nat.add_assoc]
  simp only [upS]
  rw [hp]
  rfl

/-- The positions a climb reads, as the source advances them. -/
def cpos (pos0 step : Nat) : Nat → Nat
  | 0 => pos0
  | l + 1 => wadd (cpos pos0 step l) step

/-- **`climb`**, with no bound on the positions: a path over the siblings
at `cpos`. -/
theorem climb_any {index0 node0 pos0 step header0 levels r : Nat} {cd : Call}
    (e : StdDo.run (monadLift (StageB.climb index0 node0 pos0 step header0 levels) : StdDo.Action Nat) cd = .ok r) :
    r = (upS cd index0 node0 header0 (fun l => cd (cpos pos0 step l)) (wand levels 31)).2.1 := by
  have e' : StageB.climb index0 node0 pos0 step header0 levels cd = .ok r := e
  unfold StageB.climb at e'
  rw [withCall_run] at e'
  obtain ⟨x, hx, e1⟩ := run_bind_ok e'
  have ef := run_pure_ok e1
  subst ef
  generalize wand levels 31 = L at hx ⊢
  have I := forIn_inv0 (fun i st =>
      st = ((upS cd index0 node0 header0 (fun l => cd (cpos pos0 step l)) i).1,
        (upS cd index0 node0 header0 (fun l => cd (cpos pos0 step l)) i).2.1, cpos pos0 step i,
        (upS cd index0 node0 header0 (fun l => cd (cpos pos0 step l)) i).2.2)) (by simp [upS, cpos]) ?_ hx
  · rw [I]
  intro i st r hi hs hr
  subst hs
  obtain ⟨d, hd, hr⟩ := run_bind_ok hr
  have hd := run_keccak_ok hd
  have hr := run_pure_ok hr
  subst hr hd
  refine ⟨_, rfl, ?_⟩
  simp only [upS, cpos]
  rfl

/-! ### Bits of sorted indices -/

theorem xor_split {a b d e k : Nat} (hd : d < 2 ^ k) (he : e < 2 ^ k) :
    (a * 2 ^ k + d) ^^^ (b * 2 ^ k + e) = (a ^^^ b) * 2 ^ k + (d ^^^ e) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.mul_comm a, Nat.mul_comm b, Nat.mul_comm (a ^^^ b), Nat.testBit_xor,
    Nat.testBit_two_pow_mul_add _ hd, Nat.testBit_two_pow_mul_add _ he,
    Nat.testBit_two_pow_mul_add _ (Nat.xor_lt_two_pow hd he)]
  by_cases h : i < k <;> simp [h, Nat.testBit_xor]

theorem xor_div {a b k : Nat} : (a ^^^ b) / 2 ^ k = a / 2 ^ k ^^^ b / 2 ^ k := by
  have ha := Nat.div_add_mod a (2 ^ k); have hb := Nat.div_add_mod b (2 ^ k)
  have hp : 0 < 2 ^ k := Nat.two_pow_pos k
  have e := xor_split (a := a / 2 ^ k) (b := b / 2 ^ k) (Nat.mod_lt a hp) (Nat.mod_lt b hp)
  rw [Nat.mul_comm (a / 2 ^ k), Nat.mul_comm (b / 2 ^ k), ha, hb] at e
  rw [e, Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt (Nat.xor_lt_two_pow (Nat.mod_lt a hp)
    (Nat.mod_lt b hp)), Nat.add_zero]

/-- Shifted indices stay apart while the gap is at least `2^L`. -/
theorem shift_lt {a b L : Nat} (hab : a < b) (h : 2 ^ L ≤ a ^^^ b) : a / 2 ^ L < b / 2 ^ L := by
  have hle : a / 2 ^ L ≤ b / 2 ^ L := Nat.div_le_div_right (Nat.le_of_lt hab)
  rcases Nat.lt_or_eq_of_le hle with l | e
  · exact l
  · exfalso
    have : (a ^^^ b) / 2 ^ L = 0 := by rw [xor_div, e, Nat.xor_self]
    have := (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos L)).1 this
    omega

theorem eq_of_xor_zero {a b : Nat} (h : a ^^^ b = 0) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have := congrArg (fun x => Nat.testBit x i) h
  simp only [Nat.testBit_xor, Nat.zero_testBit] at this
  revert this; cases a.testBit i <;> cases b.testBit i <;> decide

theorem xor_one {a b : Nat} (hab : a < b) (h : a ^^^ b = 1) : a % 2 = 0 ∧ b = a + 1 := by
  have e0 : (a ^^^ b) / 2 = a / 2 ^^^ b / 2 := by
    have := xor_div (a := a) (b := b) (k := 1); rwa [Nat.pow_one] at this
  rw [h] at e0
  have hq : a / 2 = b / 2 := eq_of_xor_zero e0.symm
  have e1 : (a ^^^ b) % 2 = (a % 2) ^^^ (b % 2) := by
    have := Nat.xor_mod_two_pow (a := a) (b := b) (n := 1); rwa [Nat.pow_one] at this
  rw [h] at e1
  have ha2 : a % 2 < 2 := Nat.mod_lt _ (by decide)
  have hb2 : b % 2 < 2 := Nat.mod_lt _ (by decide)
  have : a % 2 ≠ b % 2 := fun e => by rw [e, Nat.xor_self] at e1; exact absurd e1 (by decide)
  omega

theorem half_lt {a b : Nat} (hab : a < b) (h : a ^^^ b ≠ 1) : a / 2 < b / 2 := by
  have hle : a / 2 ≤ b / 2 := Nat.div_le_div_right (Nat.le_of_lt hab)
  rcases Nat.lt_or_eq_of_le hle with l | e
  · exact l
  · exfalso; apply h
    have hb : b = a + 1 := by omega
    have ha : a % 2 = 0 := by omega
    subst hb
    have e1 := xor_split (a := a / 2) (b := a / 2) (d := 0) (e := 1) (k := 1) (by decide) (by decide)
    rw [Nat.xor_self, Nat.zero_mul, Nat.zero_add, Nat.pow_one,
      show a / 2 * 2 + 0 = a by omega, show a / 2 * 2 + 1 = a + 1 by omega] at e1
    rw [e1]; rfl

theorem pair_xor {a : Nat} (ha : a % 2 = 0) : a ^^^ (a + 1) = 1 := by
  have e1 := xor_split (a := a / 2) (b := a / 2) (d := 0) (e := 1) (k := 1) (by decide) (by decide)
  rw [Nat.xor_self, Nat.zero_mul, Nat.zero_add, Nat.pow_one,
    show a / 2 * 2 + 0 = a by omega, show a / 2 * 2 + 1 = a + 1 by omega] at e1
  rw [e1]; rfl

theorem sentinel_xor {a : Nat} (ha : a < 2 ^ 25) : (33554432 ^^^ a) ≠ 1 := by
  intro h
  have := congrArg (fun x => Nat.testBit x 25) h
  simp only [Nat.testBit_xor, Nat.testBit_lt_two_pow ha] at this
  revert this; decide

/-! ### The levels of `ascend` -/

/-- Entry `k` is a right child, consumed by entry `k - 1`. -/
def sk (OI : Nat → Nat) (k : Nat) : Nat := if 1 ≤ k ∧ OI (k - 1) ^^^ OI k = 1 then 1 else 0

/-- Slots written before entry `k`. -/
def wc (OI : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => wc OI k + 1 - sk OI k

/-- The slot of the parent of entry `k`. -/
def grp (OI : Nat → Nat) (k : Nat) : Nat := wc OI k - sk OI k

theorem sk_le (OI : Nat → Nat) (k : Nat) : sk OI k ≤ 1 := by unfold sk; split <;> omega

theorem wc_le (OI : Nat → Nat) : ∀ k, wc OI k ≤ k
  | 0 => Nat.le_refl _
  | k + 1 => by have := wc_le OI k; have := sk_le OI k; simp only [wc]; omega

theorem wc_mono (OI : Nat → Nat) : ∀ k, wc OI k ≤ wc OI (k + 1) := by
  intro k; have := sk_le OI k; simp only [wc]; omega

/-- Strictly increasing entries, then the sentinel. -/
structure Level (OI : Nat → Nat) (m : Nat) : Prop where
  inc : ∀ k, k < m → OI k < OI (k + 1)
  lt : ∀ k, k < m → OI k < 2 ^ 25
  last : OI m = 33554432

namespace Level

variable {OI : Nat → Nat} {m : Nat} (hl : Level OI m)
include hl

/-- Pairs do not chain. -/
theorem sk_succ {k : Nat} (hk : k < m) (h1 : sk OI k = 1) : OI k ^^^ OI (k + 1) ≠ 1 := by
  unfold sk at h1
  split at h1
  · rename_i h
    obtain ⟨hk1, hx⟩ := h
    have hlt := hl.inc (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at hlt
    obtain ⟨_, hb⟩ := xor_one hlt hx
    intro hx'
    obtain ⟨he, _⟩ := xor_one (hl.inc k hk) hx'
    omega
  · cases h1

theorem sk_last : sk OI m = 0 := by
  unfold sk; rw [if_f]
  intro ⟨_, h⟩
  rw [hl.last, Nat.xor_comm] at h
  exact sentinel_xor (hl.lt (m - 1) (by omega)) h

theorem wc_pos {k : Nat} (hk : k < m) (h1 : sk OI k = 1) : 1 ≤ wc OI k := by
  unfold sk at h1
  split at h1
  · rename_i h
    obtain ⟨hk1, _⟩ := h
    have : sk OI (k - 1) = 0 := by
      have := hl.sk_succ (k := k - 1) (by omega)
      rw [show k - 1 + 1 = k by omega] at this
      have h2 := sk_le OI (k - 1)
      rcases Nat.lt_or_ge (sk OI (k - 1)) 1 with h3 | h3
      · omega
      · exact absurd ‹OI (k - 1) ^^^ OI k = 1› (this (by omega))
    have e : wc OI k = wc OI (k - 1) + 1 - sk OI (k - 1) := by
      rw [show k = k - 1 + 1 by omega]; rfl
    omega
  · cases h1

/-- The paired flag of the source is `sk` of the next entry. -/
theorem paired_eq {k : Nat} (hk : k < m) :
    wand (wiszero (sk OI k)) (weq (wxor (OI (k + 1)) (OI k)) 1) = sk OI (k + 1) := by
  have hs := sk_le OI k
  have e1 : sk OI (k + 1) = if OI k ^^^ OI (k + 1) = 1 then 1 else 0 := by
    unfold sk; simp only [Nat.le_add_left, true_and, Nat.add_sub_cancel]
  rw [e1]
  unfold wiszero weq wxor
  rw [show (OI (k + 1)).xor (OI k) = OI k ^^^ OI (k + 1) from Nat.xor_comm _ _]
  by_cases h1 : sk OI k = 1
  · have := hl.sk_succ hk h1
    rw [h1, if_f this, if_f (by decide)]; rfl
  · have h0 : sk OI k = 0 := by omega
    rw [h0, if_t rfl]
    by_cases hx : OI k ^^^ OI (k + 1) = 1
    · rw [if_t hx]; rfl
    · rw [if_f hx]; rfl

end Level

theorem sk_one {OI : Nat → Nat} {k : Nat} (h : sk OI k = 1) : 1 ≤ k ∧ OI (k - 1) ^^^ OI k = 1 := by
  unfold sk at h; split at h
  · assumption
  · cases h

theorem sk_zero {OI : Nat → Nat} {k : Nat} (h : sk OI k = 0) (hk : 1 ≤ k) : OI (k - 1) ^^^ OI k ≠ 1 := by
  unfold sk at h; split at h
  · cases h
  · rename_i h'; exact fun hx => h' ⟨hk, hx⟩

theorem sk_succ_def (OI : Nat → Nat) (k : Nat) :
    sk OI (k + 1) = if OI k ^^^ OI (k + 1) = 1 then 1 else 0 := by
  unfold sk; simp only [Nat.le_add_left, true_and, Nat.add_sub_cancel]

theorem wc_mono_le (OI : Nat → Nat) {k : Nat} : ∀ {k'}, k ≤ k' → wc OI k ≤ wc OI k'
  | 0, h => by rw [show k = 0 by omega]; exact Nat.le_refl _
  | k' + 1, h => by
    by_cases e : k = k' + 1
    · rw [e]; exact Nat.le_refl _
    · exact Nat.le_trans (wc_mono_le OI (k' := k') (by omega)) (wc_mono OI k')

theorem wc_one (OI : Nat → Nat) : wc OI 1 = 1 := by
  show 0 + 1 - sk OI 0 = 1; unfold sk; rw [if_f (by omega)]

theorem Level.grp_lt {OI : Nat → Nat} {m k' k : Nat} (hl : Level OI m) (h : k' < k) (hk : k ≤ m) :
    grp OI k' < wc OI k := by
  have h1 := wc_mono_le OI (k := k' + 1) (k' := k) (by omega)
  have h2 : wc OI (k' + 1) = wc OI k' + 1 - sk OI k' := rfl
  have h3 := sk_le OI k'
  unfold grp
  by_cases e : sk OI k' = 1
  · have := hl.wc_pos (by omega) e; omega
  · omega

/-- The pairing loop of a level after `k` entries: entries `OI`, nodes
`ON`, the sentinel at `m`, parents hashed under `hdr`. -/
structure Inner (cd : Call) (OI ON : Nat → Nat) (m hdr : Nat) (st0 : Array Nat) (k : Nat)
    (st : Array Nat) (skip written index : Nat) : Prop where
  size : st.size = 370
  hskip : skip = sk OI k
  hwritten : written = wc OI k
  hindex : index = OI k
  unread : ∀ k', k ≤ k' → k' ≤ m → st[212 + k']! = OI k' ∧ st[196 + k']! = ON k'
  last : 1 ≤ k → 1 ≤ wc OI k ∧ st[212 + (wc OI k - 1)]! = OI (k - 1) / 2
  inc : ∀ g, g + 1 < wc OI k → st[212 + g]! < st[212 + (g + 1)]!
  bnd : ∀ g, g < wc OI k → st[212 + g]! < 2 ^ 25
  nb : ∀ g, g < wc OI k → st[196 + g]! < 2 ^ 256
  group : ∀ k', k' < k → st[212 + grp OI k']! = OI k' / 2 ∧
    ∃ sib, st[196 + grp OI k']! = hstep cd (OI k') (ON k') hdr sib ∧ (sk OI (k' + 1) = 1 → sib = ON (k' + 1))
  frame : ∀ i, (i < 196 ∨ 228 ≤ i) → st[i]! = st0[i]!

theorem inner_step {cd : Call} {OI ON : Nat → Nat} {m hdr k : Nat} {st0 st : Array Nat}
    {skip written index sib : Nat}
    (hl : Level OI m) (hm : m ≤ 14) (hON : ∀ k', k' < m → ON k' < 2 ^ 256)
    (hk : k < m) (h : Inner cd OI ON m hdr st0 k st skip written index)
    (hsib : sk OI (k + 1) = 1 → sib = ON (k + 1)) :
    Inner cd OI ON m hdr st0 (k + 1)
      ((st.set! (212 + wc OI k) (OI k / 2)).set! (196 + wc OI k) (hstep cd (OI k) (ON k) hdr sib))
      (sk OI (k + 1)) (wc OI (k + 1)) (OI (k + 1)) := by
  have hW := wc_le OI k
  have hs1 := sk_le OI k
  have hwc : wc OI (k + 1) = wc OI k + 1 - sk OI k := rfl
  have sz := h.size
  have rd : ∀ i, i ≠ 212 + wc OI k → i ≠ 196 + wc OI k →
      ((st.set! (212 + wc OI k) (OI k / 2)).set! (196 + wc OI k) (hstep cd (OI k) (ON k) hdr sib))[i]! =
        st[i]! :=
    fun i h1 h2 => by rw [get_set_ne _ _ _ _ (Ne.symm h2), get_set_ne _ _ _ _ (Ne.symm h1)]
  have rI : ((st.set! (212 + wc OI k) (OI k / 2)).set! (196 + wc OI k)
      (hstep cd (OI k) (ON k) hdr sib))[212 + wc OI k]! = OI k / 2 := by
    rw [get_set_ne _ _ _ _ (by omega), get_set_eq _ _ _ (by omega)]
  have rN : ((st.set! (212 + wc OI k) (OI k / 2)).set! (196 + wc OI k)
      (hstep cd (OI k) (ON k) hdr sib))[196 + wc OI k]! = hstep cd (OI k) (ON k) hdr sib := by
    rw [get_set_eq _ _ _ (by rw [Exec.size_set]; omega)]
  have hOk := hl.lt k hk
  refine ⟨by rw [Exec.size_set, Exec.size_set]; exact sz, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k' h1 h2
    rw [rd _ (by omega) (by omega), rd _ (by omega) (by omega)]
    exact h.unread k' (by omega) h2
  · intro _
    by_cases e : sk OI k = 1
    · obtain ⟨hk1, hx⟩ := sk_one e
      obtain ⟨k1, rfl⟩ : ∃ k1, k = k1 + 1 := ⟨k - 1, by omega⟩
      have hw1 := hl.wc_pos hk e
      obtain ⟨_, hl2⟩ := h.last hk1
      refine ⟨by omega, ?_⟩
      rw [hwc, e, show wc OI (k1 + 1) + 1 - 1 - 1 = wc OI (k1 + 1) - 1 by omega, rd _ (by omega) (by omega), hl2]
      simp only [Nat.add_sub_cancel] at hx ⊢
      obtain ⟨he, hb⟩ := xor_one (hl.inc k1 (by omega)) hx
      omega
    · have e0 : sk OI k = 0 := by omega
      refine ⟨by omega, ?_⟩
      rw [hwc, e0, show wc OI k + 1 - 0 - 1 = wc OI k by omega, rI, Nat.add_sub_cancel]
  · intro g hg
    by_cases e : sk OI k = 1
    · rw [rd _ (by omega) (by omega), rd _ (by omega) (by omega)]
      exact h.inc g (by omega)
    · by_cases e2 : g + 1 < wc OI k
      · rw [rd _ (by omega) (by omega), rd _ (by omega) (by omega)]
        exact h.inc g e2
      · have hg1 : g + 1 = wc OI k := by omega
        have hk1 : 1 ≤ k := by omega
        obtain ⟨_, hl2⟩ := h.last hk1
        rw [rd _ (by omega) (by omega), hg1, rI, show g = wc OI k - 1 by omega, hl2]
        have hi := hl.inc (k - 1) (by omega)
        rw [show k - 1 + 1 = k by omega] at hi
        exact half_lt hi (sk_zero (by omega) hk1)
  · intro g hg
    by_cases e : g = wc OI k
    · rw [e, rI]; omega
    · rw [rd _ (by omega) (by omega)]; exact h.bnd g (by omega)
  · intro g hg
    by_cases e : g = wc OI k
    · rw [e, rN]; exact hstep_lt _ _ _ _ _
    · rw [rd _ (by omega) (by omega)]; exact h.nb g (by omega)
  · intro k' hk'
    by_cases e1 : k' < k
    · have := hl.grp_lt e1 (by omega)
      rw [rd _ (by omega) (by omega), rd _ (by omega) (by omega)]
      exact h.group k' e1
    · have e1 : k' = k := by omega
      subst e1
      by_cases e : sk OI k' = 1
      · obtain ⟨hk1, hx⟩ := sk_one e
        obtain ⟨k1, rfl⟩ : ∃ k1, k' = k1 + 1 := ⟨k' - 1, by omega⟩
        simp only [Nat.add_sub_cancel] at hx
        have s0 : sk OI k1 = 0 := by
          have := sk_le OI k1
          rcases Nat.lt_or_ge (sk OI k1) 1 with h3 | h3
          · omega
          · exact absurd hx (hl.sk_succ (by omega) (by omega))
        have hg1 : grp OI (k1 + 1) = grp OI k1 := by
          have : wc OI (k1 + 1) = wc OI k1 + 1 - sk OI k1 := rfl
          unfold grp; omega
        have hlt := hl.grp_lt (show k1 < k1 + 1 by omega) (by omega)
        obtain ⟨i1, sib', n1, c1⟩ := h.group k1 (Nat.lt_succ_self k1)
        have c1 := c1 e
        subst c1
        obtain ⟨he, hb⟩ := xor_one (hl.inc k1 (by omega)) hx
        rw [hg1, rd _ (by omega) (by omega), rd _ (by omega) (by omega), i1, n1]
        refine ⟨by omega, ON k1, ?_, ?_⟩
        · rw [hb]; exact hstep_pair he (hON _ (by omega)) (hON _ (by omega))
        · intro e2
          rw [sk_succ_def] at e2
          exact absurd (by split at e2 <;> first | assumption | cases e2) (hl.sk_succ hk e)
      · have hg : grp OI k' = wc OI k' := by unfold grp; omega
        rw [hg, rI, rN]
        exact ⟨rfl, sib, rfl, hsib⟩
  · intro i hi
    rw [rd _ (by omega) (by omega)]; exact h.frame i hi

/-! ### The levels -/

theorem slot0 (base i : Nat) (h : base + i < 2 ^ 200) : wadd (wadd base 0) i = base + i := by
  rw [wadd_small (a := base) (b := 0) (by omega), Nat.add_zero, wadd_small h]

theorem mand15 (x : Nat) (h : x < 16) : wand x 15 = x := by
  rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl]; exact Nat.and_two_pow_sub_one_of_lt_two_pow h

theorem mand31 {x : Nat} (h : x < 32) : wand x 31 = x := by
  rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl]; exact Nat.and_two_pow_sub_one_of_lt_two_pow h

theorem hdrs_eq {h : Nat} (hh : h < 2 ^ 256) : ∀ L, hdrs h L = (h + L * (2 ^ 256 - 2 ^ 32)) % 2 ^ 256
  | 0 => by simp only [hdrs, Nat.zero_mul, Nat.add_zero]; exact (Nat.mod_eq_of_lt hh).symm
  | L + 1 => by simp only [hdrs]; rw [hdrs_eq hh L]; unfold wsub; omega

theorem hdrs_shl {h a : Nat} (hh : h < 2 ^ 256) (ha : a < 32) : wsub h (wshl 32 a) = hdrs h a := by
  unfold wshl; rw [if_t (by decide), hdrs_eq hh, Nat.mod_eq_of_lt (by omega)]; unfold wsub; omega

theorem wshl_lt (k x : Nat) : wshl k x < 2 ^ 256 := by
  unfold wshl; split
  · exact Nat.mod_lt _ (by decide)
  · exact Nat.two_pow_pos 256

/-- The header of the top level of a round's tree. -/
def ascTop (round : Nat) : Nat :=
  wor (wor (wor (wor (wshl 104 92233720385727627265) (wshl 96 round)) (wshl 64 4)) (wshl 32 (wsub 22 round))) 32

theorem ascTop_lt (round : Nat) : ascTop round < 2 ^ 256 := by
  unfold ascTop wor
  exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (wshl_lt _ _)
    (wshl_lt _ _)) (wshl_lt _ _)) (wshl_lt _ _)) (by decide)

/-- After `t` levels of the second phase: `m` entries, each path `j` at
one of them. -/
structure Outer (cd : Call) (I N : Nat → Nat) (n0 top a : Nat) (s0 : Array Nat) (t : Nat)
    (st : Array Nat) (m hdr : Nat) : Prop where
  size : st.size = 370
  m1 : 1 ≤ m
  mle : m ≤ n0
  n14 : n0 ≤ 14
  hhdr : hdr = hdrs top (a + t)
  inc : ∀ k, k + 1 < m → st[212 + k]! < st[212 + (k + 1)]!
  bnd : ∀ k, k < m → st[212 + k]! < 2 ^ 25
  nb : ∀ k, k < m → st[196 + k]! < 2 ^ 256
  path : ∀ j, j < n0 → ∃ k, k < m ∧ ∃ sib : Nat → Nat,
    upS cd (I j) (N j) top sib (a + t) = (st[212 + k]!, st[196 + k]!, hdr)
  frame : ∀ i, (i < 196 ∨ 228 ≤ i) → st[i]! = s0[i]!

/-- The entries of a level once the sentinel is written. -/
def lvlI (st : Array Nat) (m k : Nat) : Nat := (st.set! (212 + m) 33554432)[212 + k]!

/-- The nodes of a level once the sentinel is written. -/
def lvlN (st : Array Nat) (m k : Nat) : Nat := (st.set! (212 + m) 33554432)[196 + k]!

namespace Outer

variable {cd : Call} {I N : Nat → Nat} {n0 top a t m hdr : Nat} {s0 st : Array Nat}
  (ho : Outer cd I N n0 top a s0 t st m hdr)
include ho

theorem lvlI_lt {k : Nat} (hk : k < m) : lvlI st m k = st[212 + k]! := by
  have := ho.mle; unfold lvlI; rw [get_set_ne _ _ _ _ (by omega)]

theorem lvlN_eq {k : Nat} (hk : k < m) : lvlN st m k = st[196 + k]! := by
  have := ho.mle; unfold lvlN; rw [get_set_ne _ _ _ _ (by omega)]

theorem hON : ∀ k, k < m → lvlN st m k < 2 ^ 256 := fun k hk => by
  rw [ho.lvlN_eq hk]; exact ho.nb k hk

theorem level : Level (lvlI st m) m := by
  have hm := ho.mle
  have := ho.n14
  have last : lvlI st m m = 33554432 := by
    unfold lvlI; rw [get_set_eq _ _ _ (by rw [ho.size]; omega)]
  refine ⟨fun k hk => ?_, fun k hk => by rw [ho.lvlI_lt hk]; exact ho.bnd k hk, last⟩
  rw [ho.lvlI_lt hk]
  by_cases e : k + 1 < m
  · rw [ho.lvlI_lt e]; exact ho.inc k e
  · rw [show k + 1 = m by omega, last]; exact ho.bnd k hk

theorem inner0 (hdr' : Nat) :
    Inner cd (lvlI st m) (lvlN st m) m hdr' (st.set! (212 + m) 33554432) 0 (st.set! (212 + m) 33554432) 0 0
      (StdDo.uncheckedRead (st.set! (212 + m) 33554432) (StageB.S.idx 0)) := by
  refine ⟨by rw [Exec.size_set]; exact ho.size, ?_, rfl, rfl, fun k' _ _ => ⟨rfl, rfl⟩,
    fun h => absurd h (by decide), fun g h => absurd h (Nat.not_lt_zero _),
    fun g h => absurd h (Nat.not_lt_zero _), fun g h => absurd h (Nat.not_lt_zero _),
    fun k h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
  unfold sk; rw [if_f (by omega)]

end Outer

theorem outer_step {cd : Call} {I N : Nat → Nat} {n0 top a t m hdr : Nat} {s0 st st2 : Array Nat}
    {skip written index : Nat}
    (ho : Outer cd I N n0 top a s0 t st m hdr)
    (hi : Inner cd (lvlI st m) (lvlN st m) m (wsub hdr 4294967296) (st.set! (212 + m) 33554432) m
      st2 skip written index) :
    Outer cd I N n0 top a s0 (t + 1) st2 written (wsub hdr 4294967296) := by
  have hl := ho.level
  have hm := ho.mle
  have := ho.n14
  have m1 := ho.m1
  have hw := hi.hwritten
  subst hw
  refine ⟨hi.size, ?_, ?_, ho.n14, ?_, hi.inc, hi.bnd, hi.nb, ?_, ?_⟩
  · have := wc_mono_le (lvlI st m) (k := 1) (k' := m) m1
    rw [wc_one] at this; exact this
  · have := wc_le (lvlI st m) m; omega
  · rw [ho.hhdr]; rfl
  · intro j hj
    obtain ⟨k, hk, sib, hp⟩ := ho.path j hj
    obtain ⟨i1, sib1, n1, _⟩ := hi.group k hk
    have hlt := hl.grp_lt hk (Nat.le_refl m)
    refine ⟨grp (lvlI st m) k, hlt, fun l => if l = a + t then sib1 else sib l, ?_⟩
    have hc : upS cd (I j) (N j) top (fun l => if l = a + t then sib1 else sib l) (a + t) =
        upS cd (I j) (N j) top sib (a + t) :=
      upS_congr cd _ _ _ (a + t) (fun l hl => if_f (by omega))
    rw [show a + (t + 1) = a + t + 1 from rfl, upS_succ, hc, hp, i1, n1, ho.lvlI_lt hk, ho.lvlN_eq hk]
    dsimp only
    rw [if_t rfl]
  · intro i hi'
    rw [hi.frame i hi', get_set_ne _ _ _ _ (by omega)]
    exact ho.frame i hi'

/-- **`ascend`, for an arbitrary `Chain.hash`.** With `n0` sorted indices
under the round's height, the first phase climbs each path alone up to the
level `alone` where two paths may meet, the second pairs neighbours level
by level up to `alone + ((height - alone) &&& 31)` levels in all, which
is the height whenever two queries are distinct. The flag holds when one
node is left; then every path, over some siblings, ends at it. -/
theorem ascend_spec {s s' : Array Nat} {round start : Nat} {cd : Call} (hr : round ≤ 1)
    (hn1 : 1 ≤ s[195]!) (hn14 : s[195]! ≤ 14)
    (hinc : ∀ j, j + 1 < s[195]! → s[212 + j]! < s[212 + (j + 1)]!)
    (hidx : ∀ j, j < s[195]! → s[212 + j]! < 2 ^ (22 - round))
    (hnode : ∀ j, j < s[195]! → s[196 + j]! < 2 ^ 256)
    (e : StageB.ascend s round start cd = .ok s') :
    s.size = 370 ∧ s'.size = 370 ∧
    ∃ alone nF, alone < 32 ∧ (2 ≤ s[195]! → alone + wand (wsub (wsub 22 round) alone) 31 = 22 - round) ∧
      s'[98]! = wand s[98]! (weq nF 1) ∧
      (nF = 1 → ∀ j, j < s[195]! → ∃ sib : Nat → Nat,
        (upS cd s[212 + j]! s[196 + j]! (ascTop round) sib
          (alone + wand (wsub (wsub 22 round) alone) 31)).2.1 = s'[196]!) ∧
      ∀ k, k ≠ 98 → k ≠ 101 → (k < 196 ∨ 228 ≤ k) → s'[k]! = s[k]! := by
  unfold StageB.ascend at e
  rw [withCall_run] at e
  obtain ⟨hsz, e0⟩ := run_guard_ok e
  have hsz : s.size = 370 := by simpa [StageB.S.size] using hsz
  obtain ⟨g, hg, e1⟩ := run_bind_ok e0
  obtain ⟨a, ha, e2⟩ := run_bind_ok e1
  obtain ⟨z, hz, e3⟩ := run_bind_ok e2
  obtain ⟨w, hw, e4⟩ := run_bind_ok e3
  have ef := run_pure_ok e4
  clear e e0 e1 e2 e3 e4
  subst ef
  have htop : wor (wor (wor (wor (wshl 104 92233720385727627265) (wshl 96 round)) (wshl 64 4))
      (wshl 32 (wsub 22 round))) 32 = ascTop round := rfl
  rw [htop] at hz hw
  rw [show s[195]! = StdDo.uncheckedRead s StageB.S.count from rfl] at hn1 hn14 hinc hidx hnode ⊢
  generalize StdDo.uncheckedRead s StageB.S.count = n0 at *
  -- the gap
  rw [show wand (wsub n0 1) 15 = n0 - 1 by
    rw [show wsub n0 1 = n0 - 1 by unfold wsub; omega, mand15 (n0 - 1) (by omega)]] at hg
  have G := forIn_inv0 (fun i g => 1 ≤ g ∧ g ≤ 16777216 ∧ ∀ j, j < i → g ≤ s[212 + j]! ^^^ s[212 + (j + 1)]!)
    ⟨by decide, by decide, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?gstep hg
  case gstep =>
    intro i g r hi ⟨g1, g2, g3⟩ hr
    have hr := run_pure_ok hr
    subst hr
    refine ⟨_, rfl, ?_⟩
    have q1 : wadd (StageB.S.idx 0) (wand i 15) = 212 + i := by
      rw [mand15 i (by omega)]; exact slot0 212 i (by omega)
    have q2 : wadd (StageB.S.idx 0) (wand (wadd i 1) 15) = 212 + (i + 1) := by
      rw [wadd_small (a := i) (b := 1) (by omega), mand15 (i + 1) (by omega)]; exact slot0 212 _ (by omega)
    try dsimp only
    rw [read_eq, read_eq, q1, q2, show ∀ x y, wxor x y = x ^^^ y from fun _ _ => rfl]
    have hx0 := hinc i (by omega)
    have hne : 1 ≤ s[212 + i]! ^^^ s[212 + (i + 1)]! := by
      rcases Nat.lt_or_ge (s[212 + i]! ^^^ s[212 + (i + 1)]!) 1 with h | h
      · have := eq_of_xor_zero (by omega : s[212 + i]! ^^^ s[212 + (i + 1)]! = 0); omega
      · exact h
    unfold choose wlt
    by_cases c : s[212 + i]! ^^^ s[212 + (i + 1)]! < g
    · rw [if_t c, if_f (by decide)]
      refine ⟨hne, by omega, fun j hj => ?_⟩
      by_cases e : j = i
      · rw [e]; exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_of_lt c) (g3 j (by omega))
    · rw [if_f c, if_t rfl]
      refine ⟨g1, g2, fun j hj => ?_⟩
      by_cases e : j = i
      · rw [e]; omega
      · exact g3 j (by omega)
  obtain ⟨G1, G2, G3⟩ := G
  obtain ⟨A1, A2, A3⟩ := logTwo_spec G1 (by omega) ha
  have hshift : ∀ j, j + 1 < n0 → s[212 + j]! / 2 ^ a < s[212 + (j + 1)]! / 2 ^ a := fun j hj =>
    shift_lt (hinc j hj) (Nat.le_trans A1 (G3 j (by omega)))
  have ha22 : 2 ≤ n0 → a < 22 - round := fun h2 => by
    have h0 := G3 0 (by omega)
    have hx := Nat.xor_lt_two_pow (hidx 0 (by omega)) (hidx (0 + 1) (by omega))
    rcases Nat.lt_or_ge a (22 - round) with h | h
    · exact h
    · have := Nat.pow_le_pow_right (n := 2) (by decide) h; omega
  -- the first phase
  rw [mand15 n0 (by omega)] at hz
  have W := forIn_inv0 (fun j st => st.size = 370 ∧
      (∀ k, k < j → st[196 + k]! = (upS cd s[212 + k]! s[196 + k]! (ascTop round)
        (fun l => cd (cpos (wadd start (wmul 32 k)) (wmul 32 n0) l)) a).2.1 ∧ st[212 + k]! = s[212 + k]! / 2 ^ a) ∧
      ∀ i, (i < 196 ∨ (196 + j ≤ i ∧ i < 212) ∨ 212 + j ≤ i) → st[i]! = s[i]!)
    ⟨hsz, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩ ?wstep hz
  case wstep =>
    intro j st r hj ⟨g1, g2, g3⟩ hr
    obtain ⟨nd, hnd, hr⟩ := run_bind_ok hr
    have hr := run_pure_ok hr
    subst hr
    have q1 : wadd (StageB.S.idx 0) (wand j 15) = 212 + j := by
      rw [mand15 j (by omega)]; exact slot0 212 j (by omega)
    have q2 : wadd (StageB.S.nodes 0) (wand j 15) = 196 + j := by
      rw [mand15 j (by omega)]; exact slot0 196 j (by omega)
    rw [read_eq, read_eq, q1, q2, g3 _ (by omega), g3 _ (by omega)] at hnd
    have hnd := climb_any hnd
    rw [mand31 A3] at hnd
    subst hnd
    refine ⟨_, rfl, ?_⟩
    try dsimp only
    rw [q1, q2, read_eq, g3 (212 + j) (by omega), wshr_eq' (by omega)]
    refine ⟨by rw [Exec.size_set, Exec.size_set]; exact g1, ?_, ?_⟩
    · intro k hk
      by_cases e : k = j
      · subst e
        refine ⟨?_, ?_⟩
        · rw [get_set_ne _ _ _ _ (by omega), get_set_eq _ _ _ (by omega)]
        · rw [get_set_eq _ _ _ (by rw [Exec.size_set]; omega)]
      · rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega),
          get_set_ne _ _ _ _ (by omega)]
        exact g2 k (by omega)
    · intro i hi
      rw [get_set_ne _ _ _ _ (by omega), get_set_ne _ _ _ _ (by omega)]
      exact g3 i (by omega)
  obtain ⟨W1, W2, W3⟩ := W
  have hdr0 := hdrs_shl (ascTop_lt round) A3
  have O0 : Outer cd (fun j => s[212 + j]!) (fun j => s[196 + j]!) n0 (ascTop round) a s 0 z n0
      (wsub (ascTop round) (wshl 32 a)) := by
    refine ⟨W1, hn1, Nat.le_refl _, hn14, hdr0, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_,
      fun j hj => ?_, fun i hi => W3 i (by omega)⟩
    · rw [(W2 k (by omega)).2, (W2 (k + 1) hk).2]; exact hshift k hk
    · rw [(W2 k hk).2]
      have := hidx k hk
      have := Nat.div_le_self s[212 + k]! (2 ^ a)
      have : 2 ^ (22 - round) ≤ 2 ^ 25 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · rw [(W2 k hk).1]; exact upS_node_lt _ _ _ _ _ (hnode k hk) _
    · refine ⟨j, hj, fun l => cd (cpos (wadd start (wmul 32 j)) (wmul 32 n0) l), ?_⟩
      try dsimp only
      rw [Nat.add_zero, (W2 j hj).1, (W2 j hj).2, hdr0, ← upS_idx cd _ _ _ (fun l => cd (cpos (wadd start (wmul 32 j)) (wmul 32 n0) l)) a,
        ← upS_hdr cd _ _ _ (fun l => cd (cpos (wadd start (wmul 32 j)) (wmul 32 n0) l)) a]
  -- the second phase
  have hT := forIn_inv0 (fun t q => Outer cd (fun j => s[212 + j]!) (fun j => s[196 + j]!) n0 (ascTop round) a s t
      q.1 q.2.1 q.2.2.2) (by exact O0) ?ostep hw
  case ostep =>
    intro t ⟨st, m, pos, hdr⟩ r ht ho hr
    simp only at ho
    obtain ⟨w2, hw2, hr⟩ := run_bind_ok hr
    have hr := run_pure_ok hr
    subst hr
    refine ⟨_, rfl, ?_⟩
    have m14 : m ≤ 14 := by have := ho.mle; omega
    have q0 : wadd (StageB.S.idx 0) (wand m 15) = 212 + m := by
      rw [mand15 m (by omega)]; exact slot0 212 m (by omega)
    rw [q0, mand15 m (by omega)] at hw2
    have hl := ho.level
    have hI := forIn_inv0 (fun k q => Inner cd (lvlI st m) (lvlN st m) m (wsub hdr 4294967296)
        (st.set! (212 + m) 33554432) k q.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (by exact ho.inner0 (wsub hdr 4294967296)) ?istep hw2
    case istep =>
      intro k ⟨st', pos', skip, written, index⟩ r hk hi hr
      simp only at hi
      obtain ⟨d, hd, hr⟩ := run_bind_ok hr
      have hd := run_keccak_ok hd
      have hr := run_pure_ok hr
      subst hr hd
      refine ⟨_, rfl, ?_⟩
      have hsk := hi.hskip
      have hwr := hi.hwritten
      have hix := hi.hindex
      subst hsk hwr hix
      obtain ⟨u1, u2⟩ := hi.unread k (by omega) (by omega)
      obtain ⟨u3, u4⟩ := hi.unread (k + 1) (by omega) (by omega)
      have hW := wc_le (lvlI st m) k
      have hs1 := sk_le (lvlI st m) k
      have r1 : wadd (StageB.S.nodes 0) (wand k 15) = 196 + k := by
        rw [mand15 k (by omega)]; exact slot0 196 k (by omega)
      have r2 : wadd (StageB.S.idx 0) (wand (wadd k 1) 15) = 212 + (k + 1) := by
        rw [wadd_small (a := k) (b := 1) (by omega), mand15 (k + 1) (by omega)]; exact slot0 212 _ (by omega)
      have r3 : wadd (StageB.S.nodes 0) (wand (wadd k 1) 15) = 196 + (k + 1) := by
        rw [wadd_small (a := k) (b := 1) (by omega), mand15 (k + 1) (by omega)]; exact slot0 196 _ (by omega)
      have r4 : wadd (StageB.S.idx 0) (wand (wc (lvlI st m) k) 15) = 212 + wc (lvlI st m) k := by
        rw [mand15 (wc (lvlI st m) k) (by omega)]; exact slot0 212 _ (by omega)
      have r5 : wadd (StageB.S.nodes 0) (wand (wc (lvlI st m) k) 15) = 196 + wc (lvlI st m) k := by
        rw [mand15 (wc (lvlI st m) k) (by omega)]; exact slot0 196 _ (by omega)
      have r6 : wsub (wadd (wc (lvlI st m) k) 1) (sk (lvlI st m) k) = wc (lvlI st m) (k + 1) := by
        rw [wadd_small (by omega)]
        show _ = wc (lvlI st m) k + 1 - sk (lvlI st m) k
        unfold wsub; omega
      try dsimp only
      simp only [read_eq, r1, r2, r3, r4, r5, r6, u2, u3, u4, wshr1, hl.paired_eq hk]
      refine inner_step hl (by omega) (ho.hON) hk hi ?_
      intro e; rw [e]; rfl
    try dsimp only
    exact outer_step ho hI
  obtain ⟨st, m, pos, hdr⟩ := w
  simp only at hT
  try dsimp only
  simp only [show StageB.S.ok = 98 from rfl, show StageB.S.cursor = 101 from rfl, read_eq]
  have fr : ∀ k, k ≠ 98 → k ≠ 101 →
      ((st.set! 98 (wand st[98]! (weq m 1))).set! 101 pos)[k]! = st[k]! := fun k k1 k2 => by
    rw [get_set_ne _ _ _ _ (Ne.symm k2), get_set_ne _ _ _ _ (Ne.symm k1)]
  refine ⟨hsz, by rw [Exec.size_set, Exec.size_set]; exact hT.size, a, m, A3, ?_, ?_, ?_, ?_⟩
  · intro h2
    have := ha22 h2
    rw [show wsub 22 round = 22 - round by unfold wsub; omega,
      show wsub (22 - round) a = 22 - round - a by unfold wsub; omega, mand31 (by omega)]
    omega
  · rw [get_set_ne _ _ _ _ (by decide), get_set_eq _ _ _ (by rw [hT.size]; decide), hT.frame 98 (by omega)]
  · intro hm1 j hj
    obtain ⟨k, hk, sib, hp⟩ := hT.path j hj
    have : k = 0 := by omega
    subst this
    try dsimp only at hp
    refine ⟨sib, ?_⟩
    rw [hp, fr _ (by decide) (by decide)]
  · intro k k1 k2 hk
    rw [fr _ k1 k2]; exact hT.frame k hk

end Refine.Raw
