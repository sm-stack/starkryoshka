import Refine.Packed
import Air
import Mathlib.Data.List.GetD

/-!
# The Stage B AIR over `F` (Phase B7c, Leg B)

The batched constraint polynomial that `StageB.Air.airCheck` evaluates, as
a function of the coin `α`, the twelve selector values `s` and the 89
openings `o`. The constraints are listed in the order `airCheck` pushes
them, each multiplied by the public selector of its group, and the batch is
`horner α airList = ∑_j α^(251-j) airList[j]`, as `close` accumulates it.

The groups follow `src/Air.lean`:

* `airPerm`: the three permutation rows (68, 58 and 32 constraints) and the
  transcript capacity (4);
* `airChain`: chain flags and routing (16), both root boundaries (4 + 4),
  the transitions to the next chain row (10);
* `airQuery`: fold rows (5 + 1) and term rows (48 + 2).

`St` holds the statement constants the constraints read: the mode, the
Stage A coins and the two roots.
-/

namespace Refine.AirF

open Finset

noncomputable section

/-- Statement constants of the AIR. -/
structure St where
  mode : ℕ
  coin : ℕ → F
  root : ℕ → F

/-- Horner evaluation of a list in push order. -/
def horner (α : F) (L : List F) : F := L.foldl (fun t e => t * α + e) 0

/-- A table key as an element of `F`. -/
noncomputable def key (i : ℕ) : F := ((StageB.Air.keys16[i % 178]! : ℕ) : F)

/-- The internal diagonal. -/
noncomputable def diag (l : ℕ) : F := key (150 + l)

/-- `circ(2,3,1,1)` on the block of lane `j`. -/
def mds (x : ℕ → F) (j : ℕ) : F :=
  let b := 4 * (j / 4)
  let t := x b + x (b + 1) + x (b + 2) + x (b + 3)
  if j % 4 = 0 then t + x b + 2 * x (b + 1)
  else if j % 4 = 1 then t + x (b + 1) + 2 * x (b + 2)
  else if j % 4 = 2 then t + x (b + 2) + 2 * x (b + 3)
  else t + x (b + 3) + 2 * x b

/-- The external layer. -/
def ext (x : ℕ → F) (i : ℕ) : F :=
  mds x i + (mds x (i % 4) + mds x (4 + i % 4) + mds x (8 + i % 4) + mds x (12 + i % 4))

/-- A full round with keys from `r`. -/
noncomputable def rnd (x : ℕ → F) (r : ℕ) : ℕ → F := ext fun l => (x l + key (r + l)) ^ 7

/-- The states of the partial rounds. -/
noncomputable def pstate (o : ℕ → F) : ℕ → ℕ → F
  | 0 => fun l => o l
  | j + 1 =>
    let z := pstate o j
    let pv := o (16 + j)
    let sum := pv + ∑ l ∈ Ico 1 16, z l
    fun l => if l = 0 then sum + pv * diag 0 else sum + z l * diag l

/-- The first permutation rows. -/
noncomputable def g0 (o : ℕ → F) : List F :=
  (List.range 16).map (fun l => o (16 + l) - rnd (ext o) 0 l) ++
  (List.range 16).map (fun l => o (32 + l) - rnd (fun l => o (16 + l)) 16 l) ++
  (List.range 16).map (fun l => o (48 + l) - rnd (fun l => o (32 + l)) 32 l) ++
  (List.range 16).map (fun l => o (64 + l) - rnd (fun l => o (48 + l)) 48 l) ++
  (List.range 4).map (fun l => o (80 + l) - o l)

/-- The second permutation rows. -/
noncomputable def g1 (o : ℕ → F) : List F :=
  (List.range 22).map (fun j => o (16 + j) - (pstate o j 0 + key (64 + j)) ^ 7) ++
  (List.range 16).map (fun l => o (38 + l) - rnd (pstate o 22) 86 l) ++
  (List.range 16).map (fun l => o (64 + l) - rnd (fun l => o (38 + l)) 102 l) ++
  (List.range 4).map (fun l => o (80 + l) - o (54 + l))

/-- The third permutation rows. -/
noncomputable def g2 (o : ℕ → F) : List F :=
  (List.range 16).map (fun l => o (16 + l) - rnd (fun l => o l) 118 l) ++
  (List.range 16).map (fun l => o (32 + l) - rnd (fun l => o (16 + l)) 134 l)

/-- Transcript capacity continuity. -/
def g3 (o : ℕ → F) : List F := (List.range 4).map (fun l => o (76 + l) - o (44 + l))

/-- The chain flag `fe`. -/
def fe (o : ℕ → F) : F := 1 - (o 53 + o 58)

/-- The node offset, as `airChain` adds it to the fourth child lane. -/
noncomputable def node : F := toF 0xb1b0bbba000000000000000000000000000000000000000000000000

/-- The selected child lane `l`. -/
noncomputable def child (o : ℕ → F) (l : ℕ) : F :=
  let c0 := o (64 + l)
  let c1 := o (68 + l)
  let c2 := o (72 + l)
  let c3 := o (76 + l) + (l / 3 : ℕ) * node
  c0 + o 59 * (c1 - c0) + o 60 * (c2 - c0) + o 59 * o 60 * ((c0 + c3) - (c1 + c2))

/-- Chain flags and routing. -/
noncomputable def g4 (o : ℕ → F) : List F :=
  [o 53 * o 53 - o 53, o 58 * o 58 - o 58, o 59 * o 59 - o 59, o 60 * o 60 - o 60,
    o 53 * o 58, (1 - o 53) * o 49, fe o * o 50, fe o * o 48] ++
  (List.range 4).map (fun l => o 53 * (o (64 + (12 + l)) - o (32 + (12 + l)))) ++
  (List.range 4).map (fun l => o 58 * ((o (32 + l) + o (54 + l)) - child o l))

/-- A root boundary. -/
def g5 (st : St) (o : ℕ → F) (r : ℕ) : List F :=
  (List.range 4).map (fun l => fe o * ((o (32 + l) + o (54 + l)) - st.root (4 * r + l)))

/-- The transitions to the next chain row. `sc` and `sfe` carry the
selectors `C` and `N1 · fe`. -/
noncomputable def g7 (st : St) (s o : ℕ → F) : List F :=
  let fa := o 53
  let fb := o 58
  let f := fe o
  let sc := s 4
  let sfe := s 7 * f
  let pw2 := o 52 * o 52
  let step := o 51 * (1 + o 59 * (o 52 - 1)) * (1 + o 60 * (pw2 - 1))
  [sc * ((o 85 + fa) - (o 49 + 2 * f)) - sfe,
    sc * ((o 86 + fb) - (o 50 + ((11 + st.mode : ℕ) : F) * f)),
    sc * fb * (o 48 - (4 * o 84 + o 59 + 2 * o 60)),
    sc * fa * (o 84 - o 48),
    sc * (o 87 - (fa * o 51 + fb * step + 7 * f)),
    sc * (o 88 - (fa * o 52 + fb * (pw2 * pw2) + f * key (170 + 6 * st.mode))) -
      sfe * key (171 + 6 * st.mode),
    sc * f * (o 76 - (0x4c45414600000001 : ℕ)),
    sc * f * o (64 + 13), sc * f * o (64 + 14), sc * f * o (64 + 15)]

/-- One level of the Stage A fold: entries `j < half` combine with `j + half`. -/
def foldLvl (L : ℕ → F) (half : ℕ) (left t step : F) : ℕ → F := fun j =>
  if j < half then left * (L j + L (j + half)) + t * step ^ j * (L j - L (j + half)) else L j

/-- The Stage A fold of `foldStage`: five levels from coin `c0`, halving
from `size`, with the inverse point powers at openings `48 …`. -/
noncomputable def foldF (st : St) (o : ℕ → F) (c0 size : ℕ) (step0 : F) : ℕ → (ℕ → F) → (ℕ → F)
  | 0, L => L
  | i + 1, L =>
    let L' := foldF st o c0 size step0 i L
    foldLvl L' (size / 2 ^ i) (1 - st.coin (c0 + i)) (st.coin (c0 + i) * o (48 + i)) (step0 ^ (2 ^ i))

/-- `triple a b c = a + u b + u² c`. -/
noncomputable def triple (a b c : F) : F := a + u * b + u ^ 2 * c

/-- The fold rows. -/
def g8 (o : ℕ → F) : List F :=
  (List.range 4).map (fun i => o (49 + i) - o (48 + i) * o (48 + i)) ++ [o 48 * o 64 - 1]

/-- The two folded values of a fold row. -/
noncomputable def f0 (st : St) (o : ℕ → F) : F :=
  foldF st o 0 16 (0xfffffffefffc0001 : ℕ) 5 o 0 * (0xf7ffffff08000001 : ℕ)

noncomputable def f1 (st : St) (o : ℕ → F) : F :=
  foldF st o 5 8 (0x1000000000 : ℕ) 5 (fun i => triple (o (3 * i)) (o (3 * i + 1)) (o (3 * i + 2))) 0 *
    (0xefffffff10000001 : ℕ)

/-- The fold row value check, under both fold selectors. -/
noncomputable def e8 (st : St) (s o : ℕ → F) : F :=
  let v := triple (o 53) (o 54) (o 55)
  s 8 * (v - f0 st o) + s 9 * (v - f1 st o)

/-- The digits' top half. -/
def top (o : ℕ → F) : F := ∑ i ∈ Ico 16 32, o (15 + i) * ((2 ^ (2 * i - 32) : ℕ) : F)

/-- The term rows. -/
noncomputable def g9 (o : ℕ → F) : List F :=
  (List.range 14).map (fun m => o (1 + m) - (if m < 2 then (o m * o m) ^ 2 else o m * o m)) ++
  (List.range 32).map (fun i =>
    (o (15 + i) * o (15 + i) - 3 * o (15 + i)) * ((o (15 + i) * o (15 + i) - 3 * o (15 + i)) + 2)) ++
  [o 47 * (top o - (0xffffffff : ℕ)) - 1,
    triple (o 54) (o 55) (o 56) - triple (o 48) (o 49) (o 50) * triple (o 51) (o 52) (o 53)]

/-- `∏_{i < n} (1 + c_(c0+lo+i) (o_(o0+lo+i) - 1))`. -/
def eqPow (st : St) (o : ℕ → F) (c0 o0 lo n : ℕ) : F :=
  ∏ i ∈ range n, (1 + st.coin (c0 + lo + i) * (o (o0 + lo + i) - 1))

/-- The two term row products, under both term selectors. -/
noncomputable def e9 (st : St) (s o : ℕ → F) : List F :=
  let ta := triple (o 48) (o 49) (o 50)
  let tb := triple (o 51) (o 52) (o 53)
  [s 10 * (ta - eqPow st o 5 3 0 6) + s 11 * (ta - eqPow st o 9 2 0 6),
    s 10 * (tb - eqPow st o 5 3 6 (5 + st.mode)) + s 11 * (tb - eqPow st o 9 2 6 (1 + st.mode))]

/-- **The batched constraints**, in push order, each under its selector. -/
noncomputable def airList (st : St) (s o : ℕ → F) : List F :=
  (g0 o).map (s 0 * ·) ++ (g1 o).map (s 1 * ·) ++ (g2 o).map (s 2 * ·) ++ (g3 o).map (s 3 * ·) ++
  (g4 o).map ((s 5 + s 6) * ·) ++ (g5 st o 0).map (s 5 * ·) ++ (g5 st o 1).map (s 6 * ·) ++
  g7 st s o ++ (g8 o).map ((s 8 + s 9) * ·) ++ [e8 st s o] ++ (g9 o).map ((s 10 + s 11) * ·) ++ e9 st s o

theorem airList_length (st : St) (s o : ℕ → F) : (airList st s o).length = 252 := by
  simp [airList, g0, g1, g2, g3, g4, g5, g7, g8, g9, e9]

/-- **The batched constraint value** at coin `α`. -/
noncomputable def term (st : St) (α : F) (s o : ℕ → F) : F := horner α (airList st s o)

/-! ### Horner sums -/

theorem horner_append (α : F) (L M : List F) :
    horner α (L ++ M) = horner α L * α ^ M.length + horner α M := by
  unfold horner
  rw [List.foldl_append]
  generalize L.foldl (fun t e => t * α + e) 0 = a
  induction M generalizing a with
  | nil => simp
  | cons x M ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, ih (0 * α + x)]
    ring

theorem horner_map_mul (α c : F) (L : List F) : horner α (L.map (c * ·)) = c * horner α L := by
  induction L using List.reverseRecOn with
  | nil => simp [horner]
  | append_singleton L x ih =>
    rw [List.map_append, horner_append, horner_append, ih]
    simp [horner]; ring

/-- Horner is the sum with weight `α^(n-1-j)` on entry `j`. -/
theorem horner_eq_sum (α : F) (L : List F) :
    horner α L = ∑ j ∈ range L.length, α ^ (L.length - 1 - j) * L.getD j 0 := by
  induction L using List.reverseRecOn with
  | nil => simp [horner]
  | append_singleton L x ih =>
    rw [horner_append, ih]
    simp only [List.length_append, List.length_singleton, sum_range_succ]
    have h1 : horner α [x] = x := by simp [horner]
    rw [h1, List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]
    simp only [List.getD_cons_zero, Nat.add_sub_cancel, pow_one, Nat.sub_self, pow_zero, one_mul]
    rw [sum_mul]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.1 hj
    rw [List.getD_append _ _ _ _ hj, mul_right_comm, ← pow_succ]
    congr 2
    omega

end

end Refine.AirF
