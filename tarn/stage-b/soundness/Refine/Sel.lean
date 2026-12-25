import Refine.Multi
import Refine.Field
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Selectors, row kernels and openings over `F` (Phase B7c, Leg B)

The closed forms of `Air.selectors` and `Functional.kernels`, over `F`:

* `selF mode R k`: selector `k` at the zerocheck point `R`, from the residue
  tables and prefix sums of `Air.residues` / `Air.prefixSums`;
* `kern k R c h`: the row kernel of shift `k` at point `R` and coins `c` in
  row block `h`, from the carry recurrence of `Functional.kernels`;
* `Op R i`: the weight table of opening `i` (`colOf i`, `kOf i`): column
  `colOf i` of the trace, weighted by `kern (kOf i)` at the Boolean coins of
  the row;
* `fl`: the flattening `(i, j) ↦ rowNum i + 32 j`.

All of them are affine in every coordinate of `R` (`selF_aff`, `ipOp_aff`),
so they have degree one there; the kernel is affine in the coins as well.
-/

noncomputable section

namespace Refine.Sel

open Finset Beep Multi Function

variable {ℓ : ℕ}

/-- Coordinate `t` of a vector, zero past its end. -/
def co (R : Fin ℓ → F) (t : ℕ) : F := if h : t < ℓ then R ⟨t, h⟩ else 0

/-- `G` reads only the coordinates in `S`. -/
def Supp (G : (Fin ℓ → F) → F) (S : Finset ℕ) : Prop := ∀ i : Fin ℓ, (i : ℕ) ∉ S → Indep G i

theorem co_update (R : Fin ℓ → F) (i : Fin ℓ) (x : F) (t : ℕ) :
    co (update R i x) t = if (i : ℕ) = t then x else co R t := by
  unfold co
  split_ifs with h1 h2 h2
  · subst h2; simp
  · rw [update_of_ne]; intro e; exact h2 (by rw [← e])
  · omega
  · rfl

theorem aff_co (t : ℕ) : Aff (fun R : Fin ℓ → F => co R t) := fun i R x => by
  simp only [co_update]; split_ifs <;> ring

theorem supp_co (t : ℕ) : Supp (fun R : Fin ℓ → F => co R t) {t} := fun i hi R x => by
  simp only [co_update]; rw [if_neg (by simpa using hi)]

theorem Supp.mono {G : (Fin ℓ → F) → F} {S T : Finset ℕ} (h : Supp G S) (hST : S ⊆ T) : Supp G T :=
  fun i hi => h i (fun hs => hi (hST hs))

theorem supp_const (a : F) : Supp (fun _ : Fin ℓ → F => a) ∅ := fun i _ => Indep.const a i

theorem Supp.add {G H : (Fin ℓ → F) → F} {S T : Finset ℕ} (hG : Supp G S) (hH : Supp H T) :
    Supp (fun R => G R + H R) (S ∪ T) := fun i hi =>
  (hG i (fun h => hi (mem_union_left _ h))).add (hH i (fun h => hi (mem_union_right _ h)))

theorem Supp.sub {G H : (Fin ℓ → F) → F} {S T : Finset ℕ} (hG : Supp G S) (hH : Supp H T) :
    Supp (fun R => G R - H R) (S ∪ T) := fun i hi =>
  (hG i (fun h => hi (mem_union_left _ h))).sub (hH i (fun h => hi (mem_union_right _ h)))

theorem Supp.mul {G H : (Fin ℓ → F) → F} {S T : Finset ℕ} (hG : Supp G S) (hH : Supp H T) :
    Supp (fun R => G R * H R) (S ∪ T) := fun i hi =>
  (hG i (fun h => hi (mem_union_left _ h))).mul (hH i (fun h => hi (mem_union_right _ h)))

theorem Supp.sum {ι : Type*} (s : Finset ι) {G : ι → (Fin ℓ → F) → F} {S : Finset ℕ}
    (h : ∀ k ∈ s, Supp (G k) S) : Supp (fun R => ∑ k ∈ s, G k R) S := fun i hi =>
  Indep.sum s fun k hk => h k hk i hi

/-- Products of affine factors on disjoint coordinates. -/
theorem aff_mulS {G H : (Fin ℓ → F) → F} {S T : Finset ℕ} (hG : Aff G) (hH : Aff H)
    (hS : Supp G S) (hT : Supp H T) (hd : Disjoint S T) : Aff (fun R => G R * H R) :=
  hG.mul hH fun i => by
    by_cases h : (i : ℕ) ∈ S
    · exact Or.inr (hT i (disjoint_left.1 hd h))
    · exact Or.inl (hS i h)

theorem aff_mulC {G : (Fin ℓ → F) → F} (hG : Aff G) (a : F) : Aff (fun R => G R * a) := by
  have := hG.cmul a
  simpa [mul_comm] using this

/-- Products of single-coordinate affine factors over distinct coordinates. -/
theorem aff_prod (s : Finset ℕ) (g : ℕ → (Fin ℓ → F) → F)
    (hg : ∀ t ∈ s, Aff (g t) ∧ Supp (g t) {t}) :
    Aff (fun R => ∏ t ∈ s, g t R) ∧ Supp (fun R => ∏ t ∈ s, g t R) s := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact ⟨Aff.const 1, supp_const 1⟩
  | insert a s ha ih =>
    obtain ⟨ih1, ih2⟩ := ih fun t ht => hg t (mem_insert_of_mem ht)
    obtain ⟨h1, h2⟩ := hg a (mem_insert_self a s)
    simp only [prod_insert ha]
    refine ⟨aff_mulS h1 ih1 h2 ih2 (by simpa using ha), ?_⟩
    rw [insert_eq]; exact h2.mul ih2

/-- A factor `if b then r_t else 1 - r_t`. -/
theorem aff_lit (b : Bool) (t : ℕ) :
    Aff (fun R : Fin ℓ → F => if b then co R t else 1 - co R t) ∧
      Supp (fun R : Fin ℓ → F => if b then co R t else 1 - co R t) {t} := by
  cases b
  · simp only [Bool.false_eq_true, if_false]
    exact ⟨(Aff.const 1).sub (aff_co t), by simpa using (supp_const (ℓ := ℓ) 1).sub (supp_co t)⟩
  · simp only [if_true]; exact ⟨aff_co t, supp_co t⟩

/-- A function of one coordinate reads only that coordinate. -/
theorem supp_fun (t : ℕ) (g : F → F) : Supp (fun R : Fin ℓ → F => g (co R t)) {t} := fun i hi R x => by
  simp only [co_update]; rw [if_neg (by simpa using hi)]

/-! ### Selectors -/

/-- Sums of `eq(r, y)` over the low `j` row bits by residue `x` mod 3
(`Air.residues`, slots `3 j + x`). -/
def tab3 (r : ℕ → F) : ℕ → ℕ → F
  | 0, x => if x = 0 then 1 else 0
  | j + 1, x => tab3 r j x + r j * (tab3 r j ((x + 2 - j % 2) % 3) - tab3 r j x)

/-- The same mod 2 (slots `36 + 3 j + x`). -/
def tab2 (r : ℕ → F) : ℕ → ℕ → F
  | 0, x => if x = 0 then 1 else 0
  | _ + 1, x => if x = 0 then 1 - r 0 else if x = 1 then r 0 else 0

/-- The residue table of modulus `m` read by `prefixSums`. -/
def tabm (r : ℕ → F) (m j x : ℕ) : F := if m = 3 then tab3 r j x else tab2 r j x

/-- `eq` of the row bits above `j` of `x`. -/
def hiEq (R : Fin ℓ → F) (x j : ℕ) : F :=
  ∏ t ∈ Ico (j + 1) 11, if x.testBit t then co R t else 1 - co R t

/-- `Air.prefixSums x m`, part `t < 3`: sum of `eq(R, y)` over rows `y < x`
with `y ≡ t (mod m)`. -/
def pre (R : Fin ℓ → F) (x m t : ℕ) : F :=
  ∑ j ∈ range 11, if x.testBit j then
    hiEq R x j * (1 - co R j) * tabm (co R) m j (((m - 1) * (x >>> (j + 1) <<< (j + 1)) + t) % m)
  else 0

/-- `Air.prefixSums x m`, last part: `eq(R, x)`. -/
def preE (R : Fin ℓ → F) (x : ℕ) : F := ∏ t ∈ range 11, if x.testBit t then co R t else 1 - co R t

/-- The rows of `Air.selectors` in each mode. -/
def rowsOf (mode : ℕ) : ℕ := if mode = 0 then 0x7cb7a977d77c4ac13a else 0x7d87ba7927914f119a

/-- Prefix sum `n` of `Air.selectors` (`C.pre n`). -/
def preN (mode : ℕ) (R : Fin ℓ → F) (n : ℕ) : F :=
  let i := n / 4
  let x := (rowsOf mode >>> (12 * i)) &&& 2047
  if n % 4 = 3 then preE R x else pre R x (3 - i / 3) (n % 4)

/-- **Selector `k`** (`C.sel k`). -/
def selF (mode : ℕ) (R : Fin ℓ → F) : ℕ → F
  | 0 => preN mode R 8
  | 1 => preN mode R 9
  | 2 => preN mode R 10 + preN mode R 11
  | 3 => preN mode R 2
  | 4 => preN mode R 10 - (preN mode R 2 + preN mode R 3)
  | 5 => (preN mode R 6 + preN mode R 7) - (preN mode R 2 + preN mode R 3)
  | 6 => (preN mode R 10 + preN mode R 11) - (preN mode R 6 + preN mode R 7)
  | 7 => preN mode R 10 - preN mode R 6
  | 8 => preN mode R (17 - mode) - preN mode R (13 - mode)
  | 9 => preN mode R (21 - mode) - preN mode R (17 - mode)
  | 10 => preN mode R (16 + mode) - preN mode R (12 + mode)
  | 11 => preN mode R (20 + mode) - preN mode R (16 + mode)
  | _ => 0

theorem tab3_aff : ∀ j x, Aff (fun R : Fin ℓ → F => tab3 (co R) j x) ∧
    Supp (fun R : Fin ℓ → F => tab3 (co R) j x) (range j)
  | 0, x => by
    simp only [tab3]
    exact ⟨Aff.const _, (supp_const _).mono (by simp)⟩
  | j + 1, x => by
    obtain ⟨a1, s1⟩ := tab3_aff j x
    obtain ⟨a2, s2⟩ := tab3_aff j ((x + 2 - j % 2) % 3)
    simp only [tab3]
    have hd : Disjoint ({j} : Finset ℕ) (range j ∪ range j) := by simp
    refine ⟨a1.add (aff_mulS (aff_co j) (a2.sub a1) (supp_co j) (s2.sub s1) hd), ?_⟩
    exact (s1.add ((supp_co j).mul (s2.sub s1))).mono (by
      intro t; simp only [mem_union, mem_range, mem_singleton]; omega)

theorem tab2_aff : ∀ j x, Aff (fun R : Fin ℓ → F => tab2 (co R) j x) ∧
    Supp (fun R : Fin ℓ → F => tab2 (co R) j x) (range j)
  | 0, x => by
    simp only [tab2]
    exact ⟨Aff.const _, (supp_const _).mono (by simp)⟩
  | j + 1, x => by
    simp only [tab2]
    have s0 : ({0} : Finset ℕ) ⊆ range (j + 1) := by simp
    split_ifs
    · exact ⟨(Aff.const 1).sub (aff_co 0), ((supp_const 1).sub (supp_co 0)).mono (by simpa using s0)⟩
    · exact ⟨aff_co 0, (supp_co 0).mono s0⟩
    · exact ⟨Aff.const 0, (supp_const 0).mono (by simp)⟩

theorem tabm_aff (m j x : ℕ) : Aff (fun R : Fin ℓ → F => tabm (co R) m j x) ∧
    Supp (fun R : Fin ℓ → F => tabm (co R) m j x) (range j) := by
  unfold tabm; split_ifs
  · exact tab3_aff j x
  · exact tab2_aff j x

theorem hiEq_aff (x j : ℕ) : Aff (fun R : Fin ℓ → F => hiEq R x j) ∧
    Supp (fun R : Fin ℓ → F => hiEq R x j) (Ico (j + 1) 11) :=
  aff_prod _ _ fun t _ => aff_lit _ t

theorem pre_aff (x m t : ℕ) : Aff (fun R : Fin ℓ → F => pre R x m t) := by
  unfold pre
  refine Aff.sum _ fun j _ => ?_
  split_ifs
  · obtain ⟨a1, s1⟩ := hiEq_aff (ℓ := ℓ) x j
    obtain ⟨a3, s3⟩ := tabm_aff (ℓ := ℓ) m j (((m - 1) * (x >>> (j + 1) <<< (j + 1)) + t) % m)
    have a2 : Aff (fun R : Fin ℓ → F => 1 - co R j) := (Aff.const 1).sub (aff_co j)
    have s2 : Supp (fun R : Fin ℓ → F => 1 - co R j) {j} := by
      simpa using (supp_const (ℓ := ℓ) 1).sub (supp_co j)
    have a12 := aff_mulS a1 a2 s1 s2 (by simp)
    refine aff_mulS a12 a3 (s1.mul s2) s3 ?_
    rw [disjoint_left]; intro u hu; simp only [mem_union, mem_Ico, mem_singleton] at hu
    simp only [mem_range]; omega
  · exact Aff.const 0

theorem preE_aff (x : ℕ) : Aff (fun R : Fin ℓ → F => preE R x) :=
  (aff_prod _ _ fun t _ => aff_lit (ℓ := ℓ) _ t).1

theorem preN_aff (mode n : ℕ) : Aff (fun R : Fin ℓ → F => preN mode R n) := by
  unfold preN; dsimp only; split_ifs
  · exact preE_aff _
  · exact pre_aff _ _ _

/-- **Every selector is affine in the point.** -/
theorem selF_aff (mode k : ℕ) : Aff (fun R : Fin ℓ → F => selF mode R k) := by
  have q := preN_aff (ℓ := ℓ) mode
  match k with
  | 0 => exact q _
  | 1 => exact q _
  | 2 => exact (q _).add (q _)
  | 3 => exact q _
  | 4 => exact (q _).sub ((q _).add (q _))
  | 5 => exact ((q _).add (q _)).sub ((q _).add (q _))
  | 6 => exact ((q _).add (q _)).sub ((q _).add (q _))
  | 7 => exact (q _).sub (q _)
  | 8 => exact (q _).sub (q _)
  | 9 => exact (q _).sub (q _)
  | 10 => exact (q _).sub (q _)
  | 11 => exact (q _).sub (q _)
  | _ + 12 => exact Aff.const (0 : F)

/-! ### Row kernels -/

/-- Equal bits, a carry in and a carry out at bit `b` (`ker b`, `10 + b`,
`20 + b`). -/
def same (r c : ℕ → F) (b : ℕ) : F := 1 + 2 * (r b * c b) - (r b + c b)
def up (r c : ℕ → F) (b : ℕ) : F := c b - r b * c b
def down (r c : ℕ → F) (b : ℕ) : F := r b - r b * c b

/-- The carry recurrence of `kernels` for shift `k`: after `b` bits, without
(`false`) and with (`true`) a carry. -/
def kd (k : ℕ) (r c : ℕ → F) : ℕ → Bool → F
  | 0, h => if h then 0 else 1
  | b + 1, false => if k.testBit b then kd k r c b false * up r c b
      else kd k r c b false * same r c b + kd k r c b true * up r c b
  | b + 1, true => if k.testBit b then kd k r c b false * down r c b + kd k r c b true * same r c b
      else kd k r c b true * down r c b

/-- **The row kernel** of shift `k` in row block `h` (`ker (32 + 2 i + h)`):
`sum_y eq(r, y) eq(c, y + k)` over the rows `y` of the eleven-bit block. -/
def kern (k : ℕ) (r c : ℕ → F) (h : Bool) : F :=
  if h then r 10 * kd k r c 10 false + (1 - r 10) * kd k r c 10 true
  else (1 - r 10) * kd k r c 10 false

theorem kd_aff (k : ℕ) (c : ℕ → F) : ∀ b h, Aff (fun R : Fin ℓ → F => kd k (co R) c b h) ∧
    Supp (fun R : Fin ℓ → F => kd k (co R) c b h) (range b)
  | 0, h => by
    simp only [kd]
    exact ⟨Aff.const _, (supp_const _).mono (by simp)⟩
  | b + 1, h => by
    obtain ⟨a0, s0⟩ := kd_aff k c b false
    obtain ⟨a1, s1⟩ := kd_aff k c b true
    have aS : Aff (fun R : Fin ℓ → F => same (co R) c b) ∧ Supp (fun R : Fin ℓ → F => same (co R) c b) {b} :=
      ⟨((Aff.const 1).add ((aff_mulC (aff_co b) (c b)).cmul 2)).sub ((aff_co b).add (Aff.const _)),
        supp_fun b (fun y => 1 + 2 * (y * c b) - (y + c b))⟩
    have aU : Aff (fun R : Fin ℓ → F => up (co R) c b) ∧ Supp (fun R : Fin ℓ → F => up (co R) c b) {b} :=
      ⟨(Aff.const _).sub (aff_mulC (aff_co b) _), supp_fun b (fun y => c b - y * c b)⟩
    have aD : Aff (fun R : Fin ℓ → F => down (co R) c b) ∧ Supp (fun R : Fin ℓ → F => down (co R) c b) {b} :=
      ⟨(aff_co b).sub (aff_mulC (aff_co b) _), supp_fun b (fun y => y - y * c b)⟩
    have hd : Disjoint (range b) {b} := by simp
    have sub : range b ∪ {b} ⊆ range (b + 1) := by intro t; simp; omega
    cases h <;> simp only [kd] <;> split_ifs
    · exact ⟨aff_mulS a0 aU.1 s0 aU.2 hd, (s0.mul aU.2).mono sub⟩
    · exact ⟨(aff_mulS a0 aS.1 s0 aS.2 hd).add (aff_mulS a1 aU.1 s1 aU.2 hd),
        ((s0.mul aS.2).add (s1.mul aU.2)).mono (by rw [union_self]; exact sub)⟩
    · exact ⟨(aff_mulS a0 aD.1 s0 aD.2 hd).add (aff_mulS a1 aS.1 s1 aS.2 hd),
        ((s0.mul aD.2).add (s1.mul aS.2)).mono (by rw [union_self]; exact sub)⟩
    · exact ⟨aff_mulS a1 aD.1 s1 aD.2 hd, (s1.mul aD.2).mono sub⟩

/-- **The kernel is affine in the point.** -/
theorem kern_aff (k : ℕ) (c : ℕ → F) (h : Bool) : Aff (fun R : Fin ℓ → F => kern k (co R) c h) := by
  obtain ⟨a0, s0⟩ := kd_aff (ℓ := ℓ) k c 10 false
  obtain ⟨a1, s1⟩ := kd_aff (ℓ := ℓ) k c 10 true
  have hd : Disjoint ({10} : Finset ℕ) (range 10) := by simp
  have h1 : Supp (fun R : Fin ℓ → F => 1 - co R 10) {10} := by
    simpa using (supp_const (ℓ := ℓ) 1).sub (supp_co 10)
  have a1' : Aff (fun R : Fin ℓ → F => 1 - co R 10) := (Aff.const 1).sub (aff_co 10)
  unfold kern; cases h <;> simp only [Bool.false_eq_true, if_false, if_true]
  · exact aff_mulS a1' a0 h1 s0 hd
  · exact (aff_mulS (aff_co 10) a0 (supp_co 10) s0 hd).add (aff_mulS a1' a1 h1 s1 hd)

/-! ### Openings -/

/-- The row of the low bits of a Boolean row vector. -/
def rowNum {k : ℕ} (b : Rows k) : ℕ := ∑ t : Fin k, if b t then 2 ^ (t : ℕ) else 0

/-- Column of opening `i`. -/
def colOf (i : ℕ) : ℕ := if i < 64 then i else if i < 80 then i - 64 else if i < 84 then i - 26 else i - 36

/-- Row shift of opening `i`. -/
def kOf (i : ℕ) : ℕ := if i < 64 then 0 else if i < 84 then 1 else 3

/-- The Boolean coins of a row. -/
def bitsF (row : ℕ) (t : ℕ) : F := if row.testBit t then 1 else 0

/-- **The weight table of opening `i` at point `R`**: entry `(b, j)` is the
trace slot `rowNum b + 32 j`, of row `slot % 2048` and column `slot / 2048`. -/
def Op (R : Fin ℓ → F) (i : ℕ) (b : Rows 5) (j : Fin 4096) : F :=
  let s := rowNum b + 32 * (j : ℕ)
  if s / 2048 = colOf i then kern (kOf i) (co R) (bitsF (s % 2048)) ((s % 2048).testBit 10) else 0

/-- **Openings are affine in the point.** -/
theorem ipOp_aff (i : ℕ) (c : Rows 5 → Fin 4096 → F) :
    Aff (fun R : Fin ℓ → F => ip (Op R i) c) := by
  unfold ip
  refine Aff.sum _ fun b _ => Aff.sum _ fun j _ => aff_mulC ?_ _
  unfold Op; dsimp only; split_ifs
  · exact kern_aff _ _ _
  · exact Aff.const 0

/-! ### Flattening -/

/-- Rows of five bits as numbers below 32. -/
def rowsEquiv : Rows 5 ≃ Fin 32 :=
  (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm).trans finFunctionFinEquiv

theorem rowsEquiv_val (b : Rows 5) : (rowsEquiv b : ℕ) = rowNum b := by
  rw [rowsEquiv, Equiv.trans_apply, finFunctionFinEquiv_apply, rowNum]
  refine sum_congr rfl fun t _ => ?_
  cases h : b t <;> simp [Equiv.arrowCongr_apply, h, finTwoEquiv]

/-- **The flattening** `(i, j) ↦ rowNum i + 32 j`. -/
def fl : Rows 5 × Fin 128 ≃ Fin 4096 :=
  ((Equiv.prodCongr rowsEquiv (Equiv.refl _)).trans (Equiv.prodComm _ _)).trans finProdFinEquiv

theorem fl_val (b : Rows 5) (j : Fin 128) : (fl (b, j) : ℕ) = rowNum b + 32 * (j : ℕ) := by
  simp [fl, finProdFinEquiv, rowsEquiv_val]

end Refine.Sel

end
