import Refine.Packed
import Layout
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The claim part of the batched functional (Phase B7c, Leg B)

`Functional.project` evaluates the batched round-0 functional on the final
polynomial: the 89 openings through their row kernels, then every linear
claim, each weighted by its power of `δ`. `claimsF` is the claim part, the
terms of `claimTerms`, `queryTerms` and the slot-zero claim, written over any
commutative `F`-algebra `R`:

* `δ : R` is the batching coin;
* `g a` is the row weight of row `a mod 1024` (`eq(ρ, a)` over the ten low row
  bits at the BEEP coins, `pack 0 (a) * pack 32 (a >> 5)`);
* `T q` is entry `q = h + 2 c` of the final polynomial (row block `h`,
  column `c`).

Over `R = F` it is what the verifier computes. Over `R = F[X]` with `δ = X`
its coefficient of `X^(89 + j)` is the weight of claim `j`, which is how
`Refine.Model` defines the claim tables. The layout functions (`nT`, `nP`,
`qOf`, `foldOf`, `root1Of`, `nonceOf`, `shiftOf`, `pinCell`) are those of
`Layout.lean`.
-/

namespace Refine.FunF

open Finset StageB

noncomputable section

variable {R : Type} [CommRing R] [Algebra F R]

local notation "↑ₐ" => algebraMap F R

/-- `a + u b + u^2 c`. -/
def trip (a b c : R) : R := a + ↑ₐ u * b + ↑ₐ (u ^ 2) * c

/-- The pin terms, highest pin first, by Horner steps in `δ`. -/
def pinsF (m : ℕ) (δ : R) (g T : ℕ → R) : R :=
  (List.range 87).foldl (fun acc i =>
    let v := 86 - i
    let cell := pinCell (87 * m + v)
    if cell = 0 then acc else
      let col := cell / 512
      let hi := if 84 < v then 1 else 0
      let x := T (hi + 2 * col) +
        (if 18 < v ∧ v < 77 then ↑ₐ u * T (2 * col + 2) + ↑ₐ (u ^ 2) * T (2 * col + 4) else 0)
      acc * δ + g ((cell % 512 + 512 * hi) % 1024) * x) 0

/-- The four rate cells. -/
def rate (T : ℕ → R) (k : ℕ) : R := trip (T (6 * k)) (T (6 * k + 2)) (T (6 * k + 4))

/-- A public as an element of `R`. -/
def pubR (pb : ℕ → F) (i : ℕ) : R := ↑ₐ (pb i)

/-- The Stage A zerocheck terms at `w = δ^(173 + 3 m)`. -/
def zeroF (m : ℕ) (pb : ℕ → F) (w : R) (g T : ℕ → R) : R :=
  let q := rate T
  let all := q 0 + q 1 + q 2 + q 3
  ∑ j ∈ range 12,
    let z : R := pubR pb (14 + j)
    let aft := w * ∏ j' ∈ Ico (j + 1) 12, (pubR pb (14 + j') : R)
    let h := q 0 + z * (q 1 + z * (q 2 + z * q 3))
    let lo := q 0 + z * (h - (all + 2 * q 0))
    let hi := z * (z ^ 4 * h - all)
    let row := 3 * (6 + m + 2 * j)
    aft * (g row * lo + g (row + 3) * hi)

/-- The private `ρ` term. -/
def rhoF (pb : ℕ → F) (w : R) (g T : ℕ → R) : R :=
  rate T 0 * pubR pb 13 * (w * (∏ j ∈ range 12, (pubR pb (14 + j) : R)) * g 18 - w * g 93)

/-- Stage A coin `i`. -/
def coinR (pb : ℕ → F) (i : ℕ) : R := pubR pb (30 + i)

/-- The running weight of the WHIR folds after `n` coins, from `w1`. -/
def muAt (m : ℕ) (pb : ℕ → F) (w1 : R) (n : ℕ) : R :=
  w1 * ∏ ii ∈ range n, (coinR pb (15 + m - ii) * (2 - coinR pb (15 + m - ii)))

/-- `1 / 2` as the verifier's base element. -/
def halfF : F := ((0x7fffffff80000001 : ℕ) : F)

/-- The WHIR fold terms of Stage A. -/
def foldsF (m : ℕ) (pb : ℕ → F) (w1 : R) (g T : ℕ → R) : R :=
  let q := rate T
  let k2 := (3 * q 0 + q 1) * ↑ₐ halfF
  let k1 := (7 * q 0 + q 1) * ↑ₐ halfF
  ∑ ii ∈ range (16 + m),
    let c := coinR pb (15 + m - ii)
    muAt m pb w1 ii * g (3 * foldOf m (15 + m - ii)) * (q 0 + c * (c * k2 - k1))

/-- The OOD answer, the private mask and the final coefficients. -/
def tailF (m : ℕ) (pb : ℕ → F) (δ w1 : R) (g T : ℕ → R) : R :=
  let q := rate T
  let mu5 := muAt m pb w1 (11 + m)
  let muE := muAt m pb w1 (16 + m)
  let β : R := pubR pb 29
  let x0 := coinR pb 9
  let lo := q 0 + x0 * (q 1 - q 0)
  let hi := q 2 + x0 * (q 3 - q 2)
  let eq0 := w1 * δ * (lo + coinR pb 10 * (hi - lo))
  mu5 * pubR pb 48 * g (3 * (root1Of m + 1)) * q 0 +
    (m : R) * (muE * q 0 * β ^ 8 * (g 18 + g 93 * pubR pb 26)) +
    ∑ i ∈ range (2 ^ (5 + m)),
      eq0 * (∏ b ∈ range (5 + m),
        if i.testBit b then coinR pb (11 + b) else 1 - coinR pb (11 + b)) * g (3 * (finalOf m + i))

/-- `claimTerms` without the pins: zerocheck, `ρ`, folds, OOD, mask and
final coefficients. -/
def stageAF (m : ℕ) (pb : ℕ → F) (δ : R) (g T : ℕ → R) : R :=
  let w := δ ^ (173 + 3 * m)
  zeroF m pb w g T + rhoF pb w g T + foldsF m pb (w * δ) g T + tailF m pb δ (w * δ) g T

/-! ### Query terms -/

/-- Prefix sums `sum_(c < n) δ^c T(h, c)`. -/
def colSum (δ : R) (T : ℕ → R) (n h : ℕ) : R := ∑ c ∈ range n, δ ^ c * T (h + 2 * c)

/-- Digit sums `sum_(i < n) 4^i T(1, 15 + i)`. -/
def digSum (T : ℕ → R) (n : ℕ) : R := ∑ i ∈ range n, ↑ₐ ((4 ^ i : ℕ) : F) * T (31 + 2 * i)

/-- Row weight of a row of any height: `eq` of its low ten bits. -/
def gg (g : ℕ → R) (a : ℕ) : R := g (a % 1024)

/-- Bit 10 of a row: its row block. -/
def blk (a : ℕ) : ℕ := a / 1024 % 2

/-- The row slots of round `r` (`T.row k`). -/
def rowv (m r : ℕ) (pb : ℕ → F) (δ w1 : R) (T : ℕ → R) (k : ℕ) : R :=
  let e := 32 + 16 * r
  if k < 4 then δ ^ (e + 2) * T (64 + 6 * k)
  else if k < 6 then δ ^ (e + 3) * T (96 + (k - 4))
  else if k < 8 then 0
  else if k < 10 then δ ^ (e + 1) * T (102 + (k - 8))
  else if k < 12 then 0
  else if k < 16 then δ ^ e * rate T (k - 12)
  else if k < 32 then
    let b := (k - 16) / 4
    δ ^ (12 * b) * colSum δ T (if b + 4 * r = 2 then 8 else 12) ((k - 16) % 4)
  else if k = 40 then muAt m pb w1 (11 + m)
  else if k = 41 then muAt m pb w1 (7 + m)
  else if k = 42 then w1 * pubR pb 68 * trip (T 109) (T 111) (T 113)
  else 0

/-- Start of round `r` among the query rows, weights and blocks. -/
def wStart (m r : ℕ) : ℕ := if r = 0 then 0 else 36 * qOf m 0 + 2
def rowStart (m r : ℕ) : ℕ := 3 * nP m + (if r = 0 then 0 else 2 * qOf m 0 + 2)
def fStart (m r : ℕ) : ℕ := nT m + (if r = 0 then 0 else qOf m 0 * (11 + m + 3))

/-- The terms of query `j` of round `r`, at the weight `w0 = δ^(176 + 3 m)`. -/
def queryF (m r : ℕ) (pb : ℕ → F) (δ w1 w0 : R) (g T : ℕ → R) (j : ℕ) : R :=
  let e := 32 + 16 * r
  let lev := 11 + m
  let rw := rowv m r pb δ w1 T
  let w := w0 * δ ^ (wStart m r + (e + 4) * j)
  let row := rowStart m r + 2 * j
  let f := fStart m r + (lev + 3 + r) * j
  let draw := 4 * nonceOf m r + 1 + j
  let atFold := colSum δ T (32 + 16 * r) 1 + δ ^ e * trip (T 107) (T 109) (T 111)
  let atTerm := δ ^ (e + 1) * T 1 - (δ ^ (e + 2) * digSum T 32 + δ ^ (e + 3) * digSum T lev)
  let leaf := 3 * (f + lev + 2 + r) + 2
  let top := 3 * f + 2
  let b0 := 3 * f
  let mm := gg g leaf * rw (8 + blk leaf) + gg g (3 * (shiftOf m r + j / 4)) * rw (12 + j % 4) +
    gg g b0 * rw (16 + blk b0) + gg g (b0 + 3) * rw (20 + blk (b0 + 3)) +
    gg g (b0 + 6) * rw (24 + blk (b0 + 6)) + (if r = 0 then 0 else gg g (b0 + 9) * rw (28 + blk (b0 + 9)))
  let v := gg g row * atFold + gg g (row + 1) * atTerm + gg g (3 * (draw / 4) + 2) * rw (draw % 4) +
    gg g top * rw (4 + blk top)
  w * (v - mm)

/-- The power of the round batching coin at query `j`. -/
def powR (r : ℕ) (pb : ℕ → F) (j : ℕ) : R :=
  let γ : R := pubR pb (48 + r)
  (if r = 0 then γ * γ else γ) * γ ^ j

/-- The end of round `r`: shift answers, fold values and the nonce row. -/
def roundEndF (m r : ℕ) (pb : ℕ → F) (δ w1 w0 : R) (g T : ℕ → R) : R :=
  let e := 32 + 16 * r
  let rw := rowv m r pb δ w1 T
  let Q := qOf m r
  let w := w0 * δ ^ (wStart m r + (e + 4) * Q)
  let row := rowStart m r + 2 * Q
  let shifts := ∑ j ∈ range Q, powR r pb j * gg g (3 * (shiftOf m r + j / 4)) * rate T (j % 4)
  let folds := ∑ j ∈ range Q, powR r pb j * gg g (rowStart m r + 2 * j + 1)
  rw (40 + r) * shifts + rw 42 * (0 - folds) +
    w * (gg g (3 * nonceOf m r + 2) * T 64 +
      gg g (row + 1) * (δ * digSum T (if m = 0 then 9 - r else 11) - digSum T 32))

/-- `queryTerms`. -/
def queriesF (m : ℕ) (pb : ℕ → F) (δ : R) (g T : ℕ → R) : R :=
  let w1 := δ ^ (174 + 3 * m)
  let w0 := δ ^ (176 + 3 * m)
  ∑ r ∈ range 2, ((∑ j ∈ range (qOf m r), queryF m r pb δ w1 w0 g T j) + roundEndF m r pb δ w1 w0 g T)

/-- **The claim part of the functional**: the slot-zero claim, the pins from
`δ^89`, the Stage A terms and the query terms. -/
def claimsF (m : ℕ) (pb : ℕ → F) (δ : R) (g T : ℕ → R) : R :=
  δ ^ 1768 * g 0 * T 0 + pinsF m δ g T * δ ^ 89 + stageAF m pb δ g T + queriesF m pb δ g T

end

end Refine.FunF
