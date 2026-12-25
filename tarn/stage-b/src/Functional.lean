import Layout
open Tarn.Surface
open scoped Tarn.Surface.WordOps
open Tarn (choose weq wlt wiszero)
set_option maxRecDepth 32000

namespace StageB.Functional

-- Every contract has its own copies of the small frames.
@[internal] def mul (a b : Nat) := times a b
@[internal] def scale (a x : Nat) := times1 a x
@[internal] def dot2 (a b c d : Nat) := sum2 a b c d
@[internal] def pinAt (i : Nat) : Pure Nat := fun _ => pure pins[i % 174]!

-- One level of an eq table at base in the pack region: from size entries v
-- to v (1-x), then v x. A level adds at most p to the limbs of an entry.
@[internal] def double (input : Array Nat) (base size x : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let n := size &&& 31
    let xa := fixA x
    let xb := fixB x
    let xc := fixC x
    let xd := fixD x
    let xe := fixE x
    let xf := fixF x
    for i in [0:n] do
      let r := s[T.pack 0 + ((base + i) &&& 63)]
      let a := r >>> 160
      let b := (r >>> 80) &&& low
      let c := r &&& low
      let u := a*xa + b*xc + c*xe
      let v := a*xb + b*xd + c*xf
      let e := join (limb0 u % p) (limb1 u v % p) (limb2 v % p)
      s[T.pack 0 + ((base + n + i) &&& 63)] := e
      s[T.pack 0 + ((base + i) &&& 63)] := less r e
    return s

-- eq over the ten low row bits at the BEEP coins as two tables of five bits:
-- the low bits at pack 0..31 and the high bits at pack 32..63. A loop of one
-- turn around a call keeps the length of the array known in a loop.
@[internal] def rowTable (input : Array Nat) (_k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    s[T.pack 0] := one
    s[T.pack 32] := one
    for b in [0:10] do
      for _ in [0:1] do
        s ← double s (32 * (b / 5)) (1 <<< (b % 5)) s[T.coins b]
    return s

-- sum_c delta^(c-first) T(h, c) over the count columns before column last,
-- by Horner steps.
@[internal] def inner (s : Array Nat) (d cell count : Nat) : Pure Nat := tarn_do
  unchecked do
    let da := fixA d
    let db := fixB d
    let dc := fixC d
    let dd := fixD d
    let de := fixE d
    let df := fixF d
    let mut a0 := 0
    let mut a1 := 0
    let mut a2 := 0
    for i in [0:(count &&& 31)] do
      let r := s[T.poly 0 + ((cell - 2*i) &&& 127)]
      let u := a0*da + a1*dc + a2*de
      let v := a0*db + a1*dd + a2*df
      a0 := (limb0 u + (r >>> 160)) % p
      a1 := (limb1 u v + ((r >>> 80) &&& low)) % p
      a2 := (limb2 v + (r &&& low)) % p
    return join a0 a1 a2

-- The prefix sum before column last from the one count columns earlier.
@[internal] def segment (input : Array Nat) (last count : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let d := s[T.delta]
    let weight := s[T.dp 0 + ((last-count) &&& 63)]
    let at0 := 2*(last-1)
    let v0 ← inner s d at0 count
    let v1 ← inner s d (at0+1) count
    let to := 2*(last &&& 127) % 131
    let src := 2*(last-count) % 131
    s[T.sum 0 + to] := s[T.sum 0 + src] + mul weight v0
    s[T.sum 1 + to] := s[T.sum 1 + src] + mul weight v1
    return s

-- delta^c at dp c, and prefix sums of the final polynomial T(h, c) =
-- poly[h + 2 c] at row block h (rows of 1024) and column c:
-- sum_(c < n) delta^c T(h, c) at sum (2 n + h), for the n below. The digit
-- sums of 4^i T(1, 15+i) over i < n sit at sum (132 + n).
@[internal] def columnSums (input : Array Nat) (_k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let d := s[T.delta]
    let mut w := one
    let n := (s.size - (T.size-65)) &&& 127
    let top := s.size - (T.size - T.dp 65)
    for c in [0:n] do
      s[top - (n-c)] := w
      w := times w d
    for h in [0:2] do
      s[T.sum h] := 0
    -- Runs end at columns 8, 12, 16, 32, 48, 53, 54, 58 and 64.
    for i in [0:9] do
      for _ in [0:1] do
        s ← segment s ((0x403a36353020100c08 >>> (8*i)) &&& 127) ((0x60401051010040408 >>> (8*i)) &&& 31)
    let mut v := 0
    s[T.sum 132] := 0
    for i in [0:32] do
      v := v + times1 s[T.poly (31+2*i)] (1 <<< (2*i))
      s[T.sum (133+i)] := v
    return s

-- Weighted terms of the pins from delta^89, then the Stage A zerocheck, the
-- WHIR chain and the final polynomial. Every permutation block outside the
-- chains sits below row 512, where the four rate cells are q. A pin cell
-- holds its row modulo 512: the last two pins sit in row block 1, at rows
-- 1536 and up.
@[internal] def claimTerms (input : Array Nat) (mode w0 : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let d := s[T.delta]
    let mut acc := 0
    for i in [0:87] do
      let u := 86 - i
      let at0 ← pinAt (87*mode + u)
      if at0 != 0 then
        let col := at0 >>> 9
        let hi := wlt 84 u
        let mut x := s[T.poly (hi + 2*col)]
        if (u > 18) && (u < 77) then
          x := x + mulU (s[T.poly (2*col+2)] + mulU s[T.poly (2*col+4)])
        let g := times s[T.pack 0 + (((at0 &&& 511) + 512*hi) &&& 31)] s[T.pack 32 + ((((at0 &&& 511) + 512*hi) >>> 5) &&& 31)]
        acc := sum2 acc d g x
    acc := mul acc (mul s[T.dp 64] s[T.dp 25])
    let q0 := triple s[T.poly 0] s[T.poly 2] s[T.poly 4]
    let q1 := triple s[T.poly 6] s[T.poly 8] s[T.poly 10]
    let q2 := triple s[T.poly 12] s[T.poly 14] s[T.poly 16]
    let q3 := triple s[T.poly 18] s[T.poly 20] s[T.poly 22]
    s[T.rate 0] := q0
    s[T.rate 1] := q1
    s[T.rate 2] := q2
    s[T.rate 3] := q3
    -- Message j holds coefficients (1 - 2 r, r^2 - r, .., r^8 - r).
    let all := q0+q1+q2+q3
    let mut after := w0
    for i in [0:12] do
      let j := 11 - i
      let r := s[T.pub (pZ + j)]
      let h := q0 + times r (q1 + times r (q2 + times r q3))
      let r2 := times r r
      let lo := q0 + times r (sub h (all+2*q0))
      let hi := times r (sub (times (times r2 r2) h) all)
      let row := 3*(6+mode+2*j)
      let g0 := times s[T.pack 0 + (row &&& 31)] s[T.pack 32 + ((row >>> 5) &&& 31)]
      let g1 := times s[T.pack 0 + ((row+3) &&& 31)] s[T.pack 32 + (((row+3) >>> 5) &&& 31)]
      acc := acc + times after (sum2 g0 lo g1 hi)
      after := times after r
    -- Private rho terms. The public layout stores rho = 0.
    let g18 := times s[T.pack 18] s[T.pack 32]
    let g93 := times s[T.pack 29] s[T.pack 34]
    acc := acc + mul (mul q0 s[T.pub pRho]) (sub (mul after g18) (mul w0 g93))
    let w1 := mul w0 d
    let mut mu := w1
    let mut mu5 := 0
    let mut mu9 := 0
    let k2 := scale (3*q0+q1) half
    let k1 := scale (7*q0+q1) half
    for ii in [0:((16 + mode) &&& 31)] do
      let i := 15 + mode - ii
      let c := s[T.pub (pCoins + i)]
      let g := times s[T.pack 0 + ((3*foldOf mode i) &&& 31)] s[T.pack 32 + (((3*foldOf mode i) >>> 5) &&& 31)]
      acc := acc + mul (mul mu g) (q0 + mul c (sub (mul c k2) k1))
      mu := mul mu (mul c (sub (2*one) c))
      mu5 := mu5 + mu*weq i 5
      mu9 := mu9 + mu*weq i 9
    -- The OOD answer. The shift queries of both rounds follow in queryTerms.
    let g0 := s[T.pub pGamma]
    let gr := times s[T.pack 0 + ((3*(root1Of mode + 1)) &&& 31)] s[T.pack 32 + (((3*(root1Of mode + 1)) >>> 5) &&& 31)]
    acc := acc + mul (mul (mul mu5 g0) gr) q0
    let fold := triple s[T.poly 109] s[T.poly 111] s[T.poly 113]
    s[T.row 40] := mu5
    s[T.row 41] := mu9
    s[T.row 42] := mul (mul w1 s[T.pub pV]) fold
    -- Private mask terms of the initial claim.
    let b2 := mul s[T.pub pBeta] s[T.pub pBeta]
    let b4 := mul b2 b2
    acc := acc + mode*mul (mul (mul mu q0) (mul b4 b4)) (g18 + mul g93 s[T.pub pEta])
    -- Final coefficients: the low two index bits pick a rate cell, the
    -- others a permutation block.
    let x0 := s[T.pub (pCoins + 9)]
    let lo := q0 + mul x0 (sub q1 q0)
    let hi := q2 + mul x0 (sub q3 q2)
    s[T.eq 0] := mul (mul w1 d) (lo + mul s[T.pub (pCoins + 10)] (sub hi lo))
    let mut size := 1
    for b in [0:((5 + mode) &&& 7)] do
      let x := s[T.pub (pCoins + 11 + b)]
      for i in [0:(size &&& 63)] do
        let v := s[T.eq i]
        let m := times v x
        s[T.eq (i+size)] := m
        s[T.eq i] := sub v m
      size := size <<< 1
    for i in [0:(size &&& 127)] do
      let g := times s[T.pack 0 + ((3*(finalOf mode + i)) &&& 31)] s[T.pack 32 + (((3*(finalOf mode + i)) >>> 5) &&& 31)]
      acc := acc + times s[T.eq i] g
    s[T.value] := s[T.value] + acc
    return s

-- Query copies, answers, coset points and index lanes, then the work rows.
-- With W the running weight, S = delta^lanes and four claims after the copy,
-- query j contributes W times
--   g[fold] (copy + S fold value) - sum_b delta^(12 b) g[chain b] rates
--   - S g[shift] answer + S delta (g[term] point - g[leaf] point')
--   + S delta^2 (g[draw] draw - g[term] digits)
--   + S delta^3 (g[top] rem - g[term] digits').
-- The row slots hold the constant cell of every such row: draws 0..3 by
-- lane, then by row block h < 2 rem 4 + h, point' 8 + h, answers 12..15 by
-- lane, chain b 16 + 4 b + h.
-- The same rows carry the powers of the round batching coin, for the shift
-- answers and the fold values of the WHIR chain.
@[internal] def queryTerms (input : Array Nat) (mode w0 : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let d2 := s[T.dp 2]
    let levels := 11 + mode
    let value := triple s[T.poly 107] s[T.poly 109] s[T.poly 111]
    let mut w := w0
    let mut acc := 0
    let mut row := 3*nP mode
    let mut f := nT mode
    for r in [0:2] do
      let e := 32 + 16*r
      let skip := s[T.dp e]
      let s1 := s[T.dp (e+1)]
      let s2 := s[T.dp (e+2)]
      let s3 := s[T.dp (e+3)]
      for h in [0:4] do
        s[T.row h] := mul s2 s[T.poly (64 + 6*h)]
        s[T.row (12+h)] := mul skip s[T.rate h]
      for h in [0:2] do
        s[T.row (4+h)] := mul s3 s[T.poly (96 + h)]
        s[T.row (8+h)] := mul s1 s[T.poly (102 + h)]
        for b in [0:4] do
          s[T.row (16+4*b+h)] := mul s[T.dp (12*b)] s[T.sum (choose (weq (b+4*r) 2) 16 24 + h)]
      let atFold := s[T.sum (65 + 32*r)] + mul skip value
      let atTerm := wsub (mul s1 s[T.poly 1]) (mul s2 s[T.sum 164] + mul s3 s[T.sum (132+levels)])
      let mut draw := 4*nonceOf mode r + 1
      let gamma := s[T.pub (pGamma + r)]
      let mut power := choose r gamma (mul gamma gamma)
      let mut shifts := 0
      let mut folds := 0
      for j in [0:((qOf mode r) &&& 31)] do
        let leaf := 3*(f + levels + 2 + r) + 2
        let top := 3*f+2
        let gs := times s[T.pack 0 + ((3*(shiftOf mode r + j/4)) &&& 31)] s[T.pack 32 + (((3*(shiftOf mode r + j/4)) >>> 5) &&& 31)]
        let gt := times s[T.pack 0 + ((row+1) &&& 31)] s[T.pack 32 + (((row+1) >>> 5) &&& 31)]
        shifts := shifts + mul (mul power gs) s[T.rate (j &&& 3)]
        folds := folds + mul power gt
        power := mul power gamma
        let b0 := 3*f
        let b1 := b0+3
        let b2 := b0+6
        let b3 := b0+9
        let gl := times s[T.pack 0 + (leaf &&& 31)] s[T.pack 32 + ((leaf >>> 5) &&& 31)]
        let e0 := times s[T.pack 0 + (b0 &&& 31)] s[T.pack 32 + ((b0 >>> 5) &&& 31)]
        let e1 := times s[T.pack 0 + (b1 &&& 31)] s[T.pack 32 + ((b1 >>> 5) &&& 31)]
        let e2 := times s[T.pack 0 + (b2 &&& 31)] s[T.pack 32 + ((b2 >>> 5) &&& 31)]
        let e3 := times s[T.pack 0 + (b3 &&& 31)] s[T.pack 32 + ((b3 >>> 5) &&& 31)]
        let gw := times s[T.pack 0 + (row &&& 31)] s[T.pack 32 + ((row >>> 5) &&& 31)]
        let gd := times s[T.pack 0 + ((3*(draw/4)+2) &&& 31)] s[T.pack 32 + (((3*(draw/4)+2) >>> 5) &&& 31)]
        let gp := times s[T.pack 0 + (top &&& 31)] s[T.pack 32 + ((top >>> 5) &&& 31)]
        let mut m := dot2 gl s[T.row (8 + ((leaf >>> 10) &&& 1))] gs s[T.row (12 + (j &&& 3))]
        m := m + dot2 e0 s[T.row (16 + ((b0 >>> 10) &&& 1))] e1 s[T.row (20 + ((b1 >>> 10) &&& 1))]
        m := m + dot2 e2 s[T.row (24 + ((b2 >>> 10) &&& 1))] (r*e3) s[T.row (28 + ((b3 >>> 10) &&& 1))]
        let v := dot2 gw atFold gt atTerm +
          dot2 gd s[T.row (draw &&& 3)] gp s[T.row (4 + ((top >>> 10) &&& 1))]
        acc := acc + mul w (sub v m)
        w := mul w (mul s3 s[T.delta])
        row := row+2
        draw := draw+1
        f := f + levels + 3 + r
      acc := acc + mul s[T.row (40+r)] shifts + (mul s[T.row 42] (sub 0 folds))
      let gn := times s[T.pack 0 + ((3*nonceOf mode r + 2) &&& 31)] s[T.pack 32 + (((3*nonceOf mode r + 2) >>> 5) &&& 31)]
      let gt := times s[T.pack 0 + ((row+1) &&& 31)] s[T.pack 32 + (((row+1) >>> 5) &&& 31)]
      let v := mul gn s[T.poly 64]
      acc := acc + mul w (v + mul gt (sub (mul s[T.delta] s[T.sum (choose mode 143 (141-r))]) s[T.sum 164]))
      w := mul w d2
      row := row+2
    s[T.value] := s[T.value] + acc
    return s

-- sum_y eq(point, y) eq(coins, y + k) over the rows of each high block, for
-- k = 0, 1, 3 at ker 32, 34 and 36. The factors of the ten low bits are
-- shared: equal bits at ker b, a carry in at 10 + b and a carry out at 20 + b.
@[internal] def kernels (input : Array Nat) (_k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    for b in [0:10] do
      let r := s[T.point b]
      let c := s[T.coins b]
      let rc := times r c
      s[T.ker b] := sub (one+2*rc) (r+c)
      s[T.ker (10+b)] := sub c rc
      s[T.ker (20+b)] := sub r rc
    let r10 := s[T.point 10]
    let e0 := sub one r10
    for i in [0:3] do
      let k := (0x310 >>> (4*i)) &&& 3
      let mut d0 := one
      let mut d1 := 0
      for b in [0:10] do
        let same := s[T.ker b]
        let up := s[T.ker (10+b)]
        let down := s[T.ker (20+b)]
        if (k >>> b) &&& 1 == 0 then
          d0 := sum2 d0 same d1 up
          d1 := times d1 down
        else
          d1 := sum2 d0 down d1 same
          d0 := times d0 up
      s[T.ker (32+2*i)] := times e0 d0
      s[T.ker (33+2*i)] := sum2 r10 d0 e0 d1
    return s

-- The fields of P which the functional reads.
@[internal] def fields (input t : Array Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    -- Four words a turn. The first 96 words agree in both layouts.
    for i in [0:24] do
      let k := 4*i
      s[k &&& 124] := t[k &&& 124]
      s[1 + (k &&& 124)] := t[1 + (k &&& 124)]
      s[2 + (k &&& 124)] := t[2 + (k &&& 124)]
      s[3 + (k &&& 124)] := t[3 + (k &&& 124)]
    for i in [0:32] do
      let k := 4*i
      s[T.poly 0 + (k &&& 124)] := t[P.poly 0 + (k &&& 124)]
      s[T.poly 1 + (k &&& 124)] := t[P.poly 1 + (k &&& 124)]
      s[T.poly 2 + (k &&& 124)] := t[P.poly 2 + (k &&& 124)]
      s[T.poly 3 + (k &&& 124)] := t[P.poly 3 + (k &&& 124)]
    return s

-- The batched functional on the BEEP final polynomial: the openings through
-- their row kernels, the slot-zero claim, then every claim term. Openings
-- 64..79 are the next row of columns 0..15, 80..83 of columns 54..57, and
-- 84..88 read columns 48..52 three rows ahead. A run of columns is a
-- difference of prefix sums, so its weight is delta to the opening index
-- minus the column index. Runs on a private T, with the result in value.
@[internal] def project (input t : Array Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    for _ in [0:1] do
      s ← fields s t
    let mode := s[T.mode]
    for _ in [0:1] do
      s ← columnSums s mode
    for _ in [0:1] do
      s ← kernels s mode
    let mut total := 0
    let mut next := 0
    let mut near := 0
    let mut far := 0
    for h in [0:2] do
      total := total + mul s[T.ker (32+h)] s[T.sum (128+h)]
      next := next + mul s[T.ker (34+h)] s[T.sum (32+h)]
      near := near + mul s[T.ker (34+h)] (wsub s[T.sum (116+h)] s[T.sum (108+h)])
      far := far + mul s[T.ker (36+h)] (wsub s[T.sum (106+h)] s[T.sum (96+h)])
    s[T.value] := total + mul next s[T.dp 64] + mul near s[T.dp 26] + mul far s[T.dp 36]
    for _ in [0:1] do
      s ← rowTable s mode
    let g := times s[T.pack 0] s[T.pack 32]
    s[T.value] := s[T.value] + mul (mul s[T.slot] g) s[T.poly 0]
    let w := mul (mul s[T.dp 64] s[T.dp 64]) s[T.dp (45+3*mode)]
    for _ in [0:1] do
      s ← claimTerms s mode w
    for _ in [0:1] do
      s ← queryTerms s mode (mul w s[T.dp 3])
    return s

end StageB.Functional
