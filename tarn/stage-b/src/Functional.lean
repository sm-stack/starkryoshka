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

-- One level of an eq table in the pack region: from size entries v to
-- v (1-x), then v x. A level adds at most p to the limbs of an entry.
@[internal] def double (input : Array Nat) (size x : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let n := size &&& 511
    let xa := fixA x
    let xb := fixB x
    let xc := fixC x
    let xd := fixD x
    let xe := fixE x
    let xf := fixF x
    for i in [0:n] do
      let r := s[T.pack 0 + (i &&& 511)]
      let a := r >>> 160
      let b := (r >>> 80) &&& low
      let c := r &&& low
      let u := a*xa + b*xc + c*xe
      let v := a*xb + b*xd + c*xf
      let e := join (limb0 u % p) (limb1 u v % p) (limb2 v % p)
      s[T.pack 0 + ((n+i) &&& 511)] := e
      s[T.pack 0 + (i &&& 511)] := less r e
    return s

-- eq over the nine low row bits at the WHIR coins, in the pack region. A loop
-- of one turn around a call keeps the length of the array known in a loop.
@[internal] def rowTable (input : Array Nat) (_k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    s[T.pack 0] := one
    for b in [0:9] do
      for _ in [0:1] do
        s ← double s (1 <<< b) s[T.coins b]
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
      let r := s[T.poly 0 + ((cell - 4*i) &&& 255)]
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
    let at0 := 4*(last-1)
    let v0 ← inner s d at0 count
    let v1 ← inner s d (at0+1) count
    let v2 ← inner s d (at0+2) count
    let v3 ← inner s d (at0+3) count
    let to := 4*(last &&& 127) % 257
    let src := 4*(last-count) % 257
    s[T.sum 0 + to] := s[T.sum 0 + src] + mul weight v0
    s[T.sum 1 + to] := s[T.sum 1 + src] + mul weight v1
    s[T.sum 2 + to] := s[T.sum 2 + src] + mul weight v2
    s[T.sum 3 + to] := s[T.sum 3 + src] + mul weight v3
    return s

-- delta^c at dp c, and prefix sums of the residual table T(h, c) at row
-- block h and column c: sum_(c < n) delta^c T(h, c) at sum (4 n + h), for the
-- n below. The digit sums of 4^i T(3, 15+i) over i < n sit at sum (260 + n).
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
    for h in [0:4] do
      s[T.sum h] := 0
    -- Runs end at columns 8, 12, 16, 32, 48, 53, 54, 58 and 64.
    for i in [0:9] do
      for _ in [0:1] do
        s ← segment s ((0x403a36353020100c08 >>> (8*i)) &&& 127) ((0x60401051010040408 >>> (8*i)) &&& 31)
    let mut v := 0
    s[T.sum 260] := 0
    for i in [0:32] do
      v := v + times1 s[T.poly (63+4*i)] (1 <<< (2*i))
      s[T.sum (261+i)] := v
    return s

-- Weighted terms of the pins from delta^89, then the Stage A zerocheck, the
-- WHIR chain and the final polynomial. Every permutation block outside the
-- chains sits below row 512, where the four rate cells are q.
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
        let mut x := s[T.poly (3*wlt 84 u + 4*col)]
        if (u > 18) && (u < 77) then
          x := x + mulU (s[T.poly (4*col+4)] + mulU s[T.poly (4*col+8)])
        acc := dot2 acc d s[T.pack (at0 &&& 511)] x
    acc := mul acc (mul s[T.dp 64] s[T.dp 25])
    let q0 := triple s[T.poly 0] s[T.poly 4] s[T.poly 8]
    let q1 := triple s[T.poly 12] s[T.poly 16] s[T.poly 20]
    let q2 := triple s[T.poly 24] s[T.poly 28] s[T.poly 32]
    let q3 := triple s[T.poly 36] s[T.poly 40] s[T.poly 44]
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
      let h := q0 + mul r (q1 + mul r (q2 + mul r q3))
      let r2 := mul r r
      let lo := q0 + mul r (sub h (all+2*q0))
      let hi := mul r (sub (mul (mul r2 r2) h) all)
      let row := 3*(6+mode+2*j)
      acc := acc + mul after (dot2 s[T.pack row] lo s[T.pack (row+3)] hi)
      after := mul after r
    -- Private rho terms. The public layout stores rho = 0.
    acc := acc + mul (mul q0 s[T.pub pRho]) (sub (mul after s[T.pack 18]) (mul w0 s[T.pack 93]))
    let w1 := mul w0 d
    let mut mu := w1
    let mut mu5 := 0
    let mut mu9 := 0
    let k2 := scale (3*q0+q1) half
    let k1 := scale (7*q0+q1) half
    for ii in [0:((16 + mode) &&& 31)] do
      let i := 15 + mode - ii
      let c := s[T.pub (pCoins + i)]
      acc := acc + mul (mul mu s[T.pack (3*foldOf mode i)]) (q0 + mul c (sub (mul c k2) k1))
      mu := mul mu (mul c (sub (2*one) c))
      mu5 := mu5 + mu*weq i 5
      mu9 := mu9 + mu*weq i 9
    -- The OOD answer. The shift queries of both rounds follow in queryTerms.
    let g0 := s[T.pub pGamma]
    acc := acc + mul (mul (mul mu5 g0) s[T.pack (3*(root1Of mode + 1))]) q0
    let f0 := s[T.poly 219]
    let fold := triple f0 s[T.poly 223] s[T.poly 227]
    s[T.row 40] := mu5
    s[T.row 41] := mu9
    s[T.row 42] := mul (mul w1 s[T.pub pV]) fold
    -- Private mask terms of the initial claim.
    let b2 := mul s[T.pub pBeta] s[T.pub pBeta]
    let b4 := mul b2 b2
    acc := acc + mode*mul (mul (mul mu q0) (mul b4 b4)) (s[T.pack 18] + mul s[T.pack 93] s[T.pub pEta])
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
      acc := acc + times s[T.eq i] s[T.pack (3*(finalOf mode + i))]
    s[T.value] := s[T.value] + acc
    return s

-- Query copies, answers, coset points and index lanes, then the work rows.
-- With W the running weight, S = delta^lanes and four claims after the copy,
-- query j contributes W times
--   g[fold] (copy + S fold value) - sum_b delta^(12 b) g[chain b] rates
--   - S g[shift] answer + S delta (g[term] point - g[leaf] point')
--   + S delta^2 (g[draw] draw - g[term] digits)
--   + S delta^3 (g[top] rem - g[term] digits').
-- The row slots hold the constant cell of every such row, by row block h:
-- draws 0..3, rem 4 + h, point' 8 + h, answers 12..15, chain b 16 + 4 b + h.
-- The same rows carry the powers of the round batching coin, for the shift
-- answers and the fold values of the WHIR chain.
@[internal] def queryTerms (input : Array Nat) (mode w0 : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let d2 := s[T.dp 2]
    let levels := 11 + mode
    let value := triple s[T.poly 215] s[T.poly 219] s[T.poly 223]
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
        s[T.row h] := mul s2 s[T.poly (128 + 12*h)]
        s[T.row (4+h)] := mul s3 s[T.poly (192 + h)]
        s[T.row (8+h)] := mul s1 s[T.poly (204 + h)]
        s[T.row (12+h)] := mul skip s[T.rate h]
        for b in [0:4] do
          s[T.row (16+4*b+h)] := mul s[T.dp (12*b)] s[T.sum (choose (weq (b+4*r) 2) 32 48 + h)]
      let atFold := s[T.sum (131 + 64*r)] + mul skip value
      let atTerm := wsub (mul s1 s[T.poly 3]) (mul s2 s[T.sum 292] + mul s3 s[T.sum (260+levels)])
      let mut draw := 4*nonceOf mode r + 1
      let gamma := s[T.pub (pGamma + r)]
      let mut power := choose r gamma (mul gamma gamma)
      let mut shifts := 0
      let mut folds := 0
      for j in [0:((qOf mode r) &&& 31)] do
        let leaf := 3*(f + levels + 2 + r) + 2
        let top := 3*f+2
        let gs := s[T.pack (3*(shiftOf mode r + j/4))]
        let gt := s[T.pack ((row+1) &&& 511)]
        shifts := shifts + mul (mul power gs) s[T.rate (j &&& 3)]
        folds := folds + mul power gt
        power := mul power gamma
        let b0 := 3*f
        let b1 := b0+3
        let b2 := b0+6
        let b3 := b0+9
        let mut m := dot2 s[T.pack (leaf &&& 511)] s[T.row (8 + ((leaf >>> 9) &&& 3))] gs s[T.row (12 + (j &&& 3))]
        m := m + dot2 s[T.pack (b0 &&& 511)] s[T.row ((16 + (b0 >>> 9)) &&& 31)] s[T.pack (b1 &&& 511)] s[T.row ((20 + (b1 >>> 9)) &&& 31)]
        m := m + dot2 s[T.pack (b2 &&& 511)] s[T.row ((24 + (b2 >>> 9)) &&& 31)] (r*s[T.pack (b3 &&& 511)]) s[T.row ((28 + (b3 >>> 9)) &&& 31)]
        let v := dot2 s[T.pack (row &&& 511)] atFold gt atTerm +
          dot2 s[T.pack ((3*(draw/4)+2) &&& 511)] s[T.row (draw &&& 3)] s[T.pack (top &&& 511)] s[T.row (4 + ((top >>> 9) &&& 3))]
        acc := acc + mul w (sub v m)
        w := mul w (mul s3 s[T.delta])
        row := row+2
        draw := draw+1
        f := f + levels + 3 + r
      acc := acc + mul s[T.row (40+r)] shifts + (mul s[T.row 42] (sub 0 folds))
      let v := mul s[T.pack (3*nonceOf mode r + 2)] s[T.poly 128]
      acc := acc + mul w (v + mul s[T.pack ((row+1) &&& 511)] (sub (mul s[T.delta] s[T.sum (choose mode 271 (269-r))]) s[T.sum 292]))
      w := mul w d2
      row := row+2
    s[T.value] := s[T.value] + acc
    return s

-- sum_y eq(point, y) eq(coins, y + k) over the rows of each high block, for
-- k = 0, 1, 3 at ker 32, 36 and 40. The factors of the nine low bits are
-- shared: equal bits at ker b, a carry in at 9 + b and a carry out at 18 + b.
@[internal] def kernels (input : Array Nat) (_k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    for b in [0:9] do
      let r := s[T.point b]
      let c := s[T.coins b]
      let rc := mul r c
      s[T.ker b] := sub (one+2*rc) (r+c)
      s[T.ker (9+b)] := sub c rc
      s[T.ker (18+b)] := sub r rc
    let r9 := s[T.point 9]
    let r10 := s[T.point 10]
    let both := mul r9 r10
    let e1 := sub r9 both
    let e2 := sub r10 both
    let e0 := sub (one+both) (r9+r10)
    for i in [0:3] do
      let k := (0x310 >>> (4*i)) &&& 3
      let mut d0 := one
      let mut d1 := 0
      for b in [0:9] do
        let same := s[T.ker b]
        let up := s[T.ker (9+b)]
        let down := s[T.ker (18+b)]
        if (k >>> b) &&& 1 == 0 then
          d0 := dot2 d0 same d1 up
          d1 := mul d1 down
        else
          d1 := dot2 d0 down d1 same
          d0 := mul d0 up
      s[T.ker (32+4*i)] := mul e0 d0
      s[T.ker (33+4*i)] := dot2 e1 d0 e0 d1
      s[T.ker (34+4*i)] := dot2 e2 d0 e1 d1
      s[T.ker (35+4*i)] := dot2 both d0 e2 d1
    return s

-- The fields of P which the functional reads.
@[internal] def fields (input t : Array Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    -- Four words a turn. The first 92 words agree in both layouts.
    for i in [0:23] do
      let k := 4*i
      s[k &&& 124] := t[k &&& 124]
      s[1 + (k &&& 124)] := t[1 + (k &&& 124)]
      s[2 + (k &&& 124)] := t[2 + (k &&& 124)]
      s[3 + (k &&& 124)] := t[3 + (k &&& 124)]
    for i in [0:64] do
      let k := 4*i
      s[T.poly 0 + (k &&& 252)] := t[P.poly 0 + (k &&& 252)]
      s[T.poly 1 + (k &&& 252)] := t[P.poly 1 + (k &&& 252)]
      s[T.poly 2 + (k &&& 252)] := t[P.poly 2 + (k &&& 252)]
      s[T.poly 3 + (k &&& 252)] := t[P.poly 3 + (k &&& 252)]
    return s

-- The batched functional on the WHIR terminal: the openings through their
-- row kernels, then every claim term. Openings 64..79 are the next row of
-- columns 0..15, 80..83 of columns 54..57, and 84..88 read columns 48..52
-- three rows ahead. A run of columns is a difference of prefix sums, so its
-- weight is delta to the opening index minus the column index.
-- Runs on a private T, with the result in value.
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
    for h in [0:4] do
      total := total + mul s[T.ker (32+h)] s[T.sum (256+h)]
      next := next + mul s[T.ker (36+h)] s[T.sum (64+h)]
      near := near + mul s[T.ker (36+h)] (wsub s[T.sum (232+h)] s[T.sum (216+h)])
      far := far + mul s[T.ker (40+h)] (wsub s[T.sum (212+h)] s[T.sum (192+h)])
    s[T.value] := total + mul next s[T.dp 64] + mul near s[T.dp 26] + mul far s[T.dp 36]
    for _ in [0:1] do
      s ← rowTable s mode
    let w := mul (mul s[T.dp 64] s[T.dp 64]) s[T.dp (45+3*mode)]
    for _ in [0:1] do
      s ← claimTerms s mode w
    for _ in [0:1] do
      s ← queryTerms s mode (mul w s[T.dp 3])
    return s

end StageB.Functional
