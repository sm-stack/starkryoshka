import Front
open Tarn.Surface
open scoped Tarn.Surface.WordOps
open Tarn (choose weq wlt wiszero)
set_option maxRecDepth 32000

namespace Vmless.Functional

-- The seven closing coins separate the high row bit and the six
-- column bits. Keep equality tables for rows [0,5), [5,11) and
-- columns [11,17) at offsets 0, 32 and 96 respectively.
buffer! T [
  delta : 1, alpha : 1, group : 1, point : 11, coins : 17, z : 13, x : 19, gamma : 2,
  pack : 160, dp : 91, ker : 36, rate : 4, eq : 32, row : 20,
  weight : 1, value : 1
]

-- One level of an eq table at base in the pack region: from size entries v
-- to v (1-x), then v x. A level adds at most p to the limbs of an entry.
@[internal] def double (input : Array Nat) (base size x : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let n := size &&& 63
    for i in [0:n] do
      let j := T.pack 0 + ((base + i) &&& 255)
      let a := s[j]
      let e := mul a x
      s[j+n] := e
      s[j] := less a e
    return s

@[internal] def rowTable (input : Array Nat) (_k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    s[T.pack 0] := one
    s[T.pack 32] := one
    s[T.pack 96] := one
    for b in [0:5] do
      s ← double s 0 (1 <<< b) s[T.coins b]
    for b in [0:6] do
      s ← double s 32 (1 <<< b) s[T.coins (5+b)]
      s ← double s 96 (1 <<< b) s[T.coins (11+b)]
    return s

@[internal] def cubic (s : Array Nat) (i : Nat) : Pure Nat := tarn_do
  unchecked do
    let k := T.pack 96 + (i &&& 63)
    return triple s[k] s[k+1] s[k+2]

-- Consecutive lanes at one power per lane or per cubic triple.
@[internal] def inner (s : Array Nat) (first count step : Nat) : Pure Nat := tarn_do
  unchecked do
    let mut v := 0
    for i in [0:(count &&& 15)] do
      let k := (first + step*(count-1-i)) &&& 63
      let mut a := s[T.pack (96+k)]
      if step == 3 then
        a ← cubic s k
      v := a + mul v s[T.delta]
    return v

-- Contract eq(point,y) eq(coins,y+k) with a one-bit carry. Overflow
-- at row 2047 vanishes. k takes the three opening offsets 0, 1 and 3.
@[internal] def kernels (input : Array Nat) (_k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let mut w := one
    for i in [0:91] do
      s[T.dp i] := w
      w := mul w s[T.delta]
    for i in [0:4] do
      let a ← cubic s (3*i)
      s[T.rate i] := a
    let mut diagonal := one
    for b in [0:11] do
      let r := s[T.point b]
      let c := s[T.coins b]
      let rc := mul r c
      s[T.ker b] := sub (one+2*rc) (r+c)
      diagonal := mul diagonal s[T.ker b]
      s[T.ker (11+b)] := less c rc
      s[T.ker (22+b)] := less r rc
    -- Offset zero never carries. Only offsets one and three need the
    -- two-state carry recurrence.
    s[T.ker 33] := diagonal
    for i in [1:3] do
      let k := (0x310 >>> (4*i)) &&& 3
      let mut d0 := one
      let mut d1 := 0
      for b in [0:11] do
        let same := s[T.ker b]
        let up := s[T.ker (11+b)]
        let down := s[T.ker (22+b)]
        if (k >>> b) &&& 1 == 0 then
          d0 := dot2 d0 same d1 up
          d1 := mul d1 down
        else
          d1 := dot2 d0 down d1 same
          d0 := mul d0 up
      s[T.ker (33+i)] := d0
    return s

-- The first 64 columns form a tensor product in delta. The next
-- opening runs cover 0..15 and 54..57. The last run covers 48..53.
@[internal] def openingRows (s : Array Nat) : Pure Nat := tarn_do
  unchecked do
    let mut all := one
    let mut first := one
    for i in [0:6] do
      let x := s[T.coins (11+i)]
      all := mul all (less one x + mul x s[T.dp (1 <<< i)])
      if i == 3 then
        first := all
    first := mul first (mul (less one s[T.coins 15]) (less one s[T.coins 16]))
    let n := dot2 s[T.dp 64] first s[T.dp 80] (← inner s 54 4 1)
    let f := mul s[T.dp 84] (← inner s 48 6 1)
    return dot2 s[T.ker 33] all s[T.ker 34] n + mul s[T.ker 35] f

@[internal] def atRow (s : Array Nat) (i : Nat) : Pure Nat := tarn_do
  unchecked do
    return mul s[T.pack (i &&& 31)] s[T.pack (32+((i >>> 5) &&& 63))]

-- Consecutive rows of one kind, step three (or six for zerocheck).
@[internal] def runSum (s : Array Nat) (row count step gap : Nat) : Pure Nat := tarn_do
  unchecked do
    let mut v := 0
    for i in [0:(count &&& 31)] do
      let r := row+step*(count-1-i)
      v := mul v s[T.dp gap] + mul s[T.pack (r &&& 31)] s[T.pack (32+((r >>> 5) &&& 63))]
    return v

-- Every known rate lane and draw of script::walk, including padding.
-- The 21 full blocks of main share a column sum with the statement.
@[internal] def transcript (s : Array Nat) : Pure Nat := tarn_do
  unchecked do
    let rate ← inner s 0 4 3
    let out ← cubic s 32
    let out6 ← inner s 32 2 3
    let out12 ← inner s 32 4 3
    let mut t := mul rate (← runSum s 0 6 3 4)
    let mut w := s[T.dp 24]
    t := t + mul (mul w out6) (← atRow s 17)
    w := mul w s[T.dp 2]
    t := t + mul (mul w out) (← runSum s 236 3 3 1)
    w := mul w s[T.dp 3]
    t := t + mul (mul w out12) (← atRow s 287)
    w := mul w s[T.dp 4]
    t := t + mul (mul w out) (← runSum s 293 13 6 1)
    w := mul w s[T.dp 13]
    t := t + mul (mul w rate) (← runSum s 366 21 3 4)
    w := mul w s[T.dp 84]
    t := t + mul (mul w out) (← atRow s 428)
    w := mul w s[T.delta]
    let cap ← inner s 12 4 1
    let a ← inner s 49 2 1
    let flags := s[T.pack (96+53)] + mul s[T.delta] s[T.pack (96+58)]
    let last ← inner s 44 4 1
    let init := dot2 cap ((← atRow s 0) + mul s[T.dp 4] (← atRow s 525)) s[T.dp 8]
      (dot2 a (← atRow s 527) (mul s[T.dp 2] flags) (← atRow s 2018))
    return t + mul w (init + mul (mul s[T.dp 12] last) (← atRow s 524))

-- The 128 hidden coefficients sit four to a row from block 143.
@[internal] def closing (input : Array Nat) (_k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let x := s[T.x 12]
    let lo := s[T.rate 0] + mul x (sub s[T.rate 1] s[T.rate 0])
    let hi := s[T.rate 2] + mul x (sub s[T.rate 3] s[T.rate 2])
    s[T.eq 0] := lo + mul s[T.x 13] (sub hi lo)
    for b in [0:5] do
      let size := 1 <<< b
      let r := s[T.x (14+b)]
      for i in [0:(size &&& 127)] do
        let a := s[T.eq i]
        let e := mul a r
        s[T.eq (i+size)] := e
        s[T.eq i] := less a e
    let mut v := 0
    for i in [0:32] do
      let row := 429 + 3*i
      let g := mul s[T.pack (row &&& 31)] s[T.pack (32+(row >>> 5))]
      v := v + mul g s[T.eq i]
    s[T.value] := s[T.value] + mul v s[T.weight]
    s[T.weight] := mul s[T.weight] s[T.delta]
    return s

-- Layer j copies two node blocks and three draws, then the incoming
-- claim, lambda and (except at the bottom) the outgoing claim. The first
-- incoming claim and lambda are pins. The remaining 2j rounds copy rho
-- from the preceding layer, first from its draws and then its coins.
@[internal] def lookup (s : Array Nat) : Pure Nat := tarn_do
  unchecked do
    let d := s[T.delta]
    let rate ← inner s 0 4 3
    let draw ← inner s 32 3 3
    let claim ← cubic s 48
    let lam ← cubic s 38
    let rho ← cubic s 58
    let coin ← cubic s 32
    let second ← cubic s 35
    let incoming := mul s[T.dp 11] claim
    let lambda := mul s[T.dp 12] lam
    let outgoing := mul s[T.dp 13] claim
    let row13 ← inner s 0 13 3
    let row14 := row13 + mul s[T.dp 13] (← cubic s 39)
    let pair := coin + mul d second
    let mut previous := 0
    let mut w := s[T.group]
    let mut v := 0
    for j in [0:9] do
      let start := 3*(6+j*(j+1))
      let nodes := start+6*j
      let after := nodes+5
      let g ← atRow s after
      let src := (← atRow s nodes) + mul s[T.dp 4] (← atRow s (nodes+3))
      let messages := dot2 src rate (mul s[T.dp 8] g) draw
      let left ← atRow s (start-1)
      let right ← atRow s (nodes-1)
      let prev := dot2 incoming right lambda left
      let m := messages + choose j prev 0 + choose (wlt j 8) (mul outgoing g) 0
      let len := choose (weq j 8) 13 14
      let t := mul (← atRow s (2020+3*j)) (choose (weq j 8) row13 row14)
      v := v + mul w (sub t m)
      w := mul w s[T.dp len]
      -- Round i reads rho at start-1+3i. Its output coin is three
      -- rows later. Reuse the interior 2j-1 rows for the next layer.
      if j > 0 then
        let middle ← runSum s (start+2) (2*j-1) 3 1
        let inputs := left + mul d middle
        let sources := dot2 pair left (mul s[T.dp 2] coin) previous
        v := v + mul w (less (mul inputs rho) sources)
        previous := middle + mul s[T.dp (2*j-1)] right
        w := mul w s[T.dp (2*j)]
    -- Consecutive zerocheck halves share one source coordinate.
    let a ← runSum s 287 26 3 1
    let b ← runSum s 245 13 3 2
    let z := less (mul a rho) (mul (mul b (one+d)) coin)
    return v + mul w z

-- Each pair of private messages contributes r H(r) and r^5 H(r),
-- where H is the cubic on the rate triples. The rho products have their
-- own column on the preceding rows.
@[internal] def zerocheck (s : Array Nat) : Pure Nat := tarn_do
  unchecked do
    let mut leaf := s[T.alpha]
    for _ in [0:6] do
      leaf := sqr leaf
    let a2 := sqr s[T.alpha]
    leaf := mul leaf (sqr a2)
    let top ← cubic s 39
    let prod ← cubic s 61
    let mut v := mul (mul leaf top) (← atRow s 2044)
    let mut products := 0
    for i in [0:13] do
      let x := s[T.z i]
      let h := mul x (s[T.rate 0] + mul x (s[T.rate 1] + mul x (s[T.rate 2] + mul x s[T.rate 3])))
      let x2 := sqr x
      let row := 288+6*i
      let a ← atRow s row
      let b ← atRow s (row+3)
      v := v + mul h (a + mul (sqr x2) b)
      products := products + (← atRow s (row-1)) + (← atRow s (row+2))
    return sub v (mul products prod)

-- For index 4q+l, first contract l against four base lanes or
-- four cubic triples. Only q and its row block remain in the loop.
@[internal] def columns (input : Array Nat) (r : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let x := s[T.x (7*r)]
    let y := s[T.x (7*r+1)]
    for g in [0:(3-2*r)] do
      for i in [0:4] do
        let col := choose r s[T.rate i] s[T.pack (96+4*g+i)]
        s[T.eq i] := col
      let a := s[T.eq 0] + mul x (sub s[T.eq 1] s[T.eq 0])
      let b := s[T.eq 2] + mul x (sub s[T.eq 3] s[T.eq 2])
      s[T.row (12+g)] := a + mul y (sub b a)
    s[T.eq 0] := one
    for b in [0:(5-2*r)] do
      let size := 1 <<< b
      let z := s[T.x ((7*r+b+2) &&& 15)]
      for i in [0:(size &&& 31)] do
        let a := s[T.eq i]
        let e := mul a z
        s[T.eq ((i+size) &&& 31)] := e
        s[T.eq i] := less a e
    for i in [0:11] do
      s[T.row i] := 0
    for q in [0:(32 >>> (2*r))] do
      let block := choose r q (q / 3)
      let g := choose r 0 (q % 3)
      let k := T.row 0 + (block &&& 15)
      s[k] := s[k] + mul s[T.eq (q &&& 31)] s[T.row (12+g)]
    return s

-- Horner in reverse draw order. The 24 indices share one column. The
-- 14 padding rows share a column polynomial and advance by four powers.
@[internal] def queries (input : Array Nat) (weight : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let mut indices := 0
    let mut padding := 0
    for j in [0:24] do
      let i := 23-j
      let row := choose (wlt i 14) (525+66*i) (651+57*i)
      indices := mul indices s[T.delta] + (← atRow s (row+2))
      if i < 14 then
        padding := mul padding s[T.dp 4] + (← atRow s (row+30))
    let padCols ← inner s 8 4 1
    let pins := dot2 indices s[T.pack (96+48)] (mul s[T.dp 24] padding) padCols
    s[T.value] := s[T.value] + mul weight pins
    s[T.weight] := mul weight s[T.dp 80]
    for r in [0:2] do
      s ← columns s r
      let gamma := s[T.gamma r]
      let mut value := 0
      for j in [0:(14-4*r)] do
        let base := choose r (1962-57*j) (1383-66*j)
        -- A leaf spans at most 30 rows, hence at most two values of
        -- the upper six bits. Apply each high weight only once.
        let mut left := 0
        let mut right := 0
        for k in [0:(11-3*r)] do
          let a := (base &&& 31)+3*k
          let term := mul s[T.pack (a &&& 31)] s[T.row k]
          if a < 32 then
            left := left + term
          else
            right := right + term
        let hi := 32+((base >>> 5) &&& 63)
        value := mul value gamma + dot2 left s[T.pack hi] right s[T.pack (hi+1)]
      let first := mul gamma (sqr (sqr gamma))
      s[T.value] := s[T.value] + mul s[T.weight] (mul first value)
      s[T.weight] := mul s[T.weight] s[T.delta]
    return s

@[internal] def fields (input c : Array Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    s[T.delta] := c[C.delta]
    s[T.alpha] := c[C.pub pAlpha]
    s[T.gamma 0] := c[C.pub pGamma0]
    s[T.gamma 1] := c[C.pub pGamma1]
    s[T.group] := c[C.group]
    for i in [0:11] do
      s[T.point i] := c[C.point i]
    for i in [0:17] do
      s[T.coins i] := c[C.bcoins i]
    for i in [0:13] do
      s[T.z i] := c[C.pub (pPoint+i)]
    for i in [0:19] do
      s[T.x i] := c[C.pub (pCoins+i)]
    return s

@[internal] def project (input c : Array Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    s ← fields s c
    s ← rowTable s 0
    s ← kernels s 0
    let rows ← openingRows s
    let pins ← transcript s
    s[T.value] := rows + mul s[T.dp 90] pins
    -- 90 openings + 131 cubic pins + 16 boundary lanes.
    s[T.weight] := mul (sqr s[T.dp 90]) s[T.dp 57]
    s ← closing s 0
    let g ← lookup s
    let w := s[T.weight]
    let z ← zerocheck s
    s[T.value] := s[T.value] + g + mul w z
    s ← queries s (mul w s[T.delta])
    return s

@[internal] def run (c : Array Nat) : Tarn.Surface.Pure (Array Nat) := fun cd => kernel_do
  let s ← project T.zeros c cd
  return c.set! C.ktotal s[T.value]!

end Vmless.Functional
