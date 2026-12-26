import Front
open Tarn.Surface
open scoped Tarn.Surface.WordOps
open Tarn (choose weq wlt wiszero)
set_option maxRecDepth 32000

namespace StageBRvm.Functional

-- Once BEEP has folded eleven row bits, the two halves of each column
-- occupy consecutive cells in poly. pack holds the 64+32 low-row factors.
buffer! T [
  delta : 1, alpha : 1, point : 12, coins : 11, z : 13, x : 19, gamma : 2, v : 1,
  poly : 128, pack : 96, dp : 103, sum : 130, digits : 33, ker : 40, rate : 4,
  eq : 128, row : 32, weight : 1, value : 1
]


-- Every contract has its own copies of the small frames.
@[internal] def sqr (x : Nat) := square x
@[internal] def mul (a b : Nat) := times a b
@[internal] def scale (a x : Nat) := times1 a x
@[internal] def dot2 (a b c d : Nat) := sum2 a b c d
-- One level of an eq table at base in the pack region: from size entries v
-- to v (1-x), then v x. A level adds at most p to the limbs of an entry.
@[internal] def double (input : Array Nat) (base size x : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let n := size &&& 63
    let xa := fixA x
    let xb := fixB x
    let xc := fixC x
    let xd := fixD x
    let xe := fixE x
    let xf := fixF x
    for i in [0:n] do
      let r := s[T.pack 0 + ((base + i) &&& 127)]
      let a := r >>> 160
      let b := (r >>> 80) &&& low
      let c := r &&& low
      let u := a*xa + b*xc + c*xe
      let v := a*xb + b*xd + c*xf
      let e := join (limb0 u % p) (limb1 u v % p) (limb2 v % p)
      s[T.pack 0 + ((base + n + i) &&& 127)] := e
      s[T.pack 0 + ((base + i) &&& 127)] := less r e
    return s

-- eq over the eleven low row bits at the BEEP coins as two tables:
-- the low bits at pack 0..63 and the high bits at pack 64..95.
@[internal] def rowTable (input : Array Nat) (_k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    s[T.pack 0] := one
    s[T.pack 64] := one
    for b in [0:11] do
      s ← double s (64 * (b / 6)) (1 <<< (b % 6)) s[T.coins b]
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

-- Prefix sums at the ends of the opening runs and the copy claims.
-- digits uses base four instead of delta, on term rows in the high half.
table! ends : Array Nat := #[8,12,16,32,39,42,48,54,58,64]
@[internal] def columnSums (input : Array Nat) (_k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let mut w := one
    let d := s[T.delta]
    for i in [0:103] do
      s[T.dp i] := w
      w := mul w d
    let mut first := 0
    for i in [0:10] do
      let last := ends[i % 10]!
      s ← segment s last (last-first)
      first := last
    let mut v := 0
    for i in [0:32] do
      v := v + scale s[T.poly (35+2*i)] (1 <<< (2*i))
      s[T.digits (1+i)] := v
    for i in [0:4] do
      s[T.rate i] := triple s[T.poly (6*i)] s[T.poly (6*i+2)] s[T.poly (6*i+4)]
    return s

-- sum_y eq(point, y) eq(coins, y + k) over the rows of each high block, for
-- k = 0, 1, 3 at ker 34, 36 and 38. The factors of the eleven low bits are
-- shared: equal bits at ker b, a carry in at 11 + b and a carry out at 22 + b.
@[internal] def kernels (input : Array Nat) (_k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    for b in [0:11] do
      let r := s[T.point b]
      let c := s[T.coins b]
      let rc := mul r c
      s[T.ker b] := sub (one+2*rc) (r+c)
      s[T.ker (11+b)] := sub c rc
      s[T.ker (22+b)] := sub r rc
    let r11 := s[T.point 11]
    let e0 := sub one r11
    for i in [0:3] do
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
      s[T.ker (34+2*i)] := mul e0 d0
      s[T.ker (35+2*i)] := dot2 r11 d0 e0 d1
    return s

-- Current 0..63, next 0..15 and 54..57, shifted 48..53.
@[internal] def openingRows (s : Array Nat) : Pure Nat := tarn_do
  unchecked do
    let mut total := 0
    for h in [0:2] do
      let n := dot2 s[T.dp 64] s[T.sum (32+h)] s[T.dp 26] (sub s[T.sum (116+h)] s[T.sum (108+h)])
      let f := mul s[T.dp 36] (sub s[T.sum (108+h)] s[T.sum (96+h)])
      total := total + dot2 s[T.ker (34+h)] s[T.sum (128+h)] s[T.ker (36+h)] n + mul s[T.ker (38+h)] f
    return total

-- The caller selects the half of the column. These tables only index
-- the eleven bits folded by BEEP.
@[internal] def atRow (s : Array Nat) (i : Nat) : Pure Nat := tarn_do
  unchecked do
    return mul s[T.pack (i &&& 63)] s[T.pack (64+((i >>> 6) &&& 31))]

-- Consecutive rows of one kind, step three (or six for zerocheck).
@[internal] def runSum (s : Array Nat) (row count step gap : Nat) : Pure Nat := tarn_do
  unchecked do
    let mut v := 0
    for i in [0:(count &&& 31)] do
      let r := row+step*(count-1-i)
      v := mul v s[T.dp gap] + mul s[T.pack (r &&& 63)] s[T.pack (64+((r >>> 6) &&& 31))]
    return v

-- A WHIR fold publishes six padding lanes on the input row and a
-- three-lane draw two rows later. The two runs use the same stride.
@[internal] def foldPins (s : Array Nat) (pad draw start n : Nat) : Pure Nat := tarn_do
  unchecked do
    return dot2 pad (← runSum s start n 3 9) draw (← runSum s (start+2) n 3 9)

-- The work nonce leaves eleven pinned lanes. Then come full rate
-- blocks, a partially filled answer block and its public draw.
@[internal] def queryPins (s : Array Nat) (nonce pad out work ans n : Nat) : Pure Nat := tarn_do
  unchecked do
    let rate := mul s[T.dp 11] s[T.sum 24]
    let head := dot2 nonce (← atRow s work) rate (← runSum s (work+3) n 3 12)
    let tailPins := dot2 pad (← atRow s ans) (mul s[T.dp 9] out) (← atRow s (ans+2))
    return head + mul s[T.dp (11+12*n)] tailPins

-- Every known rate lane and draw of script::walk, including padding.
-- The 21 full blocks of main share a column sum with the statement.
@[internal] def transcript (s : Array Nat) : Pure Nat := tarn_do
  unchecked do
    let rate := s[T.sum 24]
    let out ← inner s s[T.delta] 68 3
    let out6 ← inner s s[T.delta] 74 6
    let out12 ← inner s s[T.delta] 86 12
    let mut t := mul rate (← runSum s 0 6 3 12)
    let mut w := s[T.dp 72]
    t := t + mul (mul w out6) (← atRow s 17)
    w := mul w s[T.dp 6]
    t := t + mul (mul w out) (← runSum s 236 3 3 3)
    w := mul w s[T.dp 9]
    t := t + mul (mul w out12) (← atRow s 287)
    w := mul w s[T.dp 12]
    t := t + mul (mul w out) (← runSum s 293 13 6 3)
    w := mul w s[T.dp 39]
    t := t + mul (mul w rate) (← runSum s 366 21 3 12)
    w := mul w (mul (sqr s[T.dp 96]) s[T.dp 60])
    t := t + mul w (dot2 out (← atRow s 428) (mul s[T.dp 3] rate) (← atRow s 429))
    w := mul w s[T.dp 15]
    t := t + mul (mul w (← inner s s[T.delta] 74 3)) (← atRow s 431)
    w := mul w s[T.dp 3]
    let pad6 ← inner s s[T.delta] 22 6
    let pad9 ← inner s s[T.delta] 22 9
    let nonce ← inner s s[T.delta] 22 11
    let draw := mul s[T.dp 6] out
    -- WHIR folds (5, 5, 9). Only the first group is followed by the
    -- second commitment and OOD draw. Only the first two have queries.
    t := t + mul w (← foldPins s pad6 draw 432 5)
    w := mul w s[T.dp 45]
    t := t + mul w (dot2 rate (← atRow s 447) (mul s[T.dp 12] out) (← atRow s 449))
    t := t + mul (mul w s[T.dp 15]) (mul pad9 (← atRow s 450))
    w := mul w s[T.dp 24]
    t := t + mul w (← queryPins s nonce pad9 out 453 498 7)
    w := mul w (mul s[T.dp 95] s[T.dp 12])
    t := t + mul w (← foldPins s pad6 draw 501 5)
    w := mul w s[T.dp 45]
    t := t + mul w (← queryPins s nonce pad9 out 900 933 5)
    w := mul w s[T.dp 83]
    t := t + mul w (← foldPins s pad6 draw 936 9)
    w := mul w s[T.dp 81]
    -- Initial capacity and first and last chain boundaries.
    let cap ← inner s s[T.delta] 30 4
    t := t + mul (mul w cap) ((← atRow s 0) + mul s[T.dp 4] (← atRow s 963))
    let a ← inner s s[T.delta] 104 4
    let flags := s[T.poly 107] + mul s[T.delta] s[T.poly 117]
    return t + mul (mul w s[T.dp 8]) (dot2 a (← atRow s 965) (mul s[T.dp 4] flags) (← atRow s 3314))

-- The 512 final coefficients sit four to a row from block 172. Evaluate
-- the two low bits on the rate triples, the remaining seven on rows.
@[internal] def closing (input : Array Nat) (_k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let x := s[T.x 10]
    let lo := s[T.rate 0] + mul x (sub s[T.rate 1] s[T.rate 0])
    let hi := s[T.rate 2] + mul x (sub s[T.rate 3] s[T.rate 2])
    s[T.eq 0] := lo + mul s[T.x 11] (sub hi lo)
    for b in [0:7] do
      let size := 1 <<< b
      let r := s[T.x (12+b)]
      for i in [0:(size &&& 127)] do
        let a := s[T.eq i]
        let e := mul a r
        s[T.eq (i+size)] := e
        s[T.eq i] := less a e
    let mut v := 0
    for i in [0:128] do
      let row := 516 + 3*i
      let g := mul s[T.pack (row &&& 63)] s[T.pack (64+(row >>> 6))]
      v := v + mul g s[T.eq i]
    s[T.value] := s[T.value] + mul v s[T.weight]
    s[T.weight] := mul s[T.weight] s[T.delta]
    return s

-- Layer j copies two node blocks and three draws, then the incoming
-- claim, lambda and (except at the bottom) the outgoing claim. The first
-- incoming claim and lambda are pins. The remaining 2j rounds copy rho
-- from the preceding layer, first from its draws and then its coins.
@[internal] def lookup (s : Array Nat) : Pure (Nat × Nat) := tarn_do
  unchecked do
    let d := s[T.delta]
    let d3 := s[T.dp 3]
    let rate := s[T.sum 24]
    let draw ← inner s d 80 9
    let claim ← inner s d 100 3
    let lam ← inner s d 80 3
    let rho ← inner s d 120 3
    let coin ← inner s d 68 3
    let second ← inner s d 74 3
    let incoming := mul s[T.dp 33] claim
    let lambda := mul s[T.dp 36] lam
    let outgoing := mul s[T.dp 39] claim
    let mut w := s[T.weight]
    let mut v := 0
    for j in [0:9] do
      let start := 3*(6+j*(j+1))
      let nodes := start+6*j
      let after := nodes+5
      let g ← atRow s after
      let src := (← atRow s nodes) + mul s[T.dp 12] (← atRow s (nodes+3))
      let messages := dot2 src rate (mul s[T.dp 24] g) draw
      let prev := dot2 incoming (← atRow s (nodes-1)) lambda (← atRow s (start-1))
      let m := messages + choose j prev 0 + choose (wlt j 8) (mul outgoing g) 0
      let len := choose (weq j 8) 39 42
      let t := mul (← atRow s (3316+3*j)) s[T.sum (2*len+1)]
      v := v + mul w (sub t m)
      w := mul w s[T.dp len]
      for i in [0:2*j] do
        let r := start+3*i-1
        let fromRow := choose (wlt i 2) (start-1) (start-6*j+3*i-4)
        let a ← atRow s r
        let b ← atRow s fromRow
        v := v + mul w (sub (mul a rho) (mul b (choose (weq i 1) second coin)))
        w := mul w d3
    -- The two messages per zerocheck round share a coordinate. The
    -- first three coins of layer eight select a term instead of a row.
    for i in [0:13] do
      let r := 287+6*i
      let a := (← atRow s r) + mul d3 (← atRow s (r+3))
      let b ← atRow s (245+3*i)
      v := v + mul w (sub (mul a rho) (mul (mul b (one+d3)) coin))
      w := mul w s[T.dp 6]
    return (v,w)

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
    let top := triple s[T.poly 79] s[T.poly 81] s[T.poly 83]
    let prod := triple s[T.poly 122] s[T.poly 124] s[T.poly 126]
    let mut v := mul (mul leaf top) (← atRow s 3340)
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

-- Negative WHIR sumcheck and OOD coefficients. Keep the two suffix
-- products that scale the query answers in the two mixing rounds.
@[internal] def whir (s : Array Nat) : Pure (Nat × Nat × Nat) := tarn_do
  unchecked do
    let q := s[T.rate 0]
    let k2 := scale (3*q+s[T.rate 1]) half
    let k1 := scale (7*q+s[T.rate 1]) half
    let mut v := 0
    let mut suffix := one
    let mut s5 := 0
    let mut s10 := 0
    for j in [0:19] do
      let i := 18-j
      let r := s[T.x i]
      let row := 3*(i+choose (wlt i 5) 144 (choose (wlt i 10) 162 302))
      let h := q + mul r (sub (mul r k2) k1)
      v := v + mul (mul h suffix) (← atRow s row)
      suffix := mul suffix (mul r (sub (2*one) r))
      s5 := s5 + suffix*weq i 5
      s10 := s10 + suffix*weq i 10
    v := v + mul (mul s5 s[T.gamma 0]) (mul q (← atRow s 450))
    return (v,s5,s10)

-- Coefficients shared by every query of the same round. The first
-- round's third block copies eight lanes and pins the other four to zero.
-- The second round copies eight complete blocks across two fold rows.
@[internal] def columns (input : Array Nat) (r : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let e := 36+60*r
    let skip := s[T.dp e]
    let shift := s[T.dp (e+2+r)]
    let draw := s[T.dp (e+3+r)]
    let rem := s[T.dp (e+4+r)]
    let value := triple s[T.poly 109] s[T.poly 111] s[T.poly 113]
    let x := s[T.poly 107]
    let t := mul skip value
    s[T.row 0] := s[T.sum (65+32*r)] + t + mul s[T.dp (e+1)] x
    s[T.row 1] := mul s[T.dp 48] s[T.sum 97] + t + mul s[T.dp (e+2)] x
    let c := sub shift (s[T.dp (e+1)]+r*s[T.dp (e+2)])
    s[T.row 2] := sub (mul c s[T.poly 1]) (dot2 draw s[T.digits 32] rem s[T.digits (11-r)])
    for i in [0:4] do
      s[T.row (4+i)] := mul skip s[T.rate i]
      s[T.row (8+i)] := mul draw s[T.poly (64+6*i)]
    for h in [0:2] do
      s[T.row (12+h)] := mul shift s[T.poly (102+h)]
      s[T.row (14+h)] := mul rem s[T.poly (96+h)]
      for b in [0:8] do
        let mut rate := s[T.sum (24+h)]
        if b+8*r == 2 then
          rate := sub (2*s[T.sum (16+h)]) rate
        s[T.row (16+2*b+h)] := mul rate s[T.dp (12*b)]
    return s

-- A chain can straddle row 2048. Each block therefore selects its own
-- half of the polynomial, even when its neighbour is in the other half.
@[internal] def chain (s : Array Nat) (first r : Nat) : Pure Nat := tarn_do
  unchecked do
    let mut v := 0
    for i in [0:((3+5*r) &&& 15)] do
      let b := first+3*i
      let g := mul s[T.pack (b &&& 63)] s[T.pack (64+((b >>> 6) &&& 31))]
      v := v + mul g s[T.row (16+2*i+((b >>> 11) &&& 1))]
    return v

-- w starts just after the terminal claim. Each query consumes 41 or
-- 102 powers, and the work check consumes two. Accumulate the two WHIR
-- sums at gamma in the same pass over the answers and term rows.
@[internal] def queries (input : Array Nat) (w0 terminal s5 s10 : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let term := triple s[T.poly 113] s[T.poly 115] s[T.poly 117]
    let tv := mul term s[T.v]
    let mut row := 3315
    let mut first := 963
    let mut w := mul w0 s[T.delta]
    let mut v := 0
    let mut t := 0
    for r in [0:2] do
      s ← columns s r
      let gamma := s[T.gamma r]
      let mut power := choose r gamma (sqr gamma)
      let mut terms := 0
      let mut answers := 0
      let nonce := choose r 300 151
      let ans := choose r 306 159
      let step := 42+12*r
      let gap := s[T.dp (41+61*r)]
      for j in [0:((29-8*r) &&& 31)] do
        let a ← atRow s (3*(ans+j/4))
        let b ← atRow s (row+2)
        let y := s[T.rate (j &&& 3)]
        answers := answers + mul power (mul a y)
        terms := terms + mul power b
        power := mul power gamma
        let leaf := first+step-1
        let draw ← atRow s (3*(nonce+(j+1)/4)+2)
        let g ← atRow s row
        let h ← atRow s (row+1)
        let top ← atRow s (first+2)
        let endRow ← atRow s leaf
        let pos := dot2 g s[T.row 0] (r*h) s[T.row 1] + dot2 b s[T.row 2] draw s[T.row (8+((j+1) &&& 3))] +
          mul top s[T.row (14+(((first+2) >>> 11) &&& 1))]
        let neg := (← chain s first r) + dot2 a s[T.row (4+(j &&& 3))] endRow s[T.row (12+((leaf >>> 11) &&& 1))]
        v := v + mul w (sub pos neg)
        w := mul w gap
        first := first+step
        row := row+3
      t := t + sub (mul tv terms) (mul (choose r s10 s5) answers)
      let work := sub (mul s[T.delta] s[T.digits 10]) s[T.digits 32]
      v := v + mul w (dot2 (← atRow s (3*nonce+2)) s[T.poly 64] (← atRow s (row+2)) work)
      row := row+3
      w := mul w s[T.dp 2]
    s[T.value] := s[T.value] + v + mul w0 (wsub t terminal)
    return s

@[internal] def fields (input c : Array Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    s[T.delta] := c[C.delta]
    s[T.alpha] := c[C.pub pAlpha]
    s[T.gamma 0] := c[C.pub pGamma0]
    s[T.gamma 1] := c[C.pub pGamma1]
    s[T.v] := c[C.pub pV]
    for i in [0:12] do
      s[T.point i] := c[C.point i]
    for i in [0:11] do
      s[T.coins i] := c[C.bcoins i]
    for i in [0:13] do
      s[T.z i] := c[C.pub (pPoint+i)]
    for i in [0:19] do
      s[T.x i] := c[C.pub (pCoins+i)]
    for i in [0:128] do
      s[T.poly i] := c[C.poly i]
    return s

@[internal] def project (input c : Array Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    s ← fields s c
    s ← columnSums s 0
    s ← kernels s 0
    let rows ← openingRows s
    s ← rowTable s 0
    let pins ← transcript s
    s[T.value] := rows + mul s[T.dp 90] pins
    -- delta^897 = (delta^56)^16 delta
    let d112 := sqr s[T.dp 56]
    let d224 := sqr d112
    let d448 := sqr d224
    s[T.weight] := mul (sqr d448) s[T.delta]
    s ← closing s 0
    let (g,w) ← lookup s
    let z ← zerocheck s
    s[T.value] := s[T.value] + g + mul w z
    let (t,s5,s10) ← whir s
    s ← queries s (mul w s[T.delta]) t s5 s10
    return s

@[internal] def run (c : Array Nat) : Tarn.Surface.Pure (Array Nat) := fun cd => kernel_do
  let s ← project T.zeros c cd
  return c.set! C.ktotal s[T.value]!

end StageBRvm.Functional
