import Front
open Tarn.Surface
open scoped Tarn.Surface.WordOps
open Tarn (choose weq wlt wiszero)
set_option maxRecDepth 32000

-- Physical row offsets, selectors and tags match rvm::fixed. Slots
-- 64..83 are the openings of the next row with zero extension.
namespace Vmless.Fixed

buffer! R [
  m : 84, sel : 37, point : 13, tab : 39, ends : 22, weights : 48, sums : 48,
  beta : 14, eq : 32, num : 24, tuple : 24, port : 16, alpha : 69, leaf : 16,
  e : 48, perm : 3, index : 1, gamma : 1, bus : 1, result : 1
]


-- Third-row prefixes for the program hash, transcript and authentication
-- chains. The final boundary also gives the last row weight. At each
-- split the lower bits are summed by their residue modulo three.
@[internal] def progression (s : Array Nat) (x : Nat) : Pure (Nat × Nat × Nat × Nat) := tarn_do
  unchecked do
    let mut w := one
    let mut a := 0
    let mut b := 0
    let mut c := 0
    for i in [0:13] do
      let j := 12-i
      let hi := mul w s[R.point j]
      let lo := less w hi
      w := lo
      if (x >>> j) &&& 1 == 1 then
        w := hi
        let h := 2*((x >>> (j+1)) <<< (j+1))
        a := a + mul lo s[R.tab (3*j+h%3)]
        b := b + mul lo s[R.tab (3*j+(h+1)%3)]
        c := c + mul lo s[R.tab (3*j+(h+2)%3)]
    return (a,b,c,w)
-- Factor an endpoint into three nibbles and one parity bit. The
-- equality and prefix tables are shared by all block boundaries.
@[internal] def tables (input : Array Nat) (_k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    for j in [0:3] do
      let base := 16*j
      s[R.weights base] := one
      for b in [0:4] do
        let size := 1 <<< b
        let x := s[R.point (1+4*j+b)]
        for i in [0:(size &&& 15)] do
          let a := s[R.weights (base+i)]
          let e := mul a x
          s[R.weights (base+i+size)] := e
          s[R.weights (base+i)] := less a e
      let mut sum := 0
      for i in [0:16] do
        s[R.sums (base+i)] := sum
        sum := sum + s[R.weights (base+i)]
    return s

@[internal] def cutoff (s : Array Nat) (x : Nat) : Pure (Nat × Nat) := tarn_do
  unchecked do
    let a := (x >>> 1) &&& 15
    let b := 16+((x >>> 5) &&& 15)
    let c := 32+((x >>> 9) &&& 15)
    let hi := s[R.weights c]
    let pair := mul hi s[R.weights b]
    let before := s[R.sums c] + dot2 hi s[R.sums b] pair s[R.sums a]
    let row := mul pair s[R.weights a]
    let odd := mul row s[R.point 0]
    let even := less row odd
    return (before + choose (x &&& 1) even 0, choose (x &&& 1) odd even)

table! limits : Array Nat := #[
  6366,6426,6517,6474,6595,6594,6516,2,
  6518,6596,6729,6830,6906,6984,7117,7611,
  7649,8096,8113,8114,6548,6572]

@[internal] def selectors (input : Array Nat) (_k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    s ← tables s 0
    s[R.tab 0] := one
    for j in [0:12] do
      let r := s[R.point j]
      for i in [0:3] do
        let v := s[R.tab (3*j+i)]
        s[R.tab (3*j+3+i)] := v + mul r (sub s[R.tab (3*j+(i+2-(j &&& 1))%3)] v)
    let (_,_,hash,turn) ← progression s 1451
    let (_,_,tape,before) ← progression s 2057
    let (a,b,last,stop) ← progression s 6365
    -- Row 6365 has residue two. Include it for the full AIR but
    -- exclude it from transitions that would leave the final block.
    let c := last+stop
    s[R.sel 0] := a
    s[R.sel 1] := b
    s[R.sel 2] := c
    s[R.sel 3] := hash
    s[R.sel 4] := sub tape hash
    s[R.sel 5] := sub last tape
    s[R.sel 6] := sub c (tape+before)
    s[R.sel 8] := turn
    s[R.sel 21] := before
    s[R.sel 22] := stop
    for i in [0:22] do
      let (v,atX) ← cutoff s limits[i % 22]!
      s[R.ends i] := v
      if i == 17 then
        s[R.sel 20] := atX
      if i == 18 then
        s[R.sel 28] := atX
      if i == 6 then
        s[R.sel 29] := atX
      if i == 2 then
        s[R.sel 30] := atX
      if i == 7 then
        s[R.sel 7] := atX
      if i == 4 then
        s[R.sel 35] := atX
      if i == 5 then
        s[R.sel 36] := atX
    -- Fold pairs begin on even rows. Each pair shares the same
    -- high-bit interval, with the low bit selecting its two halves.
    for j in [0:2] do
      let parity := choose j s[R.point 0] (less one s[R.point 0])
      s[R.sel (9+j)] := mul parity (sub s[R.ends 1] s[R.ends 0])
      s[R.sel (11+j)] := mul parity (sub s[R.ends 8] s[R.ends 1])
      s[R.sel (33+j)] := mul parity (sub s[R.ends 8] s[R.ends 3])
    s[R.sel 13] := sub s[R.ends 9] s[R.ends 8]
    s[R.sel 14] := sub s[R.ends 10] s[R.ends 9]
    for j in [0:4] do
      s[R.sel (24+j)] := sub s[R.ends (11+j)] s[R.ends (10+j)]
    for j in [0:3] do
      s[R.sel (15+j)] := sub s[R.ends (15+j)] s[R.ends (14+j)]
    s[R.sel 18] := sub s[R.ends 19] s[R.ends 10]
    s[R.sel 19] := sub s[R.ends 18] (s[R.ends 17]+s[R.sel 20])
    s[R.sel 31] := sub s[R.ends 21] s[R.ends 20]
    s[R.sel 32] := sub s[R.ends 20] s[R.ends 8]
    let mut index := 0
    for i in [0:13] do
      index := index + (1 <<< i)*s[R.point i]
    s[R.sel 23] := index
    for i in [0:37] do
      s[R.sel i] := scale s[R.sel i] 1
    s[R.index] := scale (less s[R.sel 23] (2*one)) 0xaaaaaaaa00000001
    return s

-- Encode a packet as tag + beta (position + beta payload). The sign
-- applies only to the numerator. The selector gates both coordinates.
@[internal] def put (input : Array Nat) (slot flag sign tag pos payload : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let b := s[R.beta 1]
    let z := ofBase tag + mul b (pos + mul b payload)
    let i := slot &&& 31
    s[R.num i] := s[R.num i] + choose sign flag (sub 0 flag)
    s[R.tuple i] := s[R.tuple i] + mul flag z
    return s

@[internal] def ports (s : Array Nat) (first len : Nat) : Pure Nat := tarn_do
  unchecked do
    let mut v := 0
    for i in [0:(len &&& 15)] do
      v := s[R.port ((first+len-1-i) &&& 15)] + mul s[R.beta 1] v
    return v

-- The cycle poles use physical labels 16(row-6729)+port and the
-- corresponding successors. Four successors fit in one image word.
@[internal] def cycles (input : Array Nat) (_k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let b := s[R.beta 1]
    let wired := s[R.sel 18]
    let offset := sub s[R.sel 23] (6729*one)
    let start := scale (mul b offset) 16
    for j in [0:16] do
      let pole := sub s[R.gamma] (one+mul s[R.beta 2] s[R.port j])
      let a := sub pole (start+j*b)
      let d := less pole (mul b s[R.m (48+j)])
      s[R.num j] := mul wired (wsub d a)
      s[R.tuple j] := mul a d
    let mut image := 0
    for j in [0:4] do
      let mut v := 0
      for k in [0:4] do
        v := v + scale s[R.m (48+4*j+k)] (1 <<< (16*k))
      image := image + mul v s[R.beta j]
    s ← put s 16 wired 1 2 offset image
    let constants := scale (less s[R.sel 23] (8097*one)) 4
    for j in [0:4] do
      let cells ← ports s (4*j) 4
      s ← put s (17+j) s[R.sel 19] 1 2 (constants+(1385+j)*one) cells
    for j in [0:3] do
      let mut v := 0
      for k in [0:4] do
        v := v + mul s[R.beta k] s[R.m (64+4*j+k)]
      s ← put s (16+j) s[R.sel 3] 0 2 (sub (s[R.sel 23]+j*one) (2*one)) v
    return s

@[internal] def mirrors (input : Array Nat) (_k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let i := s[R.sel 23]
    let mut tape := 0
    for j in [0:4] do
      let k := 64+3*j
      let x := triple s[R.m k] s[R.m (k+1)] s[R.m (k+2)]
      s[R.leaf j] := x
      tape := tape + mul s[R.beta j] x
    s[R.leaf 4] := tape
    tape := tape + mul s[R.beta 4] (← ports s 12 4)
    s ← put s 16 s[R.sel 4] 1 3 (less s[R.index] (483*one)) tape
    for h in [0:2] do
      let pos := less (2*i+h*one) (13458*one)
      let msg ← ports s (8*h) 8
      s ← put s (17+h) s[R.sel 24] 0 3 pos msg
    let digits ← ports s 0 2
    s ← put s 16 s[R.sel 13] 1 4 (less i (6518*one)) digits
    s ← put s 17 s[R.sel 26] 0 4 (less i (6906*one)) digits
    let args ← ports s 0 12
    s ← put s 16 s[R.sel 14] 1 5 (less i (6596*one)) args
    s ← put s 17 s[R.sel 27] 0 5 (less i (6984*one)) args
    s ← put s 17 s[R.sel 25] 0 6 (less i (6830*one)) args
    s ← put s 18 s[R.sel 25] 0 7 (less i (6830*one)) s[R.port 12]
    let i5 ← ports s 0 8
    s ← put s 21 s[R.sel 29] 1 8 0 i5
    s ← put s 17 s[R.sel 28] 0 8 0 i5
    return s

-- Chain starts at 26j, 15j+330 and 14j+384 for the three ranges.
@[internal] def start (j base ext short : Nat) :=
  let a := scale j 26
  let b := scale j 15 + 330*one
  let c := scale j 14 + 384*one
  dot2 base a (less ext short) b + mul short c

@[internal] def leaves (input : Array Nat) (_k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let base := s[R.sel 9]
    let ext := s[R.sel 11]
    let j := scale (less s[R.sel 23] (6366*one)) half
    let k := less j (ofBase half)
    let pos := start j base ext s[R.sel 33]
    s[R.leaf 5] := start k s[R.sel 10] s[R.sel 12] s[R.sel 34]
    let args := (← ports s 1 5) + mul s[R.beta 5] (← ports s 7 7)
    s ← put s 16 (s[R.sel 10]+s[R.sel 12]) 1 6 k args
    s ← put s 20 (base+ext) 1 7 j (mul base s[R.port 12])
    for h in [0:4] do
      let mut block := mul ext (← ports s (4*h) 4)
      let mut on := less ext s[R.sel 29]
      let mut at0 := pos + h*one
      if h < 2 then
        let extra := mul s[R.beta 5] (s[R.m (18*h+15)] + s[R.beta 1])
        block := block + mul base ((← ports s (6*h) 5) + extra)
        on := base+ext
        at0 := at0 + 12*h*base
      s ← put s (16+h) on 1 9 at0 block
    return s

@[internal] def chains (input : Array Nat) (_k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let head := s[R.sel 5]
    let own := s[R.sel 6]
    let absorb := s[R.m 60]
    let node := s[R.m 61]
    let next := less s[R.index] (685*one)
    let b := s[R.beta 1]
    let full := mul (sub one (absorb+node)) s[R.m 59]
    let fifth := triple s[R.m 76] s[R.m 77] s[R.m 78]
    let tail := less s[R.m 79] (ofBase 0x4c45414600000002)
    let cap := dot2 s[R.beta 4] fifth s[R.beta 5] (tail+b)
    let msg := s[R.leaf 4] + mul full cap
    s ← put s 16 (mul head (less one node)) 0 9 next msg
    let rem := scale (sub s[R.m 55] (s[R.m 62]+2*s[R.m 63])) 0xbfffffff40000001
    let index := s[R.m 55] + mul node (less rem s[R.m 55])
    let state := s[R.m 54] + mul b s[R.m 55] + dot2 s[R.beta 2] s[R.m 56] s[R.beta 3] s[R.m 57]
    let after := absorb + mul b index + dot2 s[R.beta 2] s[R.m 58] s[R.beta 3] s[R.m 59]
    s ← put s 17 own 0 10 (less next one) state
    s ← put s 18 (mul head (absorb+node)) 1 10 next after
    let mut digest := s[R.m 56] + mul b s[R.m 57]
    for j in [0:4] do
      digest := digest + mul s[R.beta (2+j)] (s[R.m (36+j)]+s[R.m (16+j)])
    s ← put s 19 (mul own (sub one (absorb+node))) 1 11 (less next one) digest
    let init := s[R.sel 12] + mul b s[R.m 21] + 7*s[R.beta 2] + mul s[R.beta 3] s[R.m 36]
    for h in [0:2] do
      let on := s[R.sel 10]+choose h 0 s[R.sel 12]
      let pos := s[R.leaf 5]+13*h*one
      let last := sub (pos+12*one+2*s[R.sel 12]) (s[R.sel 34]+12*s[R.sel 30])
      let mut root := s[R.m 19] + scale b 0xefffffff00000001
      for j in [0:4] do
        root := root + mul s[R.beta (2+j)] s[R.m (24+6*h+j)]
      s ← put s (17+2*h) on 1 10 pos init
      s ← put s (18+2*h) on 0 11 last root
    return s
-- Interpolate the 24 terms and the eight padding denominators (one)
-- at the five coordinates of the last GKR layer.
@[internal] def combineLeaves (input c : Array Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    s[R.eq 0] := one
    for b in [0:5] do
      let size := 1 <<< b
      let r := c[C.pub (pTerm+b)]
      for i in [0:(size &&& 31)] do
        let x := s[R.eq i]
        let y := mul x r
        s[R.eq (size+i)] := y
        s[R.eq i] := less x y
    let mut num := 0
    let mut den := 0
    let gamma := c[C.pub (pBus+1)]
    for i in [0:24] do
      num := num + mul s[R.eq i] s[R.num i]
      let d := s[R.tuple i]
      den := den + mul s[R.eq i] (choose (wlt i 16) d (sub gamma d))
    for i in [24:32] do
      den := den + s[R.eq i]
    s[R.bus] := num + mul c[C.pub pLambda] den
    return s

@[internal] def four (s : Array Nat) (at0 : Nat) : Pure Nat := tarn_do
  unchecked do
    return s[R.m at0] + mul s[R.alpha 1] s[R.m (at0+1)] +
      dot2 s[R.alpha 2] s[R.m (at0+2)] s[R.alpha 3] s[R.m (at0+3)]

@[internal] def batch (s : Array Nat) (at0 count : Nat) : Pure Nat := tarn_do
  unchecked do
    let mut sum := 0
    for i in [0:(count &&& 63)] do
      sum := sum + mul s[R.alpha (at0+i)] s[R.e i]
    return sum

-- Capacity transitions and the digest at the end of the program hash.
@[internal] def capacity (s : Array Nat) : Pure Nat := tarn_do
  unchecked do
    let chain := s[R.sel 5]
    let start := s[R.sel 7]
    let turn := s[R.sel 8]
    let sponge := s[R.sel 3]+s[R.sel 4]
    let absorb := s[R.m 60]
    let node := s[R.m 61]
    let starts := mul chain (sub one (absorb+node))
    let base := mul starts s[R.m 59]
    let known := less (mul chain (less one node) + sponge) base
    let kept := sub (start+turn) (mul chain absorb + sponge)
    let fresh := less starts base
    let tags := scale start 0x52564d5f50524f47 + scale turn 0x52564d5f46530002 + scale fresh 0x4c45414600000001
    let cap := sub (dot2 known (← four s 76) kept (← four s 48)) tags
    let program := ofBase 12373207478520600421 + scale s[R.alpha 1] 1781777138079407456 +
      scale s[R.alpha 2] 1068165175526358873 + scale s[R.alpha 3] 15279166033530694417
    let claimed := mul turn (sub (← four s 36) program)
    return dot2 s[R.alpha 52] cap s[R.alpha 56] claimed

-- Digest routing and flags on the third permutation row.
@[internal] def third (input : Array Nat) (_k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let absorb := s[R.m 60]
    let node := s[R.m 61]
    let x := s[R.m 62]
    let y := s[R.m 63]
    let both := mul x y
    let a := less x both
    let b := less y both
    let none := sub (one+both) (x+y)
    let tag := less (← four s 76) (scale s[R.alpha 3] 0x4e4f444500000001)
    let selected := dot2 none (← four s 64) a (← four s 68) + dot2 b (← four s 72) both tag
    let placed := mul node (sub selected ((← four s 16)+(← four s 36)))
    let g := s[R.m 57]
    let g2 := sqr g
    let pt := mul (mul s[R.m 56] (one+mul x (less g one))) (one+mul y (less g2 one))
    s[R.e 0] := less (sqr absorb) absorb
    s[R.e 1] := less (sqr node) node
    s[R.e 2] := mul absorb node
    s[R.e 3] := less (sqr x) x
    s[R.e 4] := less (sqr y) y
    s[R.e 5] := mul (less one node) x
    s[R.e 6] := mul (less one node) y
    s[R.e 7] := mul absorb (less one s[R.m 54])
    s[R.e 8] := mul absorb (less s[R.m 52] s[R.m 53])
    s[R.e 9] := mul (sub one (absorb+node)) s[R.m 55]
    s[R.e 10] := less s[R.m 58] pt
    let starts := mul s[R.sel 5] (sub one (absorb+node))
    s[R.e 11] := sub s[R.m 59] (dot2 absorb g node (sqr g2) + mul starts s[R.m 59])
    let flags ← batch s 40 12
    let whole := s[R.perm 2] + mul s[R.alpha 36] placed + flags
    s[R.result] := dot2 s[R.sel 0] s[R.perm 0] s[R.sel 1] s[R.perm 1] + mul s[R.sel 2] whole + (← capacity s)
    return s

@[internal] def tripleAt (s : Array Nat) (i : Nat) : Pure Nat := tarn_do
  unchecked do
    return triple s[R.m i] s[R.m (i+1)] s[R.m (i+2)]

-- Two steps on four entries. t is the inverse sixteenth root raised to
-- the group number, and the second pair is four positions farther on.
@[internal] def fold4 (s : Array Nat) (i step t r0 r1 x0 x1 : Nat) : Pure Nat := tarn_do
  unchecked do
    let a := s[R.leaf i]
    let b := s[R.leaf (i+step)]
    let c := s[R.leaf (i+2*step)]
    let d := s[R.leaf (i+3*step)]
    let left := sub one r0
    let right := scale (mul r0 x0) t
    let lo := dot2 left (a+c) right (sub a c)
    let hi := dot2 left (b+d) (scale right 0xfffeffff00000001) (sub b d)
    return dot2 (sub one r1) (lo+hi) (scale (mul r1 x1) (mulmod t t p)) (less lo hi)

@[internal] def folds (input : Array Nat) (_k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let base := s[R.sel 9]
    let ext := s[R.sel 11]
    let leaves := base+ext
    let mix := mul base s[R.port 12]
    for i in [0:16] do
      s[R.leaf i] := dot2 ext s[R.port i] base s[R.m i] + mul mix s[R.m (18+i)]
    let r0 ← tripleAt s 67
    let r1 ← tripleAt s 70
    let mut tw := 1
    for i in [0:4] do
      let v ← fold4 s i 4 tw r0 r1 s[R.m 64] s[R.m 65]
      let mid ← tripleAt s (48+3*i)
      s[R.e i] := less v (mul leaves mid)
      -- This cell belonged to group i. Later groups never read it.
      s[R.leaf i] := mid
      tw := mulmod tw 0x1000000000 p
    let last ← fold4 s 0 1 1 (← tripleAt s 73) (← tripleAt s 76) s[R.m 66] s[R.m 82]
    s[R.e 4] := mul leaves (sub (scale last 0xefffffff10000001) (← tripleAt s 79))
    s[R.e 5] := mul ext s[R.m 61]
    s[R.e 6] := mul ext s[R.m 62]
    s[R.e 7] := mul leaves s[R.m 63]
    let first ← batch s 0 8
    let x := s[R.m 0]
    let x8 := s[R.m 18]
    s[R.e 0] := less s[R.m 1] (sqr x)
    s[R.e 1] := less s[R.m 2] (sqr s[R.m 1])
    s[R.e 2] := less x8 (sqr s[R.m 2])
    s[R.e 3] := less (mul x s[R.m 19]) one
    s[R.e 4] := less (mul (sqr x8) s[R.m 39]) one
    s[R.e 5] := s[R.m 40]
    s[R.e 6] := s[R.m 41]
    let second ← batch s 0 7
    for i in [0:4] do
      s[R.e i] := s[R.m (49+2*i)]
    let single ← batch s 7 4
    s[R.result] := s[R.result] + first + dot2 (s[R.sel 10]+s[R.sel 12]) second s[R.sel 12] single
    return s

-- Canonical base-four decomposition and variable-width query index.
@[internal] def digits (input : Array Nat) (_k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let mut all := 0
    let mut index := 0
    let mut top := 0
    for i in [0:32] do
      let d := s[R.m (6+i)]
      let v := mul d (sub d (3*one))
      s[R.e i] := mul v (v+2*one)
      let weighted := scale d (1 <<< (2*i))
      all := all + weighted
      index := index + choose (wlt i 8) weighted 0
      if i >= 16 then
        top := top + scale d (1 <<< (2*i-32))
    for i in [0:6] do
      let flag := s[R.m (48+i)]
      index := index + scale (mul flag s[R.m (14+i)]) (1 <<< (16+2*i))
      s[R.e (35+i)] := less (sqr flag) flag
    s[R.e 32] := less all s[R.m 0]
    s[R.e 33] := less (mul s[R.m 38] (sub top (ofBase 0xffffffff))) one
    s[R.e 34] := less index s[R.m 3]
    s[R.e 41] := s[R.m 4]
    s[R.e 42] := s[R.m 5]
    s[R.e 43] := s[R.m 54]
    s[R.e 44] := s[R.m 55]
    s[R.e 45] := s[R.m 62]
    s[R.e 46] := s[R.m 63]
    let total ← batch s 0 47
    s[R.result] := s[R.result] + mul s[R.sel 13] total
    return s

-- Eight equality factors checked in pairs, then four S-boxes with
-- committed cubes. Each chip has its own eight ascending weights.
@[internal] def nonlinear (input : Array Nat) (_k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let mut x := s[R.port 8]
    let mut w := s[R.port 9]
    for i in [0:4] do
      let x2 := sqr x
      let nextX ← tripleAt s (choose (weq i 3) 33 (36+3*i))
      let nextW ← tripleAt s (choose (weq i 3) 30 (45+3*i))
      let first := mul w (one+mul s[R.port (2*i)] (sub x one))
      let second := mul first (one+mul s[R.port (2*i+1)] (less x2 one))
      s[R.e (2*i)] := sub second nextW
      s[R.e (2*i+1)] := sub (sqr x2) nextX
      x := nextX
      w := nextW
    let eq ← batch s 0 8
    for i in [0:4] do
      let a := s[R.port i]+s[R.port (4+i)]
      let cube ← tripleAt s (36+3*i)
      s[R.e (2*i)] := less cube (mul a (sqr a))
      s[R.e (2*i+1)] := less s[R.port (8+i)] (mul a (sqr cube))
    let boxes ← batch s 0 8
    s[R.result] := s[R.result] + dot2 s[R.sel 14] eq s[R.sel 16] boxes
    return s

-- Dot products, multiply-add gates, the four fixed cells, and the
-- requirement that the program constants lie in the base field.
@[internal] def linear (input : Array Nat) (_k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    for i in [0:2] do
      let k := 8*i
      let a := dot2 s[R.port k] s[R.port (k+1)] s[R.port (k+2)] s[R.port (k+3)]
      s[R.e i] := sub (a+mul s[R.port (k+4)] s[R.port (k+5)]+s[R.port (k+6)]) s[R.port (k+7)]
    let dots ← batch s 0 2
    for i in [0:4] do
      let k := 4*i
      s[R.e i] := sub (mul s[R.port k] s[R.port (k+1)]+s[R.port (k+2)]) s[R.port (k+3)]
    let gates ← batch s 0 4
    let fixed := sub (s[R.port 0] + mul s[R.alpha 1] s[R.port 1] + dot2 s[R.alpha 2] s[R.port 2] s[R.alpha 3] s[R.port 3])
      (triple s[R.alpha 1] s[R.alpha 2] s[R.alpha 3])
    let mut constants := 0
    for i in [0:16] do
      constants := constants + mul s[R.alpha i] (less s[R.port i] s[R.m (3*i)])
    s[R.result] := s[R.result] + dot2 s[R.sel 15] dots s[R.sel 17] gates + dot2 s[R.sel 20] fixed s[R.sel 19] constants
    return s

@[internal] def evaluate (input c : Array Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    for i in [0:84] do
      s[R.m i] := c[C.pub (pMain+i)]
    for i in [0:13] do
      s[R.point i] := c[C.pub (pPoint+i)]
    s ← selectors s 0
    for i in [0:3] do
      s[R.perm i] := c[C.core i]
    for i in [0:16] do
      let x ← tripleAt s (3*i)
      s[R.port i] := x
    let mut w := one
    for i in [0:69] do
      s[R.alpha i] := w
      w := mul w c[C.pub pAlpha]
    s[R.gamma] := c[C.pub (pBus+1)]
    w := one
    for i in [0:6] do
      s[R.beta i] := w
      w := mul w c[C.pub pBus]
    s ← cycles s 0
    s ← mirrors s 0
    s ← leaves s 0
    s ← chains s 0
    s ← combineLeaves s c
    s ← third s 0
    s ← folds s 0
    s ← digits s 0
    s ← nonlinear s 0
    s ← linear s 0
    let mut publicWords := 0
    for j in [0:9] do
      publicWords := publicWords + mul s[R.alpha (4+j)] (less s[R.port (4+j)] c[C.words j])
    let mut width := 0
    for j in [0:6] do
      width := width + mul s[R.alpha (47+j)] s[R.m (48+j)]
    let digits := mul s[R.sel 13] (sub width (s[R.alpha 47]+s[R.alpha 48]))
    let low := dot2 s[R.alpha 47] s[R.sel 35] s[R.alpha 48] (s[R.sel 35]+s[R.sel 36])
    let upper := dot2 s[R.alpha 49] (s[R.sel 31]+s[R.sel 32]) s[R.alpha 50] s[R.sel 32]
    let boundary := dot2 s[R.alpha 60] s[R.m 60] s[R.alpha 61] s[R.m 61]
    let pins := dot2 s[R.sel 20] publicWords (s[R.sel 21]+s[R.sel 22]) boundary
    s[R.result] := s[R.result] + less (digits+low) upper + pins + mul s[R.alpha 68] s[R.bus]
    return s

@[internal] def run (c : Array Nat) : Tarn.Surface.Pure (Array Nat) := fun cd => kernel_do
  let s ← evaluate R.zeros c cd
  return c.set! C.rair s[R.result]!

end Vmless.Fixed
