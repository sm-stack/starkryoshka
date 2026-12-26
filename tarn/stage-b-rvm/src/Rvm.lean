import Front
open Tarn.Surface
open scoped Tarn.Surface.WordOps
open Tarn (choose weq wlt wiszero)
set_option maxRecDepth 32000

-- One-tree CORE_SHRINK. Offsets in m follow rvm::layout, with the
-- twenty next-row openings at 64. Selectors 0..20 follow layout::sel.
-- The one-tree relation needs neither FIRST nor LAST, so index is at 21.
namespace StageBRvm.Rvm

buffer! R [
  m : 84, sel : 22, point : 13, tab : 39, ends : 12, beta : 8, eq : 32,
  num : 24, tuple : 24, addr : 16, port : 16, alpha : 69, leaf : 16,
  e : 48, perm : 3, index : 1, wired : 1, fold : 1, program : 1,
  sum : 1, ok : 1, bus : 1, result : 1
]

namespace Bus
@[internal] def sqr (x : Nat) := square x
@[internal] def mul (a b : Nat) := times a b
@[internal] def scale (a x : Nat) := times1 a x
@[internal] def dot2 (a b c d : Nat) := sum2 a b c d

-- Third-row prefixes for the program hash, transcript and authentication
-- chains. The fourth boundary includes the final permutation. At each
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

-- Sum below x and mass at x for a contiguous chip boundary.
@[internal] def cutoff (s : Array Nat) (x : Nat) : Pure (Nat × Nat) := tarn_do
  unchecked do
    let mut a := 0
    let mut w := one
    for i in [0:13] do
      let j := 12-i
      let hit := mul w s[R.point j]
      let miss := less w hit
      w := miss
      if (x >>> j) &&& 1 == 1 then
        a := a + miss
        w := hit
    return (a,w)

-- Block starts for Key::CORE_SHRINK. 2 and 1418 start the hash and
-- transcript transitions. 2018 is the last row before the first chain.
table! limits : Array Nat := #[6336,6394,6482,6557,6685,7166,7204,7688,8083,7705,2,1418]

@[internal] def selectors (input : Array Nat) (_k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    s[R.tab 0] := one
    for j in [0:12] do
      let r := s[R.point j]
      for i in [0:3] do
        let v := s[R.tab (3*j+i)]
        s[R.tab (3*j+3+i)] := v + mul r (sub s[R.tab (3*j+(i+2-(j &&& 1))%3)] v)
    let (_,_,hash,_) ← progression s 1416
    let (_,_,tape,before) ← progression s 2018
    let (_,_,last,_) ← progression s 6333
    let (a,b,c,_) ← progression s 6336
    s[R.sel 0] := a
    s[R.sel 1] := b
    s[R.sel 2] := c
    s[R.sel 3] := hash
    s[R.sel 4] := sub tape hash
    s[R.sel 5] := sub last tape
    s[R.sel 6] := sub c (tape+before)
    for i in [0:12] do
      let (v,atX) ← cutoff s limits[i % 12]!
      s[R.ends i] := v
      if i == 7 then
        s[R.sel 20] := atX
      if i > 9 then
        s[R.sel (i-3)] := atX
    for i in [0:2] do
      let block := sub s[R.ends (i+1)] s[R.ends i]
      let odd := mul block s[R.point 0]
      s[R.sel (9+2*i)] := less block odd
      s[R.sel (10+2*i)] := odd
    for i in [2:8] do
      s[R.sel (11+i)] := sub s[R.ends (i+1)] s[R.ends i]
    s[R.sel 19] := sub s[R.ends 9] (s[R.ends 7]+s[R.sel 20])
    let mut index := 0
    for i in [0:13] do
      index := index + (1 <<< i)*s[R.point i]
    s[R.sel 21] := scale index 1
    -- Canonical selectors keep all small multiples and sums below 256p.
    for i in [0:21] do
      s[R.sel i] := scale s[R.sel i] 1
    s[R.index] := scale (sub s[R.sel 21] (2*one)) 0xaaaaaaaa00000001
    s[R.wired] := s[R.sel 15]+s[R.sel 16]+s[R.sel 17]
    s[R.fold] := s[R.sel 10]+s[R.sel 12]
    s[R.program] := s[R.wired]+s[R.fold]+s[R.sel 9]+s[R.sel 11]+s[R.sel 13]+s[R.sel 14]
    return s

-- Accumulate the public rational sum over one denominator. Its inverse
-- exists exactly when none of the nine public cells meets a pole.
@[internal] def publicSum (c : Array Nat) : Pure (Nat × Nat) := tarn_do
  unchecked do
    let beta := c[C.pub pBus]
    let b2 := sqr beta
    let g := c[C.pub (pBus+1)]
    let mut n := 0
    let mut d := one
    for i in [0:9] do
      let den := sub g (one+(4+i)*beta+scale b2 (c[C.words i] >>> 160))
      n := mul n den + d
      d := mul d den
    let reciprocal ← inv d
    return (mul n reciprocal,weq (mul d reciprocal) one)

-- Set up the sixteen memory ports. addr is the selected address, num
-- the signed multiplicity. Both include the contributions of all chips.
@[internal] def ports (input : Array Nat) (_k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let memory := s[R.sel 18]
    let tape := s[R.sel 4]
    let base := s[R.sel 9]
    let ext := s[R.sel 11]
    let eq := s[R.sel 14]
    let digits := s[R.sel 13]
    let fold := s[R.fold]
    let lead := base+ext+eq
    let cells := mul memory (sub (16*s[R.sel 21]) (ofBase 123008))
    let out := mul tape (sub (4*s[R.index]) (ofBase 816))
    let q0 := s[R.m 60]
    let q1 := s[R.m 61]
    let two := dot2 ext q0 base q1
    let first := mul lead q0
    -- The first twelve ports are wired on all three arithmetic chips.
    -- On the equality chip the last four instead use the auxiliary addresses.
    let steps := sub (two + mul eq q0) (6*base)
    let offset := sub two (6*base)
    for k in [0:12] do
      let addr := s[R.m (48+k)]
      let a := cells + k*memory + mul s[R.wired] addr
      let q := s[R.m (53+k-weq k 11)]
      let tailAddr := offset + k*(base+ext) + mul eq q + eq*weq k 11
      let headAddr := choose (wlt k 6) first steps + k*lead
      s[R.addr k] := a + choose (wlt k 8) headAddr tailAddr
      s[R.num k] := less (lead+s[R.wired]) (mul memory addr)
    let wire := s[R.sel 15]+s[R.sel 17]
    let tailBase := cells + out + mul ext q0
    for k in [12:16] do
      let addr := s[R.m (48+k)]
      s[R.addr k] := tailBase + k*(memory+ext) + mul wire addr + (k-12)*tape
      s[R.num k] := less (wire+tape+ext) (mul memory addr)
    for i in [0:2] do
      s[R.addr i] := s[R.addr i]+mul digits s[R.m (60+i)]
      s[R.num i] := s[R.num i]+digits
    s[R.addr 12] := s[R.addr 12]+mul base s[R.m 62]
    s[R.num 12] := s[R.num 12]+base
    let coins := mul fold q0
    for i in [1:5] do
      s[R.addr i] := s[R.addr i]+coins+(i-1)*fold
    let output := mul fold q1
    s[R.addr 5] := s[R.addr 5]+output
    s[R.addr 7] := s[R.addr 7]+mul fold s[R.m 62]
    for i in [0:2] do
      let on := choose i s[R.sel 10] fold
      let root := mul on s[R.m (48+i)]
      s[R.addr (8+2*i)] := s[R.addr (8+2*i)]+root
      s[R.addr (9+2*i)] := s[R.addr (9+2*i)]+root+on
    s[R.addr 12] := s[R.addr 12]+mul fold s[R.m 63]
    s[R.addr 13] := s[R.addr 13]+output+fold
    for i in [1:14] do
      let on := choose (weq i 10 + weq i 11) s[R.sel 10] fold
      s[R.num i] := s[R.num i] + choose (weq i 6) 0 on
    for k in [0:16] do
      let x := dot2 s[R.beta 1] s[R.addr k] s[R.beta 2] s[R.m (3*k)]
      s[R.tuple k] := one + x + dot2 s[R.beta 3] s[R.m (3*k+1)] s[R.beta 4] s[R.m (3*k+2)]
    return s

-- Terms 16..19 read the next rate. Fold rows also request a chain
-- start, a final digest and a leaf address, once per committed tree.
@[internal] def requests (input : Array Nat) (_k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let chain := s[R.sel 5]
    let tape := s[R.sel 4]
    let reads := chain+tape
    let count := less reads (mul chain s[R.m 61])
    let address := dot2 chain s[R.m 52] tape (sub (4*s[R.index]) (ofBase 1616))
    let b1 := s[R.beta 1]
    let b2 := s[R.beta 2]
    let b3 := s[R.beta 3]
    let b4 := s[R.beta 4]
    let b5 := s[R.beta 5]
    let b6 := s[R.beta 6]
    for j in [0:4] do
      let v := one + j*b1 + mul b2 s[R.m (64+3*j)] + dot2 b3 s[R.m (65+3*j)] b4 s[R.m (66+3*j)]
      s[R.num (16+j)] := count
      s[R.tuple (16+j)] := dot2 b1 address reads v
    let begin := 3*one + 4*b2 + b3 + 7*b5 + dot2 b4 s[R.m 21] b6 s[R.m 36]
    let finish := 5*one + mul b2 s[R.m 19] + scale s[R.beta 7] 0xefffffff00000001
    for i in [0:2] do
      let on := choose i s[R.sel 10] s[R.fold]
      let k := 21-5*i
      let place := dot2 b1 s[R.m (50+i)] b2 s[R.m (54+i)]
      let dg := dot2 b3 s[R.m (24+6*i)] b4 s[R.m (25+6*i)] + dot2 b5 s[R.m (26+6*i)] b6 s[R.m (27+6*i)]
      s[R.num k] := s[R.num k]+on
      s[R.num (k+1)] := sub s[R.num (k+1)] on
      s[R.num (k+2)] := sub s[R.num (k+2)] on
      s[R.tuple k] := s[R.tuple k] + mul on (begin+place)
      s[R.tuple (k+1)] := s[R.tuple (k+1)] + mul on (finish+dg+mul b1 s[R.m (52+i)])
      s[R.tuple (k+2)] := s[R.tuple (k+2)] + mul on (place+4*one)
    return s

-- Terms 20..23. A packed instruction consists of four 16-bit addresses
-- per word. Constants and program-hash rows also use these four terms.
@[internal] def instructions (input : Array Nat) (_k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let index := s[R.sel 21]
    let b1 := s[R.beta 1]
    let wired := s[R.wired]
    let second := wired+s[R.fold]+s[R.sel 13]
    let mut words := 0
    for i in [0:4] do
      let m := choose (weq i 0) 60 (44+4*i)
      let v := s[R.m m] + scale s[R.m (m+1)] 65536 + scale s[R.m (m+2)] 0x100000000 + scale s[R.m (m+3)] 0x1000000000000
      let on := choose (weq i 0) s[R.program] (choose (weq i 3) wired second)
      words := words + mul on (mul s[R.beta (2+i)] v)
    s[R.num 20] := s[R.program]
    s[R.tuple 20] := words + mul s[R.program] (2*one + mul b1 (sub index (ofBase 6336)))
    let constantRows := s[R.sel 19]
    let hash := s[R.sel 3]
    for j in [0:4] do
      let m := 12*j
      let v := dot2 s[R.beta 2] s[R.m m] s[R.beta 3] s[R.m (m+3)] +
        dot2 s[R.beta 4] s[R.m (m+6)] s[R.beta 5] s[R.m (m+9)]
      let offset := sub (4*index+j*one) (ofBase 29404)
      let cell := 20+j
      s[R.num cell] := s[R.num cell] + constantRows
      s[R.tuple cell] := s[R.tuple cell] + mul constantRows (2*one + mul b1 offset + v)
      if j < 3 then
        let n := 64+4*j
        let w := dot2 s[R.beta 2] s[R.m n] s[R.beta 3] s[R.m (n+1)] +
          dot2 s[R.beta 4] s[R.m (n+2)] s[R.beta 5] s[R.m (n+3)]
        s[R.num cell] := less s[R.num cell] hash
        s[R.tuple cell] := s[R.tuple cell] + mul hash (2*one + mul b1 (sub (index+j*one) (2*one)) + w)
    return s

-- Receive and send chain state. tuple stores what is subtracted from
-- gamma. Signs of the numerators follow the direction on the bus.
@[internal] def chains (input : Array Nat) (_k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let b1 := s[R.beta 1]
    let b2 := s[R.beta 2]
    let b3 := s[R.beta 3]
    let b4 := s[R.beta 4]
    let b5 := s[R.beta 5]
    let b6 := s[R.beta 6]
    let own := s[R.sel 6]
    let chain := s[R.sel 5]
    let go := s[R.m 60]+s[R.m 61]
    let stop := sub one go
    let index := s[R.m 55]
    let place := mul b1 s[R.index]
    let state := 3*one + place + dot2 b2 s[R.m 53] b3 s[R.m 54] + dot2 b4 index b5 s[R.m 56] + mul b6 s[R.m 57]
    s[R.num 20] := less s[R.num 20] own
    s[R.tuple 20] := s[R.tuple 20] + mul own state
    let mut digest := 0
    for i in [0:4] do
      digest := digest + mul s[R.beta (3+i)] (s[R.m (36+i)]+s[R.m (16+i)])
    let finish := 5*one + place + digest + dot2 b2 s[R.m 56] s[R.beta 7] s[R.m 57]
    s[R.num 22] := s[R.num 22] + mul own stop
    s[R.tuple 22] := s[R.tuple 22] + mul own finish
    let diff := scale (3*index+s[R.m 62]+2*s[R.m 63]) 0xbfffffff40000001
    let next := less index (mul s[R.m 61] diff)
    let start := place+b1+mul b2 s[R.m 52]
    let sent := 3*one+4*b2+start+dot2 b3 s[R.m 60] b4 next + dot2 b5 s[R.m 58] b6 s[R.m 59]
    s[R.num 21] := s[R.num 21] + mul chain go
    s[R.tuple 21] := s[R.tuple 21] + mul chain sent
    s[R.num 23] := s[R.num 23] + mul chain stop
    s[R.tuple 23] := s[R.tuple 23] + mul chain (start+4*one)
    return s

-- Interpolate the 24 terms and the eight padding denominators (one)
-- at the five coordinates of the last GKR layer.
@[internal] def batch (input c : Array Nat) : Pure (Array Nat) := tarn_do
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
      den := den + mul s[R.eq i] (sub gamma s[R.tuple i])
    for i in [24:32] do
      den := den + s[R.eq i]
    s[R.bus] := num + mul c[C.pub pLambda] den
    return s

@[internal] def evaluate (input c : Array Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    for i in [0:84] do
      s[R.m i] := c[C.pub (pMain+i)]
    for i in [0:13] do
      s[R.point i] := c[C.pub (pPoint+i)]
    let mut v := one
    for i in [0:8] do
      s[R.beta i] := v
      v := mul v c[C.pub pBus]
    let (sum,ok) ← publicSum c
    s[R.sum] := sum
    s[R.ok] := ok
    s ← selectors s 0
    s ← ports s 0
    s ← requests s 0
    s ← instructions s 0
    s ← chains s 0
    s ← batch s c
    return s

-- Only direct stores may cross the satellite boundary.
@[internal] def run (c : Array Nat) : Tarn.Surface.Pure (Array Nat) := fun cd => kernel_do
  let s ← evaluate R.zeros c cd
  let mut c := c
  c[C.rsum] := s[R.sum]!
  c[C.rok] := s[R.ok]!
  c[C.bus] := s[R.bus]!
  c[C.selectors 0] := s[R.sel 0]!
  c[C.selectors 1] := s[R.sel 1]!
  c[C.selectors 2] := s[R.sel 2]!
  c[C.selectors 3] := s[R.sel 3]!
  c[C.selectors 4] := s[R.sel 4]!
  c[C.selectors 5] := s[R.sel 5]!
  c[C.selectors 6] := s[R.sel 6]!
  c[C.selectors 7] := s[R.sel 7]!
  c[C.selectors 8] := s[R.sel 8]!
  c[C.selectors 9] := s[R.sel 9]!
  c[C.selectors 10] := s[R.sel 10]!
  c[C.selectors 11] := s[R.sel 11]!
  c[C.selectors 12] := s[R.sel 12]!
  c[C.selectors 13] := s[R.sel 13]!
  c[C.selectors 14] := s[R.sel 14]!
  c[C.selectors 15] := s[R.sel 15]!
  c[C.selectors 16] := s[R.sel 16]!
  c[C.selectors 17] := s[R.sel 17]!
  c[C.selectors 18] := s[R.sel 18]!
  c[C.selectors 19] := s[R.sel 19]!
  c[C.selectors 20] := s[R.sel 20]!
  return c

end Bus

-- The chip constraints use ascending powers of alpha, with the bus
-- contribution at power 68. Permutation groups come from Air.permStage.
@[internal] def mul (a b : Nat) := times a b
@[internal] def dot2 (a b c d : Nat) := sum2 a b c d
@[internal] def scale (a b : Nat) := times1 a b
@[internal] def sqr (x : Nat) := square x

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
    let known := mul chain (less one node) + sponge
    let kept := sub (start+turn) (mul chain absorb + sponge)
    let fresh := mul chain (sub one (absorb+node))
    let tags := scale start 0x52564d5f50524f47 + scale turn 0x52564d5f46530002 + scale fresh 0x4c45414600000001
    let cap := sub (dot2 known (← four s 76) kept (← four s 48)) tags
    let program := ofBase 0xe9c5b0b735764689 + scale s[R.alpha 1] 0xdae23d8cb1e60a62 +
      scale s[R.alpha 2] 0x05c88665577221fc + scale s[R.alpha 3] 0xee1406c8b8ce1361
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
    s[R.e 11] := less s[R.m 59] (dot2 absorb g node (sqr g2))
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
    for i in [0:21] do
      s[R.sel i] := c[C.selectors i]
    for i in [0:3] do
      s[R.perm i] := c[C.core i]
    for i in [0:16] do
      let x ← tripleAt s (3*i)
      s[R.port i] := x
    let mut w := one
    for i in [0:69] do
      s[R.alpha i] := w
      w := mul w c[C.pub pAlpha]
    s ← third s 0
    s ← folds s 0
    s ← digits s 0
    s ← nonlinear s 0
    s ← linear s 0
    s[R.result] := s[R.result] + mul s[R.alpha 68] c[C.bus]
    return s

@[internal] def chips (c : Array Nat) : Tarn.Surface.Pure (Array Nat) := fun cd => kernel_do
  let s ← evaluate R.zeros c cd
  return c.set! C.rair s[R.result]!

def run (input : Array Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut c := input
    c ← Bus.run c
    c ← chips c
    return c

end StageBRvm.Rvm
