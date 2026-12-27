import Front
open Tarn.Surface
open scoped Tarn.Surface.WordOps
open Tarn (choose weq wlt wiszero)
set_option maxRecDepth 32000

-- Public reduction of the Vmless inner BEEP. Its authenticated leaves
-- and closing coefficients live in the n17 table. The two leaf sums,
-- all machine openings and the closing digest are bound in the same
-- order as beep::recursive::reduce.
namespace Vmless.Inner

buffer! S [
  msg : 82, ok : 1, h : 1, claim : 1, cursor : 1, root1 : 1, seed : 1,
  coins : 19, z0 : 4, z1 : 4, beta : 28, y : 4, y0 : 4,
  idx : 24, gamma : 2, powers : 1
]

-- The public part is exactly 5008 bytes, packed at C.tab 2.
@[internal] def rd (b : Array Nat) (pos : Nat) : Pure Nat := tarn_do
  unchecked do
    let slot := (pos >>> 5) &&& 255
    let shift := (pos &&& 31)*8
    return (b[C.tab (2+slot)] <<< shift) ||| (b[C.tab (3+slot)] >>> (256-shift))


@[internal] def drawHash (state label round index retry : Nat) : Pure Nat := tarn_do
  let tail := (4 <<< 160) ||| (round <<< 128) ||| (4 <<< 96) ||| (index <<< 64) ||| (4 <<< 32) ||| retry
  let mut digest := 0
  if label < 0x10000000000000000 then
    digest ← Pure.keccakPacked [(0x030000000500000020,23,9),(state,0,32),(label,21,11),(tail,8,24)]
  else
    if label < 0x100000000000000000000 then
      digest ← Pure.keccakPacked [(0x030000000500000020,23,9),(state,0,32),(label,19,13),(tail,8,24)]
    else
      digest ← Pure.keccakPacked [(0x030000000500000020,23,9),(state,0,32),(label,18,14),(tail,8,24)]
  return digest

-- The challenge with its retries, as in Field, without a require: the
-- third value is one when a canonical draw was found.
@[internal] def challenge (state label round : Nat) : Pure (Nat × Nat × Nat) := tarn_do
  let mut h := 0
  let mut found := 0
  for retry in [0:4294967296] do
    h ← drawHash state label round 0 retry
    found := wlt (h >>> 192) p &&& wlt ((h >>> 128) &&& lane) p &&& wlt ((h >>> 64) &&& lane) p
    if found == 1 then break
  return (h,wide h,found)

-- Answer y split by its coin b into e0 = y - b e1 and e1, folded at r with
-- r1 = 1 - r: r1 e0 + r e1, reduced.
@[internal] def foldY (y b e1 r r1 : Nat) := dot2 r1 (sub y (mul b e1)) r e1

-- Coins [first, stop) of one round. Each message holds the round polynomial
-- c0 + c1 X + c2 X^2 as c0 and c2, then the split e1 of each answer. The
-- absorbed message is c0, c1, c2 with c1 = claim - 2 c0 - c2, then the four
-- splits. Answer t folds with the row coin k t + i of the round, where k is
-- the number of coins.
@[internal] def sumcheck (input b : Array Nat) (first stop : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let k := stop-first
    let mut claim := s[S.claim]
    let mut pos := s[S.cursor]
    let mut h := s[S.h]
    let mut acc := 0
    let mut good := 1
    for i in [0:(k &&& 7)] do
      let j := first+i
      let w0 ← rd b pos
      let w1 ← rd b (pos+24)
      let a := wide w0
      let c := wide w1
      acc := acc ||| carry a ||| carry c
      let w := thin (sub claim (2*a+c))
      let m := ((w >>> 128) <<< 160) ||| (((w >>> 64) &&& lane) <<< 80) ||| (w &&& lane)
      let q0 ← rd b (pos+48)
      let q1 ← rd b (pos+80)
      let q2 ← rd b (pos+112)
      let t ← Pure.keccakPacked [(absorb,23,9),(h,0,32),
        (0x0000000d626565702f73756d636865636b00000004,11,21),(j,28,4),(168,28,4),
        (w0,0,24),(w <<< 64,0,24),(w1,0,24),
        (q0,0,32),(q1,0,32),(q2,0,32)]
      let (h1,r,f) ← challenge t 0x9626565702f666f6c64 j
      good := good &&& f
      h := h1
      s[S.coins 0 + (j &&& 15)] := r
      claim := a + mul r (m + mul r c)
      let r1 := less one r
      let e0 := wide q0
      -- Three adjacent words hold four 24-byte splits. Extract each
      -- lane directly, without constructing unaligned 256-bit words.
      let e1 := join (q0 &&& lane) (q1 >>> 192) ((q1 >>> 128) &&& lane)
      let e2 := join ((q1 >>> 64) &&& lane) (q1 &&& lane) (q2 >>> 192)
      let e3 := join ((q2 >>> 128) &&& lane) ((q2 >>> 64) &&& lane) (q2 &&& lane)
      acc := acc ||| carry e0 ||| carry e1 ||| carry e2 ||| carry e3
      s[S.y 0] := foldY s[S.y 0] s[S.beta 0 + (i &&& 31)] e0 r r1
      s[S.y 1] := foldY s[S.y 1] s[S.beta 0 + ((k+i) &&& 31)] e1 r r1
      s[S.y 2] := foldY s[S.y 2] s[S.beta 0 + ((2*k+i) &&& 31)] e2 r r1
      s[S.y 3] := foldY s[S.y 3] s[S.beta 0 + ((3*k+i) &&& 31)] e3 r r1
      pos := pos+144
    s[S.ok] := s[S.ok] &&& clean acc &&& good
    s[S.h] := h
    s[S.claim] := claim
    s[S.cursor] := pos
    return s

-- The root of U1 under "beep/root1", the points z1 and their row coins under
-- "beep/z1" and "beep/b1", and the combined answers y1 under "beep/y1". The
-- folded round-zero answers move to y0.
@[internal] def round1 (input b : Array Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let pos := s[S.cursor]
    let root ← rd b pos
    let mut h ← Pure.keccakPacked [(absorb,23,9),(s[S.h],0,32),
      (0x0000000a626565702f726f6f7431000000040000000000000020,6,26),(root,0,32)]
    let mut good := 1
    for t in [0:4] do
      let (h1,z,f) ← challenge h 0x7626565702f7a31 t
      good := good &&& f
      h := h1
      s[S.z1 t] := z
    for j in [0:20] do
      let (h1,v,f) ← challenge h 0x7626565702f6231 j
      good := good &&& f
      h := h1
      s[S.beta j] := v
    let at0 := pos+32
    let next ← Pure.keccakPacked [(absorb,23,9),(h,0,32),
      (0x00000007626565702f7931000000040000000000000060,9,23),
      ((← rd b at0),0,32),((← rd b (at0+32)),0,32),((← rd b (at0+64)),0,32)]
    let mut acc := 0
    for t in [0:4] do
      let v := wide (← rd b (at0+24*t))
      acc := acc ||| carry v
      s[S.y0 t] := s[S.y t]
      s[S.y t] := v
    s[S.ok] := s[S.ok] &&& clean acc &&& good
    s[S.h] := next
    s[S.root1] := root
    s[S.cursor] := at0+96
    return s

-- The first eight bytes of
-- keccak256("starkryoshka/beep/domain/v1" || round || index) shifted right by
-- one bit, a 63-bit word below p.
@[internal] def point (round index : Nat) : Pure Nat := tarn_do
  let x ← Pure.keccakPacked [(0x737461726b72796f73686b612f626565702f646f6d61696e2f7631,5,27),
    (round,31,1),(index,24,8)]
  return x >>> 193


@[internal] def beginCore (input c : Array Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let mut h := c[C.initCore]
    let mut good := 1
    for t in [0:4] do
      let (h1,z,f) ← challenge h 0x7626565702f7a30 t
      good := good &&& f
      h := h1
      s[S.z0 t] := z
    for j in [0:28] do
      let (h1,v,f) ← challenge h 0x7626565702f6230 j
      good := good &&& f
      h := h1
      s[S.beta j] := v
    let seed ← Pure.keccakPacked [(absorb,23,9),(h,0,32),
      (0x00000007626565702f7930000000040000000000000060,9,23),
      (c[C.tab 3],0,32),(c[C.tab 4],0,32),(c[C.tab 5],0,32)]
    s[S.seed] := seed
    let mut acc := 0
    for t in [0:4] do
      let y := wide (← rd c (32+24*t))
      acc := acc ||| carry y
      s[S.y t] := y
    s[S.msg 0] := (absorb <<< 184) ||| (seed >>> 72)
    s[S.msg 1] := (seed <<< 184) ||| 0x000000076d616368696e65000000040000000000000a08
    for i in [0:80] do
      s[S.msg (2+i)] := c[C.tab (6+i)]
    let next ← Pure.keccakPacked (Tarn.Read.packedParts (Tarn.Read.tabulate (fun i => s[Tarn.wadd 0 i]!) 0 41).toArray 0 32 ++
      Tarn.Read.packedParts (Tarn.Read.tabulate (fun i => s[Tarn.wadd 41 i]!) 0 41).toArray 0 32 ++
      [(c[C.tab 86],0,8)])
    let mut v := 0
    for i in [0:84] do
      v := mul v c[C.pub pEta] + c[C.pub (pMain+83-i)]
    s[S.ok] := good &&& clean acc
    s[S.claim] := v
    s[S.h] := next
    s[S.cursor] := 2696
    return s

-- Keccak grinding and sampling with replacement. Query order is the
-- original draw order. Powers one to four are for the DEEP answers.
@[internal] def queries (input c : Array Nat) (r : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let pos := s[S.cursor]
    let mut h ← Pure.keccakPacked [(0x060000000300000020,23,9),(s[S.h],0,32),
      (4,28,4),(r,28,4),(8,28,4),((← rd c pos),0,8)]
    let good := wiszero (h >>> choose r 235 232)
    for j in [0:((14-4*r) &&& 15)] do
      h ← drawHash h 0xa626565702f7175657279 r j 0
      s[S.idx 0 + ((14*r+j) &&& 31)] := h >>> (234+r)
    let (h1,gamma,f) ← challenge h 0xa626565702f67616d6d61 r
    s[S.gamma r] := gamma
    let mut v := s[S.claim] + c[C.sums r]
    let mut g := gamma
    for t in [0:4] do
      v := v + mul g (choose r s[S.y t] s[S.y0 t])
      g := mul g gamma
    let next ← Pure.keccakPacked [(absorb,23,9),(h1,0,32),
      (0x000000076c65616673756d00000004,17,15),(r,28,4),(24,28,4),((← rd c (pos+8)),0,24)]
    s[S.claim] := v
    s[S.ok] := s[S.ok] &&& good &&& f
    s[S.h] := next
    s[S.cursor] := pos+32
    return s

-- Bind the digest of the closing polynomial, then batch the second
-- query set and the DEEP checks into the last seven quadratic folds.
@[internal] def finish (input c : Array Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let hh ← Pure.keccakPacked [(absorb,23,9),(s[S.h],0,32),
      (0x00000007626565702f7066000000040000000000000020,9,23),((← rd c 4584),0,32)]
    s[S.h] := hh
    s[S.cursor] := 4616
    s ← queries s c 1
    let mut h := s[S.h]
    let mut v := s[S.claim]
    let mut good := s[S.ok]
    let mut acc := 0
    for i in [0:7] do
      let pos := 4648+48*i
      let a ← rd c pos
      let b ← rd c (pos+24)
      let u ← Pure.keccakPacked [(absorb,23,9),(h,0,32),
        (0x00000007636c6f73696e6700000004,17,15),(12+i,28,4),(48,28,4),(a,0,24),(b,0,24)]
      let (h1,x,f) ← challenge u 0x9626565702f666f6c64 (12+i)
      good := good &&& f
      h := h1
      let m := wide a
      let n := wide b
      acc := acc ||| carry m ||| carry n
      v := m + mul x (sub v (2*m+n) + mul x n)
      s[S.coins (12+i)] := x
    s[S.claim] := v
    s[S.ok] := good &&& clean acc
    return s

-- The suffix of the folded evaluation functional at an extension point.
@[internal] def deepTerm (s : Array Nat) (z start : Nat) : Pure Nat := tarn_do
  unchecked do
    let mut v := one
    let mut x := z
    for j in [0:((19-start) &&& 15)] do
      v := mul v (one + mul s[S.coins ((start+j) &&& 31)] (sub x one))
      x := sqr x
    return v

@[internal] def baseTerm (s : Array Nat) (z start : Nat) : Pure Nat := tarn_do
  unchecked do
    let mut v := one
    let mut x := z
    for j in [0:((19-start) &&& 15)] do
      v := mul v (one + times1 s[S.coins ((start+j) &&& 31)] (x+p-1))
      x := mulmod x x p
    return v

@[internal] def terms (s : Array Nat) (r : Nat) : Pure Nat := tarn_do
  unchecked do
    let mut v := 0
    let gamma := s[S.gamma r]
    let start := 7+5*r
    for j in [0:((14-4*r) &&& 15)] do
      let idx := s[S.idx 0 + ((14*r + (13-4*r-j)) &&& 31)]
      let x ← point r idx
      let e ← baseTerm s x start
      v := mul gamma (v+e)
    for j in [0:4] do
      let e ← deepTerm s (choose r s[S.z1 (3-j)] s[S.z0 (3-j)]) start
      v := mul gamma (v+e)
    return v

@[internal] def evaluate (input c : Array Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    s ← beginCore s c
    s ← sumcheck s c 0 7
    s ← round1 s c
    s ← queries s c 0
    s ← sumcheck s c 7 12
    s ← finish s c
    let a ← terms s 0
    let b ← terms s 1
    s[S.powers] := a+b
    return s

@[internal] def run (c : Array Nat) : Tarn.Surface.Pure (Array Nat) := fun cd => kernel_do
  let s ← evaluate S.zeros c cd
  let mut c := c
  c[C.good] := s[S.ok]!
  c[C.suffix] := s[S.powers]!
  c[C.lastClaim] := s[S.claim]!
  c[C.rawSeed] := s[S.seed]!
  c[C.pub (pCoins+0)] := s[S.coins 0]!
  c[C.pub (pCoins+1)] := s[S.coins 1]!
  c[C.pub (pCoins+2)] := s[S.coins 2]!
  c[C.pub (pCoins+3)] := s[S.coins 3]!
  c[C.pub (pCoins+4)] := s[S.coins 4]!
  c[C.pub (pCoins+5)] := s[S.coins 5]!
  c[C.pub (pCoins+6)] := s[S.coins 6]!
  c[C.pub (pCoins+7)] := s[S.coins 7]!
  c[C.pub (pCoins+8)] := s[S.coins 8]!
  c[C.pub (pCoins+9)] := s[S.coins 9]!
  c[C.pub (pCoins+10)] := s[S.coins 10]!
  c[C.pub (pCoins+11)] := s[S.coins 11]!
  c[C.pub (pCoins+12)] := s[S.coins 12]!
  c[C.pub (pCoins+13)] := s[S.coins 13]!
  c[C.pub (pCoins+14)] := s[S.coins 14]!
  c[C.pub (pCoins+15)] := s[S.coins 15]!
  c[C.pub (pCoins+16)] := s[S.coins 16]!
  c[C.pub (pCoins+17)] := s[S.coins 17]!
  c[C.pub (pCoins+18)] := s[S.coins 18]!
  c[C.pub (pGamma0+0)] := s[S.gamma 0]!
  c[C.pub (pGamma0+1)] := s[S.gamma 1]!
  c[C.indices 0] := s[S.idx 0]!
  c[C.indices 1] := s[S.idx 1]!
  c[C.indices 2] := s[S.idx 2]!
  c[C.indices 3] := s[S.idx 3]!
  c[C.indices 4] := s[S.idx 4]!
  c[C.indices 5] := s[S.idx 5]!
  c[C.indices 6] := s[S.idx 6]!
  c[C.indices 7] := s[S.idx 7]!
  c[C.indices 8] := s[S.idx 8]!
  c[C.indices 9] := s[S.idx 9]!
  c[C.indices 10] := s[S.idx 10]!
  c[C.indices 11] := s[S.idx 11]!
  c[C.indices 12] := s[S.idx 12]!
  c[C.indices 13] := s[S.idx 13]!
  c[C.indices 14] := s[S.idx 14]!
  c[C.indices 15] := s[S.idx 15]!
  c[C.indices 16] := s[S.idx 16]!
  c[C.indices 17] := s[S.idx 17]!
  c[C.indices 18] := s[S.idx 18]!
  c[C.indices 19] := s[S.idx 19]!
  c[C.indices 20] := s[S.idx 20]!
  c[C.indices 21] := s[S.idx 21]!
  c[C.indices 22] := s[S.idx 22]!
  c[C.indices 23] := s[S.idx 23]!
  return c

end Vmless.Inner
