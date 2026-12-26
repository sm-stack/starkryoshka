import Front
open Tarn.Surface
open scoped Tarn.Surface.WordOps
open Tarn (choose weq wlt wiszero)
set_option maxRecDepth 32000

/-
The BEEP opening of the 2^18 table, `beep::verify_rows` with K0 = 6, up to
the final polynomial: round zero on 2^22 points with six folds, 13 queries
after 29 bits of work, round one on 2^21 points with five folds, 10 queries
after 21 bits of work. Adapted from the frozen core's `Opening.lean` and
`Queries.lean` (2^17 table, five folds, 14 queries), which this package does
not import.

The stage runs in a satellite, which cannot read the call data. The caller
copies the BEEP part of the proof, from `pcsAt` on, into `B.data`, so that a
cursor is a byte offset from `pcsAt` and `rd` reads the word there. The
caller also supplies the transcript state, the claim, the round-zero samples
and answers, the commitment root and the proof length. The stage leaves the
flag, the coins, the round-one claim and the values `Final` needs.
-/
namespace StageBRvm.Beep

buffer! B [
  ok : 1, h : 1, claim : 1, root : 1, len : 1, fin : 1, count : 1, gamma : 1, rest : 1, fok : 1,
  coins : 11, z0 : 4, z1 : 4, b0 : 24, y0 : 4, y1 : 4, xs : 13, pts : 10, val : 10,
  data : 1024
]

-- The private state of the opening. msg holds the absorbed final
-- polynomial; Tarn proves the hash of more than 64 words only from slot
-- zero. beta holds the row coins of the current round, six per point in
-- round zero and five in round one, y its combined answers as folded so
-- far, and y0 the folded round-zero answers. The distinct indices of a round
-- are in idx, with their domain points and folded leaves in pts and val;
-- place maps each draw to its distinct index. xs keeps the round-zero points
-- in draw order. eq is the row table of a round and wt its lane words for
-- round zero.
buffer! S [
  msg : 98,
  ok : 1, h : 1, claim : 1, cursor : 1, gamma : 1, root1 : 1, fin : 1, count : 1,
  coins : 11, z1 : 4, beta : 24, y : 4, y0 : 4, draw : 16, sorted : 16, place : 16,
  nodes : 16, idx : 16, pts : 16, val : 16, xs : 13, eq : 64, wt : 128
]

-- The proof word at byte offset pos from pcsAt. Shifts of 256 give zero.
def rd (b : Array Nat) (pos : Nat) : Nat :=
  (b[B.data 0 + ((pos >>> 5) &&& 1023)]! <<< ((pos &&& 31) * 8)) |||
    (b[B.data 0 + (((pos >>> 5) + 1) &&& 1023)]! >>> (256 - (pos &&& 31) * 8))

-- Every contract has its own copies of the small frames.
@[internal] def mul (a b : Nat) := times a b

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
def foldY (y b e1 r r1 : Nat) := sum2 r1 (sub y (mul b e1)) r e1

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
      let w0 := rd b pos
      let w1 := rd b (pos+24)
      let a := wide w0
      let c := wide w1
      acc := acc ||| carry a ||| carry c
      let w := thin (sub claim (2*a+c))
      let m := ((w >>> 128) <<< 160) ||| (((w >>> 64) &&& lane) <<< 80) ||| (w &&& lane)
      let t ← Pure.keccakPacked [(absorb,23,9),(h,0,32),
        (0x0000000d626565702f73756d636865636b00000004,11,21),(j,28,4),(168,28,4),
        (w0,0,24),(w <<< 64,0,24),(w1,0,24),
        (rd b (pos+48),0,32),(rd b (pos+80),0,32),(rd b (pos+112),0,32)]
      let (h1,r,f) ← challenge t 0x9626565702f666f6c64 j
      good := good &&& f
      h := h1
      s[S.coins 0 + (j &&& 15)] := r
      claim := a + mul r (m + mul r c)
      let r1 := less one r
      let e0 := wide (rd b (pos+48))
      let e1 := wide (rd b (pos+72))
      let e2 := wide (rd b (pos+96))
      let e3 := wide (rd b (pos+120))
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
    let root := rd b pos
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
      (rd b at0,0,32),(rd b (at0+32),0,32),(rd b (at0+64),0,32)]
    let mut acc := 0
    for t in [0:4] do
      let v := wide (rd b (at0+24*t))
      acc := acc ||| carry v
      s[S.y0 t] := s[S.y t]
      s[S.y t] := v
    s[S.ok] := s[S.ok] &&& clean acc &&& good
    s[S.h] := next
    s[S.root1] := root
    s[S.cursor] := at0+96
    return s

-- The final polynomial under "beep/pf": 64 bytes of frame and 96 words.
@[internal] def terminal (input b : Array Nat) (pos : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let h := s[S.h]
    s[S.msg 0] := (absorb <<< 184) ||| (h >>> 72)
    s[S.msg 1] := (h <<< 184) ||| 0x00000007626565702f7066000000040000000000000c00
    for i in [0:24] do
      let k := 4*i
      s[S.msg (2 + (k &&& 127))] := rd b (pos+32*k)
      s[S.msg (3 + (k &&& 127))] := rd b (pos+32*k+32)
      s[S.msg (4 + (k &&& 127))] := rd b (pos+32*k+64)
      s[S.msg (5 + (k &&& 127))] := rd b (pos+32*k+96)
    let next ← Tarn.Core.hashArray s 0 98 32
    s[S.h] := next
    s[S.cursor] := pos+3072
    return s

-- Every draw j becomes the key 32 index + j, so all keys are distinct. The
-- keys sit in lanes of 30 bits, eight to a word, and one subtraction with the
-- high bit of every lane set compares a key with all others: its rank is the
-- number of keys that are not larger. Equal indices are adjacent after the
-- sort. idx takes the distinct ones and place the place of each draw's index.
abbrev lanes : Nat := 0x40000001000000040000001000000040000001000000040000001
abbrev highs : Nat := 0x800000020000000800000020000000800000020000000800000020000000
abbrev unused : Nat := 0x1fffffff

-- Proof of work (29 bits before round zero, 21 before round one), then 13
-- or 10 indices of 22 or 21 bits under "beep/query".
@[internal] def sampleQueries (input b : Array Nat) (round : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let pos := s[S.cursor]
    let mut h ← Pure.keccakPacked [(0x060000000300000020,23,9),(s[S.h],0,32),
      (4,28,4),(round,28,4),(8,28,4),(rd b pos,0,8)]
    s[S.ok] := s[S.ok] &&& wiszero (h >>> choose round 235 227)
    let count := choose round 10 13
    for j in [10:16] do
      s[S.draw j] := unused
    for j in [0:(count &&& 15)] do
      h ← drawHash h 0xa626565702f7175657279 round j 0
      s[S.draw 0 + j % 16] := ((h >>> (234+round)) <<< 5) ||| j
    let mut w0 := 0
    let mut w1 := 0
    for i in [0:8] do
      w0 := (w0 <<< 30) ||| s[S.draw i]
      w1 := (w1 <<< 30) ||| s[S.draw (8+i)]
    for j in [0:(count &&& 15)] do
      let key := s[S.draw 0 + j % 16]
      let k := key*lanes + highs
      let hits := ((k-w0) &&& highs) + ((k-w1) &&& highs)
      let rank := ((hits >>> 29)*lanes) >>> 210
      s[S.sorted 0 + ((rank-1) &&& 15)] := key
    let mut n := 0
    let mut prev := 0x1000000
    for j in [0:(count &&& 15)] do
      let key := s[S.sorted j]
      let index := key >>> 5
      n := n+1-weq index prev
      prev := index
      s[S.idx 0 + ((n-1) &&& 15)] := index
      s[S.place 0 + (key &&& 15)] := n-1
    s[S.h] := h
    s[S.count] := n
    s[S.cursor] := pos+8
    return s

-- eq over the nb coins from first, entry i (bit c for coin first + c) in
-- eq, and for round zero, reduced, as the two lane words of its limbs in wt.
-- Six nested differences keep the limbs below 2^75. A row of 64 products by
-- values below 2^64 stays inside the lanes. Round one reads eq directly.
@[internal] def weights (input : Array Nat) (first nb : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    s[S.eq 0] := one
    let mut size := 1
    for c in [0:(nb &&& 7)] do
      let r := s[S.coins 0 + ((first+c) &&& 15)]
      for i in [0:(size &&& 63)] do
        let v := s[S.eq 0 + (i &&& 63)]
        let m := times v r
        s[S.eq 0 + ((i+size) &&& 63)] := m
        s[S.eq 0 + (i &&& 63)] := sub v m
      size := size <<< 1
    for i in [0:((64 >>> first) &&& 127)] do
      let v := times1 s[S.eq 0 + (i &&& 63)] 1
      s[S.eq 0 + (i &&& 63)] := v
      let l := (v >>> 80) &&& low
      s[S.wt 0 + (i &&& 63)] := lane0 (v >>> 160) l
      s[S.wt 64 + (i &&& 63)] := lane2 (v &&& low) l
    return s

-- A domain point: the first eight bytes of
-- keccak256("starkryoshka/beep/domain/v1" || round || index) shifted right by
-- one bit, a 63-bit word below p.
@[internal] def point (round index : Nat) : Pure Nat := tarn_do
  let x ← Pure.keccakPacked [(0x737461726b72796f73686b612f626565702f646f6d61696e2f7631,5,27),
    (round,31,1),(index,24,8)]
  return x >>> 193

-- The carries of the canonicity test of four base elements, in bits 64 and 192.
def spill (w : Nat) :=
  ((w &&& 0xffffffffffffffff0000000000000000ffffffffffffffff) + 0xffffffff000000000000000000000000ffffffff) |||
  (((w >>> 64) &&& 0xffffffffffffffff0000000000000000ffffffffffffffff) + 0xffffffff000000000000000000000000ffffffff)

-- sum_i eq_i leaf_i over the 64 base elements of a round-zero leaf at pos,
-- and the canonicity carries.
@[internal] def foldRow (s b : Array Nat) (pos : Nat) : Pure (Nat × Nat) := tarn_do
  unchecked do
    let mut u := 0
    let mut v := 0
    let mut acc := 0
    for i in [0:16] do
      let w := rd b (pos+32*i)
      acc := acc ||| spill w
      let k := 4*i
      let a0 := w >>> 192
      let a1 := (w >>> 128) &&& lane
      let a2 := (w >>> 64) &&& lane
      let a3 := w &&& lane
      u := u + a0*s[S.wt 0 + (k &&& 63)] + a1*s[S.wt 0 + ((k+1) &&& 63)]
      u := u + a2*s[S.wt 0 + ((k+2) &&& 63)] + a3*s[S.wt 0 + ((k+3) &&& 63)]
      v := v + a0*s[S.wt 64 + (k &&& 63)] + a1*s[S.wt 64 + ((k+1) &&& 63)]
      v := v + a2*s[S.wt 64 + ((k+2) &&& 63)] + a3*s[S.wt 64 + ((k+3) &&& 63)]
    return (join (limb0 u % p) (limb1 u v % p) (limb2 v % p), acc)

-- Read exactly one leaf for each distinct index: 64 base elements of 8
-- bytes. Hash it, fold it with the row weights and find its point. Then
-- every draw takes the point of its index.
@[internal] def leaves0 (input b : Array Nat) (start : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let mut pos := start
    let mut acc := 0
    for j in [0:(s[S.count] &&& 15)] do
      let index := s[S.idx j]
      let digest ← Pure.keccakPacked [(0x0400000003000000010000000008,18,14),(index,24,8),(512,28,4),
        (rd b pos,0,32),(rd b (pos+32),0,32),(rd b (pos+64),0,32),(rd b (pos+96),0,32),
        (rd b (pos+128),0,32),(rd b (pos+160),0,32),(rd b (pos+192),0,32),(rd b (pos+224),0,32),
        (rd b (pos+256),0,32),(rd b (pos+288),0,32),(rd b (pos+320),0,32),(rd b (pos+352),0,32),
        (rd b (pos+384),0,32),(rd b (pos+416),0,32),(rd b (pos+448),0,32),(rd b (pos+480),0,32)]
      s[S.nodes j] := digest
      let x ← point 0 index
      s[S.pts j] := x
      let (value,seen) ← foldRow s b pos
      s[S.val j] := value
      acc := acc ||| seen
      pos := pos+512
    for i in [0:13] do
      s[S.xs i] := s[S.pts 0 + (s[S.place i] &&& 15)]
    s[S.ok] := s[S.ok] &&& wiszero (acc &&& 0x1000000000000000000000000000000010000000000000000)
    s[S.cursor] := pos
    return s

-- sum_i eq_i leaf_i over the 32 extension elements of a round-one leaf at
-- pos, as unreduced limb sums with one reduction, and the canonicity
-- carries of the limbs in bit 64. A limb product is below 2^139 and each of
-- the 32 terms adds at most five, so the sums stay below 2^147.
@[internal] def fold1 (s b : Array Nat) (pos : Nat) : Pure (Nat × Nat) := tarn_do
  unchecked do
    let mut x := 0
    let mut y := 0
    let mut z := 0
    let mut acc := 0
    for i in [0:32] do
      let w := rd b (pos+24*i)
      let b0 := w >>> 192
      let b1 := (w >>> 128) &&& lane
      let b2 := (w >>> 64) &&& lane
      acc := acc ||| (b0 + 0xffffffff) ||| (b1 + 0xffffffff) ||| (b2 + 0xffffffff)
      let a := s[S.eq i]
      let a0 := a >>> 160
      let a1 := (a >>> 80) &&& low
      let a2 := a &&& low
      let t4 := a2*b2
      let t3 := a1*b2 + a2*b1
      x := x + t3 + a0*b0
      y := y + t3 + t4 + a1*b0 + a0*b1
      z := z + t4 + a2*b0 + a1*b1 + a0*b2
    return (pack x y z,acc)

-- Round one: 32 extension elements of 24 bytes, folded with the weights.
@[internal] def leaves1 (input b : Array Nat) (start : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let mut pos := start
    let mut acc := 0
    for j in [0:(s[S.count] &&& 15)] do
      let index := s[S.idx j]
      let digest ← Pure.keccakPacked [(0x0400000003000000010100000008,18,14),(index,24,8),(768,28,4),
        (rd b pos,0,32),(rd b (pos+32),0,32),(rd b (pos+64),0,32),
        (rd b (pos+96),0,32),(rd b (pos+128),0,32),(rd b (pos+160),0,32),
        (rd b (pos+192),0,32),(rd b (pos+224),0,32),(rd b (pos+256),0,32),
        (rd b (pos+288),0,32),(rd b (pos+320),0,32),(rd b (pos+352),0,32),
        (rd b (pos+384),0,32),(rd b (pos+416),0,32),(rd b (pos+448),0,32),
        (rd b (pos+480),0,32),(rd b (pos+512),0,32),(rd b (pos+544),0,32),
        (rd b (pos+576),0,32),(rd b (pos+608),0,32),(rd b (pos+640),0,32),
        (rd b (pos+672),0,32),(rd b (pos+704),0,32),(rd b (pos+736),0,32)]
      s[S.nodes j] := digest
      let x ← point 1 index
      s[S.pts j] := x
      let (v,seen) ← fold1 s b pos
      acc := acc ||| seen
      s[S.val j] := v
      pos := pos+768
    s[S.ok] := s[S.ok] &&& wiszero (acc &&& 0x10000000000000000)
    s[S.cursor] := pos
    return s

-- One path through levels levels in which no two paths meet: the siblings of
-- a path are step bytes apart.
@[internal] def climb (b : Array Nat) (index0 node0 pos0 step header0 levels : Nat) : Pure Nat := tarn_do
  unchecked do
    let mut index := index0
    let mut node := node0
    let mut pos := pos0
    let mut header := header0
    for _ in [0:(levels &&& 31)] do
      header := header - 0x100000000
      let sibling := rd b pos
      let swap := (node ^^^ sibling)*(index &&& 1)
      node ← Pure.keccakPacked [(header,10,22),(node ^^^ swap,0,32),(32,28,4),(sibling ^^^ swap,0,32)]
      index := index >>> 1
      pos := pos+step
    return node

-- The position of the highest bit of x < 2^32, 0 for 0.
@[internal] def logTwo (x : Nat) : Pure Nat := tarn_do
  let a := wlt 0xffff x <<< 4
  let xa := x >>> a
  let c := wlt 0xff xa <<< 3
  let xb := xa >>> c
  let d := wlt 0xf xb <<< 2
  let xc := xb >>> d
  let e := wlt 3 xc <<< 1
  return a+c+d+e+wlt 1 (xc >>> e)

-- The root of the opened leaves of a tree of height 22 - round. Adjacent
-- indices a, b become siblings after log2 (a xor b) levels, so below the
-- least of these every path is alone and climbs by itself. From there on
-- visit each child once per level. A right sibling consumed by its pair is
-- skipped: its hash is discarded because written does not advance, and the
-- cursor does not move. written <= j at every write, so no unread slot is
-- overwritten. An index above all others ends the list. The root ends in
-- slot 0.
@[internal] def ascend (input b : Array Nat) (round start : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let height := 22 - round
    let mut n := s[S.count]
    let mut gap := 0x1000000
    for j in [0:((n-1) &&& 15)] do
      let x := s[S.idx 0 + (j &&& 15)] ^^^ s[S.idx 0 + ((j+1) &&& 15)]
      gap := choose (wlt x gap) x gap
    let alone ← logTwo gap
    let top := (0x050000000400000001 <<< 104) ||| (round <<< 96) ||| (4 <<< 64) ||| (height <<< 32) ||| 32
    for j in [0:(n &&& 15)] do
      let index := s[S.idx 0 + (j &&& 15)]
      let node ← climb b index s[S.nodes 0 + (j &&& 15)] (start+32*j) (32*n) top alone
      s[S.nodes 0 + (j &&& 15)] := node
      s[S.idx 0 + (j &&& 15)] := index >>> alone
    let mut pos := start+32*n*alone
    let mut header := top - (alone <<< 32)
    for _ in [0:((height-alone) &&& 31)] do
      header := header - 0x100000000
      s[S.idx 0 + (n &&& 15)] := 0x2000000
      let mut skip := 0
      let mut written := 0
      let mut index := s[S.idx 0]
      for j in [0:(n &&& 15)] do
        let node := s[S.nodes 0 + (j &&& 15)]
        let next := s[S.idx 0 + ((j+1) &&& 15)]
        let paired := wiszero skip &&& weq (next ^^^ index) 1
        let sibling := choose paired s[S.nodes 0 + ((j+1) &&& 15)] (rd b pos)
        pos := pos+32*(1-paired-skip)
        let swap := (node ^^^ sibling)*(index &&& 1)
        let digest ← Pure.keccakPacked [(header,10,22),(node ^^^ swap,0,32),(32,28,4),(sibling ^^^ swap,0,32)]
        s[S.idx 0 + (written &&& 15)] := index >>> 1
        s[S.nodes 0 + (written &&& 15)] := digest
        written := written+1-skip
        skip := paired
        index := next
      n := written
    s[S.ok] := s[S.ok] &&& weq n 1
    s[S.cursor] := pos
    return s

-- The batching coin gamma, then the round-one claim: the folded claim, the
-- folded round-zero answers at gamma^(1+t) and the folded round-zero leaves
-- of the draws at gamma^(5+k).
@[internal] def combine (input : Array Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let (h,gamma,f) ← challenge s[S.h] 0xa626565702f67616d6d61 0
    let mut claim := s[S.claim]
    let mut power := gamma
    for t in [0:4] do
      claim := claim + mul power s[S.y0 t]
      power := mul power gamma
    for k in [0:13] do
      claim := claim + mul power s[S.val 0 + (s[S.place k] &&& 15)]
      power := mul power gamma
    s[S.ok] := s[S.ok] &&& f
    s[S.gamma] := gamma
    s[S.claim] := claim
    s[S.h] := h
    return s

-- Round zero on a private state: its root must agree with the commitment.
-- The rounds are two frames because Tarn v0.1.0-beta.1 loses the shape of
-- the other array b in a satellite frame after more than ten calls.
@[internal] def roundZero (input b : Array Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    s[S.ok] := 1
    s[S.h] := b[B.h]
    s[S.claim] := b[B.claim]
    for j in [0:24] do
      s[S.beta j] := b[B.b0 j]
    for t in [0:4] do
      s[S.y t] := b[B.y0 t]
    for _ in [0:1] do
      s ← sumcheck s b 0 6
    for _ in [0:1] do
      s ← round1 s b
    for _ in [0:1] do
      s ← weights s 0 6
    for _ in [0:1] do
      s ← sampleQueries s b 0
    for _ in [0:1] do
      s ← leaves0 s b s[S.cursor]
    let start := s[S.cursor]
    for _ in [0:1] do
      s ← ascend s b 0 start
    s[S.ok] := s[S.ok] &&& weq s[S.nodes 0] b[B.root]
    for _ in [0:1] do
      s ← combine s
    return s

-- Round one: its root must agree with root1, and it must end the proof.
@[internal] def roundOne (input b : Array Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    for _ in [0:1] do
      s ← sumcheck s b 6 11
    let fin := s[S.cursor]
    s[S.fin] := fin
    for _ in [0:1] do
      s ← terminal s b fin
    for _ in [0:1] do
      s ← sampleQueries s b 1
    for _ in [0:1] do
      s ← weights s 6 5
    for _ in [0:1] do
      s ← leaves1 s b s[S.cursor]
    let start1 := s[S.cursor]
    for _ in [0:1] do
      s ← ascend s b 1 start1
    s[S.ok] := s[S.ok] &&& weq s[S.nodes 0] s[S.root1] &&& weq s[S.cursor] b[B.len]
    return s

@[internal] def opening (input b : Array Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    for _ in [0:1] do
      s ← roundZero s b
    for _ in [0:1] do
      s ← roundOne s b
    return s

-- The satellite entry: Tarn moves a frame to another contract when it is
-- total, takes one array and returns that array changed by direct stores
-- only. So it runs the opening on a private array and stores the results.
@[internal] def openStage (b : Array Nat) : Tarn.Surface.Pure (Array Nat) := fun cd => kernel_do
  let r ← opening S.zeros b cd
  let mut b := b
  b[B.ok] := r[S.ok]!
  b[B.claim] := r[S.claim]!
  b[B.fin] := r[S.fin]!
  b[B.count] := r[S.count]!
  b[B.gamma] := r[S.gamma]!
  b[B.coins 0] := r[S.coins 0]!
  b[B.coins 1] := r[S.coins 1]!
  b[B.coins 2] := r[S.coins 2]!
  b[B.coins 3] := r[S.coins 3]!
  b[B.coins 4] := r[S.coins 4]!
  b[B.coins 5] := r[S.coins 5]!
  b[B.coins 6] := r[S.coins 6]!
  b[B.coins 7] := r[S.coins 7]!
  b[B.coins 8] := r[S.coins 8]!
  b[B.coins 9] := r[S.coins 9]!
  b[B.coins 10] := r[S.coins 10]!
  b[B.z1 0] := r[S.z1 0]!
  b[B.z1 1] := r[S.z1 1]!
  b[B.z1 2] := r[S.z1 2]!
  b[B.z1 3] := r[S.z1 3]!
  b[B.y1 0] := r[S.y 0]!
  b[B.y1 1] := r[S.y 1]!
  b[B.y1 2] := r[S.y 2]!
  b[B.y1 3] := r[S.y 3]!
  b[B.xs 0] := r[S.xs 0]!
  b[B.xs 1] := r[S.xs 1]!
  b[B.xs 2] := r[S.xs 2]!
  b[B.xs 3] := r[S.xs 3]!
  b[B.xs 4] := r[S.xs 4]!
  b[B.xs 5] := r[S.xs 5]!
  b[B.xs 6] := r[S.xs 6]!
  b[B.xs 7] := r[S.xs 7]!
  b[B.xs 8] := r[S.xs 8]!
  b[B.xs 9] := r[S.xs 9]!
  b[B.xs 10] := r[S.xs 10]!
  b[B.xs 11] := r[S.xs 11]!
  b[B.xs 12] := r[S.xs 12]!
  b[B.pts 0] := r[S.pts 0]!
  b[B.pts 1] := r[S.pts 1]!
  b[B.pts 2] := r[S.pts 2]!
  b[B.pts 3] := r[S.pts 3]!
  b[B.pts 4] := r[S.pts 4]!
  b[B.pts 5] := r[S.pts 5]!
  b[B.pts 6] := r[S.pts 6]!
  b[B.pts 7] := r[S.pts 7]!
  b[B.pts 8] := r[S.pts 8]!
  b[B.pts 9] := r[S.pts 9]!
  b[B.val 0] := r[S.val 0]!
  b[B.val 1] := r[S.val 1]!
  b[B.val 2] := r[S.val 2]!
  b[B.val 3] := r[S.val 3]!
  b[B.val 4] := r[S.val 4]!
  b[B.val 5] := r[S.val 5]!
  b[B.val 6] := r[S.val 6]!
  b[B.val 7] := r[S.val 7]!
  b[B.val 8] := r[S.val 8]!
  b[B.val 9] := r[S.val 9]!
  return b

end StageBRvm.Beep
