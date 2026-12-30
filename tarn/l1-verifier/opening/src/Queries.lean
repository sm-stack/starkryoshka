import Opening
open Tarn.Surface
open scoped Tarn.Surface.WordOps
open Tarn (choose weq wlt wiszero)
set_option maxRecDepth 32000

namespace Vmless

-- Every draw j becomes the key 32 index + j, so all keys are distinct. The
-- keys sit in lanes of 30 bits, eight to a word, and one subtraction with the
-- high bit of every lane set compares a key with all others: its rank is the
-- number of keys that are not larger. Equal indices are adjacent after the
-- sort. idx takes the distinct ones and place the place of each draw's index.
abbrev lanes : Nat := 0x40000001000000040000001000000040000001000000040000001
abbrev highs : Nat := 0x800000020000000800000020000000800000020000000800000020000000
abbrev unused : Nat := 0x1fffffff

-- Proof of work, then 14 or 10 indices of 22 or 21 bits under "beep/query".
def sampleQueries (input : Array Nat) (round : Nat) : Pure (Array Nat) := Pure.withCall <| tarn_do
  require! input.size == S.size
  unchecked do
    let mut s := input
    let pos := s[S.cursor]
    let mut h ← Pure.keccakPacked [(0x060000000300000020,23,9),(s[S.h],0,32),
      (4,28,4),(round,28,4),(8,28,4),(loadWord pos,0,8)]
    -- 22, then 21 leading zero bits.
    s[S.ok] := s[S.ok] &&& wiszero (h >>> (234+round))
    let count := choose round 10 14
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

-- The carries of the canonicity test of four base elements, in bits 64 and 192.
def spill (w : Nat) :=
  ((w &&& 0xffffffffffffffff0000000000000000ffffffffffffffff) + 0xffffffff000000000000000000000000ffffffff) |||
  (((w >>> 64) &&& 0xffffffffffffffff0000000000000000ffffffffffffffff) + 0xffffffff000000000000000000000000ffffffff)

-- eq over five coins from first, entry i (bit b for coin first + b) in eq,
-- and for round zero, reduced, as the two lane words of its limbs in wt. A
-- row of 32 products by values below p stays inside the lanes. Round one
-- reads eq directly, with limbs below 2^75.
def weights (input : Array Nat) (first : Nat) : Pure (Array Nat) := tarn_do
  require! input.size == S.size
  unchecked do
    let mut s := input
    s[S.eq 0] := one
    let mut size := 1
    for b in [0:5] do
      let r := s[S.coins 0 + ((first+b) &&& 15)]
      for i in [0:(size &&& 31)] do
        let v := s[S.eq 0 + i % 16]
        let m := times v r
        s[S.eq 0 + ((i+size) &&& 31)] := m
        s[S.eq 0 + i % 16] := sub v m
      size := size <<< 1
    for i in [0:((32 >>> first) &&& 63)] do
      let v := times1 s[S.eq (i &&& 31)] 1
      s[S.eq (i &&& 31)] := v
      let l := (v >>> 80) &&& low
      s[S.wt (i &&& 31)] := lane0 (v >>> 160) l
      s[S.wt (32 + (i &&& 31))] := lane2 (v &&& low) l
    return s

-- A domain point: the first eight bytes of
-- keccak256("starkryoshka/beep/domain/v1" || round || index) shifted right by
-- one bit, a 63-bit word below p.
@[internal] def point (round index : Nat) : Pure Nat := tarn_do
  let x ← Pure.keccakPacked [(0x737461726b72796f73686b612f626565702f646f6d61696e2f7631,5,27),
    (round,31,1),(index,24,8)]
  return x >>> 193

-- sum_i eq_i leaf_i over the 32 base elements of a round-zero leaf at pos,
-- and the canonicity carries.
@[internal] def foldRow (s : Array Nat) (pos : Nat) : Pure (Nat × Nat) := Pure.withCall <| tarn_do
  require! s.size == S.size
  unchecked do
    let mut u := 0
    let mut v := 0
    let mut acc := 0
    for i in [0:8] do
      let w := loadWord (pos+32*i)
      acc := acc ||| spill w
      let k := 4*i
      let a0 := w >>> 192
      let a1 := (w >>> 128) &&& lane
      let a2 := (w >>> 64) &&& lane
      let a3 := w &&& lane
      u := u + a0*s[S.wt (k &&& 31)] + a1*s[S.wt ((k+1) &&& 31)]
      u := u + a2*s[S.wt ((k+2) &&& 31)] + a3*s[S.wt ((k+3) &&& 31)]
      v := v + a0*s[S.wt (32 + (k &&& 31))] + a1*s[S.wt (32 + ((k+1) &&& 31))]
      v := v + a2*s[S.wt (32 + ((k+2) &&& 31))] + a3*s[S.wt (32 + ((k+3) &&& 31))]
    return (join (limb0 u % p) (limb1 u v % p) (limb2 v % p), acc)

-- Read exactly one leaf for each distinct index: 32 base elements of 8
-- bytes. Hash it, fold it with the row weights and find its point. Then
-- every draw takes the point of its index.
def leaves0 (input : Array Nat) (start : Nat) : Pure (Array Nat) := Pure.withCall <| tarn_do
  require! input.size == S.size
  unchecked do
    let mut s := input
    let mut pos := start
    let mut acc := 0
    for j in [0:(s[S.count] &&& 15)] do
      let index := s[S.idx j]
      let digest ← Pure.keccakPacked [(0x0400000003000000010000000008,18,14),(index,24,8),(256,28,4),
        (loadWord pos,0,32),(loadWord (pos+32),0,32),(loadWord (pos+64),0,32),
        (loadWord (pos+96),0,32),(loadWord (pos+128),0,32),(loadWord (pos+160),0,32),
        (loadWord (pos+192),0,32),(loadWord (pos+224),0,32)]
      s[S.nodes j] := digest
      let x ← point 0 index
      s[S.pts j] := x
      let (value,seen) ← foldRow s pos
      s[S.val j] := value
      acc := acc ||| seen
      pos := pos+256
    for i in [0:14] do
      s[S.xs i] := s[S.pts 0 + (s[S.place i] &&& 15)]
    s[S.ok] := s[S.ok] &&& wiszero (acc &&& 0x1000000000000000000000000000000010000000000000000)
    s[S.cursor] := pos
    return s

-- sum_i eq_i leaf_i over the 32 extension elements of a round-one leaf at
-- pos, as unreduced limb sums with one reduction, and the canonicity
-- carries of the limbs in bit 64. A limb product is below 2^139 and each of
-- the 32 terms adds at most five, so the sums stay below 2^147.
@[internal] def fold1 (s : Array Nat) (pos : Nat) : Pure (Nat × Nat) := Pure.withCall <| tarn_do
  require! s.size == S.size
  unchecked do
    let mut x := 0
    let mut y := 0
    let mut z := 0
    let mut acc := 0
    for i in [0:32] do
      let b := loadWord (pos+24*i)
      let b0 := b >>> 192
      let b1 := (b >>> 128) &&& lane
      let b2 := (b >>> 64) &&& lane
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
def leaves1 (input : Array Nat) (start : Nat) : Pure (Array Nat) := Pure.withCall <| tarn_do
  require! input.size == S.size
  unchecked do
    let mut s := input
    let mut pos := start
    let mut acc := 0
    for j in [0:(s[S.count] &&& 15)] do
      let index := s[S.idx j]
      let digest ← Pure.keccakPacked [(0x0400000003000000010100000008,18,14),(index,24,8),(768,28,4),
        (loadWord pos,0,32),(loadWord (pos+32),0,32),(loadWord (pos+64),0,32),
        (loadWord (pos+96),0,32),(loadWord (pos+128),0,32),(loadWord (pos+160),0,32),
        (loadWord (pos+192),0,32),(loadWord (pos+224),0,32),(loadWord (pos+256),0,32),
        (loadWord (pos+288),0,32),(loadWord (pos+320),0,32),(loadWord (pos+352),0,32),
        (loadWord (pos+384),0,32),(loadWord (pos+416),0,32),(loadWord (pos+448),0,32),
        (loadWord (pos+480),0,32),(loadWord (pos+512),0,32),(loadWord (pos+544),0,32),
        (loadWord (pos+576),0,32),(loadWord (pos+608),0,32),(loadWord (pos+640),0,32),
        (loadWord (pos+672),0,32),(loadWord (pos+704),0,32),(loadWord (pos+736),0,32)]
      s[S.nodes j] := digest
      let x ← point 1 index
      s[S.pts j] := x
      let (v,seen) ← fold1 s pos
      acc := acc ||| seen
      s[S.val j] := v
      pos := pos+768
    s[S.ok] := s[S.ok] &&& wiszero (acc &&& 0x10000000000000000)
    s[S.cursor] := pos
    return s

-- One path through levels levels in which no two paths meet: the siblings of
-- a path are step bytes apart.
@[internal] def climb (index0 node0 pos0 step header0 levels : Nat) : Pure Nat := Pure.withCall <| tarn_do
  unchecked do
    let mut index := index0
    let mut node := node0
    let mut pos := pos0
    let mut header := header0
    for _ in [0:(levels &&& 31)] do
      header := header - 0x100000000
      let sibling := loadWord pos
      let swap := (node ^^^ sibling)*(index &&& 1)
      node ← Pure.keccakPacked [(header,10,22),(node ^^^ swap,0,32),(32,28,4),(sibling ^^^ swap,0,32)]
      index := index >>> 1
      pos := pos+step
    return node

-- The position of the highest bit of x < 2^32, 0 for 0.
@[internal] def logTwo (x : Nat) : Pure Nat := tarn_do
  let a := wlt 0xffff x <<< 4
  let xa := x >>> a
  let b := wlt 0xff xa <<< 3
  let xb := xa >>> b
  let c := wlt 0xf xb <<< 2
  let xc := xb >>> c
  let d := wlt 3 xc <<< 1
  return a+b+c+d+wlt 1 (xc >>> d)

-- The root of the opened leaves of a tree of height 22 - round. Adjacent
-- indices a, b become siblings after log2 (a xor b) levels, so below the
-- least of these every path is alone and climbs by itself. From there on
-- visit each child once per level. A right sibling consumed by its pair is
-- skipped: its hash is discarded because written does not advance, and the
-- cursor does not move. written <= j at every write, so no unread slot is
-- overwritten. An index above all others ends the list. The root ends in
-- slot 0.
def ascend (input : Array Nat) (round start : Nat) : Pure (Array Nat) := Pure.withCall <| tarn_do
  require! input.size == S.size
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
      let node ← climb index s[S.nodes 0 + (j &&& 15)] (start+32*j) (32*n) top alone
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
        let sibling := choose paired s[S.nodes 0 + ((j+1) &&& 15)] (loadWord pos)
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
def batchQueries (input : Array Nat) : Pure (Array Nat) := Pure.withCall <| tarn_do
  require! input.size == S.size
  unchecked do
    let mut s := input
    let (h,gamma) ← challenge s[S.h] 0xa626565702f67616d6d61 0
    let mut claim := s[S.claim]
    let mut power := gamma
    for t in [0:4] do
      claim := claim + mul power s[S.y0 t]
      power := mul power gamma
    for k in [0:14] do
      claim := claim + mul power s[S.val 0 + (s[S.place k] &&& 15)]
      power := mul power gamma
    s[S.gamma] := gamma
    s[S.claim] := claim
    s[S.h] := h
    return s

end Vmless
