import Opening
open Tarn.Surface
open scoped Tarn.Surface.WordOps
open Tarn (choose weq wlt wiszero)
set_option maxRecDepth 32000

namespace StageB

-- w^(d 16^k) at 16 k + d, for the generator w of the 2^29 domain.
def rootTable (input : Array Nat) (gen : Nat) : Pure (Array Nat) := tarn_do
  require! input.size == S.size
  unchecked do
    let mut s := input
    let mut g := gen
    let mut x := 1
    for i in [0:96] do
      s[S.pw i] := x
      let y := mulmod x g p
      let last := weq (i &&& 15) 15
      x := choose last 1 y
      g := choose last y g
    return s

-- w^index for a 24-bit index.
@[internal] def rootPower (s : Array Nat) (index : Nat) : Pure Nat := tarn_do
  require! s.size == S.size
  unchecked do
    let a := mulmod s[S.pw 0 + (index &&& 15)] s[S.pw 16 + ((index >>> 4) &&& 15)] p
    let b := mulmod s[S.pw 32 + ((index >>> 8) &&& 15)] s[S.pw 48 + ((index >>> 12) &&& 15)] p
    let c := mulmod s[S.pw 64 + ((index >>> 16) &&& 15)] s[S.pw 80 + ((index >>> 20) &&& 15)] p
    return mulmod (mulmod a b p) c p

-- Every draw j becomes the key 32 index + j, so all keys are distinct. The
-- keys sit in lanes of 30 bits, eight to a word, and one subtraction with the
-- high bit of every lane set compares a key with all others: its rank is the
-- number of keys that are not larger. Equal indices are adjacent after the
-- sort. idx takes the distinct ones and slot the place of each draw's index.
abbrev lanes : Nat := 0x40000001000000040000001000000040000001000000040000001
abbrev highs : Nat := 0x800000020000000800000020000000800000020000000800000020000000
abbrev unused : Nat := 0x1fffffff

def sampleQueries (input : Array Nat) (round : Nat) : Pure (Array Nat) := Pure.withCall <| tarn_do
  require! input.size == S.size
  unchecked do
    let mut s := input
    let pos := s[S.cursor]
    let mut h ← Pure.keccakPacked [(0x060000000300000020,23,9),(s[S.h],0,32),
      (4,28,4),(round,28,4),(8,28,4),(loadWord pos,0,8)]
    -- 26 and 24 leading zero bits.
    s[S.ok] := s[S.ok] &&& wiszero (h >>> (230+2*round))
    let count := choose round 14 18
    s[S.draw 14] := unused
    s[S.draw 15] := unused
    s[S.draw 16] := unused
    s[S.draw 17] := unused
    for j in [0:(count &&& 31)] do
      h ← drawHash h 0x057175657279 round j 0
      s[S.draw 0 + j % 18] := ((h >>> 232) <<< 5) ||| j
    let mut w0 := 0
    let mut w1 := 0
    for i in [0:8] do
      w0 := (w0 <<< 30) ||| s[S.draw i]
      w1 := (w1 <<< 30) ||| s[S.draw (8+i)]
    let w2 := 0x7ffffffdfffffff7ffffffdfffffff7ffffffdfffffff000000000000000 ||| (s[S.draw 16] <<< 30) ||| s[S.draw 17]
    for j in [0:(count &&& 31)] do
      let key := s[S.draw 0 + j % 18]
      let k := key*lanes + highs
      let hits := ((k-w0) &&& highs) + ((k-w1) &&& highs) + ((k-w2) &&& highs)
      let rank := ((hits >>> 29)*lanes) >>> 210
      s[S.sorted 0 + ((rank-1) &&& 31)] := key
    let mut n := 0
    let mut prev := 0x1000000
    for j in [0:(count &&& 31)] do
      let key := s[S.sorted j]
      let index := key >>> 5
      n := n+1-weq index prev
      prev := index
      s[S.idx 0 + ((n-1) &&& 31)] := index
      s[S.slot 0 + (key &&& 31)] := n-1
    s[S.h] := h
    s[S.count] := n
    s[S.cursor] := pos+8
    return s

-- The carries of the canonicity test of four base elements, in bits 64 and 192.
def spill (w : Nat) :=
  ((w &&& 0xffffffffffffffff0000000000000000ffffffffffffffff) + 0xffffffff000000000000000000000000ffffffff) |||
  (((w >>> 64) &&& 0xffffffffffffffff0000000000000000ffffffffffffffff) + 0xffffffff000000000000000000000000ffffffff)

-- One level over the first 2 width leaf slots, without its factor 1/2: with
-- c = 1/x, (1-r)(a+b) + r c (a-b) = a + b + r e for e = (c-1) a - (c+1) b.
-- The limbs of e stay below 2^130 and are reduced only after the product.
def fold1 (a b c r0 r1 r2 : Nat) :=
  let up := c+p-1
  let down := p-1-c
  let e0 := up*(a >>> 160) + down*(b >>> 160)
  let e1 := up*((a >>> 80) &&& low) + down*((b >>> 80) &&& low)
  let e2 := up*(a &&& low) + down*(b &&& low)
  let t3 := r1*e2 + r2*e1
  let t4 := r2*e2
  let sum := a+b
  pack ((sum >>> 160) + r0*e0 + t3) (((sum >>> 80) &&& low) + r0*e1 + r1*e0 + t3 + t4)
    ((sum &&& low) + r0*e2 + r1*e1 + r2*e0 + t4)

-- x^16 when raised is one, x otherwise.
@[internal] def sixteenth (x raised : Nat) : Pure Nat := tarn_do
  let x2 := mulmod x x p
  let x4 := mulmod x2 x2 p
  let x8 := mulmod x4 x4 p
  return choose raised (mulmod x8 x8 p) x

-- Four levels over sixteen slots with coins k..k+3, for the inverse point
-- inv. Written out so that every slot has a literal address: slot i pairs
-- with slot i + width at inv z^i, for z = 2^36 of order sixteen, squared at every level.
@[internal] def fold4 (input : Array Nat) (k inv : Nat) : Pure (Array Nat) := tarn_do
  require! input.size == S.size
  unchecked do
    let mut s := input
    let r := s[S.coins k]
    let r0 := r >>> 160
    let r1 := (r >>> 80) &&& low
    let r2 := r &&& low
    s[S.leaf 0] := fold1 s[S.leaf 0] s[S.leaf 8] inv r0 r1 r2
    s[S.leaf 1] := fold1 s[S.leaf 1] s[S.leaf 9] (mulmod inv 0x1000000000 p) r0 r1 r2
    s[S.leaf 2] := fold1 s[S.leaf 2] s[S.leaf 10] (mulmod inv 0xffffffff00 p) r0 r1 r2
    s[S.leaf 3] := fold1 s[S.leaf 3] s[S.leaf 11] (mulmod inv 0xfffffffefffff001 p) r0 r1 r2
    s[S.leaf 4] := fold1 s[S.leaf 4] s[S.leaf 12] (mulmod inv 0xfffeffff00000001 p) r0 r1 r2
    s[S.leaf 5] := fold1 s[S.leaf 5] s[S.leaf 13] (mulmod inv 0xffefffff00100001 p) r0 r1 r2
    s[S.leaf 6] := fold1 s[S.leaf 6] s[S.leaf 14] (mulmod inv 0x1000000 p) r0 r1 r2
    s[S.leaf 7] := fold1 s[S.leaf 7] s[S.leaf 15] (mulmod inv 0x1000000000000000 p) r0 r1 r2
    let inv1 := mulmod inv inv p
    let q1 := s[S.coins (k+1)]
    let q10 := q1 >>> 160
    let q11 := (q1 >>> 80) &&& low
    let q12 := q1 &&& low
    s[S.leaf 0] := fold1 s[S.leaf 0] s[S.leaf 4] inv1 q10 q11 q12
    s[S.leaf 1] := fold1 s[S.leaf 1] s[S.leaf 5] (mulmod inv1 0xffffffff00 p) q10 q11 q12
    s[S.leaf 2] := fold1 s[S.leaf 2] s[S.leaf 6] (mulmod inv1 0xfffeffff00000001 p) q10 q11 q12
    s[S.leaf 3] := fold1 s[S.leaf 3] s[S.leaf 7] (mulmod inv1 0x1000000 p) q10 q11 q12
    let inv2 := mulmod inv1 inv1 p
    let q2 := s[S.coins (k+2)]
    let q20 := q2 >>> 160
    let q21 := (q2 >>> 80) &&& low
    let q22 := q2 &&& low
    s[S.leaf 0] := fold1 s[S.leaf 0] s[S.leaf 2] inv2 q20 q21 q22
    s[S.leaf 1] := fold1 s[S.leaf 1] s[S.leaf 3] (mulmod inv2 0xfffeffff00000001 p) q20 q21 q22
    let inv3 := mulmod inv2 inv2 p
    let q3 := s[S.coins (k+3)]
    let q30 := q3 >>> 160
    let q31 := (q3 >>> 80) &&& low
    let q32 := q3 &&& low
    s[S.leaf 0] := fold1 s[S.leaf 0] s[S.leaf 1] inv3 q30 q31 q32
    return s

-- Round zero folds a row of 32 base elements g_j at x zeta^-j, for zeta =
-- -2^18 of order 32. With y = 1/x and the DFT G_i = sum_j g_j zeta^(i j), the
-- five levels give sum_i eq_i(coins) y^i G_i / 32. Every twiddle is a shift,
-- so the DFT runs on signed words of up to 210 bits. They are reduced only by
-- the products with a power of y: up and down add a multiple of p above
-- every such word. wt holds the 32 weights and fac the powers of y.
abbrev above : Nat := p <<< 147
def up (a e : Nat) := (a <<< e) + above
def down (a e : Nat) := above - (a <<< e)

-- eq over the five coins, entry i as the two lane words of its limbs. A row
-- of 32 products by values below p stays inside the lanes.
def weights32 (input : Array Nat) (first : Nat) : Pure (Array Nat) := tarn_do
  require! input.size == S.size
  unchecked do
    let mut s := input
    s[S.leaf 0] := one
    let mut size := 1
    for b in [0:5] do
      let r := s[S.coins 0 + ((first+b) &&& 7)]
      for i in [0:(size &&& 31)] do
        let v := s[S.leaf 0 + i % 16]
        let m := times v r
        s[S.leaf 0 + ((i+size) &&& 31)] := m
        s[S.leaf 0 + i % 16] := sub v m
      size := size <<< 1
    for i in [0:32] do
      let v := s[S.leaf i]
      let l := ((v >>> 80) &&& low) % p
      s[S.wt i] := lane0 ((v >>> 160) % p) l
      s[S.wt (32+i)] := lane2 ((v &&& low) % p) l
    return s

-- First two levels on columns 0..3 and the twiddles. Row i of the result, at
-- leaf 8 i, is scaled by y^i. Slot 11 of fac collects the canonicity carries.
@[internal] def columns0 (input : Array Nat) (pos : Nat) : Pure (Array Nat) := Pure.withCall <| tarn_do
  require! input.size == S.size
  unchecked do
    let mut s := input
    let y1 := s[S.fac 8]
    let y2 := s[S.fac 9]
    let y3 := s[S.fac 10]
    let w0 := loadWord (pos+0)
    let w1 := loadWord (pos+64)
    let w2 := loadWord (pos+128)
    let w3 := loadWord (pos+192)
    s[S.fac 11] := s[S.fac 11] ||| spill w0 ||| spill w1 ||| spill w2 ||| spill w3
    let a0 := (w0 >>> 192)
    let c0 := (w2 >>> 192)
    let b0 := (w1 >>> 192)
    let d0 := (w3 >>> 192)
    let m0 := a0-c0
    let i0 := (b0-d0) <<< 48
    s[S.leaf 0] := a0+c0+(b0+d0)
    s[S.leaf 8] := mulmod (up (m0-i0) 0) y1 p
    s[S.leaf 16] := mulmod (up (a0+c0-(b0+d0)) 0) y2 p
    s[S.leaf 24] := mulmod (up (m0+i0) 0) y3 p
    let a1 := ((w0 >>> 128) &&& lane)
    let c1 := ((w2 >>> 128) &&& lane)
    let b1 := ((w1 >>> 128) &&& lane)
    let d1 := ((w3 >>> 128) &&& lane)
    let m1 := a1-c1
    let i1 := (b1-d1) <<< 48
    s[S.leaf 1] := a1+c1+(b1+d1)
    s[S.leaf 9] := mulmod (down (m1-i1) 18) y1 p
    s[S.leaf 17] := mulmod (up (a1+c1-(b1+d1)) 36) y2 p
    s[S.leaf 25] := mulmod (down (m1+i1) 54) y3 p
    let a2 := ((w0 >>> 64) &&& lane)
    let c2 := ((w2 >>> 64) &&& lane)
    let b2 := ((w1 >>> 64) &&& lane)
    let d2 := ((w3 >>> 64) &&& lane)
    let m2 := a2-c2
    let i2 := (b2-d2) <<< 48
    s[S.leaf 2] := a2+c2+(b2+d2)
    s[S.leaf 10] := mulmod (up (m2-i2) 36) y1 p
    s[S.leaf 18] := mulmod (up (a2+c2-(b2+d2)) 72) y2 p
    s[S.leaf 26] := mulmod (down (m2+i2) 12) y3 p
    let a3 := (w0 &&& lane)
    let c3 := (w2 &&& lane)
    let b3 := (w1 &&& lane)
    let d3 := (w3 &&& lane)
    let m3 := a3-c3
    let i3 := (b3-d3) <<< 48
    s[S.leaf 3] := a3+c3+(b3+d3)
    s[S.leaf 11] := mulmod (down (m3-i3) 54) y1 p
    s[S.leaf 19] := mulmod (down (a3+c3-(b3+d3)) 12) y2 p
    s[S.leaf 27] := mulmod (up (m3+i3) 66) y3 p
    return s

@[internal] def columns1 (input : Array Nat) (pos : Nat) : Pure (Array Nat) := Pure.withCall <| tarn_do
  require! input.size == S.size
  unchecked do
    let mut s := input
    let y1 := s[S.fac 8]
    let y2 := s[S.fac 9]
    let y3 := s[S.fac 10]
    let w0 := loadWord (pos+32)
    let w1 := loadWord (pos+96)
    let w2 := loadWord (pos+160)
    let w3 := loadWord (pos+224)
    s[S.fac 11] := s[S.fac 11] ||| spill w0 ||| spill w1 ||| spill w2 ||| spill w3
    let a0 := (w0 >>> 192)
    let c0 := (w2 >>> 192)
    let b0 := (w1 >>> 192)
    let d0 := (w3 >>> 192)
    let m0 := a0-c0
    let i0 := (b0-d0) <<< 48
    s[S.leaf 4] := a0+c0+(b0+d0)
    s[S.leaf 12] := mulmod (up (m0-i0) 72) y1 p
    s[S.leaf 20] := mulmod (down (a0+c0-(b0+d0)) 48) y2 p
    s[S.leaf 28] := mulmod (up (m0+i0) 24) y3 p
    let a1 := ((w0 >>> 128) &&& lane)
    let c1 := ((w2 >>> 128) &&& lane)
    let b1 := ((w1 >>> 128) &&& lane)
    let d1 := ((w3 >>> 128) &&& lane)
    let m1 := a1-c1
    let i1 := (b1-d1) <<< 48
    s[S.leaf 5] := a1+c1+(b1+d1)
    s[S.leaf 13] := mulmod (down (m1-i1) 90) y1 p
    s[S.leaf 21] := mulmod (down (a1+c1-(b1+d1)) 84) y2 p
    s[S.leaf 29] := mulmod (down (m1+i1) 78) y3 p
    let a2 := ((w0 >>> 64) &&& lane)
    let c2 := ((w2 >>> 64) &&& lane)
    let b2 := ((w1 >>> 64) &&& lane)
    let d2 := ((w3 >>> 64) &&& lane)
    let m2 := a2-c2
    let i2 := (b2-d2) <<< 48
    s[S.leaf 6] := a2+c2+(b2+d2)
    s[S.leaf 14] := mulmod (down (m2-i2) 12) y1 p
    s[S.leaf 22] := mulmod (up (a2+c2-(b2+d2)) 24) y2 p
    s[S.leaf 30] := mulmod (down (m2+i2) 36) y3 p
    let a3 := (w0 &&& lane)
    let c3 := (w2 &&& lane)
    let b3 := (w1 &&& lane)
    let d3 := (w3 &&& lane)
    let m3 := a3-c3
    let i3 := (b3-d3) <<< 48
    s[S.leaf 7] := a3+c3+(b3+d3)
    s[S.leaf 15] := mulmod (up (m3-i3) 30) y1 p
    s[S.leaf 23] := mulmod (up (a3+c3-(b3+d3)) 60) y2 p
    s[S.leaf 31] := mulmod (up (m3+i3) 90) y3 p
    return s

-- The last three levels on row i, added to the sums of weighted values.
def row32 (s : Array Nat) (i u v : Nat) : Pure (Nat × Nat) := tarn_do
  require! s.size == S.size
  unchecked do
    let b0 := s[S.leaf (8*i)] + s[S.leaf (8*i+4)]
    let b2 := s[S.leaf (8*i+2)] + s[S.leaf (8*i+6)]
    let b1 := s[S.leaf (8*i+1)] + s[S.leaf (8*i+5)]
    let b3 := s[S.leaf (8*i+3)] + s[S.leaf (8*i+7)]
    let e := b0-b2
    let f := (b1-b3) <<< 48
    let g0 := mulmod (b0+b2+(b1+b3)) s[S.fac 0] p
    let g4 := mulmod (b0+b2-(b1+b3)+above) s[S.fac 4] p
    let g2 := mulmod (e-f+above) s[S.fac 2] p
    let g6 := mulmod (e+f+above) s[S.fac 6] p
    let u0 := u + g0*s[S.wt i] + g4*s[S.wt (16+i)] + g2*s[S.wt (8+i)] + g6*s[S.wt (24+i)]
    let v0 := v + g0*s[S.wt (32+i)] + g4*s[S.wt (48+i)] + g2*s[S.wt (40+i)] + g6*s[S.wt (56+i)]
    let d0 := s[S.leaf (8*i)] - s[S.leaf (8*i+4)]
    let d2 := (s[S.leaf (8*i+6)] - s[S.leaf (8*i+2)]) <<< 48
    let d1 := (s[S.leaf (8*i+1)] - s[S.leaf (8*i+5)]) <<< 72
    let d3 := (s[S.leaf (8*i+3)] - s[S.leaf (8*i+7)]) <<< 24
    let e1 := d0-d2
    let f1 := (d1-d3) <<< 48
    let g1 := mulmod (d0+d2+(d1+d3)+above) s[S.fac 1] p
    let g5 := mulmod (d0+d2-(d1+d3)+above) s[S.fac 5] p
    let g3 := mulmod (e1-f1+above) s[S.fac 3] p
    let g7 := mulmod (e1+f1+above) s[S.fac 7] p
    let u1 := u0 + g1*s[S.wt (4+i)] + g5*s[S.wt (20+i)] + g3*s[S.wt (12+i)] + g7*s[S.wt (28+i)]
    let v1 := v0 + g1*s[S.wt (36+i)] + g5*s[S.wt (52+i)] + g3*s[S.wt (44+i)] + g7*s[S.wt (60+i)]
    return (u1,v1)
@[internal] def row0 (s : Array Nat) : Pure (Nat × Nat) := row32 s 0 0 0
@[internal] def row1 (s : Array Nat) (u v : Nat) : Pure (Nat × Nat) := row32 s 1 u v
@[internal] def row2 (s : Array Nat) (u v : Nat) : Pure (Nat × Nat) := row32 s 2 u v
@[internal] def row3 (s : Array Nat) (u v : Nat) : Pure (Nat × Nat) := row32 s 3 u v

-- The folded value of the row at pos in wire form, for y = 1/x.
@[internal] def fold32 (input : Array Nat) (pos y : Nat) : Pure (Array Nat) := tarn_do
  require! input.size == S.size
  unchecked do
    let mut s := input
    let y2 := mulmod y y p
    let y4 := mulmod y2 y2 p
    s[S.fac 8] := y
    s[S.fac 9] := y2
    s[S.fac 10] := mulmod y2 y p
    let mut f := 0xf7ffffff08000001
    for k in [0:8] do
      s[S.fac k] := f
      f := mulmod f y4 p
    for _ in [0:1] do
      s ← columns0 s pos
    for _ in [0:1] do
      s ← columns1 s pos
    let (u0,v0) ← row0 s
    let (u1,v1) ← row1 s u0 v0
    let (u2,v2) ← row2 s u1 v1
    let (u,v) ← row3 s u2 v2
    s[S.leaf 0] := ((limb0 u % p) <<< 128) ||| ((limb1 u v % p) <<< 64) ||| (limb2 v % p)
    return s

-- Read exactly one row for each distinct index: 32 base elements of 8
-- bytes. Hash the calldata row and fold it at x = 7 w^index. The inverse is
-- c w^(2^24-1-index) with c = w / (7 z), z = w^(2^24) of order 32. Then
-- every draw takes the point x^32 and the value of its index.
def leaves0 (input : Array Nat) (start : Nat) : Pure (Array Nat) := Pure.withCall <| tarn_do
  require! input.size == S.size
  unchecked do
    let mut s := input
    let mut pos := start
    s[S.fac 11] := 0
    for j in [0:(s[S.count] &&& 31)] do
      let index := s[S.idx j]
      let digest ← Pure.keccakPacked [(0x0400000003000000010000000008,18,14),(index,24,8),(256,28,4),
        (loadWord pos,0,32),(loadWord (pos+32),0,32),(loadWord (pos+64),0,32),
        (loadWord (pos+96),0,32),(loadWord (pos+128),0,32),(loadWord (pos+160),0,32),
        (loadWord (pos+192),0,32),(loadWord (pos+224),0,32)]
      s[S.nodes j] := digest
      let u ← rootPower s index
      let v ← rootPower s (index ^^^ 0xffffff)
      let y ← sixteenth (mulmod (7*u) (7*u) p) 1
      s[S.pts j] := y
      s ← fold32 s pos (mulmod v 0x686fb48557c636aa p)
      s[S.val j] := s[S.leaf 0]
      pos := pos+256
    for i in [0:18] do
      let at0 := s[S.slot i] &&& 31
      s[S.xs (1+i)] := s[S.pts 0 + at0]
      s[S.ys (1+i)] := s[S.val 0 + at0]
    s[S.ok] := s[S.ok] &&& wiszero (s[S.fac 11] &&& 0x1000000000000000000000000000000010000000000000000)
    s[S.cursor] := pos
    return s

-- Round one: sixteen extension elements of 24 bytes at x = 7 w^(2 index).
def leaves1 (input : Array Nat) (start : Nat) : Pure (Array Nat) := Pure.withCall <| tarn_do
  require! input.size == S.size
  unchecked do
    let mut s := input
    let mut pos := start
    let mut acc := 0
    for j in [0:(s[S.count] &&& 31)] do
      let index := s[S.idx j]
      for i in [0:16] do
        let v := wide (loadWord (pos+24*i))
        acc := acc ||| carry v
        s[S.leaf i] := v
      let digest ← Pure.keccakPacked [(0x0400000003000000010100000008,18,14),(index,24,8),(384,28,4),
        (loadWord pos,0,32),(loadWord (pos+32),0,32),(loadWord (pos+64),0,32),
        (loadWord (pos+96),0,32),(loadWord (pos+128),0,32),(loadWord (pos+160),0,32),
        (loadWord (pos+192),0,32),(loadWord (pos+224),0,32),(loadWord (pos+256),0,32),
        (loadWord (pos+288),0,32),(loadWord (pos+320),0,32),(loadWord (pos+352),0,32)]
      s[S.nodes j] := digest
      let u ← rootPower s index
      let v ← rootPower s (index ^^^ 0xffffff)
      let inv := mulmod v 0x686fb48557c636aa p
      s ← fold4 s 5 (mulmod (mulmod inv inv p) 7 p)
      let value := scale s[S.leaf 0] 0xefffffff10000001
      let y ← sixteenth (7*mulmod u u p) 1
      s[S.pts j] := y
      s[S.val j] := value
      pos := pos+384
    s[S.ok] := s[S.ok] &&& clean acc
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

-- The root of the opened leaves. Adjacent indices a, b become siblings after
-- log2 (a xor b) levels, so below the least of these every path is alone and
-- climbs by itself. From there on visit each child once per level. A right
-- sibling consumed by its pair is skipped: its hash is discarded because
-- written does not advance, and the cursor does not move. written <= j at
-- every write, so no unread slot is overwritten. An index above all others
-- ends the list. The root ends in slot 0.
def ascend (input : Array Nat) (round start : Nat) : Pure (Array Nat) := Pure.withCall <| tarn_do
  require! input.size == S.size
  unchecked do
    let mut s := input
    let mut n := s[S.count]
    let mut gap := 0x1000000
    for j in [0:((n-1) &&& 31)] do
      let x := s[S.idx 0 + (j &&& 31)] ^^^ s[S.idx 0 + ((j+1) &&& 31)]
      gap := choose (wlt x gap) x gap
    let alone ← logTwo gap
    let top := (0x050000000400000001 <<< 104) ||| (round <<< 96) ||| (4 <<< 64) ||| (24 <<< 32) ||| 32
    for j in [0:(n &&& 31)] do
      let index := s[S.idx 0 + (j &&& 31)]
      let node ← climb index s[S.nodes 0 + (j &&& 31)] (start+32*j) (32*n) top alone
      s[S.nodes 0 + (j &&& 31)] := node
      s[S.idx 0 + (j &&& 31)] := index >>> alone
    let mut pos := start+32*n*alone
    let mut header := top - (alone <<< 32)
    for _ in [0:((24-alone) &&& 31)] do
      header := header - 0x100000000
      s[S.idx 0 + (n &&& 31)] := 0x2000000
      let mut skip := 0
      let mut written := 0
      let mut index := s[S.idx 0]
      for j in [0:(n &&& 31)] do
        let node := s[S.nodes 0 + (j &&& 31)]
        let next := s[S.idx 0 + ((j+1) &&& 31)]
        let paired := wiszero skip &&& weq (next ^^^ index) 1
        let sibling := choose paired s[S.nodes 0 + ((j+1) &&& 31)] (loadWord pos)
        pos := pos+32*(1-paired-skip)
        let swap := (node ^^^ sibling)*(index &&& 1)
        let digest ← Pure.keccakPacked [(header,10,22),(node ^^^ swap,0,32),(32,28,4),(sibling ^^^ swap,0,32)]
        s[S.idx 0 + (written &&& 31)] := index >>> 1
        s[S.nodes 0 + (written &&& 31)] := digest
        written := written+1-skip
        skip := paired
        index := next
      n := written
    s[S.ok] := s[S.ok] &&& weq n 1
    s[S.cursor] := pos
    return s

end StageB
