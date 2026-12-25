import Reduce
open Tarn.Surface
open scoped Tarn.Surface.WordOps
open Tarn (choose weq wlt wiszero)
set_option maxRecDepth 32000

namespace StageB

-- BEEP over the 2^17 table: round zero on 2^22 points, round one on 2^21,
-- five folds each, 14 and 10 queries after 21 bits of work each. The batch
-- claim gains the slot-zero claim T[0] = words[0] at delta^1768. Takes the
-- fresh query state and the context, and starts the round-zero answers.
def opening (input c : Array Nat) : Pure (Array Nat) := Pure.withCall <| tarn_do
  require! input.size == S.size
  require! c.size == C.size
  unchecked do
    let mut s := input
    -- 1768 = 1024 + 512 + 128 + 64 + 32 + 8.
    let d8 ← squareN c[C.delta] 3
    let d32 ← squareN d8 2
    let d64 := mul d32 d32
    let d128 := mul d64 d64
    let d512 ← squareN d128 2
    let d1024 := mul d512 d512
    let slot := mul (mul (mul d1024 d512) (mul d128 d64)) (mul d32 d8)
    s[S.ok] := c[C.ok]
    s[S.slot] := slot
    s[S.claim] := c[C.claim] + mul slot c[C.words 0]
    s[S.h] := c[C.h]
    s[S.cursor] := zeroAt (loadWord 68) + 4248
    for j in [0:20] do
      s[S.beta j] := c[C.b0 j]
    let y0 := deepAt (loadWord 68)
    for t in [0:4] do
      s[S.y t] := wide (loadWord (y0+24*t))
    return s

-- Answer y split by its coin b into e0 = y - b e1 and e1, folded at r with
-- r1 = 1 - r: r1 e0 + r e1, reduced.
def foldY (y b e1 r r1 : Nat) := sum2 r1 (sub y (mul b e1)) r e1

-- Called for [0,5) and [5,10), the ten coin slots. Each message holds the
-- round polynomial c0 + c1 X + c2 X^2 as c0 and c2, then the split e1 of
-- each answer. The absorbed message is c0, c1, c2 with c1 = claim - 2 c0 -
-- c2, then the four splits. Answer t folds with coin 5 t + i of the round.
@[internal] def sumcheck (input : Array Nat) (first stop : Nat) : Pure (Array Nat) := Pure.withCall <| tarn_do
  require! input.size == S.size
  unchecked do
    let mut s := input
    let mut claim := s[S.claim]
    let mut pos := s[S.cursor]
    let mut h := s[S.h]
    let mut acc := 0
    for i in [0:((stop-first) &&& 7)] do
      let j := first+i
      let a := wide (loadWord pos)
      let c := wide (loadWord (pos+24))
      acc := acc ||| carry a ||| carry c
      let w := thin (sub claim (2*a+c))
      let b := ((w >>> 128) <<< 160) ||| (((w >>> 64) &&& lane) <<< 80) ||| (w &&& lane)
      let t ← Pure.keccakPacked [(absorb,23,9),(h,0,32),
        (0x0000000d626565702f73756d636865636b00000004,11,21),(j,28,4),(168,28,4),
        (loadWord pos,0,24),(w <<< 64,0,24),(loadWord (pos+24),0,24),
        (loadWord (pos+48),0,32),(loadWord (pos+80),0,32),(loadWord (pos+112),0,32)]
      let (h1,r) ← challenge t 0x9626565702f666f6c64 j
      h := h1
      s[S.coins j] := r
      claim := a + mul r (b + mul r c)
      let r1 := less one r
      let e0 := wide (loadWord (pos+48))
      let e1 := wide (loadWord (pos+72))
      let e2 := wide (loadWord (pos+96))
      let e3 := wide (loadWord (pos+120))
      acc := acc ||| carry e0 ||| carry e1 ||| carry e2 ||| carry e3
      s[S.y 0] := foldY s[S.y 0] s[S.beta i] e0 r r1
      s[S.y 1] := foldY s[S.y 1] s[S.beta (5+i)] e1 r r1
      s[S.y 2] := foldY s[S.y 2] s[S.beta (10+i)] e2 r r1
      s[S.y 3] := foldY s[S.y 3] s[S.beta (15+i)] e3 r r1
      pos := pos+144
    s[S.ok] := s[S.ok] &&& clean acc
    s[S.h] := h
    s[S.claim] := claim
    s[S.cursor] := pos
    return s

-- The root of U1 under "beep/root1", the points z1 and their row coins under
-- "beep/z1" and "beep/b1", and the combined answers y1 under "beep/y1". The
-- folded round-zero answers move to y0.
def round1 (input : Array Nat) : Pure (Array Nat) := Pure.withCall <| tarn_do
  require! input.size == S.size
  unchecked do
    let mut s := input
    let pos := s[S.cursor]
    let root := loadWord pos
    let mut h ← Pure.keccakPacked [(absorb,23,9),(s[S.h],0,32),
      (0x0000000a626565702f726f6f7431000000040000000000000020,6,26),(root,0,32)]
    for t in [0:4] do
      let (h1,z) ← challenge h 0x7626565702f7a31 t
      h := h1
      s[S.z1 t] := z
    for j in [0:20] do
      let (h1,b) ← challenge h 0x7626565702f6231 j
      h := h1
      s[S.beta j] := b
    let at0 := pos+32
    let next ← Pure.keccakPacked [(absorb,23,9),(h,0,32),
      (0x00000007626565702f7931000000040000000000000060,9,23),
      (loadWord at0,0,32),(loadWord (at0+32),0,32),(loadWord (at0+64),0,32)]
    let mut acc := 0
    for t in [0:4] do
      let v := wide (loadWord (at0+24*t))
      acc := acc ||| carry v
      s[S.y0 t] := s[S.y t]
      s[S.y t] := v
    s[S.ok] := s[S.ok] &&& clean acc
    s[S.h] := next
    s[S.root1] := root
    s[S.cursor] := at0+96
    return s

-- The final polynomial under "beep/pf": 64 bytes of frame and 96 words.
def terminal (input : Array Nat) (pos : Nat) : Pure (Array Nat) := Pure.withCall <| tarn_do
  require! input.size == S.size
  unchecked do
    let mut s := input
    let h := s[S.h]
    s[S.msg 0] := (absorb <<< 184) ||| (h >>> 72)
    s[S.msg 1] := (h <<< 184) ||| 0x00000007626565702f7066000000040000000000000c00
    for i in [0:24] do
      let k := 4*i
      s[S.msg (2 + (k &&& 127))] := loadWord (pos+32*k)
      s[S.msg (3 + (k &&& 127))] := loadWord (pos+32*k+32)
      s[S.msg (4 + (k &&& 127))] := loadWord (pos+32*k+64)
      s[S.msg (5 + (k &&& 127))] := loadWord (pos+32*k+96)
    let next ← Tarn.Core.hashArray s 0 98 32
    s[S.h] := next
    s[S.cursor] := pos+3072
    return s

-- The 128 coefficients at pos. Leaves the carries in value.
def load (input : Array Nat) (pos : Nat) : Pure (Array Nat) := Pure.withCall <| tarn_do
  require! input.size == P.size
  unchecked do
    let mut t := input
    let mut acc := 0
    let mut at0 := pos
    for i in [0:32] do
      let k := 4*i
      let v0 := wide (loadWord (at0+0))
      t[P.poly 0 + (k &&& 124)] := v0
      let v1 := wide (loadWord (at0+24))
      t[P.poly 1 + (k &&& 124)] := v1
      let v2 := wide (loadWord (at0+48))
      t[P.poly 2 + (k &&& 124)] := v2
      let v3 := wide (loadWord (at0+72))
      t[P.poly 3 + (k &&& 124)] := v3
      acc := acc ||| carry v0 ||| carry v1 ||| carry v2 ||| carry v3
      at0 := at0+96
    t[P.value] := acc
    return t

end StageB
