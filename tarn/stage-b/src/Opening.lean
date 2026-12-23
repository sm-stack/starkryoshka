import Reduce
open Tarn.Surface
open scoped Tarn.Surface.WordOps
open Tarn (choose weq wlt wiszero)
set_option maxRecDepth 32000

namespace StageB

-- WHIR v2, n17 b12, one tree, public, k=[5,4], halving, 18/14
-- queries, 26/24 work, one OOD. The point is the unit slot at zero. Takes
-- the fresh query state and the context.
def opening (input c : Array Nat) : Pure (Array Nat) := Pure.withCall <| tarn_do
  require! input.size == S.size
  require! c.size == C.size
  unchecked do
    let mut s := input
    let base ← Pure.keccakPacked [(0x010000000b00000007776869722f763200000020,12,20),(c[C.h],0,32),
      (0x0000000400000011000000040000000c00000003010300000000040000000000,0,32),
      (0x000002050400000002010100000002120e000000021a180000000101,4,28)]
    let params := parameters base 1
    let mut h ← Pure.keccakPacked [(initHead,0,32),(initTail,21,11),(params,0,32),
      (32,28,4),(0,0,32),(32,28,4),(loadWord proofAt,0,32)]
    -- Seventeen zero coordinates. The query slots are still zero.
    h ← Pure.keccakPrefixRange [(absorb,23,9),(h,0,32),(0x00000005706f696e74000000040000000000000198,11,21)]
      s (S.xs 0) 17 8 24
    -- The point claim at slot zero has value key word 0.
    h ← Pure.keccakPacked [(absorb,23,9),(h,0,32),(0x0000000676616c756573000000040000000000000030,10,22),
      ((loadWord 100 >>> 192) <<< 128,8,24),(0,8,24)]
    h ← Pure.keccakPacked [(absorb,23,9),(h,0,32),(0x00000006646972656374000000040000000000000018,10,22),
      (thin c[C.claim],8,24)]
    let (h1,_) ← challenge h 0x05616c706861 0
    let (h2,beta) ← challenge h1 0x0462657461 0
    s[S.ok] := c[C.ok]
    s[S.beta] := beta
    s[S.claim] := c[C.words 0] + mul beta c[C.claim]
    s[S.h] := h2
    s[S.cursor] := zeroAt (loadWord 68) + 4248
    return s

-- Called for [0,5) and [5,9), exactly the nine coin slots. Each message
-- holds the round polynomial at 0 and 2.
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
      let t ← Pure.keccakPacked [(absorb,23,9),(h,0,32),(0x00000002736300000004,22,10),
        (j,28,4),(48,28,4),(loadWord pos,0,32),(loadWord (pos+32),0,16)]
      let (h1,r) ← challenge t 0x04666f6c64 j
      h := h1
      s[S.coins j] := r
      let bend := scale (sub (3*a+c) (2*claim)) half
      claim := a + mul r (sub claim (2*a) + mul (sub r one) bend)
      pos := pos+48
    s[S.ok] := s[S.ok] &&& clean acc
    s[S.h] := h
    s[S.claim] := claim
    s[S.cursor] := pos
    return s

def ood (input : Array Nat) (pos : Nat) : Pure (Array Nat) := Pure.withCall <| tarn_do
  require! input.size == S.size
  unchecked do
    let mut s := input
    let t ← Pure.keccakPacked [(absorb,23,9),(s[S.h],0,32),(0x00000004726f6f74000000040000000100000020,12,20),
      (loadWord pos,0,32)]
    let (h,x) ← challenge t 0x036f6f64 1
    let next ← Pure.keccakPacked [(absorb,23,9),(h,0,32),(0x00000006616e73776572000000040000000100000018,10,22),
      (loadWord (pos+32),0,24)]
    s[S.h] := next
    s[S.ok] := s[S.ok] &&& canon (loadWord (pos+32))
    s[S.xs 0] := x
    s[S.ys 0] := loadWord (pos+32) >>> 64
    s[S.nextRoot] := loadWord pos
    s[S.cursor] := pos+56
    return s

-- Entry 0 is the OOD pair. Entries 1..18 preserve query multiplicity. The
-- answers are in wire form.
def combine (input : Array Nat) (state : Nat) : Pure (Array Nat) := tarn_do
  require! input.size == S.size
  unchecked do
    let mut s := input
    let t ← Pure.keccakPrefixRange [(absorb,23,9),(state,0,32),(0x0000000573686966740000000400000000000001b0,11,21)]
      s (S.ys 1) 18 8 24
    let (h,gamma) ← challenge t 0x0567616d6d61 0
    let mut v := 0
    for j in [0:19] do
      v := mul (v + wide (s[S.ys 18 - j] <<< 64)) gamma
    s[S.gamma] := gamma
    s[S.claim] := s[S.claim] + v
    s[S.h] := h
    return s

-- Nine variables folded: 256 coefficients, absorbed under "closing". The
-- frame 02 | 4 | 32 | h | label | round 1 | length is 64 bytes, so frame and
-- data are exactly 194 words, hashed in place.
def terminal (input : Array Nat) (pos : Nat) : Pure (Array Nat) := Pure.withCall <| tarn_do
  require! input.size == S.size
  unchecked do
    let mut s := input
    let h := s[S.h]
    s[S.msg 0] := (absorb <<< 184) ||| (h >>> 72)
    s[S.msg 1] := (h <<< 184) ||| 0x00000007636c6f73696e67000000040000000100001800
    let n := (s.size - (S.size-192)) &&& 255
    let ends := s.size - (S.size - S.msg 194)
    for i in [0:n] do
      s[ends - (n-i)] := loadWord (pos+32*i)
    let next ← Tarn.Core.hashArray s 0 194 32
    s[S.h] := next
    s[S.cursor] := pos+6144
    return s

-- The 256 canonical coefficients at pos. Leaves the carries in value.
def load (input : Array Nat) (pos : Nat) : Pure (Array Nat) := Pure.withCall <| tarn_do
  require! input.size == P.size
  unchecked do
    let mut t := input
    let mut acc := 0
    let mut at0 := pos
    for i in [0:64] do
      let k := 4*i
      let v0 := wide (loadWord (at0+0))
      t[P.poly 0 + (k &&& 252)] := v0
      let v1 := wide (loadWord (at0+24))
      t[P.poly 1 + (k &&& 252)] := v1
      let v2 := wide (loadWord (at0+48))
      t[P.poly 2 + (k &&& 252)] := v2
      let v3 := wide (loadWord (at0+72))
      t[P.poly 3 + (k &&& 252)] := v3
      acc := acc ||| carry v0 ||| carry v1 ||| carry v2 ||| carry v3
      at0 := at0+96
    t[P.value] := acc
    return t

end StageB
