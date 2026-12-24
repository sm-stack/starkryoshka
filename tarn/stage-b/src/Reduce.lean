import Protocol
open Tarn.Surface
open scoped Tarn.Surface.WordOps
open Tarn (choose weq wlt wiszero)
set_option maxRecDepth 32000

namespace StageB
abbrev absorb : Nat := 0x020000000400000020
abbrev initHead : Nat := 0x01000000070000000f737461726b72796f73686b612f76320000000100000000
abbrev initTail : Nat := 0x0100000000010000000020
abbrev pubAt : Nat := proofAt+32

-- Wire fields of the publics: 56 public, 59 private (rho, eta, coin 16).
def fieldsOf (mode : Nat) : Nat := choose mode 59 56
-- Byte offsets of the BEEP row answers y0 and of the zerocheck messages.
def deepAt (mode : Nat) : Nat := pubAt + 24*fieldsOf mode + 64
def zeroAt (mode : Nat) : Nat := deepAt mode + 3072

-- H(Init, [tag, [mode, 0], [0, key, output], outer domains and work,
-- outer queries, inner rate, queries, work, root]), then the stage-b/air
-- session. The outer schedule is BEEP: domains 2^22 and 2^21, work 25 and
-- 22, queries 14 and 10.
def start : Pure Nat := Pure.withCall <| tarn_do
  let mode := loadWord 68
  let context ← Pure.keccakPacked [
    (0x010000000900000020,23,9),
    (0x737461726b72796f73686b612f73746167652d622f6169722f76322f62656570,0,32),
    (0x0000000200000000004100 ||| (mode <<< 48),21,11),
    (loadWord 100,0,32),(loadWord 132,0,32),
    (0x0000001000000016000000150000001900000016000000020e0a00000004,2,30),
    (choose mode 0x0000000c00000002130e00000002161600000020 0x0000000b00000002151000000002121000000020,12,20),
    (loadWord proofAt,0,32)]
  return ← Pure.keccakPacked [(initHead,0,32),(initTail,21,11),(context,0,32),
    (32,28,4),(0,0,32),(0x0000000b73746167652d622f616972,17,15)]

-- Decode the publics into the canonical layout and absorb their bytes
-- under "publics". The message is 44 words, or 8 bytes and 46 words. Fields
-- and roots must be canonical.
def publics (input : Array Nat) (mode : Nat) : Pure (Array Nat) := Pure.withCall <| tarn_do
  require! input.size == C.size
  unchecked do
    let mut s := input
    s[C.mode] := mode
    let mut acc := 0
    let mut pos := pubAt
    for i in [0:59] do
      if (mode ||| (1 - (weq i pRho ||| weq i pEta ||| weq i (pCoins+16)))) == 1 then
        let v := wide (loadWord pos)
        acc := acc ||| carry v
        s[C.pub i] := v
        pos := pos+24
    s[C.pub pV] := s[C.pub pChain]
    for l in [0:8] do
      let v := ofBase (loadWord (pos+8*l) >>> 192)
      s[C.roots l] := v
      -- Statement words: key, then output.
      let w := ofBase ((loadWord (100 + 32*(l >>> 2)) >>> (192 - 64*(l &&& 3))) &&& lane)
      s[C.words l] := w
      acc := acc ||| carry v ||| carry w
    s[C.ok] := clean acc
    -- Pinned constants of the statement and of the first chain row.
    s[C.cap 0] := ofBase (choose mode 0x9f1ea7f530f20849 0x58ed696667d2eba6)
    s[C.cap 1] := ofBase (choose mode 0xe7a28c0482c04bc5 0x8347d92ef3c6ab46)
    s[C.cap 2] := ofBase (choose mode 0x4e7c1b267af5d0c3 0x6d2837e939e22dd4)
    s[C.cap 3] := ofBase (choose mode 0x68556a50c9cd1e80 0x789b5f572fe90857)
    s[C.pub pChain] := ofBase 0x4c45414600000001
    s[C.pub (pChain+4)] := ofBase 2
    s[C.pub (pChain+5)] := ofBase (11+mode)
    s[C.pub (pChain+6)] := ofBase 7
    s[C.pub (pChain+7)] := ofBase (choose mode 0xdfa8c93ba46d2666 0x10d78dd8915a171d)
    let t ← start
    for i in [0:46] do
      s[C.tab i] := loadWord (pubAt+8*mode+32*i)
    let mut h := 0
    if mode == 0 then
      h ← Pure.keccakPrefixRange [(absorb,23,9),(t,0,32),
        (0x000000077075626c696373000000040000000000000580,9,23)] s (C.tab 0) 44 0 32
    else
      h ← Pure.keccakPrefixRange [(absorb,23,9),(t,0,32),
        (0x000000077075626c6963730000000400000000000005c8,9,23),(loadWord pubAt >>> 192,24,8)] s (C.tab 0) 46 0 32
    s[C.h] := h
    return s

-- The BEEP round-zero points z0 under "beep/z0", then the row answers y0
-- under "beep/y0". The frame 02 | 4 | 32 | h | label | round 0 | length is
-- 64 bytes, so frame and answers are exactly 98 words, hashed in place.
def deep0 (input : Array Nat) : Pure (Array Nat) := Pure.withCall <| tarn_do
  require! input.size == C.size
  unchecked do
    let mut s := input
    let mut h := s[C.h]
    for t in [0:4] do
      let (h1,z) ← challenge h 0x7626565702f7a30 t
      h := h1
      s[C.z0 t] := z
    let pos := deepAt (loadWord 68)
    s[C.tab 0] := (absorb <<< 184) ||| (h >>> 72)
    s[C.tab 1] := (h <<< 184) ||| 0x00000007626565702f7930000000040000000000000c00
    for i in [0:24] do
      let k := 4*i
      s[C.tab (2 + (k &&& 127))] := loadWord (pos+32*k)
      s[C.tab (3 + (k &&& 127))] := loadWord (pos+32*k+32)
      s[C.tab (4 + (k &&& 127))] := loadWord (pos+32*k+64)
      s[C.tab (5 + (k &&& 127))] := loadWord (pos+32*k+96)
    let next ← Tarn.Core.hashArray s 0 98 32
    let mut acc := 0
    for i in [0:32] do
      let at0 := pos+96*i
      acc := acc ||| carry (wide (loadWord at0)) ||| carry (wide (loadWord (at0+24))) |||
        carry (wide (loadWord (at0+48))) ||| carry (wide (loadWord (at0+72)))
    s[C.ok] := s[C.ok] &&& clean acc
    s[C.h] := next
    return s

-- Degree-eight round without the constant: claim += sum_m c_m (r^(m+1) - rho).
def octic (pos claim r rho : Nat) : Pure (Nat × Nat) := Pure.withCall <| tarn_do
  unchecked do
    let mut acc := 0
    let mut total := 0
    let mut v := 0
    for j in [0:8] do
      let c := wide (loadWord (pos+168-24*j))
      acc := acc ||| carry c
      total := total + c
      v := times (v+c) r
    return (sub (claim+v) (mul rho total),acc)

-- Batching coin, row coins, eleven rounds, openings and the claim coin.
def reduceRows (input : Array Nat) (state : Nat) : Pure (Array Nat) := Pure.withCall <| tarn_do
  require! input.size == C.size
  unchecked do
    let mut s := input
    let (h0,alpha) ← challenge state 0x5616c706861 0
    let mut h := h0
    s[C.alpha] := alpha
    for j in [0:11] do
      let (h1,rho) ← challenge h 0x372686f j
      h := h1
      s[C.point j] := rho
    let mut claim := 0
    let mut acc := 0
    let mut pos := zeroAt (loadWord 68)
    for j in [0:11] do
      let t ← Pure.keccakPacked [(absorb,23,9),(h,0,32),(0x00000005726f756e6400000004,19,13),
        (j,28,4),(192,28,4),(loadWord pos,0,32),(loadWord (pos+32),0,32),
        (loadWord (pos+64),0,32),(loadWord (pos+96),0,32),(loadWord (pos+128),0,32),
        (loadWord (pos+160),0,32)]
      let (h1,r) ← challenge t 0x4636f696e j
      h := h1
      let (value,seen) ← octic pos claim r s[C.point j]
      acc := acc ||| seen
      claim := value
      s[C.point j] := r
      pos := pos+192
    -- The absorb frame 02 | 4 | 32 | h | "stage-b/opening" | 0 | length and
    -- the openings are exactly 69 words, the last 66 of them unaligned.
    s[C.tab 0] := (absorb <<< 184) ||| (h >>> 72)
    s[C.tab 1] := (h <<< 184) ||| 0x0f73746167652d622f6f70656e696e6700000004
    s[C.tab 2] := (0x0000000000000858 <<< 192) ||| (loadWord pos >>> 64)
    for i in [0:66] do
      s[C.tab (3+i)] := loadWord (pos+24+32*i)
    let t ← Tarn.Core.hashArray s 0 69 32
    for i in [0:89] do
      let v := wide (loadWord (pos+24*i))
      acc := acc ||| carry v
      s[C.opens i] := v
    let (h2,delta) ← challenge t 0x564656c7461 0
    s[C.delta] := delta
    s[C.ok] := s[C.ok] &&& clean acc
    s[C.h] := h2
    s[C.claim] := claim
    return s

-- The native verifier's rejections of degenerate Stage A challenges.
def admissible (s : Array Nat) : Pure Nat := tarn_do
  require! s.size == C.size
  unchecked do
    let mode := s[C.mode]
    let y ← squareN s[C.pub pOod] (11 + mode)
    let z ← squareN y (15 + mode)
    let c0 := s[C.pub pCoins]
    let bad := wiszero s[C.pub pRho] ||| wiszero s[C.pub pEta] ||| wiszero c0 ||| weq c0 one
    return (1 - weq y one) &&& (1 - weq z (choose mode (ofBase 0xf52dac93873eb7ce) (ofBase 0x44447512bd52434a))) &&& (1 - mode*bad)

end StageB
