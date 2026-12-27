import Field
open Tarn.Surface
open scoped Tarn.Surface.WordOps
open Tarn (choose weq wlt wiszero)
set_option maxRecDepth 32000

-- B1 header, outer transcript, challenge reduction and machine values.
-- Offsets below are bytes from the beginning of verify(bytes) call data.
namespace B1

abbrev proofAt : Nat := 164
abbrev pubAt : Nat := proofAt+32
abbrev fieldAt : Nat := pubAt+128
abbrev deepAt : Nat := pubAt+5008
abbrev zeroAt : Nat := deepAt+96
abbrev openAt : Nat := zeroAt+11*192
abbrev pcsAt : Nat := openAt+90*24
abbrev absorb : Nat := 0x020000000400000020

-- Extension elements of the publics, in wire order.
abbrev pBus : Nat := 0
abbrev pTerm : Nat := 2
abbrev pLambda : Nat := 7
abbrev pAlpha : Nat := 8
abbrev pPoint : Nat := 9
abbrev pMain : Nat := 22
abbrev pEta : Nat := 106

abbrev pCoins : Nat := 108

abbrev pGamma0 : Nat := 128
abbrev pGamma1 : Nat := 129
abbrev pV : Nat := 130

-- tab is hashing scratch and comes first: Tarn proves the hash of more than
-- 64 words only from slot zero. words are the nine public words of the RVM
-- statement as base registers, roots the lanes of the two roots.
buffer! C [
  tab : 160, ok : 1, h : 1, claim : 1, alpha : 1, delta : 1, point : 11,
  words : 9, roots : 8, seed : 4, closing : 4, indices : 24, sums : 2, initCore : 1, good : 1, suffix : 1, lastClaim : 1, rawSeed : 1, pub : 131, z0 : 4, b0 : 20, y0 : 4, opens : 90,
  outer : 3, core : 3, rok : 1, rsum : 1, rair : 1, bus : 1, selectors : 21,
  relation : 1, value : 1,
  bcoins : 10, poly : 128, ktotal : 1
]

-- The domains differ in their context string. The raw 65-byte statement
-- binds even noncanonical public values before the machine reduces lanes.
def start (root inner : Nat) : Pure Nat := Pure.withCall <| tarn_do
  let mut h := 0
  if inner == 1 then
    h ← Pure.keccakPacked [
      (0x01000000070000000f737461726b72796f73686b612f76320000000100000000,0,32),
      (0x0100000000010000000020,21,11),(root,0,32),(32,28,4),(0,0,32),
      (0x00000017737461726b72796f73686b612f62312f636f72652f7631,5,27)]
  else
    h ← Pure.keccakPacked [
      (0x01000000070000000f737461726b72796f73686b612f76320000000100000000,0,32),
      (0x0100000000010000000020,21,11),(root,0,32),(32,28,4),(0,0,32),
      (0x00000018737461726b72796f73686b612f62312f6f757465722f7631,4,28)]
  return ← Pure.keccakPacked [(absorb,23,9),(h,0,32),
    (0x000000077075626c696373000000040000000000000041,9,23),
    (loadWord 68,31,1),(loadWord 100,0,32),(loadWord 132,0,32)]

def publics (input : Array Nat) : Pure (Array Nat) := Pure.withCall <| tarn_do
  require! input.size == C.size
  unchecked do
    let mut s := input
    let mut acc := 0
    let h ← start (loadWord proofAt) 0
    let hc ← start (loadWord pubAt) 1
    s[C.initCore] := hc
    -- Commit the complete fixed-size public core reduction before DEEP0.
    let raw ← Tarn.Core.hashData pubAt 5008
    let outer ← Pure.keccakPacked [(absorb,23,9),(h,0,32),
      (0x000000076f70656e696e67000000040000000000000020,9,23),(raw,0,32)]
    for k in [0:157] do
      s[C.tab (2+k)] := loadWord (pubAt+32*k)
    s[C.h] := outer
    for i in [0:107] do
      let v := wide (loadWord (fieldAt+24*i))
      acc := acc ||| carry v
      s[C.pub i] := v
    for i in [0:4] do
      let a := ofBase (loadWord (pubAt+8*i) >>> 192)
      let b := ofBase (loadWord (pubAt+3704+8*i) >>> 192)
      let d := ofBase (loadWord (pubAt+4584+8*i) >>> 192)
      s[C.roots i] := a
      s[C.roots (4+i)] := b
      s[C.closing i] := d
      acc := acc ||| carry a ||| carry b ||| carry d
    let v := wide (loadWord (pubAt+4984))
    let u0 := wide (loadWord (pubAt+3840))
    let u1 := wide (loadWord (pubAt+4624))
    s[C.pub pV] := v
    s[C.sums 0] := u0
    s[C.sums 1] := u1
    s[C.words 0] := ofBase (loadWord 68)
    for l in [0:8] do
      s[C.words (1+l)] := ofBase (((loadWord (100 + 32*(l >>> 2)) >>> (192 - 64*(l &&& 3))) &&& lane) % p)
    s[C.ok] := clean (acc ||| carry v ||| carry u0 ||| carry u1)
    return s

-- The BEEP round-zero points z0 under "beep/z0", their row coins under
-- "beep/b0" (coin s of point t at index 5 t + s), then the combined answers
-- y0 under "beep/y0".
def deep0 (input : Array Nat) : Pure (Array Nat) := Pure.withCall <| tarn_do
  require! input.size == C.size
  unchecked do
    let mut s := input
    let mut h := s[C.h]
    for t in [0:4] do
      let (h1,z) ← challenge h 0x7626565702f7a30 t
      h := h1
      s[C.z0 t] := z
    for j in [0:20] do
      let (h1,b) ← challenge h 0x7626565702f6230 j
      h := h1
      s[C.b0 j] := b
    let next ← Pure.keccakPacked [(absorb,23,9),(h,0,32),
      (0x00000007626565702f7930000000040000000000000060,9,23),
      (loadWord deepAt,0,32),(loadWord (deepAt+32),0,32),(loadWord (deepAt+64),0,32)]
    let mut acc := 0
    for t in [0:4] do
      let y := wide (loadWord (deepAt+24*t))
      acc := acc ||| carry y
      s[C.y0 t] := y
    s[C.ok] := s[C.ok] &&& clean acc
    s[C.h] := next
    return s

-- Degree-eight round without the constant: claim += sum_m c_m (r^m - rho).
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

-- The constraint batching coin, the row coins rho, eleven zerocheck rounds,
-- the openings and the claim coin delta. The openings frame (76 bytes) and
-- the openings (2,160 bytes) are 69 words and 28 bytes.
def reduceRows (input : Array Nat) : Pure (Array Nat) := Pure.withCall <| tarn_do
  require! input.size == C.size
  unchecked do
    let mut s := input
    let (h0,alpha) ← challenge s[C.h] 0x5616c706861 0
    let mut h := h0
    s[C.alpha] := alpha
    for j in [0:11] do
      let (h1,rho) ← challenge h 0x372686f j
      h := h1
      s[C.point j] := rho
    let mut claim := 0
    let mut acc := 0
    let mut pos := zeroAt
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
    s[C.tab 0] := (absorb <<< 184) ||| (h >>> 72)
    s[C.tab 1] := ((h &&& 0xffffffffffffffffff) <<< 184) ||| (0x13 <<< 152) |||
      0x73746167652d622d72766d2f6f70656e696e67
    s[C.tab 2] := (0x000000040000000000000870 <<< 160) ||| (loadWord openAt >>> 96)
    for k in [0:66] do
      s[C.tab (3+k)] := loadWord (openAt+20+32*k)
    let t ← Pure.keccakPacked (Tarn.Read.packedParts (Tarn.Read.tabulate (fun i => s[Tarn.wadd 0 i]!) 0 35).toArray 0 32 ++
      Tarn.Read.packedParts (Tarn.Read.tabulate (fun i => s[Tarn.wadd 35 i]!) 0 34).toArray 0 32 ++
      [(loadWord (openAt+2132),0,28)])
    for i in [0:90] do
      let v := wide (loadWord (openAt+24*i))
      acc := acc ||| carry v
      s[C.opens i] := v
    let (h2,delta) ← challenge t 0x564656c7461 0
    s[C.delta] := delta
    s[C.ok] := s[C.ok] &&& clean acc
    s[C.h] := h2
    s[C.claim] := claim
    return s

buffer! S [
  msg : 98,
  ok : 1, h : 1, claim : 1, cursor : 1, gamma : 1, root1 : 1, slot : 1,
  coins : 10, z1 : 4, beta : 20, y : 4, y0 : 4, draw : 16, sorted : 16, place : 16, count : 1, nodes : 16,
  idx : 16, pts : 16, val : 16, xs : 14, eq : 32, wt : 64
]

-- The end of the check. Final reads the points, the folded y1 and round-one
-- leaves and the final polynomial, sets ok when the polynomial agrees with
-- them, and leaves the round-zero terms in rest. Functional
-- reads the challenges and the polynomial and leaves value. The first 96
-- words agree with T.
buffer! P [
  value : 1, mode : 1, delta : 1, point : 11, pub : 69, coins : 10, slot : 1, pad : 2,
  ok : 1, rest : 1, gamma : 1, count : 1, y1v : 4, z0 : 4, z1 : 4, xs0 : 14, xs1 : 10,
  val1 : 10, poly : 128
]
-- The private arrays of the two.
buffer! E [ pack : 264, ats : 24, vals : 24, ok : 1, rest : 1 ]

end B1
