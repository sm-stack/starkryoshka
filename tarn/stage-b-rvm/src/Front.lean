import Field
open Tarn.Surface
open scoped Tarn.Surface.WordOps
open Tarn (choose weq wlt wiszero)
set_option maxRecDepth 32000

/-
The front of the verifier: the statement, the Fiat–Shamir context, the
published RVM values, the BEEP round-zero samples, the zerocheck and the
openings (`verifier.rs` up to the `delta` draw).

Call data: `verify(bytes)` with one canonical dynamic tail, the 96-byte
header `abi.encode(uint256(zkvmId), V, publicValuesHash)` at 68 and the proof
at 164: root, publics (two roots, `first`, 131 extension elements), the
combined answers y0, twelve zerocheck messages of eight coefficients and 90
openings, then the BEEP opening.
-/
namespace StageBRvm

abbrev proofAt : Nat := 164
abbrev pubAt : Nat := proofAt+32
abbrev fieldAt : Nat := pubAt+72
abbrev deepAt : Nat := pubAt+3216
abbrev zeroAt : Nat := deepAt+96
abbrev openAt : Nat := zeroAt+12*192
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
abbrev pBeta : Nat := 107
abbrev pCoins : Nat := 108
abbrev pOod : Nat := 127
abbrev pGamma0 : Nat := 128
abbrev pGamma1 : Nat := 129
abbrev pV : Nat := 130

-- tab is hashing scratch and comes first: Tarn proves the hash of more than
-- 64 words only from slot zero. words are the nine public words of the RVM
-- statement as base registers, roots the lanes of the two roots.
buffer! C [
  tab : 205, ok : 1, h : 1, claim : 1, alpha : 1, delta : 1, point : 12,
  words : 9, roots : 8, first : 1, pub : 131, z0 : 4, b0 : 24, y0 : 4, opens : 90,
  outer : 3, core : 3, rok : 1, rsum : 1, rair : 1, bus : 1, selectors : 21,
  relation : 1, value : 1, adm : 2,
  bcoins : 11, poly : 128, ktotal : 1
]

-- H(Init, [tag, statement, schedule, queries, description, program, root])
-- with the 65-byte statement zkvmId u8 || V || publicValuesHash, then
-- init_with_mode(0, 0, 0, context, 0, "stage-b-rvm").
def start : Pure Nat := Pure.withCall <| tarn_do
  let context ← Pure.keccakPacked [
    (0x010000000700000020,23,9),
    (0x737461726b72796f73686b612f73746167652d622d72766d2f76322f62656570,0,32),
    ((0x41 <<< 8) ||| loadWord 68,27,5),
    (loadWord 100,0,32),(loadWord 132,0,32),
    (0x0000001000000016000000150000001d00000015000000020d0a00000020,2,30),
    (0x6c5d0b08e4ee3fd7a3f12e970d8848ceb111c053af7187ea8ac6ff70ddb80a74,0,32),
    (0x20,28,4),
    (0xe9c5b0b735764689dae23d8cb1e60a6205c88665577221fcee1406c8b8ce1361,0,32),
    (0x20,28,4),
    (loadWord proofAt,0,32)]
  return ← Pure.keccakPacked [
    (0x01000000070000000f737461726b72796f73686b612f76320000000100000000,0,32),
    (0x0100000000010000000020,21,11),(context,0,32),
    (32,28,4),(0,0,32),(0x0000000b73746167652d622d72766d,17,15)]

-- Decode the publics, require canonical encodings, set the public words of
-- the statement and absorb the 3,216 bytes under "publics": the frame and
-- the message are 102 words and 16 bytes.
def publics (input : Array Nat) : Pure (Array Nat) := Pure.withCall <| tarn_do
  require! input.size == C.size
  unchecked do
    let mut s := input
    let mut acc := 0
    for i in [0:131] do
      let v := wide (loadWord (fieldAt+24*i))
      acc := acc ||| carry v
      s[C.pub i] := v
    for l in [0:8] do
      let v := ofBase (loadWord (pubAt+8*l) >>> 192)
      acc := acc ||| carry v
      s[C.roots l] := v
    let first := ofBase (loadWord (pubAt+64) >>> 192)
    acc := acc ||| carry first
    s[C.first] := first
    s[C.words 0] := ofBase (loadWord 68)
    for l in [0:8] do
      s[C.words (1+l)] := ofBase (((loadWord (100 + 32*(l >>> 2)) >>> (192 - 64*(l &&& 3))) &&& lane) % p)
    s[C.ok] := clean acc
    let t ← start
    s[C.tab 0] := (absorb <<< 184) ||| (t >>> 72)
    s[C.tab 1] := ((t &&& 0xffffffffffffffffff) <<< 184) ||| (0x00000007707562 <<< 128) |||
      0x6c696373000000040000000000000c90
    for k in [0:100] do
      s[C.tab (2+k)] := loadWord (pubAt+32*k)
    -- Tarn reads at most 64 words of an array as hash parts.
    let h ← Pure.keccakPacked (Tarn.Read.packedParts (Tarn.Read.tabulate (fun i => s[Tarn.wadd 0 i]!) 0 51).toArray 0 32 ++
      Tarn.Read.packedParts (Tarn.Read.tabulate (fun i => s[Tarn.wadd 51 i]!) 0 51).toArray 0 32 ++
      [(loadWord (pubAt+3200),0,16)])
    s[C.h] := h
    return s

-- The BEEP round-zero points z0 under "beep/z0", their row coins under
-- "beep/b0" (coin s of point t at index 6 t + s), then the combined answers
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
    for j in [0:24] do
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

-- The constraint batching coin, the row coins rho, twelve zerocheck rounds,
-- the openings and the claim coin delta. The openings frame (76 bytes) and
-- the openings (2,160 bytes) are 69 words and 28 bytes.
def reduceRows (input : Array Nat) : Pure (Array Nat) := Pure.withCall <| tarn_do
  require! input.size == C.size
  unchecked do
    let mut s := input
    let (h0,alpha) ← challenge s[C.h] 0x5616c706861 0
    let mut h := h0
    s[C.alpha] := alpha
    for j in [0:12] do
      let (h1,rho) ← challenge h 0x372686f j
      h := h1
      s[C.point j] := rho
    let mut claim := 0
    let mut acc := 0
    let mut pos := zeroAt
    for j in [0:12] do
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

-- The value of the 84 main openings of the core machine at eta.
@[internal] def mainValue (c : Array Nat) : Pure Nat := tarn_do
  unchecked do
    let e := c[C.pub pEta]
    let mut v := 0
    for i in [0:84] do
      v := times v e + c[C.pub (pMain + (83 - i))]
    return v

end StageBRvm
