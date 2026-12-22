import Zerocheck
open Tarn.Surface
open scoped Tarn.Surface.WordOps
open Tarn (choose weq wlt)
set_option maxRecDepth 32000

namespace StageB

-- WHIR v1, n17 b12, one tree, public, k=[4,5], halving, 18/15
-- queries, 26/24 work, one OOD. The point is the unit slot at zero.
def opening (input : Array Nat) : Pure (Array Nat) := Pure.withCall <| tarn_do
  unchecked do
    let mut s := input
    let base ← Pure.keccakPacked [(0x010000000b00000007776869722f763100000020,12,20),(s[S.h],0,32),
      (0x0000000400000011000000040000000c00000003010300000000040000000000,0,32),
      (0x000002040500000002010100000002120f000000021a180000000101,4,28)]
    let params ← parameters base
    let mut h ← Pure.keccakPacked [(initHead,0,32),(initTail,21,11),(params,0,32),
      (32,28,4),(0,0,32),(32,28,4),(loadWord proofAt,0,32)]
    -- The first 17 unused polynomial slots are still zero.
    h ← Pure.keccakPrefixRange [(absorb,23,9),(h,0,32),(0x00000005706f696e74000000040000000000000198,11,21)]
      s (S.poly 0) 17 8 24
    h ← Pure.keccakPacked [(absorb,23,9),(h,0,32),(0x0000000676616c756573000000040000000000000030,10,22),
      (1,8,24),(0,8,24)]
    h ← Pure.keccakPacked [(absorb,23,9),(h,0,32),(0x00000006646972656374000000040000000000000018,10,22),
      (s[S.claim],8,24)]
    h ← challenge h 0x05616c706861 0
    h ← challenge h 0x0462657461 0
    s[S.beta] := sample h
    s[S.claim] := add 1 (mul (sample h) s[S.claim])
    s[S.h] := h
    s[S.cursor] := proofAt+2576
    return s

-- Called for [0,4) and [4,9), exactly the nine coin slots.
def sumcheck (input : Array Nat) (first stop : Nat) : Pure (Array Nat) := Pure.withCall <| tarn_do
  unchecked do
    let mut s := input
    let mut claim := s[S.claim]
    let mut pos := s[S.cursor]
    let mut h := s[S.h]
    let mut ok := s[S.ok]
    for i in [0:((stop-first) &&& 7)] do
      let j := (first+i) &&& 15
      let a := field pos
      let b := sub claim a
      let c := field (pos+24)
      ok := ok &&& wlt a p &&& wlt c p
      h ← Pure.keccakPacked [(absorb,23,9),(h,0,32),(0x00000002736300000004,22,10),
        (j,28,4),(48,28,4),(a,8,24),(c,8,24)]
      h ← challenge h 0x04666f6c64 j
      let r := sample h
      s[S.coins j] := r
      let second := mul half (2*p+a+c-2*b)
      claim := add (lerp a b r) (mul second (mul r (p+r-1)))
      pos := pos+48
    s[S.ok] := ok
    s[S.h] := h
    s[S.claim] := claim
    s[S.cursor] := pos
    return s

def ood (input : Array Nat) : Pure (Array Nat) := Pure.withCall <| tarn_do
  unchecked do
    let mut s := input
    let pos := s[S.cursor]
    let root := loadWord pos
    let t ← Pure.keccakPacked [(absorb,23,9),(s[S.h],0,32),(0x00000004726f6f74000000040000000100000020,12,20),
      (root,0,32)]
    let h ← challenge t 0x036f6f64 1
    let v := field (pos+32)
    let next ← Pure.keccakPacked [(absorb,23,9),(h,0,32),(0x00000006616e73776572000000040000000100000018,10,22),
      (v,8,24)]
    s[S.h] := next
    s[S.ok] := s[S.ok] &&& wlt v p
    s[S.xs 0] := sample h
    s[S.ys 0] := v
    s[S.nextRoot] := root
    s[S.cursor] := pos+56
    return s

-- Entry 0 is the OOD pair. Entries 1..18 preserve query multiplicity.
def combine (input : Array Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let t ← Pure.keccakPrefixRange [(absorb,23,9),(s[S.h],0,32),(0x0000000573686966740000000400000000000001b0,11,21)]
      s (S.ys 1) 18 8 24
    let h ← challenge t 0x0567616d6d61 0
    let gamma := sample h
    let mut claim := s[S.claim]
    let mut w := gamma
    for j in [0:19] do
      claim := add claim (mul w s[S.ys j])
      w := mul w gamma
    s[S.gamma] := gamma
    s[S.claim] := claim
    s[S.h] := h
    return s

-- keccakPacked needs literal ranges. The first 233 fields occupy 174
-- complete words and 24 bytes. The next 16 fields occupy 12 words,
-- masked to zero in mode 0. The remaining seven fields are always zero.
set_option maxHeartbeats 64000000 in
def finalHash (h pos mode : Nat) : Pure Nat := Pure.withCall <| tarn_do
  return ← Pure.keccakPacked [(absorb,23,9),(h,0,32),(0x0000000566696e616c000000040000000100001800,11,21),
    (loadWord (pos+0),0,32), (loadWord (pos+32),0,32), (loadWord (pos+64),0,32),
    (loadWord (pos+96),0,32), (loadWord (pos+128),0,32), (loadWord (pos+160),0,32),
    (loadWord (pos+192),0,32), (loadWord (pos+224),0,32), (loadWord (pos+256),0,32),
    (loadWord (pos+288),0,32), (loadWord (pos+320),0,32), (loadWord (pos+352),0,32),
    (loadWord (pos+384),0,32), (loadWord (pos+416),0,32), (loadWord (pos+448),0,32),
    (loadWord (pos+480),0,32), (loadWord (pos+512),0,32), (loadWord (pos+544),0,32),
    (loadWord (pos+576),0,32), (loadWord (pos+608),0,32), (loadWord (pos+640),0,32),
    (loadWord (pos+672),0,32), (loadWord (pos+704),0,32), (loadWord (pos+736),0,32),
    (loadWord (pos+768),0,32), (loadWord (pos+800),0,32), (loadWord (pos+832),0,32),
    (loadWord (pos+864),0,32), (loadWord (pos+896),0,32), (loadWord (pos+928),0,32),
    (loadWord (pos+960),0,32), (loadWord (pos+992),0,32), (loadWord (pos+1024),0,32),
    (loadWord (pos+1056),0,32), (loadWord (pos+1088),0,32), (loadWord (pos+1120),0,32),
    (loadWord (pos+1152),0,32), (loadWord (pos+1184),0,32), (loadWord (pos+1216),0,32),
    (loadWord (pos+1248),0,32), (loadWord (pos+1280),0,32), (loadWord (pos+1312),0,32),
    (loadWord (pos+1344),0,32), (loadWord (pos+1376),0,32), (loadWord (pos+1408),0,32),
    (loadWord (pos+1440),0,32), (loadWord (pos+1472),0,32), (loadWord (pos+1504),0,32),
    (loadWord (pos+1536),0,32), (loadWord (pos+1568),0,32), (loadWord (pos+1600),0,32),
    (loadWord (pos+1632),0,32), (loadWord (pos+1664),0,32), (loadWord (pos+1696),0,32),
    (loadWord (pos+1728),0,32), (loadWord (pos+1760),0,32), (loadWord (pos+1792),0,32),
    (loadWord (pos+1824),0,32), (loadWord (pos+1856),0,32), (loadWord (pos+1888),0,32),
    (loadWord (pos+1920),0,32), (loadWord (pos+1952),0,32), (loadWord (pos+1984),0,32),
    (loadWord (pos+2016),0,32), (loadWord (pos+2048),0,32), (loadWord (pos+2080),0,32),
    (loadWord (pos+2112),0,32), (loadWord (pos+2144),0,32), (loadWord (pos+2176),0,32),
    (loadWord (pos+2208),0,32), (loadWord (pos+2240),0,32), (loadWord (pos+2272),0,32),
    (loadWord (pos+2304),0,32), (loadWord (pos+2336),0,32), (loadWord (pos+2368),0,32),
    (loadWord (pos+2400),0,32), (loadWord (pos+2432),0,32), (loadWord (pos+2464),0,32),
    (loadWord (pos+2496),0,32), (loadWord (pos+2528),0,32), (loadWord (pos+2560),0,32),
    (loadWord (pos+2592),0,32), (loadWord (pos+2624),0,32), (loadWord (pos+2656),0,32),
    (loadWord (pos+2688),0,32), (loadWord (pos+2720),0,32), (loadWord (pos+2752),0,32),
    (loadWord (pos+2784),0,32), (loadWord (pos+2816),0,32), (loadWord (pos+2848),0,32),
    (loadWord (pos+2880),0,32), (loadWord (pos+2912),0,32), (loadWord (pos+2944),0,32),
    (loadWord (pos+2976),0,32), (loadWord (pos+3008),0,32), (loadWord (pos+3040),0,32),
    (loadWord (pos+3072),0,32), (loadWord (pos+3104),0,32), (loadWord (pos+3136),0,32),
    (loadWord (pos+3168),0,32), (loadWord (pos+3200),0,32), (loadWord (pos+3232),0,32),
    (loadWord (pos+3264),0,32), (loadWord (pos+3296),0,32), (loadWord (pos+3328),0,32),
    (loadWord (pos+3360),0,32), (loadWord (pos+3392),0,32), (loadWord (pos+3424),0,32),
    (loadWord (pos+3456),0,32), (loadWord (pos+3488),0,32), (loadWord (pos+3520),0,32),
    (loadWord (pos+3552),0,32), (loadWord (pos+3584),0,32), (loadWord (pos+3616),0,32),
    (loadWord (pos+3648),0,32), (loadWord (pos+3680),0,32), (loadWord (pos+3712),0,32),
    (loadWord (pos+3744),0,32), (loadWord (pos+3776),0,32), (loadWord (pos+3808),0,32),
    (loadWord (pos+3840),0,32), (loadWord (pos+3872),0,32), (loadWord (pos+3904),0,32),
    (loadWord (pos+3936),0,32), (loadWord (pos+3968),0,32), (loadWord (pos+4000),0,32),
    (loadWord (pos+4032),0,32), (loadWord (pos+4064),0,32), (loadWord (pos+4096),0,32),
    (loadWord (pos+4128),0,32), (loadWord (pos+4160),0,32), (loadWord (pos+4192),0,32),
    (loadWord (pos+4224),0,32), (loadWord (pos+4256),0,32), (loadWord (pos+4288),0,32),
    (loadWord (pos+4320),0,32), (loadWord (pos+4352),0,32), (loadWord (pos+4384),0,32),
    (loadWord (pos+4416),0,32), (loadWord (pos+4448),0,32), (loadWord (pos+4480),0,32),
    (loadWord (pos+4512),0,32), (loadWord (pos+4544),0,32), (loadWord (pos+4576),0,32),
    (loadWord (pos+4608),0,32), (loadWord (pos+4640),0,32), (loadWord (pos+4672),0,32),
    (loadWord (pos+4704),0,32), (loadWord (pos+4736),0,32), (loadWord (pos+4768),0,32),
    (loadWord (pos+4800),0,32), (loadWord (pos+4832),0,32), (loadWord (pos+4864),0,32),
    (loadWord (pos+4896),0,32), (loadWord (pos+4928),0,32), (loadWord (pos+4960),0,32),
    (loadWord (pos+4992),0,32), (loadWord (pos+5024),0,32), (loadWord (pos+5056),0,32),
    (loadWord (pos+5088),0,32), (loadWord (pos+5120),0,32), (loadWord (pos+5152),0,32),
    (loadWord (pos+5184),0,32), (loadWord (pos+5216),0,32), (loadWord (pos+5248),0,32),
    (loadWord (pos+5280),0,32), (loadWord (pos+5312),0,32), (loadWord (pos+5344),0,32),
    (loadWord (pos+5376),0,32), (loadWord (pos+5408),0,32), (loadWord (pos+5440),0,32),
    (loadWord (pos+5472),0,32), (loadWord (pos+5504),0,32), (loadWord (pos+5536),0,32),
    (loadWord (pos+5568),0,24),
    (mode * loadWord (pos+5592),0,32), (mode * loadWord (pos+5624),0,32),
    (mode * loadWord (pos+5656),0,32), (mode * loadWord (pos+5688),0,32),
    (mode * loadWord (pos+5720),0,32), (mode * loadWord (pos+5752),0,32),
    (mode * loadWord (pos+5784),0,32), (mode * loadWord (pos+5816),0,32),
    (mode * loadWord (pos+5848),0,32), (mode * loadWord (pos+5880),0,32),
    (mode * loadWord (pos+5912),0,32), (mode * loadWord (pos+5944),0,32),
    (0,0,32), (0,0,32), (0,0,32), (0,0,32), (0,0,32), (0,0,8)]

def terminal (input : Array Nat) : Pure (Array Nat) := Pure.withCall <| tarn_do
  -- Nine low variables folded. Prefix is fixed by mode and at most 256.
  -- S.poly starts at zero and has not been written by any prior stage.
  unchecked do
    let mut s := input
    let n := choose (loadWord 68) 249 233
    let mut ok := s[S.ok]
    let pos := s[S.cursor]
    for i in [0:n] do
      let value := field (pos+i*24)
      ok := ok &&& wlt value p
      s[S.poly i] := value
    let h ← finalHash s[S.h] pos (loadWord 68)
    s[S.ok] := ok
    s[S.h] := h
    s[S.lastCoeff] := pos+(n-1)*24
    s[S.cursor] := pos+n*24
    return s

-- Re-read the already checked prefix directly from calldata. All omitted
-- high coefficients are zero. 233 = 1 + 29*8 and 249 = 1 + 31*8.
def horner (last x : Nat) : Pure Nat := Pure.withCall <| tarn_do
  let mut v := field last
  for i in [0:(choose (loadWord 68) 31 29)] do
    let pos := last-192*i
    v := add (mul v x) (field (pos-24))
    v := add (mul v x) (field (pos-48))
    v := add (mul v x) (field (pos-72))
    v := add (mul v x) (field (pos-96))
    v := add (mul v x) (field (pos-120))
    v := add (mul v x) (field (pos-144))
    v := add (mul v x) (field (pos-168))
    v := add (mul v x) (field (pos-192))
  return v

-- The unit claim uses all nine coins. Only coins 4..8 act on shifts.
def residual (s : Array Nat) : Pure Nat := tarn_do
  unchecked do
    let mut total := s[S.poly 0]
    for j in [0:9] do
      total := mul total (p+1-s[S.coins j])
    let mut power := s[S.gamma]
    for j in [0:19] do
      let mut x := s[S.xs j]
      let mut weight := power
      for k in [4:9] do
        weight := mul weight (lerp 1 x s[S.coins k])
        x := mul x x
      let v ← horner s[S.lastCoeff] x
      total := add total (mul weight v)
      power := mul power s[S.gamma]
    return sub s[S.claim] total
end StageB
