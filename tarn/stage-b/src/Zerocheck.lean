import Protocol
open Tarn.Surface
open scoped Tarn.Surface.WordOps
open Tarn (choose weq wlt)
set_option maxRecDepth 32000

namespace StageB
abbrev absorb : Nat := 0x020000000400000020
abbrev initHead : Nat := 0x01000000070000000f737461726b72796f73686b612f76310000000100000000
abbrev initTail : Nat := 0x0100000000010000000020

def parameters (base : Nat) : Pure Nat := tarn_do
  return ← Pure.keccakPacked [
    (0x010000000300000016737461726b72796f73686b612f706172616d732f763100,0,32),
    (32,29,3),(base,0,32),(0x100,27,5)]

-- Init with the v3 tag, public statement, inner WHIR schedule and root.
def start : Pure Nat := Pure.withCall <| tarn_do
  let mode := loadWord 68
  let schedule := choose mode 0x0000000c00000002050400000002120e000000021a18
    0x0000000c00000002040500000002120f000000021a18
  let base ← Pure.keccakPacked [
    (0x010000000800000023737461726b72796f73686b612f73746167652d622f6e31,0,32),
    (0x372f76332f6d696e692d763200000002,16,16),(mode,31,1),(0x4100,26,6),
    (loadWord 100,0,32),(loadWord 132,0,32),(4,28,4),(schedule,10,22),(32,28,4),(loadWord proofAt,0,32)]
  let params ← parameters base
  let t ← Pure.keccakPacked [(initHead,0,32),(initTail,21,11),(params,0,32),
    (32,28,4),(0,0,32),(0x00000006676b722f7632,22,10)]
  -- shape = (zerocheck, 17, 4), terms X^5, AB, -Y
  let mut h ← Pure.keccakPacked [(absorb,23,9),(t,0,32),
    (0x000000057368617065000000040000000000000003021104,8,24)]
  for j in [0:3] do
    let tag := choose (weq j 0) 0xfe (choose (weq j 1) 0x0102 0x03ff)
    let c := choose (weq j 2) (p-1) 1
    h ← Pure.keccakPacked [(absorb,23,9),(h,0,32),(0x000000047465726d00000004,20,12),
      (j,28,4),(27,28,4),(tag,29,3),(c,8,24)]
  return ← challenge h 0x0467617465 0

-- Evaluate at r with prefix and suffix products. Signed binomial weights
-- divided by 6! work even when r equals one of the seven interpolation nodes.
def sextic (pos claim r : Nat) : Pure (Nat × Nat) := Pure.withCall <| tarn_do
  unchecked do
    let mut a := Array.replicate 7 (0 : Nat)
    let weights : Array Nat := #[1, p-6, 15, p-20, 15, p-6, 1]
    let first := field pos
    let mut valid := wlt first p
    a[0] := first
    a[1] := sub claim first
    for i in [2:7] do
      let x := field (pos+24*(i-1))
      valid := valid &&& wlt x p
      a[i] := x
    let mut pre := 1
    for i in [0:7] do
      a[i] := mul (mul pre weights[i]) a[i]
      pre := mul pre (p+r-i)
    let mut post := 1
    let mut v := 0
    for j in [0:7] do
      let i := 6-j
      v := add v (mul post a[i])
      post := mul post (p+r-i)
    return (mul v 0x464444444444444444444444444444444444444444444445,valid)

def reduceRows (input : Array Nat) : Pure (Array Nat) := Pure.withCall <| tarn_do
  -- Both point vectors have exactly 17 slots.
  unchecked do
    let mut s := input
    let mut h ← start
    for j in [0:17] do
      h ← challenge h 0x03726f77 j
      s[S.rows j] := sample h
    let mut claim := 0
    let mut eq := 1
    let mut ok := 1
    for j in [0:17] do
      let pos := proofAt+32+j*144
      h ← Pure.keccakPacked [(absorb,23,9),(h,0,32),(0x00000005726f756e6400000004,19,13),
        (j,28,4),(144,28,4),(loadWord pos,0,32),(loadWord (pos+32),0,32),
        (loadWord (pos+64),0,32),(loadWord (pos+96),0,32),(loadWord (pos+128),0,16)]
      h ← challenge h 0x04636f696e j
      let r := sample h
      let (value,valid) ← sextic pos claim r
      ok := ok &&& valid
      claim := value
      let y := s[S.rows j]
      eq := mul eq (lerp (sub 1 y) y r)
      s[S.point j] := r
    s[S.ok] := ok
    s[S.h] := h
    s[S.claim] := claim
    s[S.rows 0] := eq
    return s

def columns (input : Array Nat) : Pure (Array Nat) := Pure.withCall <| tarn_do
  -- All accesses are fixed offsets in S, including the four column weights.
  unchecked do
    let mut s := input
    let pos := proofAt+2480
    let x := field pos
    let a := field (pos+24)
    let b := field (pos+48)
    let y := field (pos+72)
    let x2 := mul x x
    let gate := sub (add (mul x (mul x2 x2)) (mul a b)) y
    let valid := wlt x p &&& wlt a p &&& wlt b p &&& wlt y p
    s[S.ok] := s[S.ok] &&& valid &&& weq s[S.claim] (mul gate s[S.rows 0])
    let params ← Pure.keccakPacked [(absorb,23,9),(s[S.h],0,32),
      (0x000000087465726d696e616c000000040000001100000060,8,24),
      (loadWord pos,0,32),(loadWord (pos+32),0,32),(loadWord (pos+64),0,32)]
    let t ← Pure.keccakPacked [(initHead,0,32),(initTail,21,11),(params,0,32),
      (32,28,4),(0,0,32),(0x0000001173746167652d622f776972696e672f7631,11,21)]
    let digest ← challenge t 0x07636f6c756d6e73 0
    let r := sample digest
    s[S.h] := digest
    s[S.unit] := 1
    s[S.mix 0] := 1
    s[S.mix 1] := r
    s[S.mix 2] := mul r r
    s[S.mix 3] := mul (mul r r) r
    s[S.claim] := add x (mul r (add a (mul r (add b (mul r y)))))
    return s

end StageB
