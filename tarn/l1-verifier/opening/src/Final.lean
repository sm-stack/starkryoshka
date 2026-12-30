import Front
open Tarn.Surface
open scoped Tarn.Surface.WordOps
open Tarn (choose weq wlt)
set_option maxRecDepth 32000

namespace Vmless

-- Round one reuses the distinct leaf openings in draw order, including
-- duplicates. The four folded DEEP claims precede all ten answers.
def closeOuter (input : Array Nat) : Pure (Array Nat) := Pure.withCall <| tarn_do
  require! input.size == S.size
  unchecked do
    let mut s := input
    let (h0,gamma) ← challenge s[S.h] 0xa626565702f67616d6d61 1
    s[S.gamma1] := gamma
    let mut h := h0
    let mut v := 0
    for i in [0:10] do
      v := mul gamma (v + s[S.val (s[S.place (9-i)] &&& 15)])
    for i in [0:4] do
      v := mul gamma (v + s[S.y (3-i)])
    v := v + s[S.claim]
    let mut seen := 0
    for j in [0:7] do
      let pos := s[S.cursor]+48*j
      let a := loadWord pos
      let b := loadWord (pos+24)
      let u ← Pure.keccakPacked [(absorb,23,9),(h,0,32),
        (0x00000007636c6f73696e6700000004,17,15),(j,28,4),(48,28,4),(a,0,24),(b,0,24)]
      let (next,x) ← challenge u 0x9626565702f666f6c64 j
      h := next
      let m := wide a
      let n := wide b
      seen := seen ||| carry m ||| carry n
      v := m + mul x (sub v (2*m+n) + mul x n)
      s[S.coins (10+j)] := x
    s[S.claim] := v
    s[S.ok] := s[S.ok] &&& clean seen
    return s

namespace Final


-- A round-zero evaluation includes the five row coins of round one.
-- Both sets of points include the final seven closing coins.
@[internal] def deepTerm (s : Array Nat) (z start : Nat) : Pure Nat := tarn_do
  unchecked do
    let mut v := one
    let mut x := z
    for j in [0:((17-start) &&& 15)] do
      v := mul v (one + mul s[S.coins ((start+j) &&& 31)] (sub x one))
      x := sqr x
    return v

@[internal] def baseTerm (s : Array Nat) (z start : Nat) : Pure Nat := tarn_do
  unchecked do
    let mut v := one
    let mut x := z
    for j in [0:((17-start) &&& 15)] do
      v := mul v (one + times1 s[S.coins ((start+j) &&& 31)] (x+p-1))
      x := mulmod x x p
    return v

@[internal] def terms (s : Array Nat) (r : Nat) : Pure Nat := tarn_do
  unchecked do
    let mut v := 0
    let gamma := choose r s[S.gamma1] s[S.gamma]
    let start := 5+5*r
    for j in [0:((14-4*r) &&& 15)] do
      let i := (13-4*r-j) &&& 15
      let x := choose r s[S.pts (s[S.place i] &&& 15)] s[S.xs i]
      let e ← baseTerm s x start
      v := mul gamma (v+e)
    for j in [0:4] do
      let e ← deepTerm s (choose r s[S.z1 (3-j)] s[S.z0 (3-j)]) start
      v := mul gamma (v+e)
    return v

-- Fold adjacent coefficients in place, least significant bit first.
@[internal] def evaluate (input : Array Nat) (_k : Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    for b in [0:7] do
      let r := s[S.coins (10+b)]
      for i in [0:(64 >>> b)] do
        let a := s[S.poly (2*i)]
        let x := s[S.poly (2*i+1)]
        s[S.poly i] := a + mul r (sub x a)
    return s

@[internal] def run (input : Array Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut s := input
    let a ← terms s 0
    let b ← terms s 1
    s ← evaluate s 0
    s[S.rest] := a+b
    s[S.value] := s[S.poly 0]
    return s

end Final
end Vmless
