import Queries
import Final
import Functional
open Tarn.Surface Vmless
open scoped Tarn.Surface.WordOps
set_option maxRecDepth 32000

namespace Vmless
def anchor : Tarn.Surface.Pure Nat := fun cd => pure (Tarn.Prelude.keccakSlice cd ⟨0, 32⟩)

-- The dispatcher appends 74 authenticated words to the original call.
def resume (input : Array Nat) : Pure (Array Nat) := Pure.withCall <| tarn_do
  require! input.size == C.size
  unchecked do
    let offset := (← Pure.calldataLength) - 2368
    let mut c := input
    c[C.ok] := 1
    c[C.value] := loadWord offset
    c[C.h] := loadWord (offset+32)
    c[C.pub pAlpha] := loadWord (offset+64)
    c[C.delta] := loadWord (offset+96)
    c[C.group] := loadWord (offset+128)
    for i in [0:11] do
      c[C.point i] := loadWord (offset+160+32*i)
    for i in [0:4] do
      c[C.z0 i] := loadWord (offset+512+32*i)
    for i in [0:20] do
      c[C.b0 i] := loadWord (offset+640+32*i)
    for i in [0:13] do
      c[C.pub (pPoint+i)] := loadWord (offset+1280+32*i)
    for i in [0:19] do
      c[C.pub (pCoins+i)] := loadWord (offset+1696+32*i)
    c[C.pub pGamma0] := loadWord (offset+2304)
    c[C.pub pGamma1] := loadWord (offset+2336)
    return c

def run : Pure (List Nat) := Pure.withCall <| tarn_do
  require! (← Pure.calldataLength) >= 2368
  unchecked do
    let len := loadWord 36 + 68
    let mut c := C.zeros
    for _ in [0:1] do
      c ← resume c
    let mut s := S.zeros
    for _ in [0:1] do
      s ← opening s c
    require! s[S.ok] == 1
    for _ in [0:1] do
      s ← sumcheck s 0 5
    for _ in [0:1] do
      s ← round1 s
    for _ in [0:1] do
      s ← weights s 0
    for _ in [0:1] do
      s ← sampleQueries s 0
    for _ in [0:1] do
      s ← leaves0 s s[S.cursor]
    let start := s[S.cursor]
    for _ in [0:1] do
      s ← ascend s 0 start
    require! s[S.ok] == 1
    require! s[S.nodes 0] == loadWord proofAt
    for _ in [0:1] do
      s ← batchQueries s
    for _ in [0:1] do
      s ← sumcheck s 5 10
    let final := s[S.cursor]
    for _ in [0:1] do
      s ← terminal s final
    for _ in [0:1] do
      s ← sampleQueries s 1
    for _ in [0:1] do
      s ← weights s 5
    for _ in [0:1] do
      s ← leaves1 s s[S.cursor]
    let start1 := s[S.cursor]
    for _ in [0:1] do
      s ← ascend s 1 start1
    require! s[S.ok] == 1
    require! s[S.nodes 0] == s[S.root1]
    require! s[S.cursor]+336 == len
    for _ in [0:1] do
      s ← load s final
    require! clean s[S.value] == 1
    for _ in [0:1] do
      s ← closeOuter s
    require! s[S.ok] == 1
    for i in [0:17] do
      c[C.bcoins i] := s[S.coins i]
    s ← Final.run s
    c ← Functional.run c
    require! thin s[S.claim] == thin (mul s[S.value] (s[S.rest]+c[C.ktotal]))
    -- keccak256("starkryoshka/vmless/opening/ok/v1")
    return [0x367b9bec7eb7ba6a5d6bedcf3c34822266a9e184d20deb5cb8da8fbdbdb62335 + ((← anchor) &&& 0)]

end Vmless
