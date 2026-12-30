import Inner
import Fixed
import Air
import Value
open Tarn.Surface Vmless
open scoped Tarn.Surface.WordOps
open Tarn (wiszero)
set_option maxRecDepth 32000

namespace Vmless

-- Tarn v0.1.0-beta.1 proves a loop that calls a frame inside a satellite
-- only when the program also hashes a slice of the call data (as in the
-- frozen core's `Remote.lean`).
def anchor : Tarn.Surface.Pure Nat := fun cd => pure (Tarn.Prelude.keccakSlice cd ⟨0, 32⟩)

def run : Pure (List Nat) := Pure.withCall <| tarn_do
  require! (← Pure.callValue) == 0
  require! loadWord 0 >>> 224 == 0x8e760afe
  require! loadWord 4 == 32
  let length := loadWord 36
  require! 96 <= length
  require! length < 40096
  let len := length+68
  let padding := (32-(length &&& 31)) &&& 31
  require! len+padding == (← Pure.calldataLength)
  require! loadWord len == 0
  require! loadWord 68 < 256
  unchecked do
    let mut c := C.zeros
    for _ in [0:1] do
      c ← publics c
    c ← Inner.run c
    for _ in [0:1] do
      c ← deep0 c
    for _ in [0:1] do
      c ← reduceRows c
    c ← Air.permStage c
    c ← Fixed.run c
    c ← Air.run c
    require! c[C.ok] == 1
    require! thin c[C.relation] == thin c[C.claim]
    c ← Value.run c
    require! c[C.good] == 1
    -- Fixed-length internal return. Only the dispatcher supplies these
    -- words to the opening verifier. They never appear in the proof.
    return [
      c[C.value]+((← anchor) &&& 0), c[C.h], c[C.pub pAlpha], c[C.delta],
      c[C.group], c[C.point 0], c[C.point 1], c[C.point 2],
      c[C.point 3], c[C.point 4], c[C.point 5], c[C.point 6],
      c[C.point 7], c[C.point 8], c[C.point 9], c[C.point 10],
      c[C.z0 0], c[C.z0 1], c[C.z0 2], c[C.z0 3],
      c[C.b0 0], c[C.b0 1], c[C.b0 2], c[C.b0 3],
      c[C.b0 4], c[C.b0 5], c[C.b0 6], c[C.b0 7],
      c[C.b0 8], c[C.b0 9], c[C.b0 10], c[C.b0 11],
      c[C.b0 12], c[C.b0 13], c[C.b0 14], c[C.b0 15],
      c[C.b0 16], c[C.b0 17], c[C.b0 18], c[C.b0 19],
      c[C.pub (pPoint+0)], c[C.pub (pPoint+1)], c[C.pub (pPoint+2)], c[C.pub (pPoint+3)],
      c[C.pub (pPoint+4)], c[C.pub (pPoint+5)], c[C.pub (pPoint+6)], c[C.pub (pPoint+7)],
      c[C.pub (pPoint+8)], c[C.pub (pPoint+9)], c[C.pub (pPoint+10)], c[C.pub (pPoint+11)],
      c[C.pub (pPoint+12)], c[C.pub (pCoins+0)], c[C.pub (pCoins+1)], c[C.pub (pCoins+2)],
      c[C.pub (pCoins+3)], c[C.pub (pCoins+4)], c[C.pub (pCoins+5)], c[C.pub (pCoins+6)],
      c[C.pub (pCoins+7)], c[C.pub (pCoins+8)], c[C.pub (pCoins+9)], c[C.pub (pCoins+10)],
      c[C.pub (pCoins+11)], c[C.pub (pCoins+12)], c[C.pub (pCoins+13)], c[C.pub (pCoins+14)],
      c[C.pub (pCoins+15)], c[C.pub (pCoins+16)], c[C.pub (pCoins+17)], c[C.pub (pCoins+18)],
      c[C.pub pGamma0], c[C.pub pGamma1]]

end Vmless
