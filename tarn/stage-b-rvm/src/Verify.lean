import Front
import Rvm
import Air
import Value
import Kernel0
import Kernel1
import Final
open Tarn.Surface StageBRvm
open scoped Tarn.Surface.WordOps
open Tarn (wiszero)
set_option maxRecDepth 32000

namespace StageBRvm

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
    for _ in [0:1] do
      c ← deep0 c
    for _ in [0:1] do
      c ← reduceRows c
    c ← Rvm.run c
    c ← Air.run c
    require! c[C.ok] == 1
    require! c[C.rok] == 1
    require! thin c[C.relation] == thin c[C.claim]
    c ← Value.run c
    -- The out-of-domain point of WHIR round one is admissible.
    require! wiszero (thin c[C.adm 0]) == 0
    require! wiszero (thin c[C.adm 1]) == 0
    -- The BEEP opening, in two satellites that read the proof from b.
    let mut b := Beep.B.zeros
    b[Beep.B.h] := c[C.h]
    b[Beep.B.claim] := c[C.value]
    b[Beep.B.root] := loadWord proofAt
    b[Beep.B.len] := len - pcsAt
    for j in [0:24] do
      b[Beep.B.b0 j] := c[C.b0 j]
    for t in [0:4] do
      b[Beep.B.y0 t] := c[C.y0 t]
      b[Beep.B.z0 t] := c[C.z0 t]
    for i in [0:256] do
      let k := 4*i
      b[Beep.B.data 0 + (k &&& 1023)] := loadWord (pcsAt+32*k)
      b[Beep.B.data 1 + (k &&& 1023)] := loadWord (pcsAt+32*k+32)
      b[Beep.B.data 2 + (k &&& 1023)] := loadWord (pcsAt+32*k+64)
      b[Beep.B.data 3 + (k &&& 1023)] := loadWord (pcsAt+32*k+96)
    b ← Beep.openStage b
    b ← Fin.finalStage b
    require! b[Beep.B.ok] == 1
    require! b[Beep.B.fok] == 1
    -- The functional at the coins against the final polynomial.
    for j in [0:11] do
      c[C.bcoins j] := b[Beep.B.coins j]
    let fin := pcsAt + b[Beep.B.fin]
    for j in [0:128] do
      c[C.poly j] := wide (loadWord (fin+24*j))
    c ← Kernel0.run c
    c ← Kernel1.run c
    let total := times1 c[C.ktotal 0] 1 + times1 c[C.ktotal 1] 1
    require! thin (sub b[Beep.B.claim] b[Beep.B.rest]) == thin total
    return [1 + ((← anchor) &&& 0)]

end StageBRvm
