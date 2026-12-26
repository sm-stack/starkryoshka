import Tarn.Prelude
open Tarn.Surface
open scoped Tarn.Surface.WordOps
set_option maxRecDepth 32000

/-
The Stage B RVM core verifier, `verify(bytes)(uint256)`. The registry passes
`abi.encodePacked(uint256(zkvmId), V, publicValuesHash, proof)`.

Work in progress (Checkpoint 2B, M2B.2): only the call layout is checked so
far and every call reverts.
-/

def verify : Pure (List Nat) := Pure.withCall <| tarn_do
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
  -- Reverts on every call until the verifier is in place.
  require! len == 0
  return [1]
