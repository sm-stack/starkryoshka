import Projection
open Tarn.Surface StageB
open scoped Tarn.Surface.WordOps
set_option maxRecDepth 32000

def verify : Pure (List Nat) := Pure.withCall <| tarn_do
  require! (← Pure.callValue) == 0
  -- verify(bytes) with one canonical dynamic tail. The largest packet
  -- fits in 250000 bytes, including the authenticated page headers.
  require! loadWord 0 >>> 224 == 0x8e760afe
  require! loadWord 4 == 32
  let length := loadWord 36
  require! length <= 250000
  let len := length+68
  let padding := (32-(length &&& 31)) &&& 31
  require! len+padding == (← Pure.calldataLength)
  require! loadWord len == 0
  let mode := loadWord 68
  require! mode < 2
  let mapBytes := Tarn.choose mode 200736 165056
  require! len >= mapBytes+proofAt+2576
  -- All state transitions preserve the exact size of S.zeros (464).
  -- Fixed reads are S.ok, cursor, beta, nextRoot and the first node.
  unchecked do
    let t ← reduceRows S.zeros
    let s ← columns t
    let ok := s[S.ok]
    require! ok == 1
    let o ← opening s
    let r ← sumcheck o 0 4
    let a ← ood r
    let q ← queries a 0
    let good := q[S.ok]
    require! good == 1
    require! q[S.nodes 0] == loadWord proofAt
    let c ← combine q
    let f ← sumcheck c 4 9
    let b ← terminal f
    let result ← queries b 1
    let valid := result[S.ok]
    require! valid == 1
    require! result[S.nodes 0] == result[S.nextRoot]
    let pos := result[S.cursor]
    require! pos+mapBytes == len
    let rhs ← residual result
    let beta := result[S.beta]
    let projected ← project result pos mode
    require! rhs == mul beta projected
    return [1]
