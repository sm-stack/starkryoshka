import Queries
open Tarn.Surface
open scoped Tarn.Surface.WordOps
open Tarn (choose)
set_option maxRecDepth 32000

namespace StageB

-- The facade pins the page digest. Every address in an instruction is
-- twelve bits, so the 4096-word workspace bounds every access even for
-- arbitrary calldata. The two programs use 2506 and 3027 live registers.
-- Five operations share each calldata load. Writes are sequential because
-- the compiler reuses a register immediately after its final read.
def project (input : Array Nat) (pos mode : Nat) : Pure Nat := Pure.withCall <| tarn_do
  unchecked do
    let mut s := Array.replicate 4096 (0 : Nat)
    for i in [0:288] do
      s[i] := input[i]
    for i in [0:8] do
      let v := loadWord (100+8*i) >>> 192
      require! v < 0xffffffff00000001
      s[S.lanes i] := v
    -- A full page consists of a two-word ABI header and 766 program
    -- words. Skip headers directly during loads. No decoded map in memory.
    let start := pos+64
    let n := choose mode 1055 916
    require! loadWord start == n
    let result := loadWord (start+32)
    require! result < 4096
    for i in [0:n] do
      s[296+i] := loadWord (start+64+32*i+64*Tarn.wdiv (i+2) 766)
    let code := start+64+32*n
    for i in [0:(choose mode 5198 4226)] do
      let w := loadWord (code+32*i+64*Tarn.wdiv (n+2+i) 766)
      s[((w >>> 36) &&& 4095)] := add (mul s[(w &&& 4095)] s[((w >>> 12) &&& 4095)])
        s[((w >>> 24) &&& 4095)]
      s[((w >>> 84) &&& 4095)] := add (mul s[((w >>> 48) &&& 4095)] s[((w >>> 60) &&& 4095)])
        s[((w >>> 72) &&& 4095)]
      s[((w >>> 132) &&& 4095)] := add (mul s[((w >>> 96) &&& 4095)] s[((w >>> 108) &&& 4095)])
        s[((w >>> 120) &&& 4095)]
      s[((w >>> 180) &&& 4095)] := add (mul s[((w >>> 144) &&& 4095)] s[((w >>> 156) &&& 4095)])
        s[((w >>> 168) &&& 4095)]
      s[((w >>> 228) &&& 4095)] := add (mul s[((w >>> 192) &&& 4095)] s[((w >>> 204) &&& 4095)])
        s[((w >>> 216) &&& 4095)]
    return s[result]
end StageB
