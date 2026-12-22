import Queries
open Tarn.Surface
open scoped Tarn.Surface.WordOps
open Tarn (choose)
set_option maxRecDepth 32000

namespace StageB

-- The facade checks the ordered page hashes. Each operand and destination
-- is an 11-bit register. The 2048-word array also bounds malformed calls.
-- A word contains 7 products, 5 FMAs + a product, 3 two-term dots + a
-- product, 2 four-term dots + a product, or a single ten-term dot.
def project (input : Array Nat) (pos mode : Nat) : Pure Nat := Pure.withCall <| tarn_do
  unchecked do
    let mut s := Array.replicate 2048 (0 : Nat)
    for i in [0:288] do
      s[i] := input[i]
    for i in [0:8] do
      let v := loadWord (100+8*i) >>> 192
      require! v < 0xffffffff00000001
      s[S.lanes i] := v
    -- All constants fit on page zero. Four 24-byte values occupy
    -- three words. 296 + 608 fits below the register bound.
    let start := pos+64
    let n := choose mode 608 524
    require! loadWord start == n
    let result := loadWord (start+32)
    require! result < 2048
    for i in [0:n] do
      s[296+i] := field (start+64+24*i)
    let code := start+64+24*n
    let skip := choose mode 458 395
    for i in [0:(choose mode 1820 1539)] do
      let w := loadWord (code+32*i+64*Tarn.wdiv (skip+i) 766)
      let kind := w >>> 253
      if kind == 0 then
        s[(w &&& 2047)] := mul s[((w >>> 11) &&& 2047)] s[((w >>> 22) &&& 2047)]
        s[((w >>> 33) &&& 2047)] := mul s[((w >>> 44) &&& 2047)] s[((w >>> 55) &&& 2047)]
        s[((w >>> 66) &&& 2047)] := mul s[((w >>> 77) &&& 2047)] s[((w >>> 88) &&& 2047)]
        s[((w >>> 99) &&& 2047)] := mul s[((w >>> 110) &&& 2047)] s[((w >>> 121) &&& 2047)]
        s[((w >>> 132) &&& 2047)] := mul s[((w >>> 143) &&& 2047)] s[((w >>> 154) &&& 2047)]
        s[((w >>> 165) &&& 2047)] := mul s[((w >>> 176) &&& 2047)] s[((w >>> 187) &&& 2047)]
        s[((w >>> 198) &&& 2047)] := mul s[((w >>> 209) &&& 2047)] s[((w >>> 220) &&& 2047)]
      else
        if kind == 1 then
          let v4 := add (mul s[((w >>> 22) &&& 2047)] s[((w >>> 33) &&& 2047)]) s[((w >>> 11) &&& 2047)]
          s[(w &&& 2047)] := v4
          let v8 := add (mul s[((w >>> 66) &&& 2047)] s[((w >>> 77) &&& 2047)]) s[((w >>> 55) &&& 2047)]
          s[((w >>> 44) &&& 2047)] := v8
          let v12 := add (mul s[((w >>> 110) &&& 2047)] s[((w >>> 121) &&& 2047)]) s[((w >>> 99) &&& 2047)]
          s[((w >>> 88) &&& 2047)] := v12
          let v16 := add (mul s[((w >>> 154) &&& 2047)] s[((w >>> 165) &&& 2047)]) s[((w >>> 143) &&& 2047)]
          s[((w >>> 132) &&& 2047)] := v16
          let v20 := add (mul s[((w >>> 198) &&& 2047)] s[((w >>> 209) &&& 2047)]) s[((w >>> 187) &&& 2047)]
          s[((w >>> 176) &&& 2047)] := v20
          s[((w >>> 220) &&& 2047)] := mul s[((w >>> 231) &&& 2047)] s[((w >>> 242) &&& 2047)]
        else
          if kind == 2 then
            let v4 := add (mul s[((w >>> 22) &&& 2047)] s[((w >>> 33) &&& 2047)]) s[((w >>> 11) &&& 2047)]
            let v6 := add (mul s[((w >>> 44) &&& 2047)] s[((w >>> 55) &&& 2047)]) v4
            s[(w &&& 2047)] := v6
            let v10 := add (mul s[((w >>> 88) &&& 2047)] s[((w >>> 99) &&& 2047)]) s[((w >>> 77) &&& 2047)]
            let v12 := add (mul s[((w >>> 110) &&& 2047)] s[((w >>> 121) &&& 2047)]) v10
            s[((w >>> 66) &&& 2047)] := v12
            let v16 := add (mul s[((w >>> 154) &&& 2047)] s[((w >>> 165) &&& 2047)]) s[((w >>> 143) &&& 2047)]
            let v18 := add (mul s[((w >>> 176) &&& 2047)] s[((w >>> 187) &&& 2047)]) v16
            s[((w >>> 132) &&& 2047)] := v18
            s[((w >>> 198) &&& 2047)] := mul s[((w >>> 209) &&& 2047)] s[((w >>> 220) &&& 2047)]
          else
            if kind == 3 then
              let v4 := add (mul s[((w >>> 22) &&& 2047)] s[((w >>> 33) &&& 2047)]) s[((w >>> 11) &&& 2047)]
              let v6 := add (mul s[((w >>> 44) &&& 2047)] s[((w >>> 55) &&& 2047)]) v4
              let v8 := add (mul s[((w >>> 66) &&& 2047)] s[((w >>> 77) &&& 2047)]) v6
              let v10 := add (mul s[((w >>> 88) &&& 2047)] s[((w >>> 99) &&& 2047)]) v8
              s[(w &&& 2047)] := v10
              let v14 := add (mul s[((w >>> 132) &&& 2047)] s[((w >>> 143) &&& 2047)]) s[((w >>> 121) &&& 2047)]
              let v16 := add (mul s[((w >>> 154) &&& 2047)] s[((w >>> 165) &&& 2047)]) v14
              let v18 := add (mul s[((w >>> 176) &&& 2047)] s[((w >>> 187) &&& 2047)]) v16
              let v20 := add (mul s[((w >>> 198) &&& 2047)] s[((w >>> 209) &&& 2047)]) v18
              s[((w >>> 110) &&& 2047)] := v20
              s[((w >>> 220) &&& 2047)] := mul s[((w >>> 231) &&& 2047)] s[((w >>> 242) &&& 2047)]
            else
                let v4 := add (mul s[((w >>> 22) &&& 2047)] s[((w >>> 33) &&& 2047)]) s[((w >>> 11) &&& 2047)]
                let v6 := add (mul s[((w >>> 44) &&& 2047)] s[((w >>> 55) &&& 2047)]) v4
                let v8 := add (mul s[((w >>> 66) &&& 2047)] s[((w >>> 77) &&& 2047)]) v6
                let v10 := add (mul s[((w >>> 88) &&& 2047)] s[((w >>> 99) &&& 2047)]) v8
                let v12 := add (mul s[((w >>> 110) &&& 2047)] s[((w >>> 121) &&& 2047)]) v10
                let v14 := add (mul s[((w >>> 132) &&& 2047)] s[((w >>> 143) &&& 2047)]) v12
                let v16 := add (mul s[((w >>> 154) &&& 2047)] s[((w >>> 165) &&& 2047)]) v14
                let v18 := add (mul s[((w >>> 176) &&& 2047)] s[((w >>> 187) &&& 2047)]) v16
                let v20 := add (mul s[((w >>> 198) &&& 2047)] s[((w >>> 209) &&& 2047)]) v18
                let v22 := add (mul s[((w >>> 220) &&& 2047)] s[((w >>> 231) &&& 2047)]) v20
                s[(w &&& 2047)] := v22
    return s[result]
end StageB
