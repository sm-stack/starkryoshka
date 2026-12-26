import Front
open Tarn.Surface
open scoped Tarn.Surface.WordOps
open Tarn (choose weq wlt)
set_option maxRecDepth 32000

namespace StageBRvm.Value

@[internal] def sqr (x : Nat) := square x
@[internal] def scale (a x : Nat) := times1 a x
@[internal] def mul (a b : Nat) := times a b
@[internal] def dot2 (a b c d : Nat) := sum2 a b c d
@[internal] def lanes (x d d2 : Nat) := combine x d d2

-- WHIR opening of the 64 current columns and the first 20 next columns.
-- In the latter term the shift carries into the next row until a zero bit
-- absorbs it. A carry out of bit 12 is discarded.
@[internal] def projection (c : Array Nat) : Pure Nat := tarn_do
  unchecked do
    let mut eq := one
    let mut carry := one
    let mut shift := 0
    for i in [0:13] do
      let y := c[C.pub (pPoint+i)]
      let x := c[C.pub (pCoins+i)]
      let xy := mul x y
      let same := sub (one+2*xy) (x+y)
      shift := dot2 shift same carry (less x xy)
      carry := mul carry (less y xy)
      eq := mul eq same
    -- For the next row the allowed column indices are 0..15 and 16..19.
    let mut e := c[C.pub pEta]
    let mut lo := one
    let mut mid := one
    let mut zeros := one
    for j in [0:4] do
      let x := c[C.pub (pCoins+13+j)]
      let f := less one x + mul x e
      if j < 2 then
        lo := mul lo f
      else
        mid := mul mid f
        zeros := mul zeros (less one x)
      e := sqr e
    let x := c[C.pub (pCoins+17)]
    let y := c[C.pub (pCoins+18)]
    let x1 := mul x e
    let e32 := sqr e
    let all := mul mid (mul (less one x + x1) (less one y + mul y e32))
    let next := mul (less one y) (dot2 (less one x) mid x1 zeros)
    return mul lo (dot2 eq all (mul shift (sqr e32)) next)

-- Public part of native::replay, and both OOD exclusions. Keep the
-- admissibility tests on the same squaring chain used by the term.
@[internal] def terminal (c : Array Nat) (value : Nat) : Pure (Nat × Nat × Nat) := tarn_do
  unchecked do
    let mut zeroTerm := one
    let mut suffix := one
    let mut ood := c[C.pub pGamma0]
    let mut x := c[C.pub pOod]
    for i in [0:19] do
      let r := c[C.pub (pCoins+i)]
      suffix := mul suffix (mul r (sub (2*one) r))
      zeroTerm := mul zeroTerm (less one r)
      if i >= 5 then
        ood := mul ood (one + mul r (sub x one))
        x := sqr x
    let first := sub x one
    for _ in [0:11] do
      x := sqr x
    let beta := c[C.pub pBeta]
    let start := mul value beta + c[C.first]
    let proj ← projection c
    let result := sub (mul suffix start) (mul c[C.pub pV] (zeroTerm + mul beta proj + ood))
    return (result,first,sub x (ofBase 0xf7fd0e6632895a3a))

-- delta^n, n below 1024. Only used for gaps between nonzero claims.
@[internal] def power (d n : Nat) : Pure Nat := tarn_do
  unchecked do
    let mut x := d
    let mut v := one
    for i in [0:10] do
      if (n >>> i) &&& 1 == 1 then
        v := mul v x
      x := sqr x
    return v

-- The CORE_SHRINK description and program digests, big-endian field words.
table! key : Array Nat := #[
  0x6c5d0b08e4ee3fd7, 0xa3f12e970d8848ce, 0xb111c053af7187ea, 0x8ac6ff70ddb80a74,
  0xe9c5b0b735764689, 0xdae23d8cb1e60a62, 0x05c88665577221fc, 0xee1406c8b8ce1361]

-- Contiguous published triples. Each contributes x₀ + d x₁ + d² x₂.
@[internal] def triples (c : Array Nat) (acc last count : Nat) : Pure Nat := tarn_do
  unchecked do
    let d := c[C.delta]
    let d2 := sqr d
    let d3 := mul d d2
    let mut v := acc
    for i in [0:(count &&& 127)] do
      v := mul v d3 + lanes c[C.pub ((last-i) &&& 127)] d d2
    return v

-- Each WHIR message has six private lanes, six pinned zeros and a draw.
@[internal] def folds (c : Array Nat) (acc last count : Nat) : Pure Nat := tarn_do
  unchecked do
    let d := c[C.delta]
    let d2 := sqr d
    let d3 := mul d d2
    let d6 := sqr d3
    let d9 := mul d3 d6
    let mut v := acc
    for i in [0:(count &&& 15)] do
      v := dot2 v d9 (lanes c[C.pub (pCoins+last-i)] d d2) d6
    return v

@[internal] def root (c : Array Nat) (acc start : Nat) : Pure Nat := tarn_do
  unchecked do
    let mut v := acc
    for i in [0:4] do
      v := mul v c[C.delta] + c[C.roots (start+3-i)]
    return v

-- Walk claims::emit backwards. The comments give the exponent of the
-- first term after each group, including the 90 openings. All query
-- copies have value zero. Of the 669 lookup lanes only the top lambda
-- (exponents 934..936) contributes to the value.
@[internal] def claims (c : Array Nat) (value term : Nat) : Pure Nat := tarn_do
  unchecked do
    let d := c[C.delta]
    let d2 := sqr d
    let d3 := mul d d2
    let d4 := sqr d2
    let d6 := sqr d3
    let d9 := mul d6 d3
    let mut v := mul term d + c[C.rair]                         -- 1567
    v := mul v (← power d 633) + lanes c[C.rsum] d d2          -- 934
    v := mul v (← power d 37) + c[C.pub pV]                   -- 897
    v := mul v d2
    v := mul v d + ofBase 0x10d78dd8915a171d
    v := mul v d + 7*one
    v := mul v d + 11*one
    v := mul v d + 2*one                                      -- 891
    v := mul v d4 + ofBase 0x4c45414600000001
    v := mul v d4 + ofBase 0x52564d5f46530002                 -- 883
    v ← folds c v 18 9                                        -- 802
    v := mul v d3 + lanes c[C.pub pGamma1] d d2
    v := mul v (← power d 80)                                 -- 719
    v ← folds c v 9 5                                         -- 674
    v := mul v d3 + lanes c[C.pub pGamma0] d d2
    v := mul v (← power d 113)                                -- 558
    v := mul v d3 + lanes c[C.pub pOod] d d2
    v ← root c (mul v (sqr d4)) 4                          -- 543
    v ← folds c v 4 5                                         -- 498
    v := mul v d3 + lanes c[C.pub pBeta] d d2
    v := mul v (sqr d6) + lanes value d d2                 -- 483
    v ← triples c v pEta 98                                   -- 189
    for i in [0:4] do
      let j := (0x2378 >>> (4*i)) &&& 15
      v := mul v d3 + lanes c[C.pub j] d d2
    v ← triples c v 6 3
    v ← triples c v 1 2                                       -- 162
    v := mul v d6 + c[C.first]
    v ← root c (mul v d2) 0                                   -- 150
    v := mul v d9
    for i in [0:9] do
      v := mul v d3 + c[C.words (8-i)]
    for i in [0:8] do
      v := mul v d3 + ofBase key[7-i]!
    return v                                                   -- 90

-- The openings, highest first, appended to a Horner sum in d.
@[internal] def openingSum (c : Array Nat) (d start : Nat) : Pure Nat := tarn_do
  unchecked do
    let da := fixA d
    let db := fixB d
    let dc := fixC d
    let dd := fixD d
    let de := fixE d
    let df := fixF d
    let mut a0 := start >>> 160
    let mut a1 := (start >>> 80) &&& low
    let mut a2 := start &&& low
    for i in [0:90] do
      let r := c[C.opens 89 - i]
      let u := a0*da + a1*dc + a2*de
      let v := a0*db + a1*dd + a2*df
      a0 := (limb0 u + (r >>> 160)) % p
      a1 := (limb1 u v + ((r >>> 80) &&& low)) % p
      a2 := (limb2 v + (r &&& low)) % p
    return join a0 a1 a2

@[internal] def run (input : Array Nat) : Pure (Array Nat) := tarn_do
  unchecked do
    let mut c := input
    let v ← mainValue c
    let (term,a,b) ← terminal c v
    let claimed ← claims c v term
    let total ← openingSum c c[C.delta] (scale claimed 1)
    c[C.value] := total
    c[C.adm 0] := a
    c[C.adm 1] := b
    return c

end StageBRvm.Value
